# -*- coding: utf-8 -*-
"""공개용 패류독소 지도 갱신

과학원 속보 게시판에서 새 속보를 읽어 data.js 에 더한다.
한 지점의 정확한 농도와 양식장 면허번호는 저장하지 않으며, 받은 PDF 는 읽은 뒤 지운다.
"""
import html, json, os, re, sys, tempfile, time, unicodedata
from collections import Counter
from datetime import datetime
from urllib.parse import urljoin
from urllib.robotparser import RobotFileParser

import pdfplumber
import requests

HERE = os.path.dirname(os.path.abspath(__file__))
DATA_JS = os.path.join(HERE, "data.js")
PLACES = json.load(open(os.path.join(HERE, "places.json"), encoding="utf-8"))
SITE = "https://www.nifs.go.kr"
LIST_URL = SITE + "/board/actionBoard0021List.do"
FILE_PATH = "/cmmnFile/fileDownloadStat.do"
AGENT = "toxin-map"
HEADERS = {"User-Agent": "toxin-map/3.0 (+https://github.com/ananias93-ops/toxin-map)"}
DELAY = 1.5
PAUSE = 60
FROM = "2022"            # 공개 화면에 담는 첫 해
MAX_PAGES = 8


# ── 속보 해석 ────────────────────────────────────────
VERSION = 11
flat = lambda s: re.sub(r"\s+", "", s or "")


def norm(s):
    return unicodedata.normalize("NFKC", s or "").replace("µ", "μ").replace("㎍", "μg")


class Places:
    def __init__(self):
        self.sites = PLACES["sites"]
        self.farms = [dict(zip(("lcns_no", "addr", "sgg_nm", "lat", "lng"), f)) for f in PLACES["farms"]]

    def village(self, text, city):
        for word, c, key in VILLAGES:
            if c == city and word in text:
                h = [f for f in self.farms if c in f["sgg_nm"] + f["addr"] and key in f["addr"]]
                if h:
                    la, ln = sorted(f["lat"] for f in h), sorted(f["lng"] for f in h)
                    lab = word.replace("진해구", "진해 ")
                    return {"id": None, "k": "마을:" + c + word, "lab": lab, "full": c + " " + lab, "pos": [la[len(h) // 2], ln[len(h) // 2]], "src": "마을 이름으로 어림"}
        return None

    def station(self, no, region, place):
        """번호와 지명이 모두 맞을 때만 그 정점으로 본다. (개별 시료에 같은 번호가 쓰이는 경우가 있음)"""
        k = re.sub(r"-[OS]$", "", no)
        text = flat(region) + flat(place)
        for c in (k, re.sub(r"-A$", "", k)):
            s = self.sites.get(c)
            if s and (any(flat(x) in text for x in s["keys"]) or (flat(place) in ("", "-") and s["city"].split()[-1] in text)):
                return c
        # 번호가 없거나 처음 보는 번호: 세 글자 이상 지명이 한 정점에만 맞을 때
        if k == "-" or k not in self.sites:
            hit = [c for c, s in self.sites.items() if any(len(flat(x)) >= 3 and flat(x) in text for x in s["keys"])]
            if len(hit) == 1:
                return hit[0]
        return None

    def by_name(self, seg, city):
        """금지해역 문장의 지명 → 정점 번호"""
        t, best = flat(seg), []
        for k, s in self.sites.items():
            n = max((len(flat(x)) for x in s["keys"] if flat(x) in t), default=0)
            if n:
                best.append((city in s["city"] if city else True, n, k))
        if not best:
            return None
        best.sort(reverse=True)
        return best[0][2]

    def attach(self, no, region, place):
        """시료 한 줄을 지도 위 한 지점에 붙인다.

        면허번호가 적힌 시료는 그 양식장 위치에 따로 찍고, 양식장을 못 찾으면 정점 또는 마을에 묶는다.
        같은 양식장은 속보마다 표기가 달라도 같은 지점이 되도록 면허번호로 식별한다.
        """
        t = flat(region) + flat(place)
        m = LICENCE.search(flat(place))
        lic = ""
        if m:
            area, kind, num = m[1] or "", m[2] or ("마을" if not m[1] else ""), m[4]
            lic = (kind + " " if kind else "") + num + "호"
            if area:
                want = num if area.startswith("거제") else ("진해구" if "진해" in area else area) + kind + "제" + num + "호"
                hit = [f for f in self.farms if re.sub(r"\s|양식", "", f["lcns_no"]) == want
                       and (not area.startswith("거제") or ("거제" in f["sgg_nm"] and not kind))]
                if len(hit) == 1:
                    f = hit[0]
                    lab = f["addr"].split()[-1] + " " + lic
                    return {"id": None, "k": "면허:" + want, "lab": lab, "full": f["sgg_nm"].split()[-1] + " " + lab + " 양식장",
                            "pos": [f["lat"], f["lng"]], "src": "양식장 면허번호"}
        elif "잠수기" in t:
            lic = "잠수기"
        extra = {"lic": lic} if lic else {}
        for word, city, key in AREAS:
            if word in t:
                h = [f for f in self.farms if city in f["sgg_nm"] and key in f["addr"]]
                if h:
                    la, ln = sorted(f["lat"] for f in h), sorted(f["lng"] for f in h)
                    lab = word.replace("진해구", "진해 ")
                    return dict(extra, id=None, k="마을:" + word, lab=lab, full=city + "시 " + lab + " 해역", pos=[la[len(h) // 2], ln[len(h) // 2]], src="마을 이름으로 어림")
        k = self.station(no, region, place)
        if not k:
            k = next((c for w, c in NEAR if w in t and c in self.sites), None)
        if k:
            return dict(extra, id=k)
        # 번호가 어긋났거나 처음 보는 번호라도 시군과 정점 이름이 분명하면 그 정점으로 본다
        full = re.sub(r"\s*\([^)]*\)", "", (region + " " + place)).strip()
        m = OLD_CITY_RE.search(flat(place)) or OLD_CITY_RE.search(flat(region)) or re.search(r"(통영)", "통영" if "사량" in full else "")
        if len(flat(place)) > 22:                 # 여러 칸이 한 줄로 합쳐진 경우는 추측하지 않는다
            m = None
        if m:
            h = old_match(place, OLD_CITY.get(m[1], m[1]), self)
            if h and h.get("id"):
                return dict(extra, id=h["id"])
            h = self.village(flat(region) + flat(place), OLD_CITY.get(m[1], m[1]))
            if h:
                return dict(extra, **h)
        return dict(extra, id=None, k="기타:" + flat(full), lab=full.split()[-1], full=full, pos=None, src=None)


LICENCE = re.compile(r"\((?:(진해구?|마산합포구|마산|거제시?)(한정협동|한정마을|한정|협동|마을)?|마을어[업장])(양식)?(?:제)?(\d+)호\)")
AREAS = [("초리도", "창원", "초리"), ("진해구수도", "창원", "수도"), ("잠도", "창원", "잠도"), ("연구리", "거제", "연구"),
         ("사곡리", "거제", "사곡"), ("학산리", "거제", "학산")]
# 정점 번호가 없는 마을: 어장정보의 같은 마을 양식장 가운데쯤으로 어림한다 (속보에 적힌 이름, 시군, 어장 주소의 낱말)
VILLAGES = [(w, c, k or w) for w, c, k in (("돈지", "통영", 0), ("금평", "통영", 0), ("읍덕", "통영", 0), ("미남", "통영", 0), ("장평", "통영", 0), ("삼화", "통영", 0),
    ("유호", "거제", 0), ("구영", "거제", 0), ("어온", "거제", 0), ("실전", "거제", 0), ("송진포", "거제", 0), ("농소", "거제", 0), ("학동", "거제", 0), ("오량", "거제", 0),
    ("소고도", "창원", 0), ("행암", "창원", 0), ("웅도", "창원", 0), ("부도", "창원", 0), ("진해구우도", "창원", "우도"), ("원전", "창원", "심리"), ("창포", "창원", 0), ("고현", "창원", 0), ("요장", "창원", 0),
    ("용정", "고성", 0), ("장좌", "고성", 0), ("덕명", "고성", 0), ("덕호", "고성", 0), ("양화금", "남해", 0), ("동천", "남해", 0), ("장포뒤", "남해", "양화금"), ("평사", "여수", 0), ("율림", "여수", 0), ("이목", "여수", 0),
    ("주전", "울산", 0), ("방어진", "울산", "방어"), ("구룡포", "포항", 0), ("흥해", "포항", 0), ("영도", "부산", 0), ("격포", "부안", 0), ("심원", "고창", 0), ("동호", "고창", 0),
    ("파도리", "태안", 0), ("신온", "태안", 0), ("주문진", "강릉", 0), ("대부", "안산", 0), ("원산도", "보령", 0), ("사호", "보령", 0), ("월호", "서천", 0), ("송석", "서천", 0), ("죽산", "서천", 0))]
NEAR = [("구복리", "32"), ("난포", "33"), ("명동해역", "37"), ("진해구명동", "37"), ("창원시송도", "29"), ("외산리", "28"), ("창호리", "22"), ("성포리", "21"), ("사등리", "21"), ("심리", "33-1"), ("창원시내포", "29-1")]
NUM = r"(\d+(?:\.\d+)?)"
CITY = r"(부산|창원|거제|통영|고성|남해|여수|고흥|울산|포항|영덕|사천|하동|광양|인천|군산|보령|서산|당진|태안|제주|서귀포|완도|해남|보성|장흥|진도|신안|무안|고창)(?:광역)?(?:시|군)"


def value(t):
    t = re.sub(r"(?<=\d),(?=\d{3}(?!\d))", "", t)          # 천 단위 쉼표: 1,354 → 1354
    m = re.search(NUM + r"\s*(?:[~∼～\-–]\s*" + NUM + r")?\s*(mg\s*/\s*kg|μg\s*/\s*100\s*g|μg\s*/\s*kg)", t)
    if not m:
        return None, None
    u = flat(m[3])
    k = .01 if "100" in u else .001 if u == "μg/kg" else 1
    a, b = float(m[1]) * k, float(m[2] or m[1]) * k
    return round(min(a, b), 4), round(max(a, b), 4)


def status(t):
    t = flat(t)
    return "over" if "초과" in t else "under" if "이하" in t else "none" if "불검출" in t else None


def day(t):
    return [("%s-%02d-%02d" % (a, int(b), int(c))) for a, b, c in re.findall(r"(20\d\d)\s*[.년]\s*(\d{1,2})\s*[.월]\s*(\d{1,2})", t)]


def number(t, base):
    """'6-O(8.3.)' → 번호 6-O 와 채취일 8월 3일, '261)' → 번호 26 과 각주 1)"""
    t, when = flat(t), None
    m = re.search(r"\((\d{1,2})\.(\d{1,2})\.?\)", t)
    if m:
        t = t[:m.start()] + t[m.end():]
        if base:
            y = int(base[:4]) - (int(m[1]) > int(base[5:7]))
            when = "%d-%02d-%02d" % (y, int(m[1]), int(m[2]))
    if t.endswith(")") and "(" not in t:
        t = re.sub(r"\d\)$", "", t)
    return t, when


def split_names(text):
    text = re.sub(r"\([^)]*\)", lambda m: m[0] if "수정" in m[0] else " ", text)
    text = re.sub(r"(연안|해역)\s*$", "", text.strip())
    return [x for x in re.split(r"\s*,\s*|\s*및\s*", text) if x.strip()]


def match_names(text, places):
    ids, miss, city = [], [], ""
    for seg in split_names(text):
        m = re.search(CITY, flat(seg))
        city = m[1] if m else city
        k = places.by_name(seg, city)
        if not k and city:
            k = (old_match(seg, city, places) or {}).get("id")
        (ids if k else miss).append(k or seg.strip())
    return ids, miss


def parse(path, title, places):
    with pdfplumber.open(path) as pdf:
        texts, tables = [], []
        for p in pdf.pages[:14]:
            t = norm(p.extract_text())
            texts.append(t)
            if "조사정점" in flat(t) or "조사결과" in flat(t):
                tables += p.extract_tables()
            if "알림" in flat(t)[-900:] and "학술지" in t:
                break
    text = "\n".join(texts)
    head = title + text[:300]
    toxin = "ASP" if "기억상실" in head else "DSP" if "설사" in head else "PSP"
    m = re.search(r"(20\d\d)-(\d+)\s*차", title)
    b = {"toxin": toxin, "series": m[1] if m else None, "no": int(m[2]) if m else None, "date": (day(title) or day(text) or [None])[0],
         "title": title, "from": None, "to": None, "total": None, "rows": [], "stated": True, "bans": [], "requests": [], "review": []}
    m = re.search(r"시료\s*채취\s*일시\s*:?\s*(.+)", text)
    if m:
        y = re.search(r"20\d\d", m[1])
        ds = day(m[1]) or []
        for a, c in re.findall(r"[~∼～]\s*(\d{1,2})\s*월\s*(\d{1,2})\s*일", m[1]):   # 뒤쪽 연도가 생략된 경우
            if y:
                ds.append("%s-%02d-%02d" % (y[0], int(a), int(c)))
        if ds:
            b["from"], b["to"] = ds[0], ds[-1]
    m = re.search(r"조사\s*시료\s*:?\s*총\s*(\d+)", text)
    b["total"] = int(m[1]) if m else None

    # 1) 지점별 표
    region, groups, sp_head = "", [], ""
    for t in tables:
        for r in t:
            r = [norm(c) for c in r]
            if len(r) == 5 and flat(r[2]) != "조사정점" and status(r[4]):
                region = " ".join(r[0].split()) or region
                place, sp = " ".join(r[1].split()), re.sub(r"^활", "", flat(r[3]))
                no, when = number(r[2], b["date"])
                row = dict(places.attach(no, region, place), no=no, species=sp, status=status(r[4]))
                if when:
                    row["day"] = when
                b["rows"].append(row)
            elif len(r) == 1:                       # 품종별 문장 칸
                c = r[0].strip()
                if re.match(r"^[․·∙‧.•]", c):
                    for s in re.split(r"(?:^|\n)\s*[․·∙‧.•]\s*", c):
                        s = " ".join(s.split())
                        lo, hi = value(s)
                        if s and lo is not None and status(s) in ("over", "under"):
                            groups.append({"sp": sp_head, "st": status(s), "lo": lo, "hi": hi, "where": s})
                elif len(c) < 60:
                    sp_head = flat(c)
    # 2) 문장에 적힌 농도 범위를 해당 지점에 붙인다
    for g in groups:
        ids, _ = match_names(re.split(r"연안|에서", g["where"])[0] if len(groups) == 1 else re.sub(r"(연안|해역)?\s*에서.*", "", g["where"]), places)
        rows = [r for r in b["rows"] if r["status"] == g["st"] and r["species"] in g["sp"].split(",") and "lo" not in r]
        same = [x for x in groups if x["st"] == g["st"] and x["sp"] == g["sp"]]
        if len(same) > 1:
            rows = [r for r in rows if r["id"] in ids]
        for r in rows:
            r.update(lo=g["lo"], hi=g["hi"], n=len(rows))
    # 3) 금지해역 (1쪽)
    if toxin == "PSP":
        mode, cur = None, None
        found = False
        for ln in texts[0].split("\n") if texts else []:
            f = flat(ln)
            if re.search(r"유통하시는|학술지|패류독소관리와관련|^[<\[(※□○*]*알림", f):      # 쪽 아래의 알림 문구
                mode, cur = None, None
                continue
            if len(f) < 25 and "해역" in f and re.search(r"금지|해제", f) and not re.match(r"^[-(]", f):
                mode = "lift" if "해제" in f else "requests" if "요청" in f else "bans"
                found = found or mode == "bans"
                cur = None
            elif mode and re.match(r"^\s*[-–]\s*\D?", ln) and not re.fullmatch(r"-\d+-", f):
                body = re.sub(r"^\s*[-–]\s*", "", ln).strip()
                if flat(body).startswith("없음") or not body:
                    cur = None; continue
                cur = {"text": body}
                if mode != "lift":
                    b[mode].append(cur)
            elif cur and f and not re.match(r"^\d", f) and not re.fullmatch(r"-?\d+-?", f):
                cur["text"] += " " + ln.strip()
        if not found:
            # 원문에 항목 자체가 없는 속보가 있다. 있는데 못 읽은 경우만 확인 대상으로 남긴다.
            b["stated"] = False
            if "채취금지해역" in flat(texts[0]):
                b["review"].append("금지해역 항목을 읽지 못했습니다.")
        for x in b["bans"] + b["requests"]:
            x["text"] = re.sub(r"\s*-\s*\d+\s*-\s*$", "", x["text"])
            m = re.match(r"\((\d{1,2})\.\s*(\d{1,2})\.?\)\s*(.*)", x["text"])
            x["since"] = "%02d-%02d" % (int(m[1]), int(m[2])) if m else None
            x["ids"], miss = match_names(m[3] if m else x["text"], places)
            if miss:
                b["review"].append("금지해역 위치 미확인: " + ", ".join(miss))
    if not b["rows"]:
        b["review"].append("지점별 표를 읽지 못했습니다." if "조사정점" in flat(text) else "이 속보 원문에는 지점별 표가 없습니다.")
    elif b["total"] and len(b["rows"]) != b["total"]:
        b["review"].append("원문의 조사시료는 %d점인데 표에서 읽은 것은 %d점입니다." % (b["total"], len(b["rows"])))
    b["raw"] = text if b["review"] else ""
    return b


OLD_VERSION = 2
# ── 옛 속보(2020년까지) 해석: 첨부 PDF 가 없고 게시글 본문에 문장으로 적혀 있다 ──
SPECIES = ["진주담치", "담치류", "담치", "왕우럭조개", "코끼리조개", "우럭조개", "개조개", "키조개", "피조개", "새조개", "맛조개", "새꼬막", "참꼬막", "꼬막", "바지락",
           "미더덕", "가리비", "홍합", "재첩", "백합", "동죽", "멍게", "오만둥이", "전복", "대합", "소라", "굴"]
SP = "(?:%s)(?:류)?" % "|".join(SPECIES)
SPS = SP + r"(?:\s*(?:,|및|과|와|·)\s*" + SP + ")*"
OLD_CITY = {"마산": "창원", "진해": "창원", "마산합포": "창원", "합포": "창원"}
OLD_CITY_RE = re.compile(r"(부산|창원|마산|진해|거제|통영|고성|남해|여수|고흥|울산|포항|영덕|사천|하동|광양|인천|군산|보령|서산|당진|태안|제주|서귀포|완도|해남|보성|장흥|진도|신안|무안|고창|강릉|목포|부안|서천|경주|울진|양양|속초|삼척|동해|강진|순천|화성|안산)(?:광역|특별)?(?:시|군)")
# 지금 정점 이름과 표기가 다른 옛 이름
OLD_NAME = [("111", "거제", "시방"), ("112", "거제", "능포"), ("113", "거제", "장승포"), ("114", "거제", "지세포"), ("116", "거제", "구조라"), ("37", "창원", "명동"),
            ("34", "창원", "덕동"), ("33", "창원", "난포"), ("32", "창원", "구복"), ("34-1", "창원", "옥계"), ("33-1", "창원", "심리"), ("3", "통영", "사량도"), ("4", "통영", "북만"), ("5", "통영", "남만"),
            ("66", "남해", "미조"), ("21", "거제", "사등리"), ("21", "거제", "가조도"), ("20", "통영", "가조도"), ("2", "고성", "고성만"), ("83", "남해", "강진만중앙"),
            ("40", "부산", "가덕도"), ("142", "영덕", "강구"), ("15", "통영", "지도리"), ("88", "남해", "단항")]
OLD_VAL = r"\(?\s*\d[\d,.]*\s*(?:[~\-–]\s*\d[\d,.]*\s*)?(?:μg\s*[/.]\s*100\s*g|mg\s*/\s*kg)\s*\)?"
OLD_STATE = re.compile(r"기준치?\s*(?:를|을)?\s*(?:대량\s*)?(?P<a>초과|이상|이하|미만)|(?<=에서 )(?P<c>초과|이하)(?=\s*검출)|(?P<b>불검출|미검출|검출\s*되지\s*않)")
OLD_TAIL = re.compile(r"(?:\s|" + OLD_VAL + r"|\(\s*\)|하였(?:고|으며|습니다|다)|(?:으로|가|이)?\s*검출|되(?:었|였)(?:고|으며|습니다|다)|되어|된|하여|했(?:고|으며|습니다)|습니다|입니다|이며|이고|았(?:고|으며|습니다|다)|음|함|[,.()·])*")


def old_text(page):
    """게시글 화면에서 속보 본문만 꺼낸다. (<담치류> 처럼 꺾쇠로 적힌 글자는 남긴다)"""
    page = re.sub(r"<!--.*?-->|<(script|style)\b.*?</\1>", " ", page, flags=re.S | re.I)
    page = re.sub(r"[\s\u3000]+", " ", page)
    page = re.sub(r"<br\s*/?>|</(?:p|div|tr|li|h\d)>", "\n", page, flags=re.I)
    t = html.unescape(re.sub(r"</?[a-zA-Z!?][^<>]*>", "", page))
    t = norm(t).replace("\ufeff", "").replace("\u200b", "")
    t = "\n".join(x for x in (re.sub(r"[ \t\xa0]+", " ", l).strip() for l in t.split("\n")) if x)
    i = [m.start() for m in re.finditer(r"국립수산과학원에서", t)]
    s = next((k for k in i if re.search(r"20\d\d ?년", t[k:k + 40])), None)
    if s is None:
        m = re.search(r"□?\s*발생\s*상황\s*(?=\n)", t)
        if not m:
            return ""
        t, s = "본문\n" + t[m.start():].strip(), 0
    t = t[s:]
    e = re.search(r"\n(?:다음글|이전글|목록|본 저작물은)", t)
    return t[:e.start()] if e else t


def old_fix(t):
    t = re.sub(r"[∼～〜]", "~", t)
    t = re.sub(r"\bug\b|(?<=\d)\s*ug", "μg", t)
    t = re.sub(r"μg\s*[/.]\s*1\s*0\s*0\s*g", "μg/100g", t)
    t = re.sub(r"불\s+검출", "불검출", t)
    t = t.replace("검춘", "검출")
    t = re.sub(r"(?:^|(?<=\s))[OoＯ]\s*(?=(?:" + SPS + r")\s*:|(?:미)?발생|패류채취)", "\n○ ", t, flags=re.M)     # 글머리표를 영문 O 로 적은 경우
    t = "\n".join(x for x in (l.strip() for l in t.split("\n")) if x)
    t = re.sub(r"에서\s*조사한\s*(?=[가-힣])", "의 ", t)
    # '당동(담치류, 굴) 외산리(담치류)에서 불검출' → 패종별로 나눈 줄
    out = []
    for ln in t.split("\n"):
        x = re.findall(r"([^()]*(?:\([^()]*\)[^()]*?)??)\(\s*(" + SPS + r")\s*\)", ln)
        s = re.search(r"\)[^()]*에서(?:는)?\s*(불검출|기준치\s*(?:초과|이하)[^,]*)", ln)
        if len(x) > 1 and s:
            c = ""
            for where, sp in x:
                where = re.sub(r"^[\s,○\-]*(?:및\s*)?", "", where)
                # 앞쪽에 패종 없이 적힌 지점들(거제시 동부(시방, 능포), ...)은 따로 떼어 바로 위 패종을 따르게 한다
                n = re.match(r"(.*\([^()]*\))\s*,\s*(.+)$", where)
                if n:
                    out.append("- %s에서 %s" % (n[1], s[1]))
                    where = n[2]
                m = OLD_CITY_RE.search(where)
                c = m[0] if m else c
                out.append("- %s의 %s에서 %s" % (where if m or not c else c + " " + where, sp, s[1]))
        else:
            out.append(ln)
    t = "\n".join(out)
    t = re.sub(r"되\s+(?=었|였)", "되", t)
    return t


def old_match(seg, city, places):
    f, best = flat(seg), None
    for k, s in places.sites.items():
        if city and city not in s["city"] or ("강원" in s["city"]) != ("강원" in f):
            continue
        for x in s["keys"]:
            if flat(x) in f and (city or len(flat(x)) > 2) and (not best or len(flat(x)) > best[0]):
                best = (len(flat(x)), k)
    for k, c, x in OLD_NAME:
        if x in f and (c == city or not city and k in ("111", "112", "113", "114", "116")) and k in places.sites and not best:      # 정점 이름이 직접 적혀 있으면 그것이 먼저다
            best = (len(x), k)
    if best and not re.search(r"장포\s*뒤", seg):
        return {"id": best[1]}
    for word, c, key in AREAS:
        if word in f and c == city:
            return {k: v for k, v in places.attach("-", c + "시", word).items() if k != "lic"}
    return places.village(f, city)


def old_places(text):
    """'경남 거제시(석포리, 하청리 및 대곡리), 고성군 당동 연안' → [(시군, 지명, 농도)]"""
    text = re.sub(r"등\s*\d+\s*개소", " ", text)
    text = re.sub(r"^\W*(?:그러나|또한|한편|그리고)[,\s]*", "", text)
    vals = []

    def keep(m):
        vals.append(value(m[0]))
        return "§%d§" % (len(vals) - 1)
    text = re.sub(OLD_VAL, keep, text)
    # 괄호 안에 지명이 여럿이거나 앞이 시군이면 펼친다
    def spread(m):
        head, inner = m[1].strip(), m[2]
        last = head.split()[-1] if head.split() else ""
        parts = [x for x in re.split(r"\s*,\s*|\s*및\s*|(?<=[가-힣])[와과]\s+", inner) if x.strip()]
        if re.search(r"(시|군)$", last) or len(parts) > 1:
            return ", ".join(head + " " + p for p in parts)
        return head + " " + inner
    text = re.sub(r"([^,()]*?)\(([^()]*)\)", spread, text)
    out, city = [], ""
    for seg in re.split(r"\s*,\s*|\s*및\s*|\s*그리고\s*|(?<=[가-힣])[와과]\s+|\s*~\s*|에서(?:는)?\s+(?=\S)", text):
        v = None
        m = re.search(r"§(\d+)§", seg)
        if m:
            v = vals[int(m[1])]
            seg = seg.replace(m[0], " ")
        seg = re.sub(r"\s+", " ", re.sub(r"에서(?:는|도)?\s*$|[.:]", " ", seg)).strip(" -")
        m = OLD_CITY_RE.search(seg) or re.search(r"(?:^|\s)(거제|남해|통영|창원)(?=\s|창선)", seg) or re.search(r"(마산합포|합포|진해)구", seg)
        if m:
            city = OLD_CITY.get(m[1], m[1])
        name = re.sub(r"(?:연안|해역|해상|지선|일원|일대|지역|일부|전체|모든|동쪽|동부|서부|남부|북부)(?:의|에|은|는)?(?=\s|$)", " ", seg)
        name = re.sub(r"\s+", " ", re.sub(r"(?:부산|울산|인천)광역시|경상남도|경상북도|전라남도|전라북도|(?:^|\s)(?:경남|경북|전남|전북|충남|강원|제주)(?:도)?(?=\s)", lambda k: k[0].replace("광역", "") if "광역" in k[0] else " ", name + " ")).strip()
        if not name and v and out:                # 농도만 따로 떨어진 경우 바로 앞 지점의 값
            out[-1] = out[-1][:2] + (v,)
        elif name:
            out.append((city, name, v))
    return out


BROAD = re.compile(r"^(?:그\s*외.*|.*(?:진해만|거제만|조사\s*지점|조사\s*지역|조사\s*해역|조사\s*정점|통영|남해\s*창선|나로도|강진만|자란만|자란사량도)|\S+[시군]|)$")


def parse_old(page, title, places):
    text = old_text(page)
    m = re.search(r"(20\d\d)\s*[-–]\s*(\d+)(?:\s*-\s*(\d+))?\s*(?:차|호)", title)
    toxin = "ASP" if "기억상실" in title else "DSP" if "설사" in title else "PSP"
    b = {"toxin": toxin, "series": m[1] if m else None, "no": (float(m[2] + "." + m[3]) if m[3] else int(m[2])) if m else None,
         "date": (day(title) or day(text[:200]) or [None])[0], "title": title, "from": None, "to": None, "total": None, "rows": [], "stated": False, "bans": [], "requests": [], "review": []}
    own = (day(text[:120]) or [None])[0]
    if own and b["date"] and own != b["date"]:
        gap = 0 if own[:4] != b["date"][:4] and re.search("이월", title) else abs((datetime.strptime(own, "%Y-%m-%d") - datetime.strptime(b["date"], "%Y-%m-%d")).days)
        if gap > 60:                       # 제목에 연도나 달을 잘못 적은 경우 본문의 날짜를 쓴다
            b["fixed"] = b["date"]
            b["date"] = own
        elif gap > 3:
            b["review"].append("제목의 날짜(%s)와 본문의 날짜(%s)가 다릅니다." % (b["date"], own))
    t = old_fix(text)
    lines = []
    for ln in t.split("\n")[1:] if "□" in t else t.split("\n"):
        if lines and not re.match(r"^\s*(?:[□○◦●ㅇ※*<\-–]|o\s*[가-힣])", ln):
            lines[-1] += " " + ln
        else:
            lines.append(ln)
    mode, base, sp, ban, src, seen = None, None, [], None, [], {}
    for ln in lines:
        body = re.sub(r"^[\s□○◦●ㅇ※*\-–]+|^o\s*(?=[가-힣])", "", ln).strip()
        f = flat(body)
        if not f:
            continue
        head = re.match(r"^\s*(?:[□○◦●ㅇ]|o\s*[가-힣])", ln) and len(f) < 45
        if re.match(r"^\s*□", ln):
            sp, base, mode = [], None, None
            if re.search(r"발생상황|검사현황", f) and not re.search(r"채취금지", f):
                mode, base = "rows", "none" if "미발생" in f else None
                rest = re.sub(r"^.*?(?:발생상황|검사현황)(?:및검사현황)?(?:\([^)]*\))?", "", f)
                m = re.fullmatch(r"[<\[○]*(" + SPS + r")[>\]]*:?", rest)
                if m:                              # '□ 발생상황 <담치류>' 처럼 한 줄에 적힌 경우
                    sp = re.findall(SP, m[1])
                    src.append("[%s]" % m[1])
                    continue
                if len(rest) < 8:
                    continue
        if head and "금지" in f and ("해역" in f or "현황" in f) and not re.search(r"발생에따른", f):
            ban = None if re.search(r"해제|요청", f) else "bans"
            mode = "ban" if ban else None
            only = re.search(r"(%s)에한함" % SPS, f)
            b["stated"] = b["stated"] or bool(ban)
            rest = re.split(r"금지\s*해역(?:\s*\([^)]*\))?\s*:?", body, maxsplit=1)
            if ban and len(rest) == 2 and len(flat(rest[1])) > 3 and not re.search(r"없음", rest[1]):
                body = rest[1]
            else:
                continue
        elif head and re.search(r"해역도|수온|온도|향후|당부|안내|차기", f):
            if not re.match(r"^\s*□", ln) and mode == "ban":
                mode = "rows"
            if re.search(r"수온|온도|해역도|차기", f):
                continue
            mode = None
            continue
        if mode == "ban" and re.fullmatch(r"(?:마비성패류독소)?발생상황", f):
            mode = "rows"
            continue
        if mode == "ban":
            if re.match(r"^\s*(?:[<○◦●]|o\s*[가-힣])", ln) and re.search(SP, body) and not re.search(CITY, f):
                mode = "rows"
            elif re.search(r"없음|해당없|^\*", f) or re.match(r"^\s*[※*]", ln):
                continue
            else:
                x = {"text": body, "since": None, "ids": []}
                if only:
                    x["only"] = re.sub("진주담치|담치$", "담치류", only[1])
                miss = []
                for c, name, _ in old_places(re.sub(r"<[^>]*>", "", body)):
                    hit = old_match(name, c, places)
                    if hit and hit.get("id"):
                        if hit["id"] not in x["ids"]:
                            x["ids"].append(hit["id"])
                    elif not BROAD.match(name):
                        miss.append((c + " " + name).strip())
                if miss:
                    b["review"].append("금지해역 위치 미확인: " + ", ".join(miss))
                b["bans"].append(x)
                src.append("금지해역: " + body)
                continue
        if mode != "rows" or re.search(r"^수온|수온은|온도범위|^차기|허용기준치", f):
            continue
        # 패종 이름만 있는 줄
        m = re.fullmatch(r"[<\[(]?\s*(" + SPS + r")\s*[>\])]?\s*:?", body)
        if m or re.fullmatch(r"(?:미?발생해역|발생해역및농도):?", f):
            sp = re.findall(SP, m[1]) if m else []
            if m:
                src.append("[%s]" % m[1])
            continue
        src.append(body)
        m = re.match(r"^[<\[]\s*(" + SPS + r")\s*[>\]]\s*", body) or re.match(r"^(" + SPS + r")\s*:\s*", body)
        if m:
            sp, body = re.findall(SP, m[1]), body[m.end():]
        pos, clauses = 0, []
        for s in OLD_STATE.finditer(body):
            if s.start() < pos:
                continue
            e = OLD_TAIL.match(body, s.end()).end()
            st = "none" if s["b"] else "over" if (s["a"] or s["c"]) in ("초과", "이상") else "under"
            clauses.append((body[pos:s.start()], st, body[s.end():e]))
            pos = e
        if not clauses and base:
            clauses = [(body, base, "")]
        for where, st, tail in clauses:
            kinds = sp
            m = re.search(r"(?:의|연안|해역|지선)?\s*(?:자연산\s*)?(" + SPS + r")\s*(?:에서는|에서|은|는|이|가|의)?\s*(?:마비성\s*패류독소(?:가|는)?)?\s*(?:모두)?\s*$", where)
            if m:
                kinds, where = re.findall(SP, m[1]), where[:m.start()]
            where = re.sub(r"\s*(?:에서|에서는|은|는|에|)\s*(?:마비성\s*패류독소(?:가|는)?)?\s*(?:모두)?\s*$", "", where)
            kinds = list(dict.fromkeys("담치류" if "담치" in k or k == "홍합" else k for k in kinds)) or ["패종 미기재"]
            group = value(tail)
            names = old_places(where)
            own_vals = [x[2] for x in names if x[2]]
            if group[0] is None and len(own_vals) == 1 and len(names) > 1:
                group, own_vals = own_vals[0], []          # 마지막 지명 뒤에 한 번 적힌 범위는 묶음 전체의 값
                names = [x[:2] + (None,) for x in names]
            rows, lost = [], []
            for c, name, v in names:
                if re.match(r"그\s*외", name) or BROAD.match(name) and not old_match(name, c, places):
                    if st != "none" and not re.match(r"그\s*외", name):
                        lost.append((c, name, v))
                    continue
                hit = old_match(name, c, places)
                if hit:
                    rows.append((hit, v))
                elif st != "none":
                    lost.append((c, name, v))
            for c, name, v in lost:
                full = name if not c or c in name else c + ("군" if c in ("남해", "고성", "고흥", "영덕", "당진군", "태안", "완도", "해남", "하동", "보성", "장흥", "진도", "신안", "무안", "고창", "부안", "서천", "울진", "양양", "강진") else "시") + " " + name
                rows.append(({"id": None, "k": "기타:" + flat(full), "lab": full.split()[-1], "full": full, "pos": None, "src": None}, v))
            n = len(rows)
            for hit, v in rows:
                lo, hi = v if v else group
                for k in kinds:
                    r = dict(hit, no="", species=k, status=st)
                    if st != "none" and lo is not None:
                        r.update(lo=lo, hi=hi)
                        if not v:
                            r["n"] = n
                    key = (hit.get("id") or hit["k"], k)
                    old = seen.get(key)
                    if old:                                # 같은 지점이 두 번 적히면 높은 판정을 남긴다
                        if {"over": 3, "under": 2, "none": 1}[st] > {"over": 3, "under": 2, "none": 1}[old["status"]]:
                            old.clear(); old.update(r)
                        continue
                    seen[key] = r
                    b["rows"].append(r)
            if st != "none" and rows and group[0] is None and not own_vals:
                b["review"].append("농도를 읽지 못했습니다: " + (where + " " + tail).strip()[:80])
            if st != "none" and not rows:
                b["review"].append("검출 지점을 읽지 못했습니다: " + where[:80])
            for lo, hi in [group] + own_vals:
                if lo is not None and toxin == "PSP" and (st == "over" and lo < .8 or st == "under" and hi > .85):
                    b["review"].append("판정과 농도가 맞지 않습니다: %s (%s~%s mg/kg)" % (where.strip()[:50], lo, hi))
    b["src"] = "\n".join(src)
    if not src:
        b["review"].append("본문에서 발생상황을 찾지 못했습니다.")
    b["raw"] = text if b["review"] else ""
    return b


# ── 점검보고서: 빠진 것과 주의할 점을 한 파일로 정리한다 ──
KO = {"PSP": "마비성", "DSP": "설사성", "ASP": "기억상실성"}
LIMIT = {"PSP": .8, "DSP": .16, "ASP": 20}


def title_info(t):
    m = re.search(r"(20\d\d)\s*[-–]\s*(\d+)(?:\s*-\s*\d+)?\s*(?:차|호)", t)
    return "ASP" if "기억상실" in t else "DSP" if "설사" in t else "PSP", m and m[1], m and int(m[2])


# ── 게시판 읽기 ──────────────────────────────────────
S = requests.Session()
S.headers.update(HEADERS)


class Blocked(Exception):
    pass


def fetch(method, url, **kw):
    for i in range(3):
        try:
            r = S.request(method, url, timeout=40, **kw)
        except requests.exceptions.SSLError:
            raise Blocked("보안 인증서 확인에 실패했습니다. 이 화면을 캡처해 클로드에게 보내 주세요.")
        except requests.RequestException:
            if i == 2:
                raise
            time.sleep(5 * (i + 1)); continue
        if r.status_code in (401, 403, 429):
            raise Blocked("홈페이지가 접속을 거절했습니다(%d). 시간을 두고 다시 시도하세요." % r.status_code)
        if r.status_code >= 500 and i < 2:
            time.sleep(5 * (i + 1)); continue
        r.raise_for_status()
        return r


def rows(page):
    """목록의 글을 읽는다. 첨부파일을 못 찾은 글도 id 없이 남겨, 글이 있는 쪽을 빈 쪽으로 착각하지 않게 한다."""
    out = []
    for tr in re.findall(r"<tr\b.*?</tr>", page, re.S | re.I):
        f = re.search(r"FILE_ID=([\w\-]+)", tr)
        links = [re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", a))).strip()
                 for a in re.findall(r"<a\b[^>]*>(.*?)</a>", tr, re.S | re.I)]
        title = next((x for x in links if "독소" in x or "패독" in x), "") or max(links, key=len, default="")
        title = re.sub(r"\s*(새\s*창\s*열림|새글)\s*", "", title)
        d = re.findall(r"20\d\d[-.]\d\d[-.]\d\d", re.sub(r"<[^>]+>", " ", tr))
        if not f and not (title and d):
            continue
        date = d[-1].replace(".", "-") if d else ""
        v = re.search(r"href\s*=\s*[\"']([^\"']*View\.do\?[^\"']*BBS_ID=([\w\-]+)[^\"']*)", tr)
        if not f and v and title and date:       # 첨부 없이 본문에 적힌 옛 속보
            out.append({"id": v[2], "key": v[2], "title": title, "date": date, "raw": "", "view": html.unescape(v[1])})
            continue
        out.append({"id": f.group(1) if f else None, "key": f.group(1) if f else title + date, "title": title or f.group(1), "date": date, "raw": "" if f else tr})
    return out


def attachments(page):
    """게시글 화면의 첨부파일 (번호, 이름). PDF, 한글, 그림 순으로 늘어놓는다."""
    out = {}
    for tag in re.findall(r"<(?:button|a)\b[^>]*>", page, re.I):
        m = re.search(r"(?:fnFileDown\w*\(\s*['\"]|FILE_ID=)([\w\-]+)", tag)
        if m:
            t = re.search(r"title\s*=\s*[\"']([^\"']*)", tag, re.I)
            out.setdefault(m[1], html.unescape(t[1]) if t else "")
    order = lambda x: next((i for i, k in enumerate((".pdf", ".hwpx", ".hwp", ".jpg", ".png")) if k in x[1].lower()), 9)
    return sorted(out.items(), key=order)


def form_fields(page):
    """게시판 화면에 들어 있는 숨은 입력값(페이지 번호 칸 포함)을 읽는다."""
    best = {}
    for f in re.findall(r"<form\b.*?</form>", page, re.S | re.I):
        d = {}
        for tag in re.findall(r"<input\b[^>]*>", f, re.I):
            n = re.search(r"\bname\s*=\s*[\"']([^\"']+)", tag, re.I)
            v = re.search(r"\bvalue\s*=\s*[\"']([^\"']*)", tag, re.I)
            if n and re.search(r"type\s*=\s*[\"']hidden", tag, re.I):
                d[n.group(1)] = html.unescape(v.group(1)) if v else ""
        if any("page" in k.lower() for k in d) or len(d) > len(best):
            best = d
            if any("page" in k.lower() for k in d):
                break
    return best


def find_pager(first):
    """2쪽을 실제로 불러 보고, 1쪽과 다른 목록이 나오는 방법을 고른다."""
    base = form_fields(first)
    ids = {r["key"] for r in rows(first)}
    names = [k for k in base if re.search(r"page.*(index|no|num)|^page$|currpage|curpage|cpage", k, re.I)]
    names += [m for m in re.findall(r"[?&](\w*page\w*)=\d+", html.unescape(first), re.I)]
    names += ["pageIndex", "pageNo", "page", "currentPage", "PAGE_INDEX", "PAGE_NO"]
    for n in dict.fromkeys(names):
        for method in ("POST", "GET"):
            time.sleep(DELAY)
            try:
                got = rows(page_html(method, n, base, 2))
            except requests.RequestException:
                continue
            if got and not ids & {r["key"] for r in got}:
                return method, n, base
    return None


def page_html(method, name, base, no):
    v = dict(base, **{name: str(no)})
    return fetch(method, LIST_URL, **({"data": v} if method == "POST" else {"params": v})).text


def patient(fn):
    """잠깐 끊긴 것이면 1분 쉬고 다시 시도한다."""
    for i in range(3):
        try:
            return fn()
        except requests.RequestException as e:
            if i == 2:
                raise
            print("  연결이 잠시 끊겼습니다. 1분 뒤 다시 시도합니다.", type(e).__name__)
            time.sleep(PAUSE)


NOW = "%s-%s" % (VERSION, OLD_VERSION)


def key_of(b):
    return "%s|%s|%s|%s" % (b["toxin"], b["series"] or "", b["no"] if b["no"] is not None else "", b["date"])


class Known:
    def __init__(self, items, seen):
        self.items, self.seen = items, seen
        self.used = set(seen.values())
        self.index()

    def index(self):
        self.at = {}
        for b in self.items.values():
            for d in {b["date"], b["t"].split("|")[3]}:
                self.at.setdefault(d, []).append(b)

    def find(self, title, posted=""):
        """제목의 독소·번호·날짜가 같은, 이미 해석한 속보"""
        tx, y, n = title_info(title)
        named = re.search("마비|기억상실|설사", title)
        d = day(title)
        if d:
            near = self.at.get(d[0], [])
        elif posted and y:
            near = [b for b in self.items.values() if b["series"] == y and abs((datetime.strptime(b["date"], "%Y-%m-%d") - datetime.strptime(posted, "%Y-%m-%d")).days) <= 14]
        else:
            return None
        m = re.search(r"20\d\d\s*[-–]\s*\d+\s*-\s*(\d+)\s*(?:차|호)", title)
        full = float("%s.%s" % (n, m[1])) if m else n
        hit = [b for b in near if b["toxin"] == tx or not named]
        same = [b for b in hit if b["no"] is not None and n is not None and b["no"] == full] or \
               [b for b in hit if b["no"] is not None and n is not None and int(b["no"]) == n] or \
               [b for b in hit if b["no"] is None or n is None]
        return same[0]["t"] if same else None

    def known(self, p):
        """이 글을 다시 받을 필요가 없는가"""
        s = self.seen.get(p["id"]) if p["id"] else None
        if s:
            return s in self.items or s == "x" + NOW        # x: 받았지만 해석하지 못한 글. 프로그램이 바뀌면 다시 받는다
        t = self.find(p["title"], p["date"])
        if not t:
            return False
        try:
            new = (datetime.now() - datetime.strptime(p["date"], "%Y-%m-%d")).days <= 30
        except ValueError:
            new = False
        if new and p["id"] and (t in self.used or re.search("정정|수정|재게시|변경", p["title"])):     # 고쳐서 다시 올린 글
            return False
        if p["id"]:
            self.seen[p["id"]] = t
        return True


# ── 공개용으로 바꾸기 ────────────────────────────────
COLS = ["id", "species", "status", "lo", "hi", "n", "day", "no", "k", "lab", "full", "pos", "g"]
EDGE = (0, .25, .5, .75, 1, 1.5, 2, 3, 5, 10, 20, 50, 100, 200, 500, 1000)      # 기준치의 몇 배인지로 나눈 구간
HO = re.compile(r"\s*[(\[]?\s*(?:\S*?(?:양식|어업)\s*)?제?\s*\d+(?:-\d+)?\s*호[)\]]?")


def village(r):
    f = re.sub(r"\s*양식장$", "", r.get("full") or "")
    f = re.sub(r"\s*[(\[]?\s*\S*?(?:양식|어업)?\s*제?\s*\d+(?:-\d+)?\s*호.*$", "", f).strip(" ([,")
    return f or "양식장 시료"


def section(v, toxin, over):
    """정확한 값 대신 그 값이 든 구간. 판정과 어긋나는 값은 쓰지 않는다."""
    lim = LIMIT[toxin]
    for a, z in zip(EDGE, EDGE[1:]):
        if a * lim < v <= z * lim + 1e-9:
            return (round(a * lim, 3), round(z * lim, 3)) if (a >= 1) == over else None
    return None


def public(b, spots):
    """한 값으로 적힌 농도는 구간으로 바꾸고 면허번호를 없앤다"""
    out = {k: b.get(k) for k in ("toxin", "series", "no", "date", "from", "to", "total", "stated", "bans", "requests", "t", "v")}
    out["review"], out["rows"] = [], []
    out["bans"] = [x for x in b["bans"] if not re.search("삼가|학술지|유통하시|패류독소 관리와", x["text"])]
    for q in ("bans", "requests"):
        for x in out[q]:
            if isinstance(x, dict) and x.get("text"):
                x["text"] = HO.sub("", x["text"])
    for r in b["rows"]:
        r = dict(r)
        if r.get("hi") is None or r.get("lo") == r.get("hi"):
            s = section(r["hi"], b["toxin"], r["status"] == "over") if r.get("hi") else None
            for k in ("lo", "hi", "n"):
                r.pop(k, None)
            if s:
                r["lo"], r["hi"], r["g"] = s[0], s[1], 1
        if str(r.get("k", "")).startswith("면허"):
            v = village(r)
            pos = spots.get("마을:" + v) or (r.get("pos") and [round(x, 2) for x in r["pos"]])
            r.update(k="마을:" + v, lab=v.split()[-1] + " 부근", full=v + " 부근", pos=pos)
        for k in ("full", "lab", "k", "no"):
            if isinstance(r.get(k), str) and re.search(r"\d+(?:-\d+)?\s*호", r[k]):
                r[k] = HO.sub("", r[k]).strip() or "양식장 시료"
        out["rows"].append({k: r[k] for k in COLS if r.get(k) not in (None, "")})
    return out


def load():
    t = open(DATA_JS, encoding="utf-8").read()
    d = json.loads(t[t.index("{"):t.rindex("}") + 1])
    for b in d["bulletins"]:
        b["rows"] = [{k: (v if k in ("lo", "hi", "n", "g") else d["T"][v]) for k, v in zip(d["K"], a) if v is not None} for a in b["rows"]]
    return d


def dump(d):
    words, at = [], {}

    def code(v):
        q = json.dumps(v, ensure_ascii=False)
        if q not in at:
            at[q] = len(words)
            words.append(v)
        return at[q]
    bulletins = []
    for b in sorted(d["bulletins"], key=lambda b: (b["date"], b["toxin"], b["no"] or 0)):
        rows_ = []
        for r in b["rows"]:
            assert r.get("hi") is None or r["lo"] != r["hi"], "정확한 값이 남아 있어 저장하지 않습니다"
            a = [None if r.get(k) is None else r[k] if k in ("lo", "hi", "n", "g") else code(r[k]) for k in COLS]
            while a and a[-1] is None:
                a.pop()
            rows_.append(a)
        bulletins.append(dict(b, rows=rows_))
    e = {"made": d["made"], "sites": PLACES["sites"], "seen": d.get("seen") or {}, "bulletins": bulletins, "K": COLS, "T": words}
    with open(DATA_JS + ".tmp", "w", encoding="utf-8") as f:
        f.write("window.TOXIN=" + json.dumps(e, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/") + ";")
    os.replace(DATA_JS + ".tmp", DATA_JS)


def get_pdf(p, rp):
    """속보 PDF. 게시글 안에 첨부된 경우도 찾는다."""
    ids = [p["id"]]
    if p.get("view"):
        url = urljoin(LIST_URL, p["view"])
        if not url.startswith(SITE + "/") or not rp.can_fetch(AGENT, url):
            raise ValueError("접속이 허용되지 않은 주소")
        ids = [i for i, _ in attachments(fetch("GET", url).text)[:3]]
    for i in ids:
        time.sleep(DELAY)
        raw = fetch("GET", SITE + FILE_PATH, params={"FILE_ID": i}).content
        if b"%PDF-" in raw[:1024]:
            return raw
    raise ValueError("PDF 를 찾지 못함")


def main():
    d = load()
    items = {b["t"]: b for b in d["bulletins"]}
    seen = d.setdefault("seen", {})
    before = json.dumps(seen, sort_keys=True)
    known, places = Known(items, seen), Places()
    spots = {r["k"]: r["pos"] for b in d["bulletins"] for r in b["rows"] if str(r.get("k", "")).startswith("마을:") and r.get("pos")}
    rp = RobotFileParser()
    rp.parse(patient(lambda: fetch("GET", SITE + "/robots.txt")).text.splitlines())
    if not (rp.can_fetch(AGENT, LIST_URL) and rp.can_fetch(AGENT, SITE + FILE_PATH)):
        raise Blocked("홈페이지 규칙(robots.txt)이 자동 접속을 허용하지 않습니다.")
    first = patient(lambda: fetch("GET", LIST_URL)).text
    posts, pager = rows(first), find_pager(first)
    if not posts:
        raise RuntimeError("게시판에서 속보를 찾지 못했습니다.")
    added, failed = [], []
    for no in range(1, MAX_PAGES + 1):
        if no > 1:
            if not pager:
                break
            time.sleep(DELAY)
            posts = rows(patient(lambda: page_html(*pager, no)))
        want = [p for p in posts if (p["date"] or "9") >= FROM]
        new = [p for p in want if not known.known(p)]
        print("%d쪽: %d건 중 새 글 %d건" % (no, len(posts), len(new)))
        for p in new:
            if not p["id"]:
                failed.append((p["title"], "첨부파일 없음")); continue
            try:
                raw = get_pdf(p, rp)
            except (requests.RequestException, ValueError) as e:       # 다음 실행 때 다시 시도한다
                failed.append((p["title"], type(e).__name__)); continue
            fd, tmp = tempfile.mkstemp(suffix=".pdf")
            try:
                with os.fdopen(fd, "wb") as f:
                    f.write(raw)
                b = parse(tmp, p["title"], places)
                y, e = b["series"], b.get("to") or ""
                if b["date"] and y and b["date"][:4] != y:             # 제목의 연도가 번호의 연도와 다를 때
                    if e[:4] == y:
                        b["fixed"], b["date"] = b["date"], e
                    elif b["date"][5:7] > "01":
                        b["series"] = b["date"][:4]
                if not b["date"] or not b["rows"]:
                    raise ValueError("조사 결과를 읽지 못함")
                b["t"], b["v"] = key_of(dict(b, date=b.get("fixed") or b["date"], series=y)), [VERSION, OLD_VERSION]
                for k in [k for k, x in items.items() if key_of(x) == key_of(b)]:
                    b["t"] = k
                items[b["t"]] = public(b, spots)
                seen[p["id"]] = b["t"]
                added.append(p["title"])
                print("  더함:", p["title"])
            except Exception as e:
                seen[p["id"]] = "x" + NOW
                failed.append((p["title"], type(e).__name__))
            finally:
                os.remove(tmp)
        if not new or (posts and all(p["date"] and p["date"] < FROM for p in posts)):
            break
    if added or json.dumps(seen, sort_keys=True) != before:
        d["bulletins"], d["made"] = list(items.values()), datetime.now().strftime("%Y-%m-%d %H:%M")
        dump(d)
    print("새 속보 %d건, 모두 %d건, 기준 %s" % (len(added), len(items), max(b["date"] for b in items.values())))
    if failed:
        print("::warning::읽지 못한 글 %d건: %s" % (len(failed), ", ".join("%s(%s)" % x for x in failed)[:500]))


if __name__ == "__main__":
    try:
        main()
    except (Blocked, RuntimeError, requests.RequestException) as e:
        print("::error::갱신하지 못했습니다: %s" % e)
        sys.exit(1)
