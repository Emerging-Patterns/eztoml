# an escape read back, wherever a basic string's text may sit
import Base
import ../../main.bend as T
import ../../laws/StringRenderEscapes.bend as L1
import ../../laws/defs/KeySegmentSpelling.bend as D2
import ./ControlEscapeText.bend as M1
import ./PickAndDigitSteps.bend as M2

# A basic string is read in three places, a value, a key's segment and a
# header's, and each has its own three states: the text, the character after a
# backslash, and the digits of a \u or \U escape. The lemmas here take the
# place as a parameter, so an escape is read once for all of them. dig.val is
# computed on a digit's character alone (hx.dv, hx.ok, one case per digit),
# and the number read so far and the digits left stay symbolic, so every code
# point goes through the same few lemmas.

# where the text sits: a value, one-line or multi-line, or a segment of a key
# or a header
type Place is Data:
  PStr{ml: Bool}
  PSeg{hd: Bool}

# the scanner fields an escape neither reads nor changes
type Keep is Data:
  Keep{bd: String, rw: List<&2, T.Val>, hs: List<&2, String>, he: List<&2, String>, ps: List<&2, String>,
    sk: List<&2, T.Ctx>, ab: Bool}

# the error so far
def kp.bd(kp: Keep) -> String:
  match kp:
    case Keep{bd, _rw, _hs, _he, _ps, _sk, _ab}:
      bd

# the rows
def kp.rw(kp: Keep) -> List<&2, T.Val>:
  match kp:
    case Keep{_bd, rw, _hs, _he, _ps, _sk, _ab}:
      rw

# the headers
def kp.hs(kp: Keep) -> List<&2, String>:
  match kp:
    case Keep{_bd, _rw, hs, _he, _ps, _sk, _ab}:
      hs

# the current table's path
def kp.he(kp: Keep) -> List<&2, String>:
  match kp:
    case Keep{_bd, _rw, _hs, he, _ps, _sk, _ab}:
      he

# the key's parts
def kp.ps(kp: Keep) -> List<&2, String>:
  match kp:
    case Keep{_bd, _rw, _hs, _he, ps, _sk, _ab}:
      ps

# the open containers
def kp.sk(kp: Keep) -> List<&2, T.Ctx>:
  match kp:
    case Keep{_bd, _rw, _hs, _he, _ps, sk, _ab}:
      sk

# whether the header is an array's
def kp.ab(kp: Keep) -> Bool:
  match kp:
    case Keep{_bd, _rw, _hs, _he, _ps, _sk, ab}:
      ab

# the kind of quotes around a value's string, multi-line or one-line
def ml.qk(ml: Bool) -> T.QKind:
  match ml:
    case True{}:
      T.QMulti{}
    case False{}:
      T.QBasic{}

# the kind of quotes in each place
def pl.qk(pl: Place) -> T.QKind:
  match pl:
    case PStr{ml}:
      ml.qk(ml)
    case PSeg{_hd}:
      T.QBasic{}

# the state that reads the text
def pl.lex(pl: Place) -> T.Lex:
  match pl:
    case PStr{_ml}:
      T.LStr{}
    case PSeg{hd}:
      M2.qs.lex(hd)

# the state that reads the character after a backslash
def pl.esc(pl: Place) -> T.Lex:
  match pl:
    case PStr{_ml}:
      T.LEsc{}
    case PSeg{hd}:
      T.lex.esc.lex(M2.qs.lex(hd))

# the state that reads an escape's digits
def pl.uni(pl: Place) -> T.Lex:
  T.esc.uni.lex(pl.lex(pl))

# back once a backslash is read: a segment keeps the state to return to there
def pl.bk(pl: Place, bk: T.Lex) -> T.Lex:
  match pl:
    case PStr{_ml}:
      bk
    case PSeg{hd}:
      M2.qs.lex(hd)

# the scanner in a place, in state lx, with buf in its buffer
def es.st(+pl: Place, +kp: Keep, lx: T.Lex, bk: T.Lex, un: U32, lf: U32, buf: List<&2, Char>) -> T.St:
  T.St{kp.bd(kp), kp.rw(kp), kp.hs(kp), kp.he(kp), kp.ps(kp), buf, lx, bk, pl.qk(pl), kp.sk(kp), T.HNone{}, un, lf,
    kp.ab(kp), False{}}

# the scanner reading the text
def es.tx(+pl: Place, +kp: Keep, bk: T.Lex, un: U32, lf: U32, buf: List<&2, Char>) -> T.St:
  es.st(pl, kp, pl.lex(pl), bk, un, lf, buf)

# reading an escape's digits: the number so far in un, the digits still to
# read in lf
def es.ud(+pl: Place, +kp: Keep, bk: T.Lex, un: U32, lf: U32, buf: List<&2, Char>) -> T.St:
  es.st(pl, kp, pl.uni(pl), bk, un, lf, buf)

# reading the character after a backslash
def es.bs(+pl: Place, +kp: Keep, bk: T.Lex, un: U32, lf: U32, buf: List<&2, Char>) -> T.St:
  es.st(pl, kp, pl.esc(pl), bk, un, lf, buf)

# a hexadecimal digit's character is one dig.val reads as the digit's value
def hx.dv(hx: D2.KHex) -> {D2.k3.hex.val(hx) == T.dig.val(D2.k3.hex.char(hx)) : U32}:
  match hx:
    case D2.Kx0{}:
      {==}
    case D2.Kx1{}:
      {==}
    case D2.Kx2{}:
      {==}
    case D2.Kx3{}:
      {==}
    case D2.Kx4{}:
      {==}
    case D2.Kx5{}:
      {==}
    case D2.Kx6{}:
      {==}
    case D2.Kx7{}:
      {==}
    case D2.Kx8{}:
      {==}
    case D2.Kx9{}:
      {==}
    case D2.KxA{True{}}:
      {==}
    case D2.KxA{False{}}:
      {==}
    case D2.KxB{True{}}:
      {==}
    case D2.KxB{False{}}:
      {==}
    case D2.KxC{True{}}:
      {==}
    case D2.KxC{False{}}:
      {==}
    case D2.KxD{True{}}:
      {==}
    case D2.KxD{False{}}:
      {==}
    case D2.KxE{True{}}:
      {==}
    case D2.KxE{False{}}:
      {==}
    case D2.KxF{True{}}:
      {==}
    case D2.KxF{False{}}:
      {==}

# and one dig.ok takes for a digit of base 16
def hx.ok(hx: D2.KHex) -> {True{} == T.dig.ok(T.dig.val(D2.k3.hex.char(hx)), 16) : Bool}:
  match hx:
    case D2.Kx0{}:
      {==}
    case D2.Kx1{}:
      {==}
    case D2.Kx2{}:
      {==}
    case D2.Kx3{}:
      {==}
    case D2.Kx4{}:
      {==}
    case D2.Kx5{}:
      {==}
    case D2.Kx6{}:
      {==}
    case D2.Kx7{}:
      {==}
    case D2.Kx8{}:
      {==}
    case D2.Kx9{}:
      {==}
    case D2.KxA{True{}}:
      {==}
    case D2.KxA{False{}}:
      {==}
    case D2.KxB{True{}}:
      {==}
    case D2.KxB{False{}}:
      {==}
    case D2.KxC{True{}}:
      {==}
    case D2.KxC{False{}}:
      {==}
    case D2.KxD{True{}}:
      {==}
    case D2.KxD{False{}}:
      {==}
    case D2.KxE{True{}}:
      {==}
    case D2.KxE{False{}}:
      {==}
    case D2.KxF{True{}}:
      {==}
    case D2.KxF{False{}}:
      {==}

# the scan mode sends a hexadecimal digit to the fast step
def hx.scan(
  hx: D2.KHex,
  st: T.St
) -> {T.MScan{T.read.fast(st, D2.k3.hex.char(hx))} == T.doc.scan(st, D2.k3.hex.char(hx)) : T.Mode}:
  match hx:
    case D2.Kx0{}:
      {==}
    case D2.Kx1{}:
      {==}
    case D2.Kx2{}:
      {==}
    case D2.Kx3{}:
      {==}
    case D2.Kx4{}:
      {==}
    case D2.Kx5{}:
      {==}
    case D2.Kx6{}:
      {==}
    case D2.Kx7{}:
      {==}
    case D2.Kx8{}:
      {==}
    case D2.Kx9{}:
      {==}
    case D2.KxA{True{}}:
      {==}
    case D2.KxA{False{}}:
      {==}
    case D2.KxB{True{}}:
      {==}
    case D2.KxB{False{}}:
      {==}
    case D2.KxC{True{}}:
      {==}
    case D2.KxC{False{}}:
      {==}
    case D2.KxD{True{}}:
      {==}
    case D2.KxD{False{}}:
      {==}
    case D2.KxE{True{}}:
      {==}
    case D2.KxE{False{}}:
      {==}
    case D2.KxF{True{}}:
      {==}
    case D2.KxF{False{}}:
      {==}

# the digits an escape reads: eight when lg, four otherwise
def hx.n(lg: Bool) -> U32:
  match lg:
    case True{}:
      8
    case False{}:
      4

# the letter after its backslash
def hx.u(lg: Bool) -> Char:
  match lg:
    case True{}:
      'U'
    case False{}:
      'u'

# the fast step on an escape's digit is uni.step, in every place
def es.ud.fast(
  pl: Place,
  +kp: Keep,
  +cc: Char,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>
) -> {T.read.once2(T.uni.step(es.ud(pl, kp, bk, un, lf, buf), cc, pl.lex(pl)))
  == T.read.fast(es.ud(pl, kp, bk, un, lf, buf), cc) : T.St}:
  match pl:
    case PStr{_ml}:
      {==}
    case PSeg{False{}}:
      {==}
    case PSeg{True{}}:
      {==}

# a digit that is not the last one joins the number, and one fewer is left
def es.dig(
  +pl: Place,
  +kp: Keep,
  +hx: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  el: {U32.is_eq(lf, 1) == False{} : Bool},
  ih: PP(T.doc.read(rest, T.MScan{es.ud(pl, kp, bk, D2.k3.hex.acc(un, hx), U32.sub(lf, 1), buf)}))
) -> PP(T.doc.read(SCon{D2.k3.hex.char(hx), rest}, T.MScan{es.ud(pl, kp, bk, un, lf, buf)})):
  +st = {es.ud(pl, kp, bk, un, lf, buf) : T.St}
  %hx.scan(hx, st) : PP(T.doc.read(rest, _))
  %es.ud.fast(pl, kp, D2.k3.hex.char(hx), bk, un, lf, buf) : PP(T.doc.read(rest, T.MScan{_}))
  %hx.ok(hx) :
    PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.go(_, st, D2.k3.hex.char(hx), pl.lex(pl), un, lf))}))
  %hx.dv(hx) : PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.next(U32.is_eq(lf, 1), st,
    U32.add(U32.mul(un, 16), _), pl.lex(pl), lf))}))
  %Equal.sym(Bool, U32.is_eq(lf, 1), False{}, el) :
    PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.next(_, st, D2.k3.hex.acc(un, hx), pl.lex(pl), lf))}))
  ih

# the last digit: the number is a Unicode scalar value, pushed as the
# character, and the text is read on with uni and left at 0
def es.end(
  +pl: Place,
  +kp: Keep,
  +hx: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  eo: {D2.k3.scalar(D2.k3.hex.acc(un, hx)) == True{} : Bool},
  ih: PP(T.doc.read(rest, T.MScan{es.tx(pl, kp, bk, 0, 0, Chr{D2.k3.hex.acc(un, hx)} <> buf)}))
) -> PP(T.doc.read(SCon{D2.k3.hex.char(hx), rest}, T.MScan{es.ud(pl, kp, bk, un, 1, buf)})):
  +st = {es.ud(pl, kp, bk, un, 1, buf) : T.St}
  %hx.scan(hx, st) : PP(T.doc.read(rest, _))
  %es.ud.fast(pl, kp, D2.k3.hex.char(hx), bk, un, 1, buf) : PP(T.doc.read(rest, T.MScan{_}))
  %hx.ok(hx) :
    PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.go(_, st, D2.k3.hex.char(hx), pl.lex(pl), un, 1))}))
  %hx.dv(hx) : PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.next(True{}, st,
    U32.add(U32.mul(un, 16), _), pl.lex(pl), 1))}))
  %Equal.sym(Bool, T.uni.ok(D2.k3.hex.acc(un, hx)), True{}, eo) :
    PP(T.doc.read(rest, T.MScan{T.read.once2(T.uni.finish(_, st, D2.k3.hex.acc(un, hx), pl.lex(pl)))}))
  ih

# a backslash in the text
def es.back(
  pl: Place,
  +kp: Keep,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  ih: PP(T.doc.read(rest, T.MScan{es.bs(pl, kp, pl.bk(pl, bk), un, lf, buf)}))
) -> PP(T.doc.read(SCon{'\\', rest}, T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  match pl:
    case PStr{False{}}:
      ih
    case PStr{True{}}:
      ih
    case PSeg{False{}}:
      ih
    case PSeg{True{}}:
      ih

# the fast step on the character after it is esc.use, in every place
def es.bs.fast(
  pl: Place,
  +kp: Keep,
  +cc: Char,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>
) -> {T.read.once2(T.esc.use(T.esc.of(cc), es.bs(pl, kp, bk, un, lf, buf), pl.lex(pl)))
  == T.read.fast(es.bs(pl, kp, bk, un, lf, buf), cc) : T.St}:
  match pl:
    case PStr{_ml}:
      {==}
    case PSeg{False{}}:
      {==}
    case PSeg{True{}}:
      {==}

# the character a mark stands for is the one esc.of reads it as
def mark.of(mm: D2.KMark) -> {T.EChar{D2.k3.mark.dec(mm)} == T.esc.of(D2.k3.mark.char(mm)) : T.Esc}:
  match mm:
    case D2.KmQuote{}:
      {==}
    case D2.KmBack{}:
      {==}
    case D2.KmB{}:
      {==}
    case D2.KmF{}:
      {==}
    case D2.KmN{}:
      {==}
    case D2.KmR{}:
      {==}
    case D2.KmT{}:
      {==}

# a step that ends in the text opens no string, whatever the mark was
def es.wrap(
  pl: Place,
  +kp: Keep,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>
) -> {T.MScan{es.tx(pl, kp, bk, un, lf, buf)} == T.doc.wrap(es.tx(pl, kp, bk, un, lf, buf)) : T.Mode}:
  match pl:
    case PStr{_ml}:
      {==}
    case PSeg{False{}}:
      {==}
    case PSeg{True{}}:
      {==}

# the scan mode sends a mark to the fast step
def mark.scan(
  mm: D2.KMark,
  +s0: T.St,
  +s1: T.St,
  +ef: {s1 == T.read.fast(s0, D2.k3.mark.char(mm)) : T.St},
  ew: {T.MScan{s1} == T.doc.wrap(s1) : T.Mode}
) -> {T.MScan{s1} == T.doc.scan(s0, D2.k3.mark.char(mm)) : T.Mode}:
  match mm:
    case D2.KmQuote{}:
      %ef : {T.MScan{s1} == T.doc.wrap(_) : T.Mode}
      ew
    case D2.KmBack{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}
    case D2.KmB{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}
    case D2.KmF{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}
    case D2.KmN{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}
    case D2.KmR{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}
    case D2.KmT{}:
      %ef : {T.MScan{s1} == T.MScan{_} : T.Mode}
      {==}

# a mark after a backslash pushes the character it stands for
def mark.fast(
  +pl: Place,
  +kp: Keep,
  +mm: D2.KMark,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>
) -> {es.tx(pl, kp, bk, un, lf, D2.k3.mark.dec(mm) <> buf)
  == T.read.fast(es.bs(pl, kp, bk, un, lf, buf), D2.k3.mark.char(mm)) : T.St}:
  %es.bs.fast(pl, kp, D2.k3.mark.char(mm), bk, un, lf, buf) :
    {es.tx(pl, kp, bk, un, lf, D2.k3.mark.dec(mm) <> buf) == _ : T.St}
  %mark.of(mm) : {es.tx(pl, kp, bk, un, lf, D2.k3.mark.dec(mm) <> buf)
    == T.read.once2(T.esc.use(_, es.bs(pl, kp, bk, un, lf, buf), pl.lex(pl))) : T.St}
  {==}

# a two-character escape pushes the character it stands for, and uni and left
# stay
def es.mark(
  +pl: Place,
  +kp: Keep,
  +mm: D2.KMark,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  ih: PP(T.doc.read(rest, T.MScan{es.tx(pl, kp, pl.bk(pl, bk), un, lf, D2.k3.mark.dec(mm) <> buf)}))
) -> PP(T.doc.read(SCon{'\\', SCon{D2.k3.mark.char(mm), rest}}, T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  +b2 = {pl.bk(pl, bk) : T.Lex}
  +buf2 = {D2.k3.mark.dec(mm) <> buf : List<&2, Char>}
  es.back(pl, kp, bk, un, lf, buf, SCon{D2.k3.mark.char(mm), rest}, PP,
    %mark.scan(mm, es.bs(pl, kp, b2, un, lf, buf), es.tx(pl, kp, b2, un, lf, buf2),
      mark.fast(pl, kp, mm, b2, un, lf, buf), es.wrap(pl, kp, b2, un, lf, buf2)) : PP(T.doc.read(rest, _))
    ih)

# u and U start the digits, four or eight of them
def es.open(
  +pl: Place,
  +kp: Keep,
  lg: Bool,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  ih: PP(T.doc.read(rest, T.MScan{es.ud(pl, kp, pl.bk(pl, bk), 0, hx.n(lg), buf)}))
) -> PP(T.doc.read(SCon{'\\', SCon{hx.u(lg), rest}}, T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  match lg:
    case False{}:
      es.back(pl, kp, bk, un, lf, buf, SCon{'u', rest}, PP,
        %es.bs.fast(pl, kp, 'u', pl.bk(pl, bk), un, lf, buf) : PP(T.doc.read(rest, T.MScan{_}))
        ih)
    case True{}:
      es.back(pl, kp, bk, un, lf, buf, SCon{'U', rest}, PP,
        %es.bs.fast(pl, kp, 'U', pl.bk(pl, bk), un, lf, buf) : PP(T.doc.read(rest, T.MScan{_}))
        ih)

# the number un and four more digits write
def hx.four(un: U32, dd: D2.KHex, cc: D2.KHex, bb: D2.KHex, aa: D2.KHex) -> U32:
  D2.k3.hex.acc(D2.k3.hex.acc(D2.k3.hex.acc(D2.k3.hex.acc(un, dd), cc), bb), aa)

# the last four digits of an escape, un the number the ones before them write
def es.four(
  +pl: Place,
  +kp: Keep,
  +dd: D2.KHex,
  +cc: D2.KHex,
  +bb: D2.KHex,
  +aa: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  eo: {D2.k3.scalar(hx.four(un, dd, cc, bb, aa)) == True{} : Bool},
  ih: PP(T.doc.read(rest, T.MScan{es.tx(pl, kp, bk, 0, 0, Chr{hx.four(un, dd, cc, bb, aa)} <> buf)}))
) -> PP(T.doc.read(D2.k3.hex4.text(dd, cc, bb, aa, rest), T.MScan{es.ud(pl, kp, bk, un, 4, buf)})):
  +n1 = {D2.k3.hex.acc(un, dd) : U32}
  +n2 = {D2.k3.hex.acc(n1, cc) : U32}
  +t1 = {SCon{D2.k3.hex.char(aa), rest} : String}
  +t2 = {SCon{D2.k3.hex.char(bb), t1} : String}
  es.dig(pl, kp, dd, bk, un, 4, buf, SCon{D2.k3.hex.char(cc), t2}, PP, {==},
    es.dig(pl, kp, cc, bk, n1, 3, buf, t2, PP, {==},
      es.dig(pl, kp, bb, bk, n2, 2, buf, t1, PP, {==},
        es.end(pl, kp, aa, bk, D2.k3.hex.acc(n2, bb), buf, rest, PP, eo, ih))))

# the rest of the text read once an escape's digits have pushed a character
def es.Next(
  +pl: Place,
  +kp: Keep,
  bk: T.Lex,
  buf: List<&2, Char>,
  rest: String,
  PP: T.Doc -> Type
) -> Type:
  PP(T.doc.read(rest, T.MScan{es.tx(pl, kp, pl.bk(pl, bk), 0, 0, buf)}))

# `\u` and four digits push the character they name, and leave uni and left
# at 0
def es.u4(
  +pl: Place,
  +kp: Keep,
  +dd: D2.KHex,
  +cc: D2.KHex,
  +bb: D2.KHex,
  +aa: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  eo: {D2.k3.scalar(D2.k3.hex4(dd, cc, bb, aa)) == True{} : Bool},
  ih: es.Next(pl, kp, bk, Chr{D2.k3.hex4(dd, cc, bb, aa)} <> buf, rest, PP)
) -> PP(T.doc.read(D2.k3.pc.text(D2.KpU4{dd, cc, bb, aa}, rest), T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  es.open(pl, kp, False{}, bk, un, lf, buf, D2.k3.hex4.text(dd, cc, bb, aa, rest), PP,
    es.four(pl, kp, dd, cc, bb, aa, pl.bk(pl, bk), 0, buf, rest, PP, eo, ih))

# `\U` and eight digits push the character they name, and leave uni and left
# at 0
def es.u8(
  +pl: Place,
  +kp: Keep,
  +hh: D2.KHex,
  +gg: D2.KHex,
  +ff: D2.KHex,
  +ee: D2.KHex,
  +dd: D2.KHex,
  +cc: D2.KHex,
  +bb: D2.KHex,
  +aa: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  eo: {D2.k3.scalar(D2.k3.hex8(hh, gg, ff, ee, dd, cc, bb, aa)) == True{} : Bool},
  ih: es.Next(pl, kp, bk, D2.k3.pc.char(D2.KpU8{hh, gg, ff, ee, dd, cc, bb, aa}) <> buf, rest, PP)
) -> PP(T.doc.read(D2.k3.pc.text(D2.KpU8{hh, gg, ff, ee, dd, cc, bb, aa}, rest),
  T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  +b2 = {pl.bk(pl, bk) : T.Lex}
  +n1 = {D2.k3.hex.acc(0, hh) : U32}
  +n2 = {D2.k3.hex.acc(n1, gg) : U32}
  +n3 = {D2.k3.hex.acc(n2, ff) : U32}
  +t4 = {D2.k3.hex4.text(dd, cc, bb, aa, rest) : String}
  +t5 = {SCon{D2.k3.hex.char(ee), t4} : String}
  +t6 = {SCon{D2.k3.hex.char(ff), t5} : String}
  es.open(pl, kp, True{}, bk, un, lf, buf, D2.k3.hex4.text(hh, gg, ff, ee, t4), PP,
    es.dig(pl, kp, hh, b2, 0, 8, buf, SCon{D2.k3.hex.char(gg), t6}, PP, {==},
      es.dig(pl, kp, gg, b2, n1, 7, buf, t6, PP, {==},
        es.dig(pl, kp, ff, b2, n2, 6, buf, t5, PP, {==},
          es.dig(pl, kp, ee, b2, n3, 5, buf, t4, PP, {==},
            es.four(pl, kp, dd, cc, bb, aa, b2, D2.k3.hex.acc(n3, ee), buf, rest, PP, eo, ih))))))

# `\u00` and the two digits of the code point uu, hi being sixteen times the
# first one's value and tx the text they are read from
def es.u2(
  +pl: Place,
  +kp: Keep,
  +uu: U32,
  +bb: D2.KHex,
  +aa: D2.KHex,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  +tx: String,
  et: {D2.k3.pc.text(D2.KpU4{D2.Kx0{}, D2.Kx0{}, bb, aa}, rest) == tx : String},
  +hi: U32,
  eh: {hi == U32.mul(D2.k3.hex.acc(0, bb), 16) : U32},
  eu: {uu == U32.add(hi, D2.k3.hex.val(aa)) : U32},
  eo: {D2.k3.scalar(uu) == True{} : Bool},
  ih: es.Next(pl, kp, bk, Chr{uu} <> buf, rest, PP)
) -> PP(T.doc.read(tx, T.MScan{es.tx(pl, kp, bk, un, lf, buf)})):
  +nn = {D2.k3.hex4(D2.Kx0{}, D2.Kx0{}, bb, aa) : U32}
  +en = {Equal.trans(U32, uu, U32.add(hi, D2.k3.hex.val(aa)), nn, eu,
    Equal.trans(U32, U32.add(hi, D2.k3.hex.val(aa)), D2.k3.hex.acc(D2.k3.hex.acc(0, bb), aa), nn,
      Equal.cong(U32, U32, zz => U32.add(zz, D2.k3.hex.val(aa)), hi, U32.mul(D2.k3.hex.acc(0, bb), 16), eh),
      Equal.cong(U32, U32, zz => D2.k3.hex.acc(D2.k3.hex.acc(zz, bb), aa), 0,
        D2.k3.hex.acc(D2.k3.hex.acc(0, D2.Kx0{}), D2.Kx0{}), {==}))) : {uu == nn : U32}}
  %et : PP(T.doc.read(_, T.MScan{es.tx(pl, kp, bk, un, lf, buf)}))
  es.u4(pl, kp, D2.Kx0{}, D2.Kx0{}, bb, aa, bk, un, lf, buf, rest, PP,
    (%en : {D2.k3.scalar(_) == True{} : Bool} eo),
    (%en : es.Next(pl, kp, bk, Chr{_} <> buf, rest, PP) ih))

# uni or left after a control's escape: 0 when it was a \u one, and as it was
# when it was a mark
def es.n(zz: Bool, nn: U32) -> U32:
  match zz:
    case True{}:
      0
    case False{}:
      nn

# a control read back from ss, the text of its escape
def es.CtlS(
  +pl: Place,
  +kp: Keep,
  +uu: U32,
  ss: String,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type
) -> Type:
  +b2 = {pl.bk(pl, bk) : T.Lex}
  (@zz: Bool -> PP(T.doc.read(rest, T.MScan{es.tx(pl, kp, b2, es.n(zz, un), es.n(zz, lf), Chr{uu} <> buf)}))) ->
    PP(T.doc.read(String.append(ss, rest), T.MScan{es.tx(pl, kp, bk, un, lf, buf)}))

# a control's escape reads back as the control
def es.ctl(
  +pl: Place,
  +kp: Keep,
  +uu: U32,
  +bk: T.Lex,
  +un: U32,
  +lf: U32,
  +buf: List<&2, Char>,
  +rest: String,
  -PP: T.Doc -> Type,
  h_c: {Bool.or(U32.is_lt(uu, 32), U32.is_eq(uu, 127)) == True{} : Bool}
) -> es.CtlS(pl, kp, uu, L1.esc(Chr{uu}), bk, un, lf, buf, rest, PP):
  +e0 = {{==} : {0 == U32.mul(D2.k3.hex.acc(0, D2.Kx0{}), 16) : U32}}
  +e1 = {{==} : {16 == U32.mul(D2.k3.hex.acc(0, D2.Kx1{}), 16) : U32}}
  +e7 = {{==} : {112 == U32.mul(D2.k3.hex.acc(0, D2.Kx7{}), 16) : U32}}
  M1.ctl.esc.all(kk => ss => es.CtlS(pl, kp, kk, ss, bk, un, lf, buf, rest, PP), uu, h_c,
    ih => es.u2(pl, kp, 0, D2.Kx0{}, D2.Kx0{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(0), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 1, D2.Kx0{}, D2.Kx1{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(1), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 2, D2.Kx0{}, D2.Kx2{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(2), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 3, D2.Kx0{}, D2.Kx3{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(3), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 4, D2.Kx0{}, D2.Kx4{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(4), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 5, D2.Kx0{}, D2.Kx5{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(5), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 6, D2.Kx0{}, D2.Kx6{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(6), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 7, D2.Kx0{}, D2.Kx7{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(7), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.mark(pl, kp, D2.KmB{}, bk, un, lf, buf, rest, PP, ih(False{})),
    ih => es.mark(pl, kp, D2.KmT{}, bk, un, lf, buf, rest, PP, ih(False{})),
    ih => es.mark(pl, kp, D2.KmN{}, bk, un, lf, buf, rest, PP, ih(False{})),
    ih => es.u2(pl, kp, 11, D2.Kx0{}, D2.KxB{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(11), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.mark(pl, kp, D2.KmF{}, bk, un, lf, buf, rest, PP, ih(False{})),
    ih => es.mark(pl, kp, D2.KmR{}, bk, un, lf, buf, rest, PP, ih(False{})),
    ih => es.u2(pl, kp, 14, D2.Kx0{}, D2.KxE{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(14), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 15, D2.Kx0{}, D2.KxF{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(15), rest), {==}, 0, e0, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 16, D2.Kx1{}, D2.Kx0{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(16), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 17, D2.Kx1{}, D2.Kx1{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(17), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 18, D2.Kx1{}, D2.Kx2{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(18), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 19, D2.Kx1{}, D2.Kx3{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(19), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 20, D2.Kx1{}, D2.Kx4{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(20), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 21, D2.Kx1{}, D2.Kx5{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(21), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 22, D2.Kx1{}, D2.Kx6{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(22), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 23, D2.Kx1{}, D2.Kx7{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(23), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 24, D2.Kx1{}, D2.Kx8{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(24), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 25, D2.Kx1{}, D2.Kx9{}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(25), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 26, D2.Kx1{}, D2.KxA{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(26), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 27, D2.Kx1{}, D2.KxB{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(27), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 28, D2.Kx1{}, D2.KxC{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(28), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 29, D2.Kx1{}, D2.KxD{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(29), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 30, D2.Kx1{}, D2.KxE{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(30), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 31, D2.Kx1{}, D2.KxF{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(31), rest), {==}, 16, e1, {==}, {==}, ih(True{})),
    ih => es.u2(pl, kp, 127, D2.Kx7{}, D2.KxF{False{}}, bk, un, lf, buf, rest, PP,
      String.append(M1.ctl.txt(127), rest), {==}, 112, e7, {==}, {==}, ih(True{})))
