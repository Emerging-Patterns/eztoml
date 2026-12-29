# what a well-formed table says of its first row, whatever kind of value the
# row holds, and the rows and elements that no well-formed list has
#
# The inductions over a document's rows meet a value of eight kinds (a
# string, a span, an integer, a float, a boolean, a datetime, an array, an
# inline table) and prove the same thing of each. Here well-formedness is
# taken apart for all eight at once, so those inductions can take a value vv
# without asking its kind.
import Base
import ../../main.bend as T
import ../../src/eq.bend as Eq
import ../../laws/defs/BareValueGrammar.bend as D1

# whether a value may sit in a value position: no table, no element of an
# array of tables, no array of tables and no pair
def is.val(vv: T.Val) -> Bool:
  match vv:
    case T.VHead{_p, _r}:
      False{}
    case T.VAot{_p, _r}:
      False{}
    case T.VAots{_p, _e}:
      False{}
    case T.VPair{_n, _v}:
      False{}
    case _:
      True{}

# a pair of a value in a well-formed table, by its two tests in the order an
# atom's are made: its value and its key, then the rest
def rv.atom(
  aa: Bool,
  bb: Bool,
  cc: Bool,
  hh: {T.wf.then(Bool.and(aa, bb), _u => cc) == True{} : Bool}
) -> {Bool.and(aa, Bool.and(bb, cc)) == True{} : Bool}:
  match aa bb:
    case True{} True{}:
      hh
    case True{} False{}:
      hh
    case False{} _b:
      hh

# and in the order an array's or an inline table's are: its key, its value,
# then the rest
def rv.list(
  aa: Bool,
  bb: Bool,
  cc: Bool,
  hh: {T.wf.then(bb, _u => T.wf.then(aa, _v => cc)) == True{} : Bool}
) -> {Bool.and(aa, Bool.and(bb, cc)) == True{} : Bool}:
  match aa bb:
    case True{} True{}:
      hh
    case True{} False{}:
      hh
    case False{} True{}:
      hh
    case False{} False{}:
      hh

# a pair of a value in a well-formed table: the value, the key and the rest
# are well-formed
def rv(
  +kk: String,
  vv: T.Val,
  +t: List<&2, T.Val>,
  +hp: String,
  hv: {is.val(vv) == True{} : Bool},
  hw: {T.wf.go(T.VPair{kk, vv} <> t, T.WfRows{hp}) == True{} : Bool}
) -> {Bool.and(D1.cv.wf(vv), Bool.and(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}))) == True{} : Bool}:
  match vv:
    case T.VHead{+p, +r}:
      Eq.bit.absurd(&2, {Bool.and(D1.cv.wf(T.VHead{p, r}), Bool.and(T.wf.key(kk, t), T.wf.go(t,
        T.WfRows{hp}))) == True{} : Bool}, hv)
    case T.VAot{+p, +r}:
      Eq.bit.absurd(&2, {Bool.and(D1.cv.wf(T.VAot{p, r}), Bool.and(T.wf.key(kk, t), T.wf.go(t,
        T.WfRows{hp}))) == True{} : Bool}, hv)
    case T.VAots{+p, +r}:
      Eq.bit.absurd(&2, {Bool.and(D1.cv.wf(T.VAots{p, r}), Bool.and(T.wf.key(kk, t), T.wf.go(t,
        T.WfRows{hp}))) == True{} : Bool}, hv)
    case T.VPair{+p, +r}:
      Eq.bit.absurd(&2, {Bool.and(D1.cv.wf(T.VPair{p, r}), Bool.and(T.wf.key(kk, t), T.wf.go(t,
        T.WfRows{hp}))) == True{} : Bool}, hv)
    case T.VArr{+xs}:
      rv.list(T.wf.go(xs, T.WfItems{}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VInl{+xs}:
      rv.list(T.wf.go(xs, T.WfInl{}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VStr{+a1}:
      rv.atom(T.wf.atom(T.VStr{a1}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VSpan{+a1, +a2}:
      rv.atom(T.wf.atom(T.VSpan{a1, a2}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VInt{+a1, +a2}:
      rv.atom(T.wf.atom(T.VInt{a1, a2}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VFlo{+a1, +a2}:
      rv.atom(T.wf.atom(T.VFlo{a1, a2}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VBool{+a1}:
      rv.atom(T.wf.atom(T.VBool{a1}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)
    case T.VWhen{+a1}:
      rv.atom(T.wf.atom(T.VWhen{a1}), T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), hw)

# the value is well-formed
def rv.wf(
  +kk: String,
  +vv: T.Val,
  +t: List<&2, T.Val>,
  +hp: String,
  hv: {is.val(vv) == True{} : Bool},
  hw: {T.wf.go(T.VPair{kk, vv} <> t, T.WfRows{hp}) == True{} : Bool}
) -> {D1.cv.wf(vv) == True{} : Bool}:
  Eq.and.left(D1.cv.wf(vv), Bool.and(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp})), rv(kk, vv, t, hp, hv, hw))

# the key and the rest are
def rv.kt(
  +kk: String,
  +vv: T.Val,
  +t: List<&2, T.Val>,
  +hp: String,
  hv: {is.val(vv) == True{} : Bool},
  hw: {T.wf.go(T.VPair{kk, vv} <> t, T.WfRows{hp}) == True{} : Bool}
) -> {Bool.and(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp})) == True{} : Bool}:
  Eq.and.right(D1.cv.wf(vv), Bool.and(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp})), rv(kk, vv, t, hp, hv, hw))

# the key is
def rv.key(
  +kk: String,
  +vv: T.Val,
  +t: List<&2, T.Val>,
  +hp: String,
  hv: {is.val(vv) == True{} : Bool},
  hw: {T.wf.go(T.VPair{kk, vv} <> t, T.WfRows{hp}) == True{} : Bool}
) -> {T.wf.key(kk, t) == True{} : Bool}:
  Eq.and.left(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), rv.kt(kk, vv, t, hp, hv, hw))

# the rest is
def rv.more(
  +kk: String,
  +vv: T.Val,
  +t: List<&2, T.Val>,
  +hp: String,
  hv: {is.val(vv) == True{} : Bool},
  hw: {T.wf.go(T.VPair{kk, vv} <> t, T.WfRows{hp}) == True{} : Bool}
) -> {T.wf.go(t, T.WfRows{hp}) == True{} : Bool}:
  Eq.and.right(T.wf.key(kk, t), T.wf.go(t, T.WfRows{hp}), rv.kt(kk, vv, t, hp, hv, hw))

# a pair of a value on its own is a well-formed inline table when its value
# and its name are: an atom's
def ro.atom(
  aa: Bool,
  bb: Bool,
  ea: {aa == True{} : Bool},
  eb: {bb == True{} : Bool}
) -> {T.wf.then(Bool.and(aa, Bool.and(bb, True{})), _u => True{}) == True{} : Bool}:
  match aa bb:
    case True{} True{}:
      {==}
    case True{} False{}:
      eb
    case False{} _b:
      ea

# an array's or an inline table's
def ro.list(
  aa: Bool,
  bb: Bool,
  ea: {aa == True{} : Bool},
  eb: {bb == True{} : Bool}
) -> {T.wf.then(Bool.and(bb, True{}), _u => T.wf.then(aa, _v => True{})) == True{} : Bool}:
  match aa bb:
    case True{} True{}:
      {==}
    case False{} True{}:
      ea
    case True{} False{}:
      eb
    case False{} False{}:
      eb

# and any value's
def ro(
  +kk: String,
  vv: T.Val,
  hv: {is.val(vv) == True{} : Bool},
  h1: {D1.cv.wf(vv) == True{} : Bool},
  hk: {T.wf.text(kk) == True{} : Bool}
) -> {T.wf.go([T.VPair{kk, vv}], T.WfInl{}) == True{} : Bool}:
  match vv:
    case T.VStr{+a}:
      ro.atom(T.wf.atom(T.VStr{a}), T.wf.text(kk), h1, hk)
    case T.VSpan{+a, +b}:
      ro.atom(T.wf.atom(T.VSpan{a, b}), T.wf.text(kk), h1, hk)
    case T.VInt{+a, +b}:
      ro.atom(T.wf.atom(T.VInt{a, b}), T.wf.text(kk), h1, hk)
    case T.VFlo{+a, +b}:
      ro.atom(T.wf.atom(T.VFlo{a, b}), T.wf.text(kk), h1, hk)
    case T.VBool{+a}:
      ro.atom(T.wf.atom(T.VBool{a}), T.wf.text(kk), h1, hk)
    case T.VWhen{+a}:
      ro.atom(T.wf.atom(T.VWhen{a}), T.wf.text(kk), h1, hk)
    case T.VArr{+xs}:
      ro.list(T.wf.go(xs, T.WfItems{}), T.wf.text(kk), h1, hk)
    case T.VInl{+xs}:
      ro.list(T.wf.go(xs, T.WfInl{}), T.wf.text(kk), h1, hk)
    case T.VHead{+p, +r}:
      Eq.bit.absurd(&2, {T.wf.go([T.VPair{kk, T.VHead{p, r}}], T.WfInl{}) == True{} : Bool}, hv)
    case T.VAot{+p, +r}:
      Eq.bit.absurd(&2, {T.wf.go([T.VPair{kk, T.VAot{p, r}}], T.WfInl{}) == True{} : Bool}, hv)
    case T.VAots{+p, +r}:
      Eq.bit.absurd(&2, {T.wf.go([T.VPair{kk, T.VAots{p, r}}], T.WfInl{}) == True{} : Bool}, hv)
    case T.VPair{+p, +r}:
      Eq.bit.absurd(&2, {T.wf.go([T.VPair{kk, T.VPair{p, r}}], T.WfInl{}) == True{} : Bool}, hv)

# whether a value is an element of an array of tables
def is.aot(vv: T.Val) -> Bool:
  match vv:
    case T.VAot{_p, _r}:
      True{}
    case _:
      False{}

# an array of tables holds nothing but its elements
def el.no(
  vv: T.Val,
  +et: List<&2, T.Val>,
  +pp: String,
  hn: {is.aot(vv) == False{} : Bool}
) -> {T.wf.go(vv <> et, T.WfElems{pp}) == False{} : Bool}:
  match vv:
    case T.VAot{+q, +r}:
      Eq.bit.absurd2(&2, {T.wf.go(T.VAot{q, r} <> et, T.WfElems{pp}) == False{} : Bool}, hn)
    case T.VStr{_a}:
      {==}
    case T.VSpan{_a, _b}:
      {==}
    case T.VInt{_a, _b}:
      {==}
    case T.VFlo{_a, _b}:
      {==}
    case T.VBool{_a}:
      {==}
    case T.VWhen{_a}:
      {==}
    case T.VArr{_a}:
      {==}
    case T.VInl{_a}:
      {==}
    case T.VHead{_a, _b}:
      {==}
    case T.VAots{_a, _b}:
      {==}
    case T.VPair{_n, T.VStr{_a}}:
      {==}
    case T.VPair{_n, T.VSpan{_a, _b}}:
      {==}
    case T.VPair{_n, T.VInt{_a, _b}}:
      {==}
    case T.VPair{_n, T.VFlo{_a, _b}}:
      {==}
    case T.VPair{_n, T.VBool{_a}}:
      {==}
    case T.VPair{_n, T.VWhen{_a}}:
      {==}
    case T.VPair{_n, T.VArr{_a}}:
      {==}
    case T.VPair{_n, T.VInl{_a}}:
      {==}
    case T.VPair{_n, T.VHead{_a, _b}}:
      {==}
    case T.VPair{_n, T.VAots{_a, _b}}:
      {==}
    case T.VPair{_n, T.VAot{_a, _b}}:
      {==}
    case T.VPair{_n, T.VPair{_a, _b}}:
      {==}

# a test, then nothing, answers False
def wt.no(ok: Bool) -> {T.wf.then(ok, _u => False{}) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# so a table with an array of tables that starts with anything else is not
# well-formed
def aots.no(
  +kk: String,
  +pp: String,
  +vv: T.Val,
  +et: List<&2, T.Val>,
  +t: List<&2, T.Val>,
  +hp: String,
  hn: {is.aot(vv) == False{} : Bool}
) -> {T.wf.go(T.VPair{kk, T.VAots{pp, vv <> et}} <> t, T.WfRows{hp}) == False{} : Bool}:
  +ok = {Bool.and(T.wf.key(kk, t), T.str.eq(pp, T.tree.pre(hp, kk))) : Bool}
  %Equal.sym(Bool, T.wf.go(vv <> et, T.WfElems{pp}), False{}, el.no(vv, et, pp, hn)) :
    {T.wf.then(ok, _u => T.wf.then(_, _v => T.wf.go(t, T.WfRows{hp}))) == False{} : Bool}
  wt.no(ok)

# no list is well-formed and not
def tf.no(kk, -AA: Kind(kk), bb: Bool, hh: {bb == True{} : Bool}, h0: {bb == False{} : Bool}) -> AA:
  match bb:
    case True{}:
      Eq.bit.absurd2(kk, AA, h0)
    case False{}:
      Eq.bit.absurd(kk, AA, hh)
