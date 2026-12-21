module

public import DebSokal.OrderThree.Minors

/-!
# Integer forms for four-row determinants

A term consists of four vector indices and a signed integer coefficient. Sort the indices
with the alternating sign, discard repetitions and combine equal terms. The action `actOn
g` collects contributions of degree `g` after extracting a common factor from the row
update.
-/

@[expose] public section

namespace DebSokal.Four

abbrev W := ℕ × ℕ × ℕ × ℕ
abbrev Term := W × ℤ
abbrev Form := List Term
abbrev Choices := List (ℕ × ℕ)
def cell (i : ℕ) : Choices := [(0,i+4),(1,i)]
def del (i : ℕ) : Choices := if i%4 = 0 then [] else [(0,i-1)]
def full (i : ℕ) : Choices :=
  if i%4 = 0 then cell i else (0,i-1)::(1,i-1)::cell i

def key (w : W) : ℕ := ((w.1 * 64 + w.2.1)*64 + w.2.2.1)*64 + w.2.2.2

def sort4 (a b c d : ℕ) (w : ℤ) : Form :=
  let (i,j,w) := if a<b then (a,b,w) else (b,a,-w)
  let (k,l,w) := if c<d then (c,d,w) else (d,c,-w)
  let (i,k,w) := if i<k then (i,k,w) else (k,i,-w)
  let (j,l,w) := if j<l then (j,l,w) else (l,j,-w)
  let (j,k,w) := if j<k then (j,k,w) else (k,j,-w)
  if (i == j || j == k || k == l) then [] else [((i,j,k,l),w)]

def raw (g : ℕ) (w : ℤ) (a b c d : Choices) : Form :=
  a.flatMap fun i => b.flatMap fun j => c.flatMap fun k => d.flatMap fun l =>
    if i.1+j.1+k.1+l.1 = g then sort4 i.2 j.2 k.2 l.2 w else []

def act (g : ℕ) (t : Term) : Form :=
  let (a,b,c,d) := t.1
  raw g t.2 (del a) (full b) (full c) (full d) ++
  raw g t.2 (cell a) (del b) (full c) (full d) ++
  raw g t.2 (cell a) (cell b) (del c) (full d) ++
  raw g t.2 (cell a) (cell b) (cell c) (del d)

def ins (t : Term) : Form → Form
  | [] => [t]
  | u::l =>
    if key t.1 < key u.1 then t::u::l
    else if t.1 = u.1 then
      if t.2+u.2 = 0 then l else (t.1,t.2+u.2)::l
    else u::ins t l

def norm (f : Form) : Form := f.foldr ins []

def actOn (g : ℕ) (f : Form) : Form :=
  norm (f.flatMap (act g))

end DebSokal.Four
