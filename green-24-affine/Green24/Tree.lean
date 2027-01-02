module

public import Green24.Roots
public import Green24.Triangle

@[expose] public section

namespace Green24.Cone

/-- Bring a ray to the front. An out-of-range index adds a zero ray,
which cannot invalidate a sufficient upper bound. -/
def pick : Nat → List Ray → Ray × List Ray
  | _, [] => (zero,[])
  | 0, r::rs => (r,rs)
  | i+1, r::rs =>
    let (x,t) := pick i rs
    (x,r::t)

theorem pick_sub (i : Nat) (R : List Ray) : R ⊆ (pick i R).1 :: (pick i R).2 := by
  induction R generalizing i with
  | nil => simp
  | cons r rs ih =>
    cases i with
    | zero => simp [pick]
    | succ i =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · simp [pick]
      have t := ih i h
      simp only [pick,List.mem_cons] at *
      grind

def move (i j : Nat) (R : List Ray) :=
  let (x,t) := pick i R
  let (y,u) := pick j t
  x::y::u

theorem move_sub (i j : Nat) (R : List Ray) : R ⊆ move i j R := by
  intro a ha
  rcases List.mem_cons.mp (pick_sub i R ha) with e|h
  · simp [move,e]
  exact List.mem_cons_of_mem _ (pick_sub j _ h)

inductive Tree where
  | tip (s : Strategy)
  | mix (m : Mix) (vs : List Ray)
  | fork (i j : Nat) (r s d : Int) (z : Ray) (l h : Tree)

def checkTree (both : Bool) : Tree → List Ray → Bool
  | .tip s, R => triangle (value both s) R
  | .mix m vs, R => triangle (fun p q => mixValue both m p q + gram vs p q) R
  | .fork i j r s d z l h, R =>
    let (x,t) := pick i R
    let (y,u) := pick j t
    decide (0 < r ∧ 0 < s ∧ 0 < d ∧ scale d z = add (scale r x) (scale s y)) &&
    checkTree both l (z::y::u) && checkTree both h (z::x::u)

theorem checkTree_sound (both : Bool) (tree : Tree) (R : List Ray)
    (ok : checkTree both tree R = true) : Certified both R := by
  induction tree generalizing R with
  | tip s => exact triangle_leaf (s:=s) ok
  | mix m vs => exact triangle_mix (m:=m) (vs:=vs) ok
  | fork i j r s d z l h left right =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hr,hs,hd,e⟩,L⟩,H⟩ := ok
    intro p hp
    exact Certified.split e hd hr hs (left _ L) (right _ H) p (hp.mono (move_sub i j R))

def checkForest (both : Bool) (rs : List (List Ray)) (ts : List Tree) :=
  decide (rs.length = ts.length) && (rs.zip ts).all fun p => checkTree both p.2 p.1

theorem forest_sound {both : Bool} {rs : List (List Ray)} {ts : List Tree}
    (ok : checkForest both rs ts = true) : ∀ R ∈ rs, Certified both R := by
  intro R hr
  simp only [checkForest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨t,ht⟩ := partner ok.1 hr
  exact checkTree_sound both t R (ok.2 (R,t) ht)

end Green24.Cone

namespace Green24.Cone

def SliceOK (both : Bool) (R : List (List Ray)) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → ∀ r, R[i]? = some r → Certified both r

theorem slice_check {both : Bool} {R : List (List Ray)} {a b : Nat} {ts : List Tree}
    (h : checkForest both ((R.drop a).take (b-a)) ts = true) :
    SliceOK both R a b := by
  intro i lo hi r hr
  apply forest_sound h
  have g : ((R.drop a).take (b-a))[i-a]? = some r := by
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo,hr]
  exact List.mem_of_getElem? g

theorem SliceOK.join {both : Bool} {R : List (List Ray)} {a b c : Nat}
    (l : SliceOK both R a b) (r : SliceOK both R b c) : SliceOK both R a c := by
  intro i lo hi
  by_cases p : i < b
  · exact l i lo p
  exact r i (by omega) hi

theorem SliceOK.finish {both : Bool} {R : List (List Ray)} {b : Nat}
    (h : SliceOK both R 0 b) (len : R.length=b) : ∀ r ∈ R, Certified both r := by
  intro r hr
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  exact h i (by omega) (by omega) r (by rw [List.getElem?_eq_getElem hi,eq])

end Green24.Cone
