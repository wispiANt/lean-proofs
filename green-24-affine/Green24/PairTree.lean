module

public import Green24.Product

@[expose] public section

namespace Green24.Cone.Pair

inductive Weights where
  | last (k : Nat) (s : Rule)
  | more (k : Nat) (s : Rule) (rest : Weights)

def evaluate : Weights → Ray → Ray → Int
  | .last k s, p, q => (k+1:Int)*test s p q
  | .more k s rest, p, q => (k:Int)*test s p q + evaluate rest p q

theorem evaluate_upper (m : Weights) : Upper (evaluate m) := by
  induction m with
  | last k s => exact (test_upper s).times (show 0 ≤ (k+1:Int) by omega)
  | more k s _ ih => exact ((test_upper s).times (Int.natCast_nonneg k)).plus ih

theorem evaluate_sym (m : Weights) : Symmetric (evaluate m) := by
  intro p q
  induction m <;> simp_all only [evaluate,test_sym _ p q]

theorem evaluate_pos {p : Ray} (v : Valid p) (h : ¬Covered true p) (m : Weights) :
    0 < evaluate m p p := by
  induction m with
  | last k s => exact Int.mul_pos (show 0 < (k+1:Int) by omega) (test_pos v h s)
  | more k s _ ih =>
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (test_pos v h s))
    rw [evaluate]
    omega

def Done (R : List Ray) := ∀ p, Valid p → Span R p → Covered true p

theorem sufficient {m : Weights} {vs R : List Ray}
    (ok : triangle (fun p q => evaluate m p q + gram vs p q) R = true) : Done R := by
  intro p v hp
  have upper := (evaluate_upper m).plus (gram_upper vs)
  have h := square (by intro p q; dsimp only; rw [evaluate_sym _ p q,sym_gram _ p q]) ok
  have e := upper.hull h hp
  apply Classical.byContradiction
  intro bad
  have := evaluate_pos v bad m
  have := gram_diag vs p
  omega

inductive Proof where
  | tip (s : Rule)
  | mix (m : Weights) (vs : List Ray)
  | fork (i j : Nat) (r s d : Int) (z : Ray) (l h : Proof)

def check : Proof → List Ray → Bool
  | .tip s, R => triangle (test s) R
  | .mix m vs, R => triangle (fun p q => evaluate m p q + gram vs p q) R
  | .fork i j r s d z l h, R =>
    let (x,t) := pick i R
    let (y,u) := pick j t
    decide (0 < r ∧ 0 < s ∧ 0 < d ∧ scale d z = add (scale r x) (scale s y)) &&
    check l (z::y::u) && check h (z::x::u)

theorem sound (tree : Proof) (R : List Ray) (ok : check tree R = true) : Done R := by
  induction tree generalizing R with
  | tip s =>
    intro p v hp
    have e := (test_upper s).hull (square (test_sym s) ok) hp
    exact Classical.byContradiction fun bad => (Int.not_le_of_gt (test_pos v bad s)) e
  | mix m vs => exact sufficient (m:=m) (vs:=vs) ok
  | fork i j r s d z l h left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hr,hs,hd,e⟩,L⟩,H⟩ := ok
    intro p v hp
    exact (subdivision e hd hr hs (hp.mono (move_sub i j R))).elim
      (left _ L p v) (right _ H p v)

def forest (rs : List (List Ray)) (ts : List Proof) :=
  decide (rs.length = ts.length) && (rs.zip ts).all fun p => check p.2 p.1

theorem checked {rs : List (List Ray)} {ts : List Proof}
    (ok : forest rs ts = true) : ∀ R ∈ rs, Done R := by
  intro R hr
  simp only [forest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨t,ht⟩ := partner ok.1 hr
  exact sound t R (ok.2 (R,t) ht)

def Segment (R : List (List Ray)) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → ∀ r, R[i]? = some r → Done r

theorem segment {R : List (List Ray)} {a b : Nat} {ts : List Proof}
    (h : forest ((R.drop a).take (b-a)) ts = true) : Segment R a b := by
  intro i lo hi r hr
  apply checked h
  have g : ((R.drop a).take (b-a))[i-a]? = some r := by
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le lo,hr]
  exact List.mem_of_getElem? g

theorem Segment.join {R : List (List Ray)} {a b c : Nat}
    (l : Segment R a b) (r : Segment R b c) : Segment R a c := by
  intro i lo hi
  by_cases p : i < b
  · exact l i lo p
  exact r i (by omega) hi

theorem Segment.finish {R : List (List Ray)} {b : Nat}
    (h : Segment R 0 b) (len : R.length=b) : ∀ r ∈ R, Done r := by
  intro r hr
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  exact h i (by omega) (by omega) r (by rw [List.getElem?_eq_getElem hi,eq])

end Green24.Cone.Pair
