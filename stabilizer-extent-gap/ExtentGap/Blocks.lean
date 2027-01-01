module
public import ExtentGap.Encode
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m t k l r : ℕ}

structure Blocks (A : Bits t → Bits m) (B : Bits t → Bits n) (P : Bits t → ℂ)
    (W : Bits r → Bits t) (R : Bits l → Bits t) (K : Bits k → Bits t) : Prop where
  left : AffineMap A
  right : AffineMap B
  inj : ∀ x y, A x = A y → B x = B y → x = y
  ph : QPhase P
  rad : Param (radical P A B) R
  ker : Param (nulls A) K
  lin : additive W
  sep : ∀ i j, sumSpace (radical P A B) (nulls A) (add (W i) (W j)) → i = j
  full : ∀ x, ∃ i, sumSpace (radical P A B) (nulls A) (add (W i) x)

namespace Blocks
variable {A : Bits t → Bits m} {B : Bits t → Bits n} {P : Bits t → ℂ}
  {W : Bits r → Bits t} {R : Bits l → Bits t} {K : Bits k → Bits t}
  (h : Blocks A B P W R K)
include h

theorem separateR : separates A R := by
  intro x i j he
  change A (add x (R i)) = A (add x (R j)) at he
  have hh := (h.left.same _ _).mpr he
  rw [exchange,add_same,origin_add] at hh
  exact h.rad.inj (h.inj _ _ ((h.left.same _ _).mp hh)
    (Eq.trans (h.rad.mem i).1 (Eq.symm (h.rad.mem j).1)))

theorem separateK : separates B K := by
  intro x i j he
  change B (add x (K i)) = B (add x (K j)) at he
  have hh := (h.right.same _ _).mpr he
  rw [exchange,add_same,origin_add] at hh
  exact h.ker.inj (h.inj _ _ (Eq.trans (h.ker.mem i) (Eq.symm (h.ker.mem j)))
    ((h.right.same _ _).mp hh))

theorem left_index {i j : Bits r} {a b : Bits l}
    (he : A (add (W i) (R a)) = A (add (W j) (R b))) : i = j := by
  have hh := (h.left.same _ _).mpr he
  rw [exchange,← h.rad.lin] at hh
  apply h.sep
  refine ⟨_,_,h.rad.mem (add a b),hh,?_⟩
  rw [xor_comm (add (W i) (W j)),add_cancel]

theorem ortho_left : Ortho (fun i => col P A R (W i)) := by
  intro i j
  split
  · subst j
    exact col_unit h.separateR h.ph _
  · next hij => exact col_disjoint h.separateR P fun _ _ he => hij (h.left_index he)

theorem ortho_right : Ortho (fun i => col P B K (W i)) := by
  intro i j
  split
  · subst j
    exact col_unit h.separateK h.ph _
  · next hij =>
    by_cases hc : ∃ a b, B (add (W i) (K a)) = B (add (W j) (K b))
    swap
    · push Not at hc
      exact col_disjoint h.separateK P hc
    obtain ⟨a,b,he⟩ := hc
    have hh := (h.right.same _ _).mpr he
    rw [exchange,← h.ker.lin] at hh
    let d := add (add (W i) (W j)) (K (add a b))
    have hn : ¬ radical P A B d := by
      intro hd
      apply hij
      apply h.sep
      refine ⟨_,_,hd,h.ker.mem (add a b),?_⟩
      unfold d
      rw [xor_assoc,add_same,add_origin]
    have hx : ¬ ∀ x e, nulls A e → quotientPhase P d (add x e) = quotientPhase P d x :=
      fun e => hn ⟨hh,e⟩
    push Not at hx
    obtain ⟨x,e,he,hne⟩ := hx
    obtain ⟨u,rfl⟩ := (h.ker.range e).mpr he
    exact col_cancel h.separateK h.ker.lin h.right h.ph _ hh ⟨u,quotient_flip h.ph hne⟩

def paramMap (W : Bits r → Bits t) (R : Bits l → Bits t) (K : Bits k → Bits t)
    (p : Bits r × Bits l × Bits k) := add (add (W p.1) (R p.2.1)) (K p.2.2)

theorem map_left (i a b) : A (paramMap W R K (i,a,b)) = A (add (W i) (R a)) :=
  h.left.invariant (h.ker.mem b) _

theorem map_right (i a b) : B (paramMap W R K (i,a,b)) = B (add (W i) (K b)) := by
  change B (add (add (W i) (R a)) (K b)) = _
  rw [xor_assoc,xor_comm (R a),← xor_assoc,h.right.invariant (h.rad.mem a).1]

theorem bijective : Function.Bijective (paramMap W R K) := by
  constructor
  · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ he
    have hx := congrArg A he
    have hy := congrArg B he
    rw [h.map_left,h.map_left] at hx
    rw [h.map_right,h.map_right] at hy
    obtain rfl := h.left_index hx
    exact Prod.ext rfl (Prod.ext (h.separateR _ hx) (h.separateK _ hy))
  · intro x
    obtain ⟨i,a,b,ha,hb,he⟩ := h.full x
    obtain ⟨u,rfl⟩ := (h.rad.range _).mpr ha
    obtain ⟨v,rfl⟩ := (h.ker.range _).mpr hb
    refine ⟨(i,u,v),?_⟩
    change add (add (W i) (R u)) (K v) = x
    rw [xor_assoc,he,add_cancel]

theorem scale_eq : scale t = scale r * (scale l * scale k) := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ h.bijective)
  simp only [Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hc
  have he : (2:ℝ)^t = 2^r * (2^l * 2^k) := by exact_mod_cast hc.symm
  unfold scale
  rw [he,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),mul_inv,mul_inv]

theorem split_phase (i a b) :
    P (paramMap W R K (i,a,b)) =
      star (P (W i)) * P (add (W i) (R a)) * P (add (W i) (K b)) := by
  have hh := (h.rad.mem a).2 (W i) _ (h.ker.mem b)
  rw [← quotient_star h.ph,← hh,quotient_mul h.ph]
  change P (add (add (W i) (R a)) (K b)) = _
  rw [xor_assoc,xor_comm (R a),← xor_assoc]

theorem factor (s : Bits m × Bits n → ℂ)
    (hs : ∀ x, s (A x,B x) = (scale t : ℂ) * P x)
    (hz : ∀ p, p ∉ Set.range (fun x => (A x,B x)) → s p = 0) :
    s = linked (fun i x => star (P (W i)) * col P A R (W i) x)
      (fun i => col P B K (W i)) := by
  funext p
  let E := fun x => (A x,B x)
  have hi : Function.Injective E :=
    fun x y he => h.inj x y (congrArg Prod.fst he) (congrArg Prod.snd he)
  have he : s p = ∑ x, if E x = p then (scale t : ℂ) * P x else 0 := by
    by_cases hp : p ∈ Set.range E
    · obtain ⟨x,rfl⟩ := hp
      simp only [hi.eq_iff,sum_ite_eq',mem_univ,ite_true]
      exact hs x
    · have hx (x) : E x ≠ p := fun he => hp ⟨_,he⟩
      simp [hz p hp,hx]
  rw [he,← Equiv.sum_comp (Equiv.ofBijective _ h.bijective),Fintype.sum_prod_type,linked,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,tensor]
  simp only [col]
  simp only [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (if (A (paramMap W R K (i,a,b)),B (paramMap W R K (i,a,b))) = p
    then (scale t : ℂ) * P (paramMap W R K (i,a,b)) else 0) = _
  simp only [h.map_left,h.map_right,Prod.ext_iff,h.split_phase,h.scale_eq]
  push_cast
  by_cases hx : A (add (W i) (R a)) = p.1 <;>
    by_cases hy : B (add (W i) (K b)) = p.2 <;> simp [hx,hy]
  ac_rfl

end Blocks
end ExtentGap
