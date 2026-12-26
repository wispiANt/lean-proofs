module
public import KSUlocalBoxes
@[expose] public section
namespace ULocal
open Finset KSRandom KSAttachment
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S A : Finset V}
  {q k a r : ℕ} {τ ρ D z p : ℝ}
private theorem damped_choose (hz : 0 ≤ z) (k r : ℕ) :
    ((2*k+r).choose r : ℝ) * z^r ≤
      Real.exp (2*k*z) * Real.exp z ^ r := by
  calc
    _ ≤ ((2*k+r : ℕ) : ℝ)^r / r.factorial * z^r :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (((2*k+r : ℕ) : ℝ)*z)^r / r.factorial := by rw [mul_pow]; ring
    _ ≤ Real.exp (((2*k+r : ℕ) : ℝ)*z) :=
          Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul,
        Real.exp_add, Real.exp_natCast_mul]

def excess (k a : ℕ) (ρ : ℝ) := ⌈(a:ℝ)-k-ρ*k⌉₊
def phi (z p : ℝ) (k : ℕ) := Real.exp z * (p*k/z^2)

theorem excess_term (hp : 0 ≤ p) (hz : 0 < z) (hpk : Real.exp z * p*k ≤ z^2) {r : ℕ}
    (le : excess k a ρ ≤ r) :
    ((2*k+r).choose r : ℝ) * (p*k/z)^r ≤
      Real.exp (2*k*z) * phi z p k ^ excess k a ρ := by
  have a := mul_le_mul_of_nonneg_right (damped_choose hz.le k r)
    (show (0:ℝ) ≤ (p*k/z^2)^r by positivity)
  rw [mul_assoc,mul_assoc (Real.exp _),← mul_pow,← mul_pow] at a
  have eq : z * (p*k/z^2) = p*k/z := by field_simp
  rw [eq] at a
  have b : Real.exp z * (p*k/z^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),← mul_assoc]
    exact hpk
  exact a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) b le) (by positivity))

def nearFront (p : ℝ) (k : ℕ) := (↑(2*k).factorial : ℝ) * p^(2*k) / 2^(2*k)

omit [Fintype V] in
theorem edgeCount_eq {w : Finset (V × V)} (E : V → V → Prop)
    (he : ∀ i j, E i j ↔ (i,j) ∈ w) :
    edgeCount S A E = ((S ×ˢ A) ∩ w).card := by
  classical
  unfold edgeCount
  congr 1
  ext x
  simp only [mem_filter,mem_inter,he,Prod.mk.eta]

omit [Fintype V] in
theorem near_term (hp : 0 ≤ p) (hz : 0 < z) (hz' : z ≤ 1)
    (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D)
    (hpk : Real.exp z * p*S.card ≤ z^2)
    (lo : S.card ≤ A.card) (hi : A.card ≤ 2*S.card) (r : ℕ) :
    ((nearBoxes S A τ ρ (2*S.card+r)).card : ℝ) * p^(2*S.card+r) ≤
      nearFront p S.card * Real.exp (S.card*(8*z+D*τ)) * phi z p S.card ^ excess S.card A.card ρ := by
  by_cases h : (nearBoxes S A τ ρ (2*S.card+r)).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    unfold nearFront phi
    positivity
  obtain ⟨w,hw⟩ := h
  have he : excess S.card A.card ρ ≤ r := by
    obtain ⟨⟨_,eq⟩,_,_,num⟩ := mem_boxes.mp hw
    have a : edgeCount S A (net w) ≤ w.card := by
      rw [edgeCount_eq (w := w) (net w) (fun _ _ => Iff.rfl)]
      exact card_le_card inter_subset_right
    rw [eq] at a
    unfold excess
    apply Nat.ceil_le.mpr
    have b := num.trans (Nat.cast_le.mpr a)
    push_cast at b
    linarith
  let k := S.card
  have bound : (z^2/2 * Real.exp (3*z))^A.card ≤
      (z^2/2)^k * Real.exp (6*k*z) := by
    rw [mul_pow,← Real.exp_natCast_mul]
    have hi' : (A.card : ℝ) ≤ 2*k := by exact_mod_cast hi
    exact mul_le_mul (pow_le_pow_of_le_one (by positivity) (by nlinarith) lo)
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  have raw := (near_box_bound (S:=S) (A:=A) (τ:=τ) (ρ:=ρ) (r:=r) hz hD hd rfl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (by positivity))
  rw [mul_assoc _ (_ * _) (z^_),← Nat.add_choose_mul_factorial_mul_factorial (2*S.card) r,
    Nat.cast_mul,Nat.cast_mul] at raw
  have fp : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr raw)
    (show 0 ≤ p^(2*S.card+r) by positivity)).trans ?_
  have nn : 0 ≤ nearFront p k * Real.exp (6*k*z + D*(τ*k)) := by unfold nearFront; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (excess_term hp hz hpk he) nn).trans ?_)
  · apply le_of_eq
    unfold nearFront k
    rw [Real.exp_add,pow_add,pow_add,div_pow,div_pow,mul_pow,← pow_mul]
    rw [show 2*S.card = S.card + S.card by omega,pow_add,pow_add,pow_add]
    field_simp
  · rw [← mul_assoc _ (Real.exp (2*S.card*z)),mul_assoc (nearFront _ _),← Real.exp_add]
    exact le_of_eq (by unfold k; congr 3; ring)

theorem near_mass (hp : 0 ≤ p) (hq : p ≤ 1) (hz : 0 < z) (hz' : z ≤ 1)
    (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D)
    (hpk : Real.exp z * p*S.card ≤ z^2)
    (lo : S.card ≤ A.card) (hi : A.card ≤ 2*S.card) :
    mass p (fun s => rowsAndCols S A τ ρ (net s)) ≤
      ↑((S ×ˢ A).card + 1) * (nearFront p S.card * Real.exp (S.card*(8*z+D*τ)) * phi z p S.card ^ excess S.card A.card ρ) := by
  classical
  let M := (S ×ˢ A).card + 1
  let C := fun r (z : Finset (V × V)) => ∃ w ∈ nearBoxes S A τ ρ (2*S.card+r), w ⊆ z
  refine (KSRect.union_bound hp hq (range M) C ?_).trans ?_
  · intro z hz
    let w := z ∩ (S ×ˢ A)
    have sub : w ⊆ S ×ˢ A := inter_subset_right
    have hw : w ∈ nearBoxes S A τ ρ w.card := by
      refine ULocal.mem_boxes.mpr ⟨⟨sub,rfl⟩,?_,?_,?_⟩
      · intro i hi
        obtain ⟨v,hv,u,hu,ne,ev,eu⟩ := hz.1 i hi
        exact ⟨v,hv,u,hu,ne,mem_inter.mpr ⟨ev,mem_product.mpr ⟨hi,hv⟩⟩,
          mem_inter.mpr ⟨eu,mem_product.mpr ⟨hi,hu⟩⟩⟩
      · obtain ⟨B,bs,few,col⟩ := hz.2.1
        refine ⟨B,bs,few,?_⟩
        intro j hj
        obtain ⟨v,hv,u,hu,ne,ev,eu⟩ := col j hj
        exact ⟨v,hv,u,hu,ne,mem_inter.mpr ⟨ev,mem_product.mpr ⟨hv,bs hj⟩⟩,
          mem_inter.mpr ⟨eu,mem_product.mpr ⟨hu,bs hj⟩⟩⟩
      · refine hz.2.2.trans (Nat.cast_le.mpr ?_)
        rw [edgeCount_eq (w := z) (net z) (fun _ _ => Iff.rfl),edgeCount_eq (w := w) (net w) (fun _ _ => Iff.rfl)]
        unfold w
        rw [inter_comm z, ← inter_assoc]; simp
    refine ⟨w.card - 2*S.card,mem_range.mpr ?_,w,?_,inter_subset_left⟩
    · have := card_le_card sub
      unfold M
      omega
    · rwa [Nat.add_sub_of_le (near_min hw)]
  conv_rhs => rw [← nsmul_eq_mul,← card_range ((S ×ˢ A).card + 1),← sum_const]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (near_term hp hz hz' hD hd hpk lo hi r)
  refine (KSRect.union_bound hp hq (nearBoxes S A τ ρ (2*S.card+r)) (fun w => cylinder w ∅) ?_).trans ?_
  · rintro x ⟨w,hw,sub⟩
    exact ⟨w,hw,sub,disjoint_empty_left _⟩
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w hw
  exact le_of_eq (by rw [cyl _ _ (disjoint_empty_right _),(mem_boxes.mp hw).1.2]; simp)

end
end ULocal
