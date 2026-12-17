module
public import Kurz.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import PaperLib.Combinatorics.Additive.CommonEnergy
import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import PaperLib.Combinatorics.Additive.PlunneckeRuzsa

noncomputable section
namespace Kurz
open Finset
open scoped Classical Pointwise
variable {V : Type} [AddCommGroup V] [Module F V]

private theorem selfZero (x : V) : x + x = 0 := by
  rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

private theorem sumZero (x y : V) : x + y = 0 ↔ x = y := by
  rw [← selfZero y, add_right_cancel_iff]

private theorem charAdd (ξ : Dual V) (x y : V) :
    chi ξ (x + y) = chi ξ x * chi ξ y := by
  unfold chi
  rw [map_add]
  generalize ξ x = a
  generalize ξ y = b
  have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    simp [show (1 : F) + 1 = 0 by decide]

variable [Fintype V]
private theorem spanSmall (B : Finset V) (hne : B.Nonempty) (D : ℝ)
    (hD : (#(B + B) : ℝ) ≤ D * #B) (n : ℕ) (hn : D^4 ≤ n) :
    (#(pts (Submodule.span F (B : Set V))) : ℝ) ≤ 2^n * D * #B := by
  have h4 := pluennecke_ruzsa_sum_le hne (fun _ : Fin 4 => B) (fun _ => D) (fun _ => hD)
  have h4' : (#(B + B + B + B) : ℝ) ≤ D^4 * #B := by
    rw [sum_const, prod_const, card_univ, Fintype.card_fin, show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul, succ_nsmul, succ_nsmul, one_smul] at h4
    exact h4
  obtain ⟨X, -, -, -, hx, hcov⟩ := ruzsa_covering_direct_add_le hne h4'
  let K := Submodule.span F (X : Set V)
  let T := pts K + (B + B)
  have hzero : 0 ∈ T := by
    obtain ⟨x, h⟩ := hne
    exact mem_add.mpr ⟨0, by simp [pts], 0, mem_add.mpr ⟨x,h,x,h,selfZero x⟩, zero_add _⟩
  have hsub : pts (Submodule.span F (B : Set V)) ⊆ T := by
    intro y hy
    suffices ∀ t ∈ T, t + y ∈ T by simpa using this 0 hzero
    have hy' := (mem_filter.mp hy).2
    clear hy
    induction hy' using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ih jh =>
      intro t ht
      rw [← add_assoc]
      exact jh _ (ih _ ht)
    | smul a x _ ih =>
      rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) a with rfl | rfl
      · simp
      · simpa using ih
    | mem x h =>
      intro t ht
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ht
      obtain ⟨w,hw,z,hz,he⟩ := mem_add.mp (hcov (mem_add.mpr ⟨v,hv,x,h,rfl⟩))
      rw [add_assoc, ← he, ← add_assoc]
      refine mem_add.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, K.add_mem (mem_filter.mp hu).2
        (Submodule.subset_span hw)⟩, z, ?_, rfl⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
      exact mem_add.mpr ⟨a,ha,b,hb,by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (selfZero b)]⟩
  have hk : #(pts K) ≤ 2^n := by
    have eq : #(pts K) = Fintype.card K := (Fintype.card_subtype (· ∈ K)).symm
    rw [eq, Module.card_eq_pow_finrank (K := F), ZMod.card]
    exact Nat.pow_le_pow_right (by decide)
      ((finrank_span_finset_le_card (R := F) X).trans (Nat.cast_le.mp (hx.trans hn)))
  calc
    _ ≤ (#(pts K) : ℝ) * #(B + B) := by
      exact_mod_cast (card_le_card hsub).trans card_add_le
    _ ≤ (2 : ℝ)^n * (D * #B) := by gcongr; exact_mod_cast hk
    _ = _ := by ring

variable [Fintype (Dual V)]
omit [Fintype V] in
private theorem energyEq (o : Orth (V := V)) (A : Finset V) :
    (∑ ξ : Dual V, (∑ x ∈ A, chi ξ x)^4) =
      (Fintype.card (Dual V) : ℝ) * A.addEnergy A := by
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let q := fun z : (V × V) × (V × V) => z.1.1 + z.2.1 + (z.1.2 + z.2.2)
  have h (ξ : Dual V) : (∑ x ∈ A, chi ξ x)^4 = ∑ z ∈ Q, chi ξ (q z) := by
    simp only [Q, q, sum_product, charAdd]
    simp_rw [show ∀ a b c d : ℝ, a * c * (b * d) = a * (b * (c * d)) from
      fun a b c d => by ring, ← mul_sum, ← sum_mul]
    ring
  simp_rw [h]
  rw [sum_comm, addEnergy, ← sum_boole, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [o]
  simp [q, sumZero]

private theorem pairEq {S A : Finset V} {d : ℕ} (o : Orth (V := V)) (ha : A ⊆ S)
    (hz : 0 ∉ S) :
    (∑ ξ : Dual V, walsh (weight S d) ξ * ∑ x ∈ A, chi ξ x) =
      (Fintype.card (Dual V) : ℝ) * #A := by
  have h (x : V) (hx : x ∈ A) :
      ∑ ξ : Dual V, walsh (weight S d) ξ * chi ξ x = Fintype.card (Dual V) := by
    simp only [walsh, sum_mul, mul_assoc, ← charAdd]
    rw [sum_comm]
    unfold Orth at o
    simp_rw [← mul_sum, o, sumZero]
    have ne : x ≠ 0 := by rintro rfl; exact hz (ha hx)
    simp [weight, ind, ha hx, ne]
  simp_rw [mul_sum]
  rw [sum_comm, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_comm]

private theorem energyLarge (S A : Finset V) (r d : ℕ) (i : Input S r d)
    (o : Orth (V := V)) (s : Spectrum S r d) (ha : A ⊆ S)
    (hl : (scale r : ℝ) / 8 ≤ #A) :
    1 / (64 * (d : ℝ)^3) * (#A : ℝ)^3 ≤ A.addEnergy A := by
  let N : ℝ := Fintype.card (Dual V)
  let M : ℝ := scale r
  let f := walsh (weight S d)
  let g := fun ξ : Dual V => ∑ x ∈ A, chi ξ x
  let u := fun ξ : Dual V => if f ξ = 0 then (0 : ℝ) else 1
  have hm : 0 < M := by unfold M scale; positivity
  have hn : 0 < N := by unfold N; positivity
  have hd := i.pos
  have hp : 0 < (#A : ℝ) := (div_pos hm (by norm_num : (0:ℝ)<8)).trans_le hl
  have hu : (∑ ξ, u ξ ^ 2) ≤ 2 * (d : ℝ) * N / M := by
    rw [le_div_iff₀ hm, sum_mul]
    refine le_trans (sum_le_sum fun ξ _ => ?_) s.l1
    change u ξ ^ 2 * M ≤ |f ξ|
    unfold u
    split
    · simp
    next hx =>
      obtain ⟨z,hz⟩ := s.lattice ξ
      change f ξ = M * z at hz
      have hz' : z ≠ 0 := by rintro rfl; simp [hz] at hx
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz'
      rw [hz, abs_mul, abs_of_pos hm, one_pow, one_mul]
      exact le_mul_of_one_le_right hm.le h1
  have hfg : (N * #A)^2 ≤ (2 * d * M * N) * (∑ ξ, u ξ * g ξ ^ 2) := by
    have cs := sum_mul_sq_le_sq_mul_sq univ f (fun ξ => u ξ * g ξ)
    have h1 (ξ : Dual V) : f ξ * (u ξ * g ξ) = f ξ * g ξ := by
      unfold u; split <;> simp_all only [zero_mul, one_mul]
    have h2 (ξ : Dual V) : (u ξ * g ξ)^2 = u ξ * g ξ ^ 2 := by
      unfold u; split <;> simp
    simp_rw [h1, h2] at cs
    rw [show ∑ ξ, f ξ * g ξ = N * #A from pairEq o ha i.zero] at cs
    refine cs.trans (mul_le_mul_of_nonneg_right s.l2 (sum_nonneg fun ξ _ => ?_))
    unfold u; split <;> simp [sq_nonneg]
  have hgg : (∑ ξ, u ξ * g ξ ^ 2)^2 ≤ 2 * (d : ℝ) * N / M * (N * A.addEnergy A) := by
    have cs := sum_mul_sq_le_sq_mul_sq univ u (fun ξ => g ξ ^ 2)
    simp_rw [← pow_mul, show 2 * 2 = 4 from rfl] at cs
    rw [show ∑ ξ, g ξ ^ 4 = N * A.addEnergy A from energyEq o A] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < N^4 * M * (8 * (d : ℝ)^3) by positivity)
  calc
    _ = N^4 * (M / 8) * (#A : ℝ)^3 := by field_simp; norm_num
    _ ≤ N^4 * (#A : ℝ) * (#A : ℝ)^3 := by gcongr
    _ = ((N * #A)^2)^2 := by ring
    _ ≤ ((2 * d * M * N) * (∑ ξ, u ξ * g ξ ^ 2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) hfg 2
    _ ≤ (2 * d * M * N)^2 * (2 * d * N / M * (N * A.addEnergy A)) := by
      rw [mul_pow]; gcongr
    _ = _ := by field_simp; ring

public theorem densityBound (d : ℕ) (hd : 0 < d) : ∃ b : ℝ, 0 < b ∧ DensityBound d b := by
  let c := 1 / (64 * (d : ℝ)^3)
  have hc : 0 < c := by unfold c; positivity
  let D := (2^41 / c^19) / (c / 8)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (D^4)
  refine ⟨min (c / 64) (1 / (2^n * D)), by positivity, ?_⟩
  intro V _ _ _ _ S r i _ o s A ha hl
  have hp : 0 < (#A : ℝ) := lt_of_lt_of_le (by unfold scale; positivity) hl
  obtain ⟨B,hba,hb,hlo,-,hhi⟩ :=
    balog_szemeredi_gowers_self_add (card_pos.mp (Nat.cast_pos.mp hp)) hc
      (energyLarge S A r d i o s ha hl)
  have hsum : (#(B + B) : ℝ) ≤ D * #B := by
    refine hhi.trans ?_
    calc
      _ = D * (c / 8 * #A) := by unfold D; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hD.le
  let K := Submodule.span F (B : Set V)
  have hbk : B ⊆ pts K := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, Submodule.subset_span hx⟩
  refine ⟨K, ?_, ?_⟩
  · calc
      _ ≤ c / 64 * scale r := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c / 8 * ((scale r : ℝ) / 8) := by ring
      _ ≤ c / 8 * #A := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ #B := hlo
      _ ≤ (#(pts K) : ℝ) := Nat.cast_le.mpr (card_le_card hbk)
  · calc
      _ ≤ 1 / (2^n * D) * #(pts K) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1 / (2^n * D) * (2^n * D * #B) :=
        mul_le_mul_of_nonneg_left (spanSmall B hb D hsum n hn.le) (by positivity)
      _ = (#B : ℝ) := by field_simp
      _ ≤ _ := Nat.cast_le.mpr (card_le_card (subset_inter hba hbk))

end Kurz
