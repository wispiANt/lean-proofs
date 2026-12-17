module

public import Badea.Canonical
public import Badea.ConcreteSlots
public import Badea.Placement

@[expose] public section

/-! Uniform simultaneous endpoint placement for the companion step. -/
open IspMinimal Polynomial
noncomputable section
namespace Badea

private def Accuracy (F : Finset ℕ) (B η δ : ℝ) : Prop :=
    ∀ {D : Type} [NormedRing D] [NormedAlgebra ℝ D] [NormOneClass D]
      (ρ : ℂ[X] →ₐ[ℝ] D) (u : ℂ[X]) (x L P : D) (f g : ℕ → ℂ),
      (∀ i ∈ F, ‖ρ (C (f i))‖ ≤ B) → (∀ i ∈ F, ‖ρ (C (g i))‖ ≤ B) →
      x * L = L ^ 2 → x * P = P ^ 2 → L * P = 0 → P * L = 0 →
      ‖P - L‖ ≤ 1 → ‖ρ X‖ ≤ 1 → ‖x‖ ≤ 1 → ‖L‖ ≤ 1 → ‖P‖ ≤ 1 →
      ‖ρ (u * X) - (P - L)‖ ≤ η → ‖ρ X - x‖ ≤ η →
      let target := (∑ i ∈ F, ρ (C (f i)) * x ^ i) * L ^ 2 +
        (∑ i ∈ F, ρ (C (g i)) * x ^ i) * P ^ 2
      ‖target‖ ≤ 1 → ∃ p : ℂ[X], ‖ρ (X ^ 2 * p)‖ ≤ 1 ∧ ‖ρ (X ^ 2 * p) - target‖ < δ

private theorem polynomial_place (F : Finset ℕ) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ Accuracy F B η δ := by
  obtain ⟨η, hη, _, h⟩ := uniform_place_endpoints.{0} F (fun _ => B) hδ
  refine ⟨η, hη, ?_⟩
  intro D _ _ _ ρ u x L P f g hf hg hL hP hlp hpl hZ hs hx hl hp hyZ hsx target ht
  let I := LinearMap.range (ρ.toLinearMap.comp (LinearMap.mulLeft ℝ (X ^ 2)))
  have hi : ∀ v ∈ ρ.range, v * (ρ X) ^ 2 ∈ I := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    change ρ (X ^ 2 * p) = ρ p * (ρ X) ^ 2
    rw [mul_comm, map_mul, map_pow]
  rw [map_mul] at hyZ
  obtain ⟨_, ⟨p, rfl⟩, hv, he⟩ := h ρ.range I (ρ X) (ρ u) x L P
    (fun i => ρ (C (f i))) (fun i => ρ (C (g i))) hi ⟨X, rfl⟩ ⟨u, rfl⟩
    ((Commute.all X u).map ρ) (fun i h => ⟨⟨_, rfl⟩, hf i h⟩)
    (fun i h => ⟨⟨_, rfl⟩, hg i h⟩) hL hP hlp hpl hZ hs hx hl hp hyZ hsx ht
  exact ⟨p, hv, he⟩

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

private theorem lift_sum (F : Finset ℕ) (f : ℕ → K →L[ℂ] K) :
    ∑ i ∈ F, lift d (f i) = lift d (∑ i ∈ F, f i) := by
  induction F using Finset.induction_on with
  | empty => simp [lift_zero]
  | insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    rfl

section

variable {D : Type} [NormedRing D] [NormedAlgebra ℝ D]

private def evaluation (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D) (s : Pw d K →L[ℂ] Pw d K) :
    ℂ[X] →ₐ[ℝ] D :=
  G.comp ((aeval s).restrictScalars ℝ)

private theorem evaluation_C (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D) (s : Pw d K →L[ℂ] Pw d K) (z : ℂ) :
    evaluation G s (C z) = G (z • 1) := by
  change G (aeval s (C z)) = _
  rw [aeval_C, Algebra.algebraMap_eq_smul_one]

private theorem scalar_times {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z : ℂ) (T : V →L[ℂ] V) : (z • (1 : V →L[ℂ] V)) * T = z • T := by
  rw [smul_mul_assoc, one_mul]

private theorem scalar_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z : ℂ) : ‖z • (1 : V →L[ℂ] V)‖ ≤ ‖z‖ := by
  rw [norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact le_rfl

private theorem tail_eq (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D) (s : Pw d K →L[ℂ] Pw d K)
    (t : K →L[ℂ] K) (F : Finset ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ F, evaluation G s (C (f i)) * (G (lift d t)) ^ i =
      G (lift d (∑ i ∈ F, f i • t ^ i)) := by
  rw [← lift_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluation_C, ← map_pow, ← map_mul, lift_pow, scalar_times]
  rfl

set_option maxHeartbeats 500000 in
private theorem chain_quotient (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D) (s y : Pw d K →L[ℂ] Pw d K)
    {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) (hp : s ^ q = z • y) :
    evaluation G s (C z⁻¹ * X ^ (q-1) * X) = G y := by
  change G (aeval s (C z⁻¹ * X ^ (q-1) * X)) = G y
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq, map_mul, aeval_C,
    map_pow, aeval_X, hp, Algebra.algebraMap_eq_smul_one, scalar_times, inv_smul_smul₀ hz]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
private theorem target_eq (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D) (s : Pw d K →L[ℂ] Pw d K)
    (t A B : K →L[ℂ] K) (F : Finset ℕ) (a b : ℕ → ℂ)
    (ha : (∑ i ∈ F, a i • t ^ i) * t ^ 2 = A)
    (hb : (∑ i ∈ F, b i • t ^ i) * t ^ 2 = B) :
    (∑ i ∈ F, evaluation G s (C (a i)) * (G (lift d t)) ^ i) *
        (G (endPair d t 0)) ^ 2 +
    (∑ i ∈ F, evaluation G s (C (b i)) * (G (lift d t)) ^ i) *
        (G (endPair d 0 t)) ^ 2 = G (endPair d A B) := by
  rw [tail_eq, tail_eq, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add G]
  simp only [pow_two, endPair_mul, lift_mul_endPair, endPair_add, mul_zero, zero_add, add_zero]
  rw [pow_two] at ha hb
  rw [ha, hb]

set_option maxHeartbeats 900000 in
private theorem placed [NormOneClass D]
    (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] D)
    (s y : Pw d K →L[ℂ] Pw d K) (t A B : K →L[ℂ] K)
    (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (hz : z ≠ 0) (hp : s ^ q = z • y)
    (η δ R M : ℝ) (h : Accuracy (Finset.range q) (R * M) η δ)
    (hR : 0 < R) (hr : ∀ v, ‖G v‖ ≤ R * ‖v‖)
    (a b : ℕ → ℂ) (hma : ∀ i ∈ Finset.range q, ‖a i‖ ≤ M)
    (hmb : ∀ i ∈ Finset.range q, ‖b i‖ ≤ M)
    (ea : (∑ i ∈ Finset.range q, a i • t ^ i) * t ^ 2 = A)
    (eb : (∑ i ∈ Finset.range q, b i • t ^ i) * t ^ 2 = B)
    (hs : ‖G s‖ ≤ 1) (hy : ‖G y - G (endPair d (-t) t)‖ ≤ η)
    (hx : ‖G s - G (lift d t)‖ ≤ η) (hrep : ‖G (lift d t)‖ ≤ 1)
    (hZ : ‖G (endPair d (-t) t)‖ ≤ 1) (hL : ‖G (endPair d t 0)‖ ≤ 1)
    (hP : ‖G (endPair d 0 t)‖ ≤ 1) (hn : ‖G (endPair d A B)‖ ≤ 1) :
    ∃ T ∈ Alg2 s, ‖G T‖ ≤ 1 ∧ ‖G T - G (endPair d A B)‖ < δ := by
  have heX : evaluation G s X = G s := by
    change G (aeval s X) = _
    rw [aeval_X]
  have heC (w : ℂ) (hw : ‖w‖ ≤ M) : ‖evaluation G s (C w)‖ ≤ R * M := by
    rw [evaluation_C]
    refine (hr _).trans (mul_le_mul_of_nonneg_left ?_ hR.le)
    exact (scalar_norm w).trans hw
  have hdiff : G (endPair d 0 t) - G (endPair d t 0) =
      G (endPair d (-t) t) := by rw [← map_sub, endPair_sub, zero_sub, sub_zero]
  have htgt := target_eq G s t A B (Finset.range q) a b ea eb
  rw [← htgt] at hn
  obtain ⟨p, hv, he⟩ := h (evaluation G s) (C z⁻¹ * X ^ (q-1)) (G (lift d t))
    (G (endPair d t 0)) (G (endPair d 0 t)) a b
    (fun i hi => heC _ (hma i hi)) (fun i hi => heC _ (hmb i hi))
    (by rw [← map_mul, ← map_pow, pow_two, lift_mul_endPair, endPair_mul]; simp)
    (by rw [← map_mul, ← map_pow, pow_two, lift_mul_endPair, endPair_mul]; simp)
    (by rw [← map_mul, endPair_mul, zero_mul, mul_zero, endPair_zero, map_zero])
    (by rw [← map_mul, endPair_mul, zero_mul, mul_zero, endPair_zero, map_zero])
    (by rw [hdiff]; exact hZ)
    (by rw [heX]; exact hs) hrep
    hL hP
    (by rw [chain_quotient G s y hq hz hp, hdiff]; exact hy) (by rw [heX]; exact hx) hn
  rw [htgt] at he
  exact ⟨aeval s (X ^ 2 * p), ⟨p, rfl⟩, hv, he⟩

end

set_option maxHeartbeats 500000 in
private theorem placed_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (G : (Pw d K →L[ℂ] Pw d K) →ₐ[ℝ] (E →L[ℝ] E))
    (s y : Pw d K →L[ℂ] Pw d K) (t A B : K →L[ℂ] K)
    (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (hz : z ≠ 0) (hp : s ^ q = z • y)
    (η δ R M : ℝ) (h : Accuracy (Finset.range q) (R * M) η δ)
    (hR : 0 < R) (hr : ∀ v, ‖G v‖ ≤ R * ‖v‖)
    (a b : ℕ → ℂ) (hma : ∀ i ∈ Finset.range q, ‖a i‖ ≤ M)
    (hmb : ∀ i ∈ Finset.range q, ‖b i‖ ≤ M)
    (ea : (∑ i ∈ Finset.range q, a i • t ^ i) * t ^ 2 = A)
    (eb : (∑ i ∈ Finset.range q, b i • t ^ i) * t ^ 2 = B)
    (hs : ‖G s‖ ≤ 1) (hy : ‖G y - G (endPair d (-t) t)‖ ≤ η)
    (hx : ‖G s - G (lift d t)‖ ≤ η) (hrep : ‖G (lift d t)‖ ≤ 1)
    (hZ : ‖G (endPair d (-t) t)‖ ≤ 1) (hL : ‖G (endPair d t 0)‖ ≤ 1)
    (hP : ‖G (endPair d 0 t)‖ ≤ 1) (hn : ‖G (endPair d A B)‖ ≤ 1) :
    ∃ T ∈ Alg2 s, ‖G T‖ ≤ 1 ∧ ‖G T - G (endPair d A B)‖ < δ :=
  placed G s y t A B q hq z hz hp η δ R M h hR hr a b hma hmb ea eb hs hy hx hrep hZ hL hP hn

private theorem neg_norm_op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (h : ‖A‖ ≤ 1) : ‖-A‖ ≤ 1 := by rwa [norm_neg]

private theorem zero_norm_op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(0 : E →L[ℝ] E)‖ ≤ 1 := by simp

variable [FiniteDimensional ℂ K]

set_option maxHeartbeats 150000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem concrete_placement (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (L : ℝ) (t : K →L[ℂ] K)
    (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (hk : ∀ x, φ (t x) = 0)
    (hc : ‖realize g t‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d : ℕ) (l : Fin (d+1) → ℝ), (∀ i, l i = 0 ∨ l i = L) →
      l 0 = 0 → l (Fin.last d) = 0 → ∀ (s y : Pw d K →L[ℂ] Pw d K) (z : ℂ),
      z ≠ 0 → s ^ q = z • y → let G := slots g φ l
      ‖realize G s‖ ≤ 1 →
      ‖realize G y - realize G (endPair d (-t) t)‖ ≤ η →
      ‖realize G s - realize G (lift d t)‖ ≤ η →
      ∀ A ∈ Alg2 t, ‖realize g A‖ ≤ 1 → ∀ B ∈ Alg2 t, ‖realize g B‖ ≤ 1 →
      ∃ T ∈ Alg2 s, ‖realize G T‖ ≤ 1 ∧ ‖realize G T - realize G (endPair d A B)‖ < δ := by
  refine (canonical_tails g t q ht).elim fun M hm =>
    (uniform_comparison g φ L).elim fun R hr =>
    (polynomial_place (Finset.range q) (R * M) hδ).elim fun η h => ⟨η, h.1, ?_⟩
  intro d l hl h₀ h₁ s y z hz hp G hs hy hx A hA ha B hB hb
  refine (hm.2 A hA ha).elim fun a ea => (hm.2 B hB hb).elim fun b eb => ?_
  have : Nontrivial (Pw d K) := (Module.finrank_pos_iff (R := ℂ)).mp
    (by rw [finrank_Pw, ht.finrank_eq]; exact Nat.mul_pos hq (Nat.succ_pos d))
  have : Nontrivial G.embed.range := (chart G).injective.nontrivial
  have hrep := repeat_opNorm g φ l t hk X (by simp)
  rw [aeval_X] at hrep
  have hzero : ‖realize g 0‖ ≤ 1 := by rw [map_zero]; exact zero_norm_op
  have hneg : ‖realize g (-t)‖ ≤ 1 := by rw [map_neg]; exact neg_norm_op (realize g t) hc
  have hZ := endPair_bound g φ l h₀ h₁ (-t) t hneg hc
  have hL := endPair_bound g φ l h₀ h₁ t 0 hc hzero
  have hP := endPair_bound g φ l h₀ h₁ 0 t hzero hc
  have hN := endPair_bound g φ l h₀ h₁ A B ha hb
  have hstep := placed_real (K := K) (d := d) (E := G.embed.range)
    (realize G) s y t A B q hq z hz hp η δ R M h.2 hr.1 (hr.2 d l hl)
    a b ea.1 eb.1 ea.2 eb.2 hs hy hx (hrep.trans hc) hZ hL hP hN
  exact hstep

end Badea
