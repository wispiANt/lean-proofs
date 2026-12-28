module

public import Joined.WindowMerge.EdgeProduct
public import Joined.WindowMerge.ResetTestKernel

@[expose] public section

open MeasureTheory Set
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem sigma_clip_bound {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (F : Sigma Ω → ℝ) (h : ∀ i, ClipBound univ (fun x => F ⟨i,x⟩)) : ClipBound univ F := by
  choose C hC hB using fun i => (h i).2
  refine ⟨(measurable_sigma_path_iff _).mpr fun i => (h i).1,∑ i, C i,
    Finset.sum_nonneg (fun i _ => hC i),?_⟩
  rintro ⟨i,x⟩ _
  exact (hB i x (mem_univ _)).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

theorem edge_sum_regular {n : ℕ} (v : Fin n → Fin 3 → ℝ) (both : Bool) (s : ℝ) :
    ClipBound univ (fun x : Fin n → StartOneTriple => ∑ i, edgeReading (v i) both s (x i)) := by
  choose C hC hB using fun i => (edge_reading_bound (v i) both s).2
  refine ⟨Finset.measurable_sum _ fun i _ => (edge_reading_bound (v i) both s).1.comp
    (measurable_pi_apply i),∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun x _ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB i _ (mem_univ _))

set_option maxHeartbeats 1800000 in
theorem reset_edge_translation {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    {C : Type*} [Fintype C] (coin : C → ℝ) (hcoin : ∀ x, 0 ≤ coin x) (hc₁ : ∑ x, coin x = 1)
    (v : Λ → ℝ) (τ d l c L R s : ℝ) (both : Bool) (hτ : 0 ≤ τ) (hd : 0 < d)
    (hc₀ : 0 < c) (hl : c*d ≤ l) (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (slot : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P)
    (h₀ : L ≤ 0) (h₁ : 0 ≤ R) (hs : s ∈ Icc L R)
    (hu : ∀ n (p : P ≃ Λ) i, ∀ e : StartLetters,
      0 ≤ startUnmarkedMass (paddedScores (slot n) p v i) (d/l) L R (e 0) (e 1) (e 2)) :
    let I := (Fin (⌊l+l⌋₊+1) × (P ≃ Λ)) × C
    let Ω (r : I) := Fin (r.1.1.val+1) → StartOneTriple
    let w (r : I) := resetCountMass l r.1.1 / Fintype.card (P ≃ Λ) * coin r.2
    let V (r : I) := paddedScores (slot r.1.1) r.1.2 v
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (V r i) (d/l) L R)
    let ζ := finitePathMixture w ν
    let X (x : Sigma Ω) (t : ℝ) := ∑ i, edgeReading (V x.1 i) both t (x.2 i)
    (∫ x, (X x s-X x 0+s)^2 ∂ζ) ≤ 48*τ*|s|+(582/c)*τ^2*s^2 := by
  intro I Ω w V ν ζ X
  have hl₀ : 0 < l := (mul_pos hc₀ hd).trans_le hl
  have hκ : 0 ≤ d/l := by positivity
  have hw₀ (r : I) : 0 ≤ w r := mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl₀.le r.1.1) (by positivity)) (hcoin _)
  have hw : ∑ r, w r = 1 := by
    exact private_reset_mass (J := P ≃ Λ) l coin hc₁
  obtain ⟨q₀⟩ := private_nonempty coin hc₁
  haveI (r : I) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (r.1.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (V r i) (d/l) L R) :=
      start_one_triple_probability _ _ _ _ (h₀.trans h₁) hκ (hu r.1.1 r.1.2 i)
    unfold ν; infer_instance
  have hV (r : I) i j : |V r i j| ≤ τ := by
    cases i using Fin.cases with
    | zero => simpa [V,paddedScores] using hτ
    | succ i => simpa [V,paddedScores] using hv (r.1.2 (slot r.1.1 (i,j)))
  have hx (t) : ClipBound univ (fun x => X x t) :=
    sigma_clip_bound _ (fun r => edge_sum_regular (V r) both t)
  have hD : ClipBound univ (fun x => (X x s-X x 0+s)^2) := by
    have hconst : ClipBound univ (fun _ : Sigma Ω => -s) :=
      ⟨measurable_const,|-s|,abs_nonneg _,fun _ _ => le_rfl⟩
    have h := ((hx s).sub (hx 0)).sub hconst
    simpa only [sub_neg_eq_add,sq] using h.mul h
  let E (r : I) := ∑ i, ∑ j, (V r i j)^2
  let B (r : I) := (d/l*(∑ i, tripleDrift (V r i))-1)^2
  have hE : ∑ r, w r*E r ≤ 6*l/d := by
    unfold w
    rw [private_reset_average l coin hc₁ q₀ _ (by intros; rfl)]
    exact reset_padded_energy v d l hd hl₀.le hn slot
  have hB : ∑ r, w r*B r ≤ (582/c)*τ^2 := by
    have hz : tripleDrift (fun _ => 0) = 0 := by simp [tripleDrift]
    unfold w
    rw [private_reset_average l coin hc₁ q₀ _ (by intros; rfl)]
    simpa only [B,V,paddedScores,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hz,zero_add]
      using reset_drift_error v τ d l c hτ hd hc₀ hl hv hc hn hN slot
  let k := 8*τ*(d/l)*|s|
  unfold ζ
  rw [path_mixture_integral w ν hw₀ hw _ hD]
  calc
    _ ≤ ∑ r, w r*(k*E r+B r*s^2) := by
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hw₀ r)
      exact edge_product_translation (V r) (d/l) L R τ s both h₀ h₁ hs hκ hτ (hV r) (hu r.1.1 r.1.2)
    _ = k*(∑ r, w r*E r)+(∑ r, w r*B r)*s^2 := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ k*(6*l/d)+((582/c)*τ^2)*s^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hE (by unfold k; positivity))
        (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
    _ = _ := by unfold k; field_simp; ring
end
end WindowMerge
