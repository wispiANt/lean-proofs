module

public import FixedProof.Close.Interface
public import FixedProof.Close.GaussAux
public import FixedProof.Close.Lemma14

@[expose] public section

/-!
# Transfer between families and Gaussian sets

`IsCoup x μ e η`: `μ` is a joint law of a uniform `d`-set `X` and a standard normal vector `G`, and outside an event of
probability `η` all prefix counts satisfy `|X_j - p j - σ ⟨V_j, G⟩| ≤ e j`.
-/

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace LastClose

open HalfBound (Phi)

variable {r : ℕ}

/-- a joint law with error `e` outside probability `η` -/
structure IsCoup (x : Last.Data r) (μ : Measure (Finset (Fin x.n) × Eucl x.n)) (e : ℕ → ℝ) (η : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  lawX : ∀ S : Finset (Fin x.n), μ.real {ω | ω.1 = S} = if S.card = x.d then (x.n.choose x.d : ℝ)⁻¹ else 0
  lawG : ∀ B : Set (Eucl x.n), MeasurableSet B → μ.real {ω | ω.2 ∈ B} = (stdGaussian (Eucl x.n)).real B
  err : μ.real {ω | ∃ j : ℕ, j ≤ x.n ∧
    e j < |((ω.1 ∩ Last.inside x.n j).card : ℝ) - x.p * j - sig x * ⟪prefVec x.n j, ω.2⟫|} ≤ η

/-- density of a family -/
noncomputable def dens (x : Last.Data r) (F : Finset (Finset (Fin x.n))) : ℝ := (F.card : ℝ) / (x.n.choose x.d : ℝ)

/-- the event that the coupling fails -/
def bad (x : Last.Data r) (e : ℕ → ℝ) : Set (Finset (Fin x.n) × Eucl x.n) := {ω | ∃ j : ℕ, j ≤ x.n ∧
    e j < |((ω.1 ∩ Last.inside x.n j).card : ℝ) - x.p * j - sig x * ⟪prefVec x.n j, ω.2⟫|}

lemma not_bad {x : Last.Data r} {e : ℕ → ℝ} {ω : Finset (Fin x.n) × Eucl x.n} (h : ω ∉ bad x e) {j : ℕ}
    (hj : j ≤ x.n) : |((ω.1 ∩ Last.inside x.n j).card : ℝ) - x.p * j - sig x * ⟪prefVec x.n j, ω.2⟫| ≤ e j :=
  not_lt.1 fun h1 => h ⟨j, hj, h1⟩

lemma isClosed_half {n : ℕ} (u : Eucl n) (v : ℝ) : IsClosed {g : Eucl n | ⟪u, g⟫ ≤ v} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma isOpen_half {n : ℕ} (u : Eucl n) (v : ℝ) : IsOpen {g : Eucl n | v < ⟪u, g⟫} :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

namespace IsCoup
variable {x : Last.Data r} {μ : Measure (Finset (Fin x.n) × Eucl x.n)} {e : ℕ → ℝ} {η : ℝ}

lemma family (h : IsCoup x μ e η) {F : Finset (Finset (Fin x.n))} (hF : Last.Sized x.d F) :
    μ.real {ω | ω.1 ∈ F} = dens x F := by
  have := h.prob
  have heq : {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ F} = ⋃ S ∈ F, {ω | ω.1 = S} := by
    ext ω; simp
  rw [heq]
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset (Fin x.n)))
      (fun S => {ω : Finset (Fin x.n) × Eucl x.n | ω.1 = S}) := by
    intro S _ T _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  rw [measureReal_biUnion_finset hdisj (fun S _ => measurable_fst (measurableSet_singleton S))]
  have hsum : ∑ S ∈ F, μ.real {ω | ω.1 = S} = ∑ _S ∈ F, (x.n.choose x.d : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun S hS => by rw [h.lawX S, ite_eq_left (hF S hS)]
  rw [hsum, sum_const, nsmul_eq_mul, dens, div_eq_mul_inv]

lemma card_ne (h : IsCoup x μ e η) : μ.real {ω | ω.1.card ≠ x.d} = 0 := by
  have := h.prob
  have heq : {ω : Finset (Fin x.n) × Eucl x.n | ω.1.card ≠ x.d} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin x.n) => S.card ≠ x.d), {ω | ω.1 = S} := by
    ext ω; simp
  rw [heq]
  refine le_antisymm ((measureReal_biUnion_finset_le _ _).trans_eq ?_) measureReal_nonneg
  exact Finset.sum_eq_zero fun S hS => by rw [h.lawX S, ite_eq_right (mem_filter.1 hS).2]

/-- outside the bad event a member of `F` gives a point of the Gaussian set of `F` -/
lemma mem_gauss {F : Finset (Finset (Fin x.n))} {ω : Finset (Fin x.n) × Eucl x.n} (hb : ω ∉ bad x e)
    (hF : ω.1 ∈ F) : ω.2 ∈ gaussSet x F e := by
  simp only [gaussSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨ω.1, hF, fun j _ hj => by linarith [(abs_le.1 (not_bad hb hj.le)).1]⟩

lemma family_le (h : IsCoup x μ e η) {F : Finset (Finset (Fin x.n))} (hF : Last.Sized x.d F) :
    dens x F ≤ (stdGaussian (Eucl x.n)).real (gaussSet x F e) + η := by
  have := h.prob
  rw [← h.family hF, ← h.lawG _ (isClosed_gaussSet x F e).measurableSet]
  have hsub : {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ F} ⊆ {ω | ω.2 ∈ gaussSet x F e} ∪ bad x e := fun ω hω => by
    by_cases hb : ω ∈ bad x e
    · exact Or.inr hb
    · exact Or.inl (mem_gauss hb hω)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h.err))

/-- the family and its Gaussian set, as events -/
lemma family_symm (h : IsCoup x μ e η) {F : Finset (Finset (Fin x.n))} (hF : Last.Sized x.d F) :
    μ.real (symmDiff {ω | ω.1 ∈ F} {ω | ω.2 ∈ gaussSet x F e}) ≤
      (stdGaussian (Eucl x.n)).real (gaussSet x F e) - dens x F + 2 * η := by
  have := h.prob
  have hE := (isClosed_gaussSet x F e).measurableSet
  have hmF : MeasurableSet {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ F} := measurable_fst (Finset.measurableSet F)
  have hmE : MeasurableSet {ω : Finset (Fin x.n) × Eucl x.n | ω.2 ∈ gaussSet x F e} := measurable_snd hE
  have hsub : {ω | ω.1 ∈ F} \ {ω | ω.2 ∈ gaussSet x F e} ⊆ bad x e :=
    fun ω hω => by_contra fun hb => hω.2 (mem_gauss hb hω.1)
  have h1 : μ.real ({ω | ω.1 ∈ F} \ {ω | ω.2 ∈ gaussSet x F e}) ≤ η := (measureReal_mono hsub).trans h.err
  have h2 := measureReal_sdiff_add_inter (μ := μ) (s := {ω | ω.1 ∈ F}) hmE
  have h3 := measureReal_sdiff_add_inter (μ := μ) (s := {ω | ω.2 ∈ gaussSet x F e}) hmF
  rw [Set.inter_comm] at h3
  have h4 := measureReal_union_le (μ := μ) ({ω | ω.1 ∈ F} \ {ω | ω.2 ∈ gaussSet x F e})
    ({ω | ω.2 ∈ gaussSet x F e} \ {ω | ω.1 ∈ F})
  rw [h.lawG _ hE] at h3
  rw [h.family hF] at h2
  rw [Set.symmDiff_def]
  linarith

lemma symm_family (h : IsCoup x μ e η) {F B : Finset (Finset (Fin x.n))} (hF : Last.Sized x.d F)
    (hB : Last.Sized x.d B) : μ.real (symmDiff {ω | ω.1 ∈ F} {ω | ω.1 ∈ B}) = dens x (symmDiff F B) := by
  have heq : symmDiff {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ F} {ω | ω.1 ∈ B} = {ω | ω.1 ∈ symmDiff F B} := by
    ext ω; simp [Set.mem_symmDiff, Finset.mem_symmDiff]
  rw [heq]
  refine h.family fun S hS => ?_
  rcases Finset.mem_symmDiff.1 hS with h1 | h1
  · exact hF S h1.1
  · exact hB S h1.1

lemma symm_gauss (h : IsCoup x μ e η) {A B : Set (Eucl x.n)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (symmDiff {ω | ω.2 ∈ A} {ω | ω.2 ∈ B}) = (stdGaussian (Eucl x.n)).real (symmDiff A B) := by
  have heq : symmDiff {ω : Finset (Fin x.n) × Eucl x.n | ω.2 ∈ A} {ω | ω.2 ∈ B} = {ω | ω.2 ∈ symmDiff A B} := by
    ext ω; simp [Set.mem_symmDiff]
  rw [heq, h.lawG _ (hA.symmDiff hB)]

/-- an event of the set that is outside a Gaussian strip for a good `ω` with the right size -/
lemma strip (h : IsCoup x μ e η) {S : Set (Finset (Fin x.n) × Eucl x.n)} {A : Set (Eucl x.n)} (hA : MeasurableSet A)
    (hS : ∀ ω ∈ S, ω ∉ bad x e → ω.1.card = x.d → ω.2 ∈ A) : μ.real S ≤ (stdGaussian (Eucl x.n)).real A + η := by
  have := h.prob
  have hsub : S ⊆ ({ω | ω.2 ∈ A} ∪ bad x e) ∪ {ω | ω.1.card ≠ x.d} := fun ω hω => by
    by_cases hb : ω ∈ bad x e
    · exact Or.inl (Or.inr hb)
    · by_cases hc : ω.1.card = x.d
      · exact Or.inl (Or.inl (hS ω hω hb hc))
      · exact Or.inr hc
  have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have h2 := measureReal_union_le (μ := μ) {ω | ω.2 ∈ A} (bad x e)
  have h3 : μ.real (bad x e) ≤ η := h.err
  rw [h.card_ne] at h1
  rw [h.lawG _ hA] at h2
  linarith

end IsCoup

/-! ## The block at one cut -/

/-- the block is a half space up to the error `ε` at the cut `m` -/
lemma block_cut (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {K : ℕ} {e : ℕ → ℝ} (h0 : 0 < x.m K)
    (hn : x.m K < x.n) {a : ℝ} (ha : e (x.m K) ≤ a * (sig x * ‖prefVec x.n (x.m K)‖))
    {ω : Finset (Fin x.n) × Eucl x.n} (hb : ω ∉ bad x e) (hc : ω.1.card = x.d) :
    (ω.1 ∈ Last.block x.n x.d (x.m K) K → ⟪unitPref x.n (x.m K), ω.2⟫ ≤ -(lam x (x.m K) * x.z) + a) ∧
    (⟪unitPref x.n (x.m K), ω.2⟫ ≤ -(lam x (x.m K) * x.z) - a → ω.1 ∈ Last.block x.n x.d (x.m K) K) := by
  have hs := sig_pos hr x hw
  have hv := norm_prefVec_pos h0 hn
  have hsv : 0 < sig x * ‖prefVec x.n (x.m K)‖ := by positivity
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn0 : (0 : ℝ) < x.n := by exact_mod_cast data_n_pos x
  have hK : x.p * x.m K - K = lam x (x.m K) * x.z * (sig x * ‖prefVec x.n (x.m K)‖) := by
    rw [← zCut_eq_lam_mul_z hr x hw]
    have hmr : (x.m K : ℝ) = x.t + r * K := by unfold Last.Data.m; push_cast; rfl
    have hu := data_u_real x
    have e1 : x.p * x.m K - K = ((x.t : ℝ) + x.u * x.m K / x.n) / r := by
      unfold Last.Data.p
      rw [eq_div_iff hr0.ne', eq_comm, ← sub_eq_zero]
      field_simp
      rw [hmr]
      linear_combination ((x.t : ℝ) + r * K) * hu
    rw [e1]; unfold zCut; field_simp
  have hg : ⟪prefVec x.n (x.m K), ω.2⟫ = ‖prefVec x.n (x.m K)‖ * ⟪unitPref x.n (x.m K), ω.2⟫ := by
    rw [unitPref, real_inner_smul_left]; field_simp
  have herr := abs_le.1 (not_bad hb hn.le)
  rw [hg] at herr
  constructor
  · intro hB
    have hX : ((ω.1 ∩ Last.inside x.n (x.m K)).card : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hB).2.2
    refine le_of_mul_le_mul_right ?_ hsv
    linarith [herr.1]
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hsv.le
    have hX : ((ω.1 ∩ Last.inside x.n (x.m K)).card : ℝ) ≤ K := by linarith [herr.2]
    exact mem_filter.2 ⟨mem_univ _, hc, by exact_mod_cast hX⟩

lemma block_sized (x : Last.Data r) (K : ℕ) : Last.Sized x.d (Last.block x.n x.d (x.m K) K) :=
  fun _ hX => (mem_filter.1 hX).2.1

/-- density of the block, and distance from the half space with threshold `-z`, `l₁ ≤ z ≤ l₂` -/
lemma block_bounds (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) {K : ℕ} {e : ℕ → ℝ} {η : ℝ}
    {μ : Measure (Finset (Fin x.n) × Eucl x.n)} (h : IsCoup x μ e η) (h0 : 0 < x.m K)
    (hn : x.m K < x.n) {a : ℝ} (ha : e (x.m K) ≤ a * (sig x * ‖prefVec x.n (x.m K)‖)) {l₁ l₂ : ℝ}
    (h1 : l₁ ≤ lam x (x.m K) * x.z - a) (h2 : lam x (x.m K) * x.z + a ≤ l₂) :
    Phi (-l₂) - η ≤ dens x (Last.block x.n x.d (x.m K) K) ∧
    dens x (Last.block x.n x.d (x.m K) K) ≤ Phi (-l₁) + η ∧
    ∀ z, l₁ ≤ z → z ≤ l₂ → μ.real (symmDiff {ω | ω.1 ∈ Last.block x.n x.d (x.m K) K}
      {ω | ω.2 ∈ {g : Eucl x.n | ⟪unitPref x.n (x.m K), g⟫ ≤ -z}}) ≤ Phi (-l₁) - Phi (-l₂) + η := by
  have hp := h.prob
  have hu := norm_unitPref h0 hn
  have hB := block_sized x K
  have key := fun ω hb hc => block_cut hr x hw h0 hn ha (ω := ω) hb hc
  refine ⟨?_, ?_, fun z hz1 hz2 => ?_⟩
  · have h3 := h.strip (S := {ω | ω.1 ∉ Last.block x.n x.d (x.m K) K})
      (isOpen_half (unitPref x.n (x.m K)) (-l₂)).measurableSet fun ω hω hb hc => by
        by_contra hh
        exact hω ((key ω hb hc).2 (by have : ⟪unitPref x.n (x.m K), ω.2⟫ ≤ -l₂ := not_lt.1 hh
                                      linarith))
    rw [stdGaussian_real_inner_Ioi hu] at h3
    have h4 := probReal_compl_eq_one_sub (μ := μ) (s := {ω | ω.1 ∈ Last.block x.n x.d (x.m K) K})
      (measurable_fst (Finset.measurableSet _))
    rw [h.family hB] at h4
    have h5 : {ω : Finset (Fin x.n) × Eucl x.n | ω.1 ∈ Last.block x.n x.d (x.m K) K}ᶜ =
      {ω | ω.1 ∉ Last.block x.n x.d (x.m K) K} := rfl
    rw [h5] at h4
    linarith
  · rw [← h.family hB, ← stdGaussian_real_inner_Iic hu]
    exact h.strip (isClosed_half _ _).measurableSet fun ω hω hb hc =>
      le_trans ((key ω hb hc).1 hω) (by linarith : -(lam x (x.m K) * x.z) + a ≤ -l₁)
  · have hsub : {g : Eucl x.n | ⟪unitPref x.n (x.m K), g⟫ ≤ -l₂} ⊆ {g | ⟪unitPref x.n (x.m K), g⟫ ≤ -l₁} :=
      fun g hg => le_trans hg (by linarith : -l₂ ≤ -l₁)
    rw [← stdGaussian_real_inner_Iic hu, ← stdGaussian_real_inner_Iic hu,
      ← measureReal_sdiff hsub (isClosed_half _ _).measurableSet]
    refine h.strip ((isClosed_half _ _).measurableSet.diff (isClosed_half _ _).measurableSet) fun ω hω hb hc => ?_
    rcases (Set.mem_symmDiff).1 hω with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨le_trans ((key ω hb hc).1 h3) (by linarith : -(lam x (x.m K) * x.z) + a ≤ -l₁),
        fun h5 => h4 (le_trans h5 (by linarith : -l₂ ≤ -z))⟩
    · exact ⟨le_trans h3 (by linarith : -z ≤ -l₁),
        fun h5 => h4 ((key ω hb hc).2 (le_trans h5 (by linarith : -l₂ ≤ -(lam x (x.m K) * x.z) - a)))⟩

end LastClose
