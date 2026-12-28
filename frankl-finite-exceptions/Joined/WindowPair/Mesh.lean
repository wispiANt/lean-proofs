module

public import Joined.WindowPair.RowFunction

@[expose] public section

/-! The mesh of the claim in 17.1: `E[ψ(G_T-G_0)]` on `T ≥ 0` and on `T < 0` from bounds for the
cells. `G` is only left continuous at `T`. -/

namespace WindowPair

open MeasureTheory Finset Filter
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mesh_weight {Δ : ℝ} (hΔ : 0 ≤ Δ) (M : ℕ) :
    ∑ j ∈ range M, Δ/(1+(j+1:ℕ)*Δ)^2 ≤ 1 := by
  have h (j : ℕ) : Δ/(1+(j+1:ℕ)*Δ)^2 ≤ 1/(1+(j:ℕ)*Δ)-1/(1+(j+1:ℕ)*Δ) := by
    have h₁ : 0 < 1+(j:ℝ)*Δ := by positivity
    push_cast
    have h₂ : 0 < 1+((j:ℝ)+1)*Δ := by positivity
    rw [div_sub_div _ _ h₁.ne' h₂.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have h₃ : 1+(j:ℝ)*Δ ≤ 1+((j:ℝ)+1)*Δ := by nlinarith
    have : 1*(1+((j:ℝ)+1)*Δ)-(1+(j:ℝ)*Δ)*1 = Δ := by ring
    rw [this,sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hΔ) h₂.le
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_range_sub' (fun j : ℕ => 1/(1+(j:ℝ)*Δ))]
  have : 0 ≤ 1/(1+(M:ℝ)*Δ) := by positivity
  norm_num at this ⊢
  exact this

theorem mesh_weight' {Δ : ℝ} (hΔ : 0 ≤ Δ) (M : ℕ) :
    ∑ j ∈ range M, Δ/(1+(j:ℝ)*Δ)^2 ≤ 1+Δ := by
  rcases M with _|M
  · simp; positivity
  · rw [sum_range_succ']
    have := mesh_weight hΔ M
    simp only [Nat.cast_zero,zero_mul,add_zero,one_pow,div_one]
    linarith

theorem sum_upto {M j₀ : ℕ} (hj : j₀ ≤ M) (f : ℕ → ℝ) {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ j < M, p j ↔ j < j₀) :
    ∑ j ∈ range M, (if p j then f (j+1)-f j else 0) = f j₀-f 0 := by
  rw [← sum_range_sub f j₀,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨h₁,h₂⟩; exact (hp j h₁).mp h₂
  · intro h; exact ⟨h.trans_le hj,(hp j (h.trans_le hj)).mpr h⟩

variable {T : Ω → ℝ} {G : ℝ → Ω → ℝ} {R D : ℝ}

/-- The data of the mesh. -/
structure MeshData (P : Measure Ω) (T : Ω → ℝ) (G : ℝ → Ω → ℝ) (R D : ℝ) : Prop where
  R0 : 0 < R
  mT : Measurable T
  bT : ∀ ω, |T ω| ≤ R
  mG : ∀ s, Measurable (G s)
  bG : ∀ s ω, |G s ω| ≤ D
  left : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => G s ω) (Set.Icc (-R) (T ω)) (T ω)

theorem mesh_tendsto {g : ℝ → ℝ} {t : ℝ} (hg : ContinuousWithinAt g (Set.Icc (-R) t) t)
    {x : ℕ → ℝ} (hx : ∀ M, x (M+1) ∈ Set.Icc (-R) t) (hx' : ∀ M : ℕ, t-R/(M+1:ℕ) ≤ x (M+1)) :
    Tendsto (fun M => g (x (M+1))) atTop (𝓝 (g t)) := by
  refine hg.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hx⟩)
  have h₀ : Tendsto (fun M : ℕ => t-R/(M+1:ℕ)) atTop (𝓝 (t-0)) :=
    tendsto_const_nhds.sub ((tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ tendsto_const_nhds hx' fun M => (hx M).2

omit [IsProbabilityMeasure P] in
theorem MeshData.pos_limit (h : MeshData P T G R D) : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ =>
    ∑ j ∈ range (M+1), if (j+1:ℕ)*(R/(M+1:ℕ)) ≤ T ω then
      G ((j+1:ℕ)*(R/(M+1:ℕ))) ω-G ((j:ℕ)*(R/(M+1:ℕ))) ω else 0) atTop
    (𝓝 (if 0 ≤ T ω then G (T ω) ω-G 0 ω else 0)) := by
  filter_upwards [h.left] with ω hω
  have hR := h.R0
  have hT := abs_le.mp (h.bT ω)
  have hΔ (M : ℕ) : 0 < R/(M+1:ℕ) := by positivity
  split_ifs with h₀
  · let j₀ (M : ℕ) := ⌊T ω/(R/(M:ℕ))⌋₊
    have hj (M : ℕ) : j₀ (M+1) ≤ M+1 := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (hΔ M),mul_div_cancel₀ _ (by positivity)]; exact hT.2
    have hs (M : ℕ) := sum_upto (hj M) (fun j => G ((j:ℕ)*(R/(M+1:ℕ))) ω)
      (p := fun j => ((j+1:ℕ):ℝ)*(R/(M+1:ℕ)) ≤ T ω) fun j _ => by
        rw [← le_div_iff₀ (hΔ M),← Nat.le_floor_iff (div_nonneg h₀ (hΔ M).le)]; rfl
    simp only [hs,Nat.cast_zero,zero_mul]
    refine Tendsto.sub_const ?_ _
    refine mesh_tendsto (g := fun s => G s ω) hω (x := fun M => (j₀ M:ℕ)*(R/(M:ℕ)))
      (fun M => ⟨?_,?_⟩) fun M => ?_
    · have : 0 ≤ (j₀ (M+1):ℝ)*(R/(M+1:ℕ)) := by positivity
      linarith
    · exact (le_div_iff₀ (hΔ M)).mp (Nat.floor_le (div_nonneg h₀ (hΔ M).le))
    · have := Nat.lt_floor_add_one (T ω/(R/(M+1:ℕ)))
      rw [div_lt_iff₀ (hΔ M),add_mul,one_mul] at this
      change T ω-R/(M+1:ℕ) ≤ (⌊T ω/(R/(M+1:ℕ))⌋₊:ℝ)*(R/(M+1:ℕ))
      linarith
  · refine tendsto_const_nhds.congr fun M => (sum_eq_zero fun j _ => if_neg ?_).symm
    have : 0 ≤ ((j+1:ℕ):ℝ)*(R/(M+1:ℕ)) := by positivity
    linarith

omit [IsProbabilityMeasure P] in
theorem MeshData.neg_limit (h : MeshData P T G R D) : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ =>
    ∑ j ∈ range (M+1), if T ω < -((j:ℕ)*(R/(M+1:ℕ))) then
      G (-((j+1:ℕ)*(R/(M+1:ℕ)))) ω-G (-((j:ℕ)*(R/(M+1:ℕ)))) ω else 0) atTop
    (𝓝 (if T ω < 0 then G (T ω) ω-G 0 ω else 0)) := by
  filter_upwards [h.left] with ω hω
  have hR := h.R0
  have hT := abs_le.mp (h.bT ω)
  have hΔ (M : ℕ) : 0 < R/(M+1:ℕ) := by positivity
  split_ifs with h₀
  · let j₀ (M : ℕ) := ⌈-T ω/(R/(M:ℕ))⌉₊
    have hj (M : ℕ) : j₀ (M+1) ≤ M+1 := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ (hΔ M),mul_div_cancel₀ _ (by positivity)]; linarith
    have hs (M : ℕ) := sum_upto (hj M) (fun j => G (-((j:ℕ)*(R/(M+1:ℕ)))) ω)
      (p := fun j => T ω < -(((j:ℕ):ℝ)*(R/(M+1:ℕ)))) fun j _ => by
        rw [Nat.lt_ceil,lt_div_iff₀ (hΔ M)]
        constructor <;> intro h <;> linarith
    simp only [hs,Nat.cast_zero,zero_mul,neg_zero]
    refine Tendsto.sub_const ?_ _
    refine mesh_tendsto (g := fun s => G s ω) hω (x := fun M => -((j₀ M:ℕ)*(R/(M:ℕ))))
      (fun M => ⟨?_,?_⟩) fun M => ?_
    · have : (j₀ (M+1):ℝ)*(R/(M+1:ℕ)) ≤ (M+1:ℕ)*(R/(M+1:ℕ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj M) (hΔ M).le
      rw [mul_div_cancel₀ _ (by positivity)] at this
      change -R ≤ -((j₀ (M+1):ℝ)*(R/(M+1:ℕ)))
      linarith
    · have := (div_le_iff₀ (hΔ M)).mp (Nat.le_ceil (-T ω/(R/(M+1:ℕ))))
      change -((⌈-T ω/(R/(M+1:ℕ))⌉₊:ℝ)*(R/(M+1:ℕ))) ≤ T ω
      linarith
    · have := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ -T ω) (hΔ M).le)
      have := mul_lt_mul_of_pos_right this (hΔ M)
      rw [add_mul,one_mul,div_mul_cancel₀ _ (hΔ M).ne'] at this
      change T ω-R/(M+1:ℕ) ≤ -((⌈-T ω/(R/(M+1:ℕ))⌉₊:ℝ)*(R/(M+1:ℕ)))
      linarith
  · refine tendsto_const_nhds.congr fun M => (sum_eq_zero fun j _ => if_neg ?_).symm
    have : 0 ≤ ((j:ℕ):ℝ)*(R/(M+1:ℕ)) := by positivity
    linarith

theorem mesh_limit {ψ : Ω → ℝ} (hψ : Measurable ψ) {B : ℝ} (hψB : ∀ ω, |ψ ω| ≤ B)
    {S : ℕ → Ω → ℝ} {L : Ω → ℝ} (hS : ∀ M, Measurable (S M)) {E : ℝ} (hE : ∀ M ω, |S M ω| ≤ E)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun M => S M ω) atTop (𝓝 (L ω))) {b : ℕ → ℝ} {c : ℝ}
    (hb : Tendsto b atTop (𝓝 c)) (h : ∀ M, |∫ ω, ψ ω*S M ω ∂P| ≤ b M) :
    |∫ ω, ψ ω*L ω ∂P| ≤ c := by
  have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun M ω => ψ ω*S M ω)
    (f := fun ω => ψ ω*L ω) (fun _ => B*E) (fun M => (hψ.mul (hS M)).aestronglyMeasurable)
    (integrable_const _) (fun M => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hψB ω) (hE M ω) (abs_nonneg _) ((abs_nonneg _).trans (hψB ω)))
    (hl.mono fun ω h => h.const_mul _)
  exact le_of_tendsto_of_tendsto this.abs hb (Eventually.of_forall h)

/-- A partial sum of the mesh is a difference of two values of `G`. -/
theorem partial_le {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ D) {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (M : ℕ) :
    |∑ j ∈ range M, (if p j then f (j+1)-f j else 0)| ≤ 2*D := by
  classical
  let q (j : ℕ) := j = M ∨ ¬p j
  have hex : ∃ j, q j := ⟨M,Or.inl rfl⟩
  have hj : Nat.find hex ≤ M := Nat.find_min' hex (Or.inl rfl)
  rw [sum_upto hj f fun j hjM => ?_]
  · exact (abs_sub _ _).trans (by linarith [hf (Nat.find hex),hf 0])
  · constructor
    · intro h
      by_contra h'
      rcases Nat.find_spec hex with h₁|h₁
      · rw [h₁] at h'; exact h' hjM
      · exact h₁ (hp _ _ (not_lt.mp h') h)
    · intro h
      have := Nat.find_min hex h
      simp only [q,not_or,not_not] at this
      exact this.2

theorem cell_sum {ψ : Ω → ℝ} (hψ : Measurable ψ) {B : ℝ} (hψB : ∀ ω, |ψ ω| ≤ B) {M : ℕ}
    {F : ℕ → Ω → ℝ} (hF : ∀ j, Measurable (F j)) {E : ℝ} (hE : ∀ j ω, |F j ω| ≤ E) {b : ℕ → ℝ}
    (h : ∀ j < M, |∫ ω, ψ ω*F j ω ∂P| ≤ b j) :
    |∫ ω, ψ ω*∑ j ∈ range M, F j ω ∂P| ≤ ∑ j ∈ range M, b j := by
  simp only [mul_sum]
  have hi (j : ℕ) : Integrable (fun ω => ψ ω*F j ω) P :=
    integrable_of_abs_le (hψ.mul (hF j)) (B := B*E) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hψB ω) (hE j ω) (abs_nonneg _) ((abs_nonneg _).trans (hψB ω))
  rw [integral_finsetSum _ fun j _ => hi j]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => h j (mem_range.mp hj))

/-- The part `T ≥ 0`. -/
theorem MeshData.pos_bound (h : MeshData P T G R D) {ψ : Ω → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hψB : ∀ ω, |ψ ω| ≤ B) {c : ℝ} (hc : 0 ≤ c)
    (hcell : ∀ a b, 0 ≤ a → a < b → b ≤ R →
      |∫ ω, ψ ω*(if b ≤ T ω then G b ω-G a ω else 0) ∂P| ≤ c*((b-a)/(1+b)^2)) :
    |∫ ω, ψ ω*(if 0 ≤ T ω then G (T ω) ω-G 0 ω else 0) ∂P| ≤ c := by
  have hR := h.R0
  have hΔ (M : ℕ) : 0 < R/(M+1:ℕ) := by positivity
  have mF (a b : ℝ) : Measurable fun ω => if b ≤ T ω then G b ω-G a ω else 0 :=
    Measurable.ite (measurableSet_le measurable_const h.mT) ((h.mG b).sub (h.mG a)) measurable_const
  have bF (a b : ℝ) (ω : Ω) : |if b ≤ T ω then G b ω-G a ω else 0| ≤ 2*D := by
    have h₁ := h.bG b ω; have h₂ := h.bG a ω
    split_ifs
    · exact (abs_sub _ _).trans (by linarith)
    · rw [abs_zero]; linarith [abs_nonneg (G b ω)]
  refine mesh_limit hψ hψB (fun M => Finset.measurable_sum _ fun j _ => mF _ _) (E := 2*D)
    (fun M ω => ?_) h.pos_limit (b := fun _ => c) tendsto_const_nhds fun M => ?_
  · refine partial_le (f := fun j => G ((j:ℕ)*(R/(M+1:ℕ))) ω) (fun j => h.bG _ ω)
      (p := fun j => ((j+1:ℕ):ℝ)*(R/(M+1:ℕ)) ≤ T ω) (fun i j hij hj => ?_) (M+1)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hΔ M).le) hj
    exact_mod_cast Nat.succ_le_succ hij
  · refine (cell_sum (b := fun j => c*((R/(M+1:ℕ))/(1+(j+1:ℕ)*(R/(M+1:ℕ)))^2)) hψ hψB
      (fun j => mF _ _) (fun j => bF _ _) fun j hj => ?_).trans ?_
    · have h₁ : ((j+1:ℕ):ℝ)*(R/(M+1:ℕ)) ≤ (M+1:ℕ)*(R/(M+1:ℕ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hΔ M).le
      rw [mul_div_cancel₀ _ (by positivity)] at h₁
      have e : ((j+1:ℕ):ℝ)*(R/(M+1:ℕ))-(j:ℕ)*(R/(M+1:ℕ)) = R/(M+1:ℕ) := by push_cast; ring
      have := hcell ((j:ℕ)*(R/(M+1:ℕ))) ((j+1:ℕ)*(R/(M+1:ℕ))) (by positivity)
        (by linarith [hΔ M]) h₁
      rwa [e] at this
    · rw [← mul_sum]
      exact mul_le_of_le_one_right hc (mesh_weight (hΔ M).le (M+1))

/-- The part `T < 0`; the term with `C` disappears in the limit. -/
theorem MeshData.neg_bound (h : MeshData P T G R D) {ψ : Ω → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hψB : ∀ ω, |ψ ω| ≤ B) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hcell : ∀ a b, -R ≤ a → a < b → b ≤ 0 →
      |∫ ω, ψ ω*(if T ω < b then G a ω-G b ω else 0) ∂P| ≤
        c*((b-a)/(1+|b|)^2)+C*(b-a)*P.real {ω | a ≤ T ω ∧ T ω < b}) :
    |∫ ω, ψ ω*(if T ω < 0 then G (T ω) ω-G 0 ω else 0) ∂P| ≤ c := by
  have hR := h.R0
  have hΔ (M : ℕ) : 0 < R/(M+1:ℕ) := by positivity
  have mF (a b : ℝ) : Measurable fun ω => if T ω < b then G a ω-G b ω else 0 :=
    Measurable.ite (measurableSet_lt h.mT measurable_const) ((h.mG a).sub (h.mG b)) measurable_const
  have bF (a b : ℝ) (ω : Ω) : |if T ω < b then G a ω-G b ω else 0| ≤ 2*D := by
    have h₁ := h.bG b ω; have h₂ := h.bG a ω
    split_ifs
    · exact (abs_sub _ _).trans (by linarith)
    · rw [abs_zero]; linarith [abs_nonneg (G b ω)]
  have hz : Tendsto (fun M : ℕ => R/(M+1:ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun M : ℕ => c*(1+R/(M+1:ℕ))+C*(R/(M+1:ℕ))) atTop (𝓝 c) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add hz).const_mul c |>.add (hz.const_mul C)
    simpa using this
  refine mesh_limit hψ hψB (fun M => Finset.measurable_sum _ fun j _ => mF _ _) (E := 2*D)
    (fun M ω => ?_) h.neg_limit hb fun M => ?_
  · refine partial_le (f := fun j => G (-((j:ℕ)*(R/(M+1:ℕ)))) ω) (fun j => h.bG _ ω)
      (p := fun j => T ω < -(((j:ℕ):ℝ)*(R/(M+1:ℕ)))) (fun i j hij hj => ?_) (M+1)
    refine lt_of_lt_of_le hj (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (hΔ M).le))
    exact_mod_cast hij
  · let A (j : ℕ) : Set Ω := {ω | -((j+1:ℕ)*(R/(M+1:ℕ))) ≤ T ω ∧ T ω < -((j:ℕ)*(R/(M+1:ℕ)))}
    refine (cell_sum (b := fun j => c*((R/(M+1:ℕ))/(1+(j:ℝ)*(R/(M+1:ℕ)))^2)+
      C*(R/(M+1:ℕ))*P.real (A j)) hψ hψB (fun j => mF _ _) (fun j => bF _ _) fun j hj => ?_).trans ?_
    · have h₁ : ((j+1:ℕ):ℝ)*(R/(M+1:ℕ)) ≤ (M+1:ℕ)*(R/(M+1:ℕ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hΔ M).le
      rw [mul_div_cancel₀ _ (by positivity)] at h₁
      have e : -((j:ℕ)*(R/(M+1:ℕ)))- -(((j+1:ℕ):ℝ)*(R/(M+1:ℕ))) = R/(M+1:ℕ) := by
        push_cast; ring
      have h₂ : 0 ≤ (j:ℝ)*(R/(M+1:ℕ)) := by positivity
      have := hcell (-((j+1:ℕ)*(R/(M+1:ℕ)))) (-((j:ℕ)*(R/(M+1:ℕ)))) (by linarith)
        (by linarith [hΔ M]) (by linarith)
      rwa [e,abs_neg,abs_of_nonneg h₂] at this
    · rw [sum_add_distrib,← mul_sum,← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left (mesh_weight' (hΔ M).le (M+1)) hc) ?_
      refine mul_le_of_le_one_right (mul_nonneg hC (hΔ M).le) ?_
      have mA (j : ℕ) : MeasurableSet (A j) :=
        (measurableSet_le measurable_const h.mT).inter (measurableSet_lt h.mT measurable_const)
      have hd : Pairwise (Function.onFun Disjoint A) := by
        have key {i j : ℕ} (hij : i < j) : Disjoint (A i) (A j) :=
          Set.disjoint_left.mpr fun ω h₁ h₂ => by
            have : ((i+1:ℕ):ℝ)*(R/(M+1:ℕ)) ≤ (j:ℕ)*(R/(M+1:ℕ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hΔ M).le
            have := h₁.1; have := h₂.2; linarith
        intro i j hij
        rcases lt_or_gt_of_ne hij with h'|h'
        · exact key h'
        · exact (key h').symm
      rw [← measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun j _ => mA j]
      exact measureReal_le_one
end WindowPair
