module

public import Joined.Location.ProjectionError
public import Joined.Location.ProjectionRegression

@[expose] public section

namespace Location

open Filter Finset LastTools
open scoped Topology

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem swap_preserves_population (M : Finset α) {x y : α} (hx : x ∈ M) (hy : y ∈ M) :
    M.map (Equiv.swap x y).toEmbedding = M := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
  simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem threshold_preserves_swap (v : α → ℝ) {x y : α} (h : v x = v y) :
    ∀ X : Finset α, (if 0 ≤ ∑ z ∈ X.map (Equiv.swap x y).toEmbedding, v z then (1:ℝ) else 0) =
      (if 0 ≤ ∑ z ∈ X, v z then 1 else 0) := by
  have hV (z : α) : v ((Equiv.swap x y) z) = v z := by
    rw [Equiv.swap_apply_def]
    split_ifs with hx hy
    · rwa [hx,eq_comm]
    · rwa [hy]
    · rfl
  intro X
  simp only [sum_map,Equiv.toEmbedding_apply,hV]

theorem cell_score_bound (M : Finset α) (k : ℕ)
    (hk₀ : 0 < k) (hk : k < M.card) (cell : α → ι) (w : α → ℝ)
    (m : ℝ) (hm : 0 < m)
    (hcell : ∀ x ∈ M, m ≤ vfac M k * ((M.filter fun y => cell y = cell x).card : ℝ))
    (hw : ∀ x ∈ M, ∀ y ∈ M, cell x = cell y → w x = w y)
    (hw₂ : vfac M k * ∑ x ∈ M, w x^2 ≤ 1) :
    ∀ x ∈ M, |w x| ≤ √(1/m) := by
  intro x hx
  let I := M.filter fun y => cell y = cell x
  have hh : ∑ y ∈ I, w y^2 = (I.card : ℝ) * w x^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    have hy' := mem_filter.mp hy
    rw [hw x hx y hy'.1 hy'.2.symm]
  have hsum : ∑ y ∈ I, w y^2 ≤ ∑ y ∈ M, w y^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hvar := mul_le_mul_of_nonneg_left hsum (vfac_pos hk₀ hk).le |>.trans hw₂
  rw [hh, ← mul_assoc] at hvar
  have h := mul_le_mul_of_nonneg_right (hcell x hx) (sq_nonneg (w x)) |>.trans hvar
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg (1/m))).mp
  rw [sq_abs, Real.sq_sqrt (by positivity), le_div_iff₀ hm, mul_comm]
  exact h

/-- §19.3 for finite populations partitioned into cells. The lower cell
size is measured using the exact slice variance factor. Under the paper's
normalization, a fixed positive lower bound follows from cell length
at least εr/4. -/
theorem cell_halfspace_projection_littleO_indexed {A : ℕ → Type*} [∀ i, DecidableEq (A i)] (M : (i : ℕ) → Finset (A i)) (k : ℕ → ℕ)
    (cell : (i : ℕ) → A i → ι) (v : (i : ℕ) → A i → ℝ) (b : ℕ → ℝ)
    (m C : ℝ) (hm : 0 < m) (hC : 0 ≤ C) (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/(M i).card ≤ C*(b i)^2)
    (hcell : ∀ᶠ i in atTop,
      (∀ x ∈ M i, m ≤ vfac (M i) (k i) * (((M i).filter fun y => cell i y = cell i x).card : ℝ)) ∧
      ∀ x ∈ M i, ∀ y ∈ M i, cell i x = cell i y → v i x = v i y) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : A i → ℝ,
      (∑ x ∈ M i, w x) = 0 →
      (∑ x ∈ M i, v i x*w x) = 0 → vfac (M i) (k i) * ∑ x ∈ M i, w x^2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i := by
  intro e he
  let D : ℝ := √(1/m)
  have ht := bounded_direction_projection_littleO_indexed M k v b D C
    (Real.sqrt_nonneg _) hC hb hdata e he
  filter_upwards [hdata,hcell,ht] with i hi hci hti w hw hvw hw₂
  let g (X : Finset (A i)) := if 0 ≤ ∑ x ∈ X, v i x then (1:ℝ) else 0
  have hk₀ : 0 < k i := by have := hi.2.1; omega
  have hk : k i < (M i).card := by have := hi.2.2.1; omega
  have hv₂ : 0 < ∑ x ∈ M i, v i x^2 := by
    have hn : 0 ≤ ∑ x ∈ M i, v i x^2 := sum_nonneg fun _ _ => sq_nonneg _
    by_contra! h
    have hh : (∑ x ∈ M i, v i x^2) = 0 := le_antisymm h hn
    have hh' := hi.2.2.2.2.1
    rw [hh,mul_zero] at hh'
    exact zero_ne_one hh'
  let R := orthogonalRegression (M i) (k i) g (v i)
  let σ := √(vfac (M i) (k i) * ∑ x ∈ M i, R x^2)
  let w₀ (x : A i) := R x/σ
  have hred := projection_direction_reduction (M i) (k i) hk₀ hk g (v i) w
    hi.2.2.2.1 hv₂ hw hvw hw₂
  change (∑ x ∈ M i, w₀ x) = 0 ∧ (∑ x ∈ M i, v i x*w₀ x) = 0 ∧
    (vfac (M i) (k i) * ∑ x ∈ M i, w₀ x^2) ≤ 1 ∧ _ at hred
  have hconst (x : A i) (hx : x ∈ M i) (y : A i) (hy : y ∈ M i) (hxy : cell i x = cell i y) :
      w₀ x = w₀ y := by
    let π := Equiv.swap x y
    have hv₁ := hci.2 x hx y hy hxy
    have hvπ (z : A i) : v i (π z) = v i z := by
      simp only [π, Equiv.swap_apply_def]
      split_ifs with hx' hy'
      · rwa [hx',eq_comm]
      · rwa [hy']
      · rfl
    have h := orthogonal_regression_cell_constant (M i) (k i) g (v i) π
      (swap_preserves_population (M i) hx hy) (threshold_preserves_swap (v i) hv₁) hvπ x
    change R (π x) = R x at h
    have hpx : π x = y := Equiv.swap_apply_left x y
    rw [hpx] at h
    simp [w₀,h]
  have hw₀B := cell_score_bound (M i) (k i) hk₀ hk (cell i) w₀ m hm hci.1 hconst hred.2.2.1
  have hh := hti w₀ hred.1 hw₀B hred.2.1 hred.2.2.1
  have hnorm (u : A i → ℝ) : smean (M i) (k i) (fun X => g X * ∑ x ∈ X, u x) =
      smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, u x else 0) := by
    apply smean_congr
    intro X _ _
    unfold g
    split_ifs <;> simp
  exact (le_of_eq (congrArg (fun y : ℝ => y^2) (hnorm w).symm)).trans
    (hred.2.2.2.trans ((le_of_eq (congrArg (fun y : ℝ => y^2) (hnorm w₀))).trans hh))


theorem cell_halfspace_projection_littleO (M : ℕ → Finset α) (k : ℕ → ℕ)
    (cell : ℕ → α → ι) (v : ℕ → α → ℝ) (b : ℕ → ℝ)
    (m C : ℝ) (hm : 0 < m) (hC : 0 ≤ C) (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧
      (∑ x ∈ M i, v i x) = 0 ∧ (vfac (M i) (k i) * ∑ x ∈ M i, v i x^2) = 1 ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/(M i).card ≤ C*(b i)^2)
    (hcell : ∀ᶠ i in atTop,
      (∀ x ∈ M i, m ≤ vfac (M i) (k i) * (((M i).filter fun y => cell i y = cell i x).card : ℝ)) ∧
      ∀ x ∈ M i, ∀ y ∈ M i, cell i x = cell i y → v i x = v i y) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : α → ℝ,
      (∑ x ∈ M i, w x) = 0 →
      (∑ x ∈ M i, v i x*w x) = 0 → vfac (M i) (k i) * ∑ x ∈ M i, w x^2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i :=
  cell_halfspace_projection_littleO_indexed (A := fun _ => α) M k cell v b m C hm hC hb hdata hcell


/-- Squared norm of the projection of the threshold on centered linear
statistics orthogonal to its score, in the exact slice inner product. -/
noncomputable def cellThresholdProjection (M : Finset α) (k : ℕ) (v : α → ℝ) : ℝ :=
  sSup {a : ℝ | ∃ w : α → ℝ,
    (∑ x ∈ M, w x) = 0 ∧ (∑ x ∈ M, v x*w x) = 0 ∧
    vfac M k * ∑ x ∈ M, w x^2 ≤ 1 ∧
    a = (smean M k (fun X => if 0 ≤ ∑ x ∈ X, v x then ∑ x ∈ X, w x else 0))^2}

omit [DecidableEq α] in
private theorem threshold_projection_nonneg (M : Finset α) (k : ℕ) (v : α → ℝ) :
    0 ≤ cellThresholdProjection M k v := by
  apply Real.sSup_nonneg
  intro a ha
  obtain ⟨w, _, _, _, rfl⟩ := ha
  exact sq_nonneg _

/-- The squared projection bound in the paper's normalization
`∑ v² / r = 1`. Cells of size at least `δ*r` suffice. -/
theorem cell_halfspace_projection_indexed {A : ℕ → Type*} [∀ i, DecidableEq (A i)] (M : (i : ℕ) → Finset (A i)) (r k : ℕ → ℕ)
    (cell : (i : ℕ) → A i → ι) (v : (i : ℕ) → A i → ℝ) (b : ℕ → ℝ)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ 2 ≤ r i ∧
      (M i).card = r i*k i ∧ (∑ x ∈ M i, v i x) = 0 ∧
      (∑ x ∈ M i, v i x^2) = r i ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/k i ≤ C*(b i)^2)
    (hcell : ∀ᶠ i in atTop,
      (∀ x ∈ M i, δ*r i ≤ (((M i).filter fun y => cell i y = cell i x).card : ℝ)) ∧
      ∀ x ∈ M i, ∀ y ∈ M i, cell i x = cell i y → v i x = v i y) :
    ∀ e > 0, ∀ᶠ i in atTop, |cellThresholdProjection (M i) (k i) (v i)| ≤ e*b i := by
  let V (i : ℕ) := vfac (M i) (k i)
  let σ (i : ℕ) := √(V i*(r i : ℝ))
  let u (i : ℕ) (x : A i) := v i x/σ i
  let B (i : ℕ) := 2*b i
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul 2
  have hfactor : ∀ᶠ i in atTop, (1/2 : ℝ)/(r i : ℝ) ≤ V i ∧ (1/2:ℝ) ≤ σ i := by
    filter_upwards [hdata] with i hi
    have hj := hi.2.2.2
    have hk : (2:ℝ) ≤ k i := by exact_mod_cast hi.2.1
    have hr : (2:ℝ) ≤ r i := by exact_mod_cast hi.2.2.1
    have hN : ((M i).card : ℝ) = (r i : ℝ)*k i := by exact_mod_cast hj.1
    have hp : (k i : ℝ)/(M i).card = 1/(r i : ℝ) := by rw [hN]; field_simp
    have hk' : k i < (M i).card := by
      rw [hj.1]
      nlinarith only [hi.2.1,hi.2.2.1,Nat.mul_le_mul_right (k i) hi.2.2.1]
    have hv := vfac_ge (show 0 < k i by omega) hk'
    rw [hp] at hv
    have hfrac : (1:ℝ)/r i ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hV : (1/2 : ℝ)/(r i : ℝ) ≤ V i := by
      change _ ≤ vfac (M i) (k i)
      refine le_trans ?_ hv
      rw [show (1/2 : ℝ)/(r i:ℝ) = (1/(r i:ℝ))*(1/2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hfrac]) (by positivity)
    refine ⟨hV,?_⟩
    have hsq : (1/2:ℝ) ≤ V i * r i := (div_le_iff₀ (show 0 < (r i : ℝ) by linarith)).mp hV
    exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      change _ ≤ (√(V i*(r i:ℝ)))^2
      rw [Real.sq_sqrt (by linarith only [hsq])]
      linarith only [hsq])
  have hdata' : ∀ᶠ i in atTop, 0 < B i ∧ 2 ≤ k i ∧ k i+2 ≤ (M i).card ∧
      (∑ x ∈ M i, u i x) = 0 ∧ (V i * ∑ x ∈ M i, u i x^2) = 1 ∧
      (∀ x ∈ M i, |u i x| ≤ B i) ∧ (1:ℝ)/(M i).card ≤ C*(B i)^2 := by
    filter_upwards [hdata,hfactor] with i hi hf
    have hj := hi.2.2.2
    have hσ : 0 < σ i := by linarith only [hf.2]
    have hr : (2:ℕ) ≤ r i := hi.2.2.1
    have hk : 2 ≤ k i := hi.2.1
    have hsize : k i+2 ≤ (M i).card := by
      rw [hj.1]
      have h := Nat.mul_le_mul_right (k i) hr
      omega
    have hσ₂ : (σ i)^2 = V i*r i := Real.sq_sqrt (mul_nonneg
      ((div_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hf.1) (Nat.cast_nonneg _))
    refine ⟨mul_pos (by norm_num) hi.1,hk,hsize,?_,?_,?_,?_⟩
    · simp only [u, ← sum_div,hj.2.1,zero_div]
    · simp only [u,div_pow,← sum_div,hj.2.2.1,← mul_div_assoc,← hσ₂,div_self (pow_ne_zero _ hσ.ne')]
    · intro x hx
      dsimp only [u,B]
      rw [abs_div,abs_of_pos hσ,div_le_iff₀ hσ]
      nlinarith only [hj.2.2.2.1 x hx,mul_le_mul_of_nonneg_left hf.2
        (mul_nonneg (by norm_num : (0:ℝ)≤2) hi.1.le)]
    · have hNk : (k i : ℝ) ≤ (M i).card := by exact_mod_cast (show k i ≤ (M i).card by omega)
      refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (k i : ℝ)) hNk).trans
        (hj.2.2.2.2.trans ?_)
      dsimp only [B]
      nlinarith only [mul_nonneg hC (sq_nonneg (b i))]
  have hcell' : ∀ᶠ i in atTop,
      (∀ x ∈ M i, δ/2 ≤ V i * (((M i).filter fun y => cell i y = cell i x).card : ℝ)) ∧
      ∀ x ∈ M i, ∀ y ∈ M i, cell i x = cell i y → u i x = u i y := by
    filter_upwards [hdata,hfactor,hcell] with i hi hf hc
    have hrN := hi.2.2.1
    have hr : 0 < (r i:ℝ) := by exact_mod_cast (show 0 < r i by omega)
    have hV : 0 ≤ V i := (by positivity : 0 ≤ (1/2 : ℝ)/(r i:ℝ)).trans hf.1
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · have h := mul_le_mul hf.1 (hc.1 x hx) (by positivity : 0 ≤ δ*(r i:ℝ)) hV
      convert h using 1
      field_simp
    · simp only [u,hc.2 x hx y hy hxy]
  intro e he
  have hProj := cell_halfspace_projection_littleO_indexed M k cell u B (δ/2) C (by positivity) hC
    hB hdata' hcell' (e/2) (by positivity)
  filter_upwards [hProj,hfactor] with i hp hf
  have hσ : 0 < σ i := by linarith only [hf.2]
  rw [abs_of_nonneg (threshold_projection_nonneg (M i) (k i) (v i))]
  unfold cellThresholdProjection
  apply csSup_le
  · exact ⟨0,(fun _ => 0),by simp,by simp,by simp,by simp [smean]⟩
  · intro a ha
    obtain ⟨w, hw, hvw, hw₂, rfl⟩ := ha
    have huw : ∑ x ∈ M i, u i x*w x = 0 := by
      simp only [u, div_mul_eq_mul_div, ← sum_div, hvw, zero_div]
    have h := hp w hw huw hw₂
    have hEq (X : Finset (A i)) : (0 ≤ ∑ x ∈ X, u i x) ↔ (0 ≤ ∑ x ∈ X, v i x) := by
      simp only [u,← sum_div]
      simpa only [zero_mul] using (le_div_iff₀ hσ : (0:ℝ) ≤ _ / σ i ↔ _)
    simp_rw [hEq] at h
    convert h using 1 <;> dsimp [B] <;> ring

theorem cell_halfspace_projection (M : ℕ → Finset α) (r k : ℕ → ℕ)
    (cell : ℕ → α → ι) (v : ℕ → α → ℝ) (b : ℕ → ℝ)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C) (hb : Tendsto b atTop (𝓝 0))
    (hdata : ∀ᶠ i in atTop, 0 < b i ∧ 2 ≤ k i ∧ 2 ≤ r i ∧
      (M i).card = r i*k i ∧ (∑ x ∈ M i, v i x) = 0 ∧
      (∑ x ∈ M i, v i x^2) = r i ∧
      (∀ x ∈ M i, |v i x| ≤ b i) ∧ (1:ℝ)/k i ≤ C*(b i)^2)
    (hcell : ∀ᶠ i in atTop,
      (∀ x ∈ M i, δ*r i ≤ (((M i).filter fun y => cell i y = cell i x).card : ℝ)) ∧
      ∀ x ∈ M i, ∀ y ∈ M i, cell i x = cell i y → v i x = v i y) :
    ∀ e > 0, ∀ᶠ i in atTop, |cellThresholdProjection (M i) (k i) (v i)| ≤ e*b i :=
  cell_halfspace_projection_indexed (A := fun _ => α) M r k cell v b δ C hδ hC hb hdata hcell


end Location
