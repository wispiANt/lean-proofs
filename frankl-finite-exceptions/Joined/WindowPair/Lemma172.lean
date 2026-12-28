module

public import Joined.WindowPair.FixedBilinear
public import Joined.WindowPair.PairCounts

@[expose] public section

/-! Lemma 17.2 for the pair of rows: both parts, in dual form for the second. The only input
is a bound of the linear part of `Z` given the count, (16.3). -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable
attribute [local irreducible] pathAt rowZ rowZ₀

variable {d k N : ℕ} {l R u κ τ : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem markSq_nonneg {P Λ ι X : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
    [Fintype ι] [MeasurableSpace X] (M : Λ → Λ → Measure X) (a b : ι → P)
    (f : (P ≃ Λ) → (ι → X) → ℝ) : 0 ≤ markSq M a b f :=
  av_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem PairWindow.window (h : PairWindow d k N v κ τ l R u) : R ≤ u := by
  have := h.R0; have := h.Ru; linarith

theorem PairWindow.cardA (h : PairWindow d k N v κ τ l R u) :
    0 < (rowA d k).card ∧ (rowA d k).card < Fintype.card (PPos d k) := by
  have := h.d0
  rw [card_rowA,card_PPos]; omega

theorem disRate_union : disRate (Fintype.card (PPos d k)) (rowA d k ∪ rowB d k)ᶜ.card
    (rowA d k).card ≤ 1/2 := by
  have hU : (rowA d k ∪ rowB d k).card = d+d := by
    rw [card_union_of_disjoint (pairPos (J := ∅)).disj,card_rowA,card_rowB]
  rw [card_compl,hU,card_rowA,card_PPos]
  unfold disRate
  have e₁ : 3*d+k-(d+d) = d+k := by omega
  have e₂ : 3*d+k-d = 2*d+k := by omega
  have e₃ : 3*d+k-(d+k) = 2*d := by omega
  rw [e₁,e₂,e₃]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  push_cast
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hd'.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem disRate_rows (h : PairWindow d k N v κ τ l R u) :
    disRate (Fintype.card (PPos d k)) (rowB d k).card (rowA d k).card ≤ d/((N:ℝ)-d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast h.d0
  have hN : ((3*d+k-d : ℕ):ℝ) = (N:ℝ)-d := by
    rw [← h.card,Nat.cast_sub (by omega)]
  have h2 : (d:ℝ) ≤ ((3*d+k-d : ℕ):ℝ) := by exact_mod_cast (by omega : d ≤ 3*d+k-d)
  rw [card_rowA,card_rowB,card_PPos]
  unfold disRate
  rw [← hN]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h2 (Nat.cast_nonneg _))

/-- The factor of 17.2: `p = 2κτu` bounds the probability of a mark. -/
noncomputable def lossRate (κ τ u r : ℝ) : ℝ := 2*(2*κ*τ*u)+r+2*Real.sqrt (2*κ*τ*u)

theorem cov_counts (h : PairWindow d k N v κ τ l R u) :
    (∫ x : PState d k N l, meanZ R f v x*meanZ' R f v x ∂continuousResetMergeLaw v κ l u) =
      ∑ n, resetCountMass l n*markPair (tripleLaw v κ u) (aPos (J := slotSet d (range n.val)))
        bPos oPos (rowZ (rowA d k) aPos bPos R f v) (rowZ (rowB d k) bPos oPos R f v) := by
  have hτ := h.τ0.le
  refine (state_integral (F := fun x => meanZ R f v x*meanZ' R f v x) (D := (R+N*τ)*(R+N*τ))
    h.l0 h.κ0.le h.u0.le h.hv h.clip ((meanZ_measurable h.R0).mul (meanZ'_measurable h.R0))
    fun x => ?_).trans ?_
  · exact abs_mul_le_mul (rowZ_le h.R0 h.hv hτ _ _) (rowZ_le h.R0 h.hv hτ _ _)
  · rfl

/-- The linear part of `Z'` on the row `B` is that of `Z` on the row `A`. -/
theorem linear_rotate {J : Finset (Fin d)} {q : ℝ} [Nonempty (PPos d k ≃ Fin N)]
    (h : LinearPart (edgeLaw v κ u) (rowA d k) (aPos (J := J)) bPos
      (rowZ (rowA d k) aPos bPos R f v) q) :
    LinearPart (edgeLaw v κ u) (rowB d k) (bPos (J := J)) oPos
      (rowZ (rowB d k) bPos oPos R f v) q := by
  intro w
  have h₀ := h w
  simp only [← integral_mul_const] at h₀ ⊢
  rw [mean_rotate (edgeLaw v κ u) (F := fun e x => rowZ (rowA d k) aPos bPos R f v e x*
    ∑ y ∈ (rowA d k).map e.toEmbedding, w y) fun e x => ?_]
  · refine h₀.trans_eq (congrArg (q * ·) ?_)
    rw [order_image (rowA d k) (fun X => (∑ x ∈ X, w x)^2),
      order_image (rowB d k) (fun X => (∑ x ∈ X, w x)^2),card_rowA,card_rowB]
  · have h₁ : (rowB d k).map ((rotate d k).trans e).toEmbedding =
        (rowA d k).map e.toEmbedding := by
      rw [← rotate_rowB,map_map]; rfl
    rw [h₁]
    unfold rowZ; simp only [rowZ₀_rotate]

/-- 17.2, first part: `|EZZ'| ≤ (O(𝗉^{1/2})+1/(r-1))H₂+Q`. -/
theorem pair_covariance (h : PairWindow d k N v κ τ l R u) {Q : ℝ}
    (hQ : LinearCounts k R f v κ l u d Q) :
    |∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂trialLaw d k v κ l u| ≤
      lossRate κ τ u (d/((N:ℝ)-d))*(∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u)+Q := by
  obtain ⟨q,hq₀,hqQ,hq⟩ := hQ
  have := h.orders
  let hh (n : Fin (⌊l+l⌋₊+1)) := markSq (edgeLaw v κ u) (aPos (J := slotSet d (range n.val))) bPos
    (rowZ (rowA d k) aPos bPos R f v)
  have hw (n) := reset_count_mass_nonneg l h.l0 n
  have hhH : ∑ n, resetCountMass l n*hh n ≤ ∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u := by
    rw [sq_counts h]
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (rowZ_markSq h _) (hw n)
  set r := 2*(2*κ*τ*u)+disRate (Fintype.card (PPos d k)) (rowB d k).card (rowA d k).card+
    2*Real.sqrt (2*κ*τ*u) with hr
  have hr₀ : 0 ≤ r := by
    have := disRate_nonneg (Fintype.card (PPos d k)) (rowB d k).card (rowA d k).card
    have := h.slotLaw.r0
    positivity
  have hrl : r ≤ lossRate κ τ u (d/((N:ℝ)-d)) := by
    unfold lossRate
    have := disRate_rows h
    linarith
  rw [cov_mean h,cov_counts h]
  have hb (n : Fin (⌊l+l⌋₊+1)) : |markPair (tripleLaw v κ u) (aPos (J := slotSet d (range n.val)))
      bPos oPos (rowZ (rowA d k) aPos bPos R f v) (rowZ (rowB d k) bPos oPos R f v)| ≤
        r*hh n+q n := by
    have hb := row_test_bilinear (pairPos (J := slotSet d (range n.val))) h.slotLaw
      (g := rowZ (rowB d k) bPos oPos R f v)
      (rowZ_measurable h.R0) (rowZ_measurable h.R0) (rowZ_le h.R0 h.hv h.τ0.le)
      (rowZ_le h.R0 h.hv h.τ0.le) (rowZ_local h.R0 h.window) (rowZ_local h.R0 h.window)
      (rowB_symm pairPos) h.cardA.1 h.cardA.2 (hq₀ n) (hq₀ n) (hq n) (linear_rotate (hq n))
      (by rw [card_rowB]; exact h.d0)
    rw [rowZ_markSq',Real.mul_self_sqrt (markSq_nonneg _ _ _ _),Real.mul_self_sqrt (hq₀ n)] at hb
    exact hb
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun n =>
    r*(resetCountMass l n*hh n)+resetCountMass l n*q n) fun n _ => ?_).trans ?_)
  · rw [abs_mul,abs_of_nonneg (hw n)]
    refine (mul_le_mul_of_nonneg_left (hb n) (hw n)).trans_eq ?_
    ring
  · rw [sum_add_distrib,← mul_sum]
    refine add_le_add ((mul_le_mul_of_nonneg_left hhH hr₀).trans
      (mul_le_mul_of_nonneg_right hrl (integral_nonneg fun _ => sq_nonneg _))) hqQ

theorem proj_counts (h : PairWindow d k N v κ τ l R u) {ψ : UData N l R → ℝ}
    (hψ : Measurable ψ) {D : ℝ} (hD : ∀ y, |ψ y| ≤ D) :
    (∫ x : PState d k N l, meanZ R f v x*ψ (trialU R (x,(0,0)))
        ∂continuousResetMergeLaw v κ l u) =
      ∑ n, resetCountMass l n*markPair (tripleLaw v κ u) (aPos (J := slotSet d (range n.val)))
        bPos oPos (rowZ (rowA d k) aPos bPos R f v)
        (pathTest (rowA d k ∪ rowB d k) bPos oPos (Set.Icc (-(2*R)) (2*R)) fun y => ψ (n,y)) := by
  have hτ := h.τ0.le
  have hu : Measurable fun x : PState d k N l => trialU R (x,((0:ℝ),(0:ℝ))) :=
    trialU_measurable.comp (measurable_id.prodMk measurable_const)
  refine (state_integral (F := fun x => meanZ R f v x*ψ (trialU R (x,(0,0))))
    (D := (R+N*τ)*D) h.l0 h.κ0.le h.u0.le h.hv h.clip
    ((meanZ_measurable h.R0).mul (hψ.comp hu)) fun x => ?_).trans ?_
  · exact abs_mul_le_mul (rowZ_le h.R0 h.hv hτ _ _) (hD _)
  · rfl

theorem test_sq (h : PairWindow d k N v κ τ l R u) {ψ : UData N l R → ℝ}
    (hψ : Measurable ψ) {D : ℝ} (hD : ∀ y, |ψ y| ≤ D) :
    (∫ ω, ψ (trialU R ω)^2 ∂trialLaw d k v κ l u) =
      ∑ n, resetCountMass l n*markSq (edgeLaw v κ u) (bPos (J := slotSet d (range n.val))) oPos
        (pathTest (rowA d k ∪ rowB d k) bPos oPos (Set.Icc (-(2*R)) (2*R)) fun y => ψ (n,y)) := by
  rw [trial_integral h (F := fun ω => ψ (trialU R ω)^2)
    ((hψ.comp trialU_measurable).pow_const 2) fun ω => abs_sq_le (hD _)]
  have e₁ (x : PState d k N l) : (∫ θ, ψ (trialU R (x,θ))^2 ∂coinLaw.prod coinLaw) =
      ψ (trialU R (x,(0,0)))^2 := by
    have e (θ : ℝ × ℝ) : trialU R (x,θ) = trialU R (x,(0,0)) := rfl
    simp only [e,integral_const,probReal_univ,one_smul]
  simp only [e₁]
  have hu : Measurable fun x : PState d k N l => trialU R (x,((0:ℝ),(0:ℝ))) :=
    trialU_measurable.comp (measurable_id.prodMk measurable_const)
  refine (state_integral (F := fun x => ψ (trialU R (x,(0,0)))^2)
    h.l0 h.κ0.le h.u0.le h.hv h.clip ((hψ.comp hu).pow_const 2)
    fun x => abs_sq_le (hD _)).trans ?_
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e => ?_)
  exact marks₂_mean h (J := slotSet d (range n.val)) e
    (K := fun y => pathTest (rowA d k ∪ rowB d k) bPos oPos (Set.Icc (-(2*R)) (2*R))
      (fun y => ψ (n,y)) e y^2)
    ((pathTest_measurable (hψ.comp measurable_prodMk_left) e).pow_const 2)

/-- 17.2, second part in dual form: `|E[Zψ(𝒰)]| ≤ ((½+O(𝗉^{1/2}))√H₂+√Q)‖ψ(𝒰)‖₂`. -/
theorem pair_projection (h : PairWindow d k N v κ τ l R u) {Q : ℝ}
    (hQ : LinearCounts k R f v κ l u d Q) {ψ : UData N l R → ℝ} (hψ : Measurable ψ) {D : ℝ}
    (hD : ∀ y, |ψ y| ≤ D) :
    |∫ ω, trialZ R f v ω*ψ (trialU R ω) ∂trialLaw d k v κ l u| ≤
      (lossRate κ τ u (1/2)*Real.sqrt (∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u)+
        Real.sqrt Q)*Real.sqrt (∫ ω, ψ (trialU R ω)^2 ∂trialLaw d k v κ l u) := by
  obtain ⟨q,hq₀,hqQ,hq⟩ := hQ
  have := h.orders
  set H := ∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u with hH
  let hh (n : Fin (⌊l+l⌋₊+1)) := markSq (edgeLaw v κ u) (aPos (J := slotSet d (range n.val))) bPos
    (rowZ (rowA d k) aPos bPos R f v)
  have hhH : ∑ n, resetCountMass l n*hh n ≤ H := by
    rw [hH,sq_counts h]
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (rowZ_markSq h _)
      (reset_count_mass_nonneg l h.l0 n)
  have hr₀ : 0 ≤ disRate (Fintype.card (PPos d k)) (rowA d k ∪ rowB d k)ᶜ.card (rowA d k).card :=
    disRate_nonneg _ _ _
  rw [test_mean h hψ hD,proj_counts h hψ hD]
  refine (count_sum (ρ := 2*(2*κ*τ*u)) (p := 2*κ*τ*u) (h := hh) (q := q)
    (fun n => reset_count_mass_nonneg l h.l0 n) (fun n => markSq_nonneg _ _ _ _)
    (fun n => markSq_nonneg _ _ _ _) hq₀ h.slotLaw.r0 hr₀ (fun n => ?_) hhH
    (test_sq h hψ hD).ge hqQ).trans ?_
  · have hψn : Measurable fun y : Set.Icc (-(2*R)) (2*R) → Finset (Fin N) => ψ (n,y) :=
      hψ.comp measurable_prodMk_left
    have hB : 0 ≤ R+N*τ := by have := h.R0; have := h.τ0; positivity
    have hwin : ∀ z ∈ Set.Icc (-(2*R)) (2*R), |z| ≤ u := fun z hz => (abs_le.mpr hz).trans h.Ru
    exact union_test_bound (pairPos (J := slotSet d (range n.val))) h.slotLaw
      (D := max (R+N*τ) D) (rowZ_measurable h.R0) (pathTest_measurable hψn)
      (fun e x => (rowZ_le h.R0 h.hv h.τ0.le e x).trans (le_max_left _ _))
      (fun e x => (hD _).trans (le_max_right _ _)) (rowZ_local h.R0 h.window)
      (pathTest_local hwin _) (pathTest_symm pairPos _) h.cardA.1 h.cardA.2 (hq₀ n) (hq n)
  · refine mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right ?_
      (Real.sqrt_nonneg _)) _) (Real.sqrt_nonneg _)
    unfold lossRate
    have := disRate_union (d := d) (k := k)
    linarith

end WindowPair
