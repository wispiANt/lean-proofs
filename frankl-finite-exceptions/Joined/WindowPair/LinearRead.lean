module

public import Joined.WindowHomogeneous.LinearPath
public import Joined.WindowPair.RowRead

@[expose] public section

/-! (16.3) jointly with the count gives a bound of the linear part of `Z` at every count. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

/-- A bound for families of tests, one at each index, is a bound at each index whose mean is not
larger. -/
theorem split_bound {ι W : Type*} [Fintype ι] [Zero W] [SMul ℝ W] {w : ι → ℝ} (hw : ∀ n, 0 ≤ w n)
    {M S : ι → W → ℝ} (hM : ∀ n c g, M n (c • g) = c*M n g) (hS : ∀ n c g, S n (c • g) = c^2*S n g)
    (hS₀ : ∀ n g, 0 ≤ S n g) {B : ι → ℝ} (hB₀ : ∀ n, 0 ≤ B n) (hB : ∀ n g, M n g^2 ≤ B n*S n g)
    {Q : ℝ} (hQ₀ : 0 ≤ Q)
    (hQ : ∀ g : ι → W, (∑ n, w n*M n (g n))^2 ≤ Q*∑ n, w n*S n (g n)) :
    ∃ q : ι → ℝ, (∀ n, 0 ≤ q n) ∧ ∑ n, w n*q n ≤ Q ∧ ∀ n g, M n g^2 ≤ q n*S n g := by
  let A (n : ι) : Set ℝ := Set.range fun g => M n g^2/S n g
  have hA (n : ι) : BddAbove (A n) := ⟨B n,by
    rintro _ ⟨g,rfl⟩
    rcases (hS₀ n g).eq_or_lt with h|h
    · change _/S n g ≤ _; rw [← h,div_zero]; exact hB₀ n
    · exact (div_le_iff₀ h).mpr (hB n g)⟩
  have hq (n : ι) (g : W) : M n g^2/S n g ≤ sSup (A n) := le_csSup (hA n) ⟨g,rfl⟩
  refine ⟨fun n => sSup (A n),fun n => (div_nonneg (sq_nonneg _) (hS₀ n 0)).trans (hq n 0),?_,?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hs : 0 ≤ ∑ n, w n := sum_nonneg fun n _ => hw n
    have hε' : 0 < ε/(1+∑ n, w n) := by positivity
    have hex (n : ι) : ∃ g, sSup (A n)-ε/(1+∑ n, w n) < M n g^2/S n g := by
      obtain ⟨_,⟨g,rfl⟩,hg⟩ := exists_lt_of_lt_csSup (⟨_,⟨(0:W),rfl⟩⟩ : (A n).Nonempty)
        (sub_lt_self (sSup (A n)) hε')
      exact ⟨g,hg⟩
    choose g hg using hex
    let p (n : ι) := M n (g n)^2/S n (g n)
    have h₁ (n : ι) : M n ((M n (g n)/S n (g n)) • g n) = p n := by
      rw [hM]; simp only [p]; ring
    have h₂ (n : ι) : S n ((M n (g n)/S n (g n)) • g n) = p n := by
      rw [hS]; simp only [p]
      rcases eq_or_ne (S n (g n)) 0 with h|h
      · rw [h]; simp
      · field_simp
    have h₃ := hQ fun n => (M n (g n)/S n (g n)) • g n
    simp only [h₁,h₂] at h₃
    have h₄ : 0 ≤ ∑ n, w n*p n :=
      sum_nonneg fun n _ => mul_nonneg (hw n) (div_nonneg (sq_nonneg _) (hS₀ _ _))
    have h₅ : ∑ n, w n*p n ≤ Q := by
      rcases h₄.eq_or_lt with h|h
      · rw [← h]; exact hQ₀
      · rw [sq] at h₃; exact le_of_mul_le_mul_right h₃ h
    calc ∑ n, w n*sSup (A n) ≤ ∑ n, (w n*p n+w n*(ε/(1+∑ n, w n))) := by
          refine sum_le_sum fun n _ => ?_
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by have := hg n; simp only [p]; linarith) (hw n)
      _ = ∑ n, w n*p n+(∑ n, w n)*(ε/(1+∑ n, w n)) := by rw [sum_add_distrib,sum_mul]
      _ ≤ Q+ε := by
          refine add_le_add h₅ ?_
          rw [mul_div_assoc',div_le_iff₀ (by positivity)]; nlinarith
  · intro n g
    rcases (hS₀ n g).eq_or_lt with h|h
    · have := hB n g; rw [← h,mul_zero] at this ⊢; exact this
    · exact (div_le_iff₀ h).mp (hq n g)

section
attribute [local irreducible] pathAt markLaw rowZ rowZ₀

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ}

theorem order_marks_rowZ (h : PairWindow d k N v κ τ l R u) (n : ℕ) (e : PPos d k ≃ Fin N)
    (c : ℝ) : (∫ x, c*rowZ (rowA d k) aPos bPos R f v e (marks₁ x)
      ∂markLaw (J := slotSet d (range n)) v κ u e) =
    c*∫ x, rowZ (rowA d k) aPos bPos R f v e x ∂Measure.pi fun i : ↥(slotSet d (range n)) =>
      edgeLaw v κ u (e (aPos i)) (e (bPos i)) := by
  rw [← integral_const_mul]
  exact marks₁_mean h (J := slotSet d (range n)) e
    (K := fun x => c*rowZ (rowA d k) aPos bPos R f v e x) ((rowZ_measurable h.R0 e).const_mul c)

theorem finite_bound {l : ℝ} (H : ℕ → Finset (Fin N) → ℝ) :
    ∃ D : ℝ, ∀ (n : Fin (⌊l+l⌋₊+1)) U, |H n.val U| ≤ D :=
  ⟨∑ z : Fin (⌊l+l⌋₊+1) × Finset (Fin N), |H z.1.val z.2|,
    fun n U => single_le_sum (f := fun z : Fin (⌊l+l⌋₊+1) × Finset (Fin N) =>
      |H z.1.val z.2|) (fun _ _ => abs_nonneg _) (mem_univ (n,U))⟩

/-- `E[H(L,A)Z]` as a mean over the counts. -/
theorem start_read (h : PairWindow d k N v κ τ l R u) (H : ℕ → Finset (Fin N) → ℝ) :
    (∫ ω, H ω.1.1.1.val (stateA ω.1 0)*trialZ R f v ω ∂trialLaw d k v κ l u) =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*av fun e : PPos d k ≃ Fin N =>
        H n.val ((rowA d k).map e.toEmbedding)*∫ x, rowZ (rowA d k) aPos bPos R f v e x
          ∂Measure.pi fun i : ↥(slotSet d (range n.val)) => edgeLaw v κ u (e (aPos i)) (e (bPos i)) := by
  have := h.probState
  have := h.prob
  obtain ⟨D,hD⟩ := finite_bound (l := l) H
  have b₁ (ω : Trial d k N l) := trialZ_le (f := f) h.R0 h.hv h.τ0.le ω
  have mH : Measurable fun ω : Trial d k N l => H ω.1.1.1.val (stateA ω.1 0) :=
    (measurable_of_countable fun z : Fin (⌊l+l⌋₊+1) × Finset (Fin N) =>
      H z.1.val z.2).comp (((state_measurable (F := fun x : PState d k N l => x.1.1) fun r => by
        change Measurable fun _ => r.1
        exact measurable_const).comp measurable_fst).prodMk
          (stateA_measurable measurable_fst measurable_const))
  rw [trial_integral h (F := fun ω => H ω.1.1.1.val (stateA ω.1 0)*trialZ R f v ω)
    (mH.mul (trialZ_measurable h.R0)) fun ω => abs_mul_le_mul (hD _ _) (b₁ ω)]
  let F (x : PState d k N l) : ℝ := H x.1.1.val ((rowA d k).map x.1.2.toEmbedding)*
    rowZ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2)
  have hF (x) : |F x| ≤ D*(R+N*τ) := abs_mul_le_mul (hD _ _) (rowZ_le h.R0 h.hv h.τ0.le _ _)
  have mF : Measurable F := state_measurable fun r => by
    have m₁ : Measurable (marks₁ (J := slotSet d (range r.1.val))) := marks₁_measurable
    exact (Measurable.comp (g := rowZ (rowA d k) aPos bPos R f v r.2)
      (rowZ_measurable h.R0 r.2) m₁).const_mul (H r.1.val ((rowA d k).map r.2.toEmbedding))
  have e₁ : ∀ᵐ x : PState d k N l ∂continuousResetMergeLaw v κ l u,
      (∫ θ, H x.1.1.val (stateA x 0)*trialZ R f v (x,θ) ∂coinLaw.prod coinLaw) = F x := by
    filter_upwards [state_good (d := d) (k := k) (l := l) h.κ0.le h.u0.le h.hv h.clip] with x hx
    have : stateA x 0 = (rowA d k).map x.1.2.toEmbedding :=
      pathAt_zero fun i => (hx i).1.pos₂ h.u0.le
    rw [integral_const_mul,trialZ_mean,this]; rfl
  rw [integral_congr_ae e₁,state_integral h.l0 h.κ0.le h.u0.le h.hv h.clip mF hF]
  exact sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e =>
    order_marks_rowZ h n.val e (H n.val ((rowA d k).map e.toEmbedding)))

theorem start_mean (h : PairWindow d k N v κ τ l R u) (H : ℕ → Finset (Fin N) → ℝ) :
    (∫ ω, H ω.1.1.1.val (stateA ω.1 0) ∂trialLaw d k v κ l u) =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*av fun e : PPos d k ≃ Fin N =>
        H n.val ((rowA d k).map e.toEmbedding) := by
  have := h.probState
  have := h.prob
  obtain ⟨D,hD⟩ := finite_bound (l := l) H
  have mH : Measurable fun ω : Trial d k N l => H ω.1.1.1.val (stateA ω.1 0) :=
    (measurable_of_countable fun z : Fin (⌊l+l⌋₊+1) × Finset (Fin N) =>
      H z.1.val z.2).comp (((state_measurable (F := fun x : PState d k N l => x.1.1) fun r => by
        change Measurable fun _ => r.1
        exact measurable_const).comp measurable_fst).prodMk
          (stateA_measurable measurable_fst measurable_const))
  rw [trial_integral h (F := fun ω => H ω.1.1.1.val (stateA ω.1 0)) mH fun ω => hD _ _]
  simp only [integral_const,probReal_univ,one_smul]
  let F (x : PState d k N l) : ℝ := H x.1.1.val ((rowA d k).map x.1.2.toEmbedding)
  have mF : Measurable F := state_measurable fun r => by
    change Measurable fun _ => H r.1.val ((rowA d k).map r.2.toEmbedding)
    exact measurable_const
  have e₁ : ∀ᵐ x : PState d k N l ∂continuousResetMergeLaw v κ l u, H x.1.1.val (stateA x 0) = F x := by
    filter_upwards [state_good (d := d) (k := k) (l := l) h.κ0.le h.u0.le h.hv h.clip] with x hx
    have : stateA x 0 = (rowA d k).map x.1.2.toEmbedding :=
      pathAt_zero fun i => (hx i).1.pos₂ h.u0.le
    rw [this]
  rw [integral_congr_ae e₁,state_integral h.l0 h.κ0.le h.u0.le h.hv h.clip mF fun x => hD _ _]
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e => ?_)
  have := markLaw_probability (k := k) (J := slotSet d (range n.val)) h.κ0.le h.u0.le h.hv h.clip e
  change (∫ _, H n.val ((rowA d k).map e.toEmbedding)
    ∂markLaw (J := slotSet d (range n.val)) v κ u e) = _
  rw [integral_const,probReal_univ,one_smul]

theorem row_affine {e : PPos d k ≃ Fin N} (hd : 0 < d) (hN : 0 < N) (g : Fin N → ℝ) :
    ∑ x ∈ (rowA d k).map e.toEmbedding, g x = d*((∑ x, g x)/N)+
      ∑ x ∈ (rowA d k).map e.toEmbedding, (g x-(∑ x, g x)/N) := by
  rw [sum_sub_distrib,sum_const,card_map,card_rowA,nsmul_eq_mul]; ring

/-- (16.3) jointly with the count implies `LinearCounts`. -/
theorem linear_counts (h : PairWindow d k N v κ τ l R u) {Q : ℝ} (hQ₀ : 0 ≤ Q)
    (hQ : ∀ (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ), (∀ n, ∑ x, g n x = 0) →
      (∫ ω, affine a g ω.1.1.1.val (stateA ω.1 0)*trialZ R f v ω ∂trialLaw d k v κ l u)^2 ≤
        Q*∫ ω, (affine a g ω.1.1.1.val (stateA ω.1 0))^2 ∂trialLaw d k v κ l u) :
    LinearCounts k R f v κ l u d Q := by
  have hN : 0 < N := by have := h.d0; have := h.card; omega
  have := h.orders
  let Y (n : Fin (⌊l+l⌋₊+1)) (e : PPos d k ≃ Fin N) : ℝ := ∫ x, rowZ (rowA d k) aPos bPos R f v e x
    ∂Measure.pi fun i : ↥(slotSet d (range n.val)) => edgeLaw v κ u (e (aPos i)) (e (bPos i))
  let V (g : Fin N → ℝ) (e : PPos d k ≃ Fin N) : ℝ := ∑ x ∈ (rowA d k).map e.toEmbedding, g x
  have hV (c : ℝ) (g : Fin N → ℝ) (e) : V (c • g) e = c*V g e := by
    simp only [V,Pi.smul_apply,smul_eq_mul,mul_sum]
  obtain ⟨q,hq₀,hqQ,hq⟩ := split_bound (w := fun n : Fin (⌊l+l⌋₊+1) => resetCountMass l n)
    (fun n => reset_count_mass_nonneg l h.l0 n)
    (M := fun n g => av fun e => Y n e*V g e) (S := fun n g => av fun e => V g e^2)
    (B := fun n => av fun e => Y n e^2) (Q := Q)
    (fun n c g => by simp only [hV]; rw [← av_mul_left]; exact av_congr fun e => by ring)
    (fun n c g => by simp only [hV,mul_pow]; rw [← av_mul_left])
    (fun n g => av_nonneg fun e => sq_nonneg _) (fun n => av_nonneg fun e => sq_nonneg _)
    (fun n g => av_cauchy_sq (Y n) (V g)) hQ₀ fun g => by
      let G (n : ℕ) : Fin N → ℝ := if hn : n < ⌊l+l⌋₊+1 then g ⟨n,hn⟩ else 0
      have hG (n : Fin (⌊l+l⌋₊+1)) : G n.val = g n := by simp only [G,n.isLt,dite_true]
      have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have h₁ := hQ (fun n => d*((∑ x, G n x)/N)) (fun n x => G n x-(∑ x, G n x)/N) fun n => by
        rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp; ring
      rw [start_read h,start_mean h fun n U => (affine (fun n => d*((∑ x, G n x)/N))
        (fun n x => G n x-(∑ x, G n x)/N) n U)^2] at h₁
      have e₁ (n : Fin (⌊l+l⌋₊+1)) (e : PPos d k ≃ Fin N) :
          affine (fun n => d*((∑ x, G n x)/N)) (fun n x => G n x-(∑ x, G n x)/N) n.val
            ((rowA d k).map e.toEmbedding) = V (g n) e := by
        unfold affine
        rw [← hG n]; exact (row_affine h.d0 hN (G n.val)).symm
      simp only [e₁] at h₁
      refine Eq.trans_le ?_ h₁
      congr 1
      exact sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e => mul_comm _ _)
  exact ⟨q,hq₀,hqQ,fun n g => hq n g⟩
end
end WindowPair
