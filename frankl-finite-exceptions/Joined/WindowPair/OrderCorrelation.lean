module

public import Joined.WindowPair.OrderMean

@[expose] public section

/-! The two correlation bounds for uniform orders used in 17.2. -/

set_option linter.unusedSectionVars false

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators

variable {P Λ : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]

/-- `φ` depends only on the labels at the positions `T`. -/
def ReadsAt (T : Finset P) (φ : (P ≃ Λ) → ℝ) : Prop :=
  ∀ e e' : P ≃ Λ, (∀ p ∈ T, e p = e' p) → φ e = φ e'

def offEquiv {T : Finset P} (τ : Off T) : (P ≃ Λ) ≃ (P ≃ Λ) :=
  ⟨fun e => (off τ).trans e,fun e => (off τ).symm.trans e,
    fun e => by ext; simp,fun e => by ext; simp⟩

/-- The mean over the orders is the mean of the means over the positions off `T`. -/
theorem av_off (T : Finset P) (F : (P ≃ Λ) → ℝ) :
    av F = av fun e => av fun τ : Off T => F ((off τ).trans e) := by
  rw [av_comm]
  have h (τ : Off T) : av (fun e => F ((off τ).trans e)) = av F := av_equiv (offEquiv τ) F
  simp only [h,av_const]

theorem ReadsAt.off {T : Finset P} {φ : (P ≃ Λ) → ℝ} (h : ReadsAt T φ) (τ : Off T)
    (e : P ≃ Λ) : φ ((off τ).trans e) = φ e :=
  h _ _ fun p hp => by rw [Equiv.trans_apply,off_apply τ hp]

theorem av_reads {T S : Finset P} (hST : Disjoint S T) {φ : (P ≃ Λ) → ℝ} (hφ : ReadsAt T φ)
    (h : Finset Λ → ℝ) : av (fun e => φ e*h (S.map e.toEmbedding)) =
      av fun e => φ e*dis univ S.card h (T.map e.toEmbedding) := by
  rw [av_off T]
  congr 1
  funext e
  simp only [hφ.off]
  rw [av_mul_left,off_image hST]

/-- A function of the labels at `T` against a function of the set of labels at `S`. -/
theorem reads_correlation [Nonempty (P ≃ Λ)] {T S : Finset P} (hST : Disjoint S T)
    {φ : (P ≃ Λ) → ℝ} (hφ : ReadsAt T φ) (h : Finset Λ → ℝ) :
    |av fun e => φ e*h (S.map e.toEmbedding)| ≤
      Real.sqrt (av fun e => φ e^2)*Real.sqrt (ms univ T.card (dis univ S.card h)) := by
  rw [av_reads hST hφ]
  refine (av_cauchy _ _).trans_eq ?_
  rw [order_image T (fun X => dis univ S.card h X^2)]
  rfl

/-- `ψ` depends only on the labels at `W` and on the set of labels at `S`. -/
def ReadsSet (W S : Finset P) (ψ : (P ≃ Λ) → ℝ) : Prop :=
  ∀ e e' : P ≃ Λ, (∀ p ∈ W, e p = e' p) → S.map e.toEmbedding = S.map e'.toEmbedding →
    ψ e = ψ e'

theorem ReadsSet.sq {W S : Finset P} {ψ : (P ≃ Λ) → ℝ} (h : ReadsSet W S ψ) :
    ReadsSet W S fun e => ψ e^2 := fun e e' h₁ h₂ => by simp only [h e e' h₁ h₂]

/-- The mean over the positions off `W`. -/
noncomputable def offMean (W : Finset P) (ψ : (P ≃ Λ) → ℝ) (e : P ≃ Λ) : ℝ :=
  av fun τ : Off W => ψ ((off τ).trans e)

theorem offMean_reads (W : Finset P) (ψ : (P ≃ Λ) → ℝ) : ReadsAt W (offMean W ψ) := by
  classical
  intro e e' h
  -- `e' = σ.trans e` with `σ` off `W`
  let σ : Equiv.Perm P := e'.trans e.symm
  have hσ (p) (hp : p ∈ W) : σ p = p := by
    simp only [σ,Equiv.trans_apply]; rw [← h p hp]; simp
  let σ' : Off W := σ.subtypePerm fun p => by
    constructor
    · intro hp hh; exact hp (by rw [hσ p hh]; exact hh)
    · intro hp hh
      have h₁ := hσ _ hh
      exact hp ((σ.injective h₁) ▸ hh)
  have hs : off σ' = σ := by
    ext p
    by_cases hp : p ∈ W
    · rw [off_apply _ hp,hσ p hp]
    · exact Equiv.Perm.ofSubtype_apply_of_mem σ' hp
  have he : e' = σ.trans e := by ext p; simp [σ]
  unfold offMean
  rw [← av_equiv (Equiv.mulLeft σ') (fun τ : Off W => ψ ((off τ).trans e))]
  congr 1
  funext τ
  have : off (σ'*τ) = off σ'*off τ := map_mul _ _ _
  simp only [Equiv.coe_mulLeft,this,hs]
  rw [he]
  rfl

/-- Conditionally on the labels at `W`: the labels at `T` have correlation at most `√ρ`
with the set of labels at `S`. -/
theorem reads_conditional [Nonempty (P ≃ Λ)] {W T S : Finset P} (hSW : Disjoint S W)
    (hTW : Disjoint T W) (hST : Disjoint S T) (hS₀ : 0 < S.card) (hT₀ : 0 < T.card)
    {φ ψ : (P ≃ Λ) → ℝ} (hφ : ReadsAt (W ∪ T) φ) (hψ : ReadsSet W S ψ) :
    |av fun e => φ e*(ψ e-offMean W ψ e)| ≤
      Real.sqrt (disRate (Fintype.card P-W.card) T.card S.card)*
        (Real.sqrt (av fun e => φ e^2)*Real.sqrt (av fun e => ψ e^2)) := by
  set ρ := disRate (Fintype.card P-W.card) T.card S.card
  let Q := {p : P // p ∉ W}
  have hQ : Fintype.card Q = Fintype.card P-W.card := by
    rw [Fintype.card_subtype_compl]; simp
  let S' : Finset Q := S.subtype (· ∉ W)
  let T' : Finset Q := T.subtype (· ∉ W)
  have hS' : S'.map (Function.Embedding.subtype _) = S := by
    rw [subtype_map]; exact filter_true_of_mem fun p hp => disjoint_left.mp hSW hp
  have hT' : T'.map (Function.Embedding.subtype _) = T := by
    rw [subtype_map]; exact filter_true_of_mem fun p hp => disjoint_left.mp hTW hp
  have hSc : S'.card = S.card := by rw [← card_map (Function.Embedding.subtype _),hS']
  have hTc : T'.card = T.card := by rw [← card_map (Function.Embedding.subtype _),hT']
  have hd : Disjoint S' T' := by
    rw [disjoint_left]; intro p hp hq
    exact disjoint_left.mp hST (mem_subtype.mp hp) (mem_subtype.mp hq)
  have hle : T'.card+S'.card ≤ Fintype.card Q := by
    rw [add_comm,← card_union_of_disjoint hd]; exact card_le_univ _
  -- for each order
  have key (e : P ≃ Λ) : |av fun τ : Off W => φ ((off τ).trans e)*
      (ψ ((off τ).trans e)-offMean W ψ e)| ≤
        Real.sqrt ρ*(Real.sqrt (av fun τ : Off W => φ ((off τ).trans e)^2)*
          Real.sqrt (av fun τ : Off W => ψ ((off τ).trans e)^2)) := by
    -- `ψ` as a function of a set
    let good (X : Finset Q) := ∃ τ : Off W, S'.map τ.toEmbedding = X
    have : DecidablePred good := fun _ => Classical.propDecidable _
    let h (X : Finset Q) : ℝ := if hX : good X then ψ ((off hX.choose).trans e) else 0
    have hh (τ : Off W) : h (S'.map τ.toEmbedding) = ψ ((off τ).trans e) := by
      have hX : good (S'.map τ.toEmbedding) := ⟨τ,rfl⟩
      simp only [h,dite_eq_left hX]
      refine hψ _ _ (fun p hp => ?_) ?_
      · simp only [Equiv.trans_apply,off_apply _ hp]
      · have h₁ (σ : Off W) : S.map ((off σ).trans e).toEmbedding =
            (S'.map σ.toEmbedding).map ((Function.Embedding.subtype _).trans e.toEmbedding) := by
          rw [← hS']; simp only [map_map]; congr 1; ext p; simp [off]
        rw [h₁,h₁,hX.choose_spec]
    let m := offMean W ψ e
    have hm : realExpect (powersetCard S'.card univ) h = m := by
      rw [← perm_image S' h]; simp only [hh]; rfl
    let h₁ (X : Finset Q) := h X-m
    have hφ' : ReadsAt T' (fun τ : Q ≃ Q => φ ((off τ).trans e)) := by
      intro τ τ' hτ
      refine hφ _ _ fun p hp => ?_
      rcases mem_union.mp hp with hp|hp
      · simp only [Equiv.trans_apply,off_apply _ hp]
      · have hpW : p ∉ W := disjoint_left.mp hTW hp
        have h₂ := hτ ⟨p,hpW⟩ (mem_subtype.mpr hp)
        have h₃ (σ : Off W) : off σ p = σ ⟨p,hpW⟩ :=
          Equiv.Perm.ofSubtype_apply_of_mem σ hpW
        simp only [Equiv.trans_apply]
        rw [h₃,h₃,h₂]
    have hne : (powersetCard S'.card (univ : Finset Q)).Nonempty :=
      powersetCard_nonempty.mpr (card_le_univ _)
    have h₀ : ∑ X ∈ powersetCard S'.card (univ : Finset Q), h₁ X = 0 := by
      have h₂ := hm
      rw [show realExpect (powersetCard S'.card univ) h =
        (∑ X ∈ powersetCard S'.card (univ : Finset Q), h X)/
          (powersetCard S'.card (univ : Finset Q)).card from expect_eq_sum_div_card _ _,
        div_eq_iff (by exact_mod_cast hne.card_pos.ne')] at h₂
      simp only [h₁]
      rw [sum_sub_distrib,h₂,sum_const,nsmul_eq_mul]; ring
    have hc := reads_correlation (P := Q) (Λ := Q) hd hφ' h₁
    have hr := dis_centred (I := (univ : Finset Q)) (A := T'.card) (B := S'.card)
      (by rw [card_univ]; exact hle) (by rw [card_univ]; omega) (by rw [card_univ]; omega) h₀
    rw [card_univ,hQ,hTc,hSc] at hr
    rw [hTc,hSc] at hc
    have hv : ms (univ : Finset Q) S.card h₁ ≤
        av fun τ : Off W => ψ ((off τ).trans e)^2 := by
      have h₂ : ms (univ : Finset Q) S.card h₁ =
          av fun τ : Off W => (ψ ((off τ).trans e)-m)^2 := by
        rw [← hSc]
        change realExpect _ _ = _
        rw [← perm_image S' (fun X => h₁ X^2)]
        simp only [h₁,hh]
        rfl
      have h₃ : (av fun τ : Off W => (ψ ((off τ).trans e)-m)^2) =
          (av fun τ : Off W => ψ ((off τ).trans e)^2)-m^2 := by
        have : (fun τ : Off W => (ψ ((off τ).trans e)-m)^2) = fun τ : Off W =>
            (ψ ((off τ).trans e)^2-2*m*ψ ((off τ).trans e))+m^2 := by funext τ; ring
        rw [this,av_add,av_sub,av_mul_left,av_const]
        change _-2*m*m+m^2 = _
        ring
      rw [h₂,h₃]; linarith [sq_nonneg m]
    simp only [h₁,hh] at hc
    refine hc.trans ?_
    calc
      _ ≤ Real.sqrt (av fun τ : Off W => φ ((off τ).trans e)^2)*
          Real.sqrt (ρ*av fun τ : Off W => ψ ((off τ).trans e)^2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hr.trans ?_)) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hv (disRate_nonneg _ _ _)
      _ = _ := by rw [Real.sqrt_mul (disRate_nonneg _ _ _)]; ring
  have hconst (τ : Off W) (e : P ≃ Λ) : offMean W ψ ((off τ).trans e) = offMean W ψ e :=
    (offMean_reads W ψ).off τ e
  rw [av_off W]
  simp only [hconst]
  refine (av_abs _).trans ((av_mono key).trans ?_)
  rw [av_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (le_abs_self _).trans ((av_cauchy _ _).trans_eq ?_)
  simp only [Real.sq_sqrt (av_nonneg fun τ => sq_nonneg _)]
  rw [← av_off W (fun e => φ e^2),← av_off W (fun e => ψ e^2)]

end WindowPair
