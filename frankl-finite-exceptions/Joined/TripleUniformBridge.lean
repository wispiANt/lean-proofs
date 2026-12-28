module

public import Joined.TripleMarginReads
public import Joined.TripleParentBridge

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_uniform_bridge (L T η : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (p : ℝ≥0) (N : ℝ) (_ : 0 ≤ N) (_ : N ≤ 2) (_ : (p:ℝ) ≤ T)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (_ : TrialRankTest l h A B f)
    (c : α → ℝ) (d : β → ℝ) (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (_ : ∀ x, |c x| ≤ L) (_ : ∀ y, |d y| ≤ L)
    (P R : ℝ) (_ : 1 ≤ P) (_ : 1 ≤ R) (n₁ n₂ : ℕ)
    (_ : TripleMargins (Fintype.card α) n₁ A.card C.card l h η P)
    (_ : TripleMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) η P)
    (_ : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*P^16),
    let w (x : ℝ) := N * Real.exp (-((p:ℝ)*x^2)/2)
    let Y (i) (o : TrialOrders α β) := (trialFront α (A.card+i)).map o.1.toEmbedding
    let U (i) (o : TrialOrders α β) := (trialFront β (B.card-i)).map o.2.toEmbedding
    (∑ i ∈ Icc l h, 𝔼 o : TrialOrders α β, w (trialAggregateScore c d P (A.card+i) (B.card-i) o) *
        trialSigned f i (Y i o) (U i o)) - W*R^2 ≤ tripleRow A B l h f c d P w := by
  let H := 2*(1+2*T)
  let E := 8*L*H/η + 4*(2*(2*T))*L^2 + 800*2/η^2 + 10*L*H/η
  have hh' : 0 ≤ H := by unfold H; positivity
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨E*64,by positivity,?_⟩
  intro p N hn hn' ht α β _ _ _ _ A C B D l h hl hh f hf c d hc hd hbc hbd P R hP hR n₁ n₂ ha hb hm w Y U
  obtain ⟨layout,fit⟩ := triple_margin_reads A C B D l h hl hh n₁ n₂ η P ha hb
  have hfit := (fit 0 (mem_Icc.mpr ⟨add_nonpos hl hl,add_nonneg hh hh⟩)).1
  have hbound := triple_parent_bridge p N hn A C B D l h _ _ hl hh f hf c d hc hd L hL hbc hbd
    P η P R hP hη hP hR hm n₁ n₂ hfit layout
  rw [sub_le_iff_le_add',← sub_le_iff_le_add]
  refine (le_abs_self _).trans (hbound.trans ?_)
  have hp : 0 < P := by linarith
  have hr : 0 < R := by linarith
  have hr' : R ≤ R^2 := by nlinarith
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hp.ne'),mul_assoc E]
  unfold E H
  gcongr

end Window.Pairs
