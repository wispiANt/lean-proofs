module

public import Joined.TrialRowOrderLaw
public import Joined.TrialSplitDisjoint
public import Joined.TripleLayout
public import Joined.TripleProductLine
public import Joined.TripleRowTransport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_forward_path (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a b k m n n₁ n₂ : ℕ) (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η)
    (ha : TripleBand (Fintype.card α) n₁ a b (a+n) b η P)
    (hb : TripleBand (Fintype.card β) n₂ (k+n) m k m η P)
    (f : Finset α → Finset β → ℝ) (mask : Finset α → Finset β → Bool)
    (c : α → ℝ) (hc : ∑ x, c x = 0) (d : β → ℝ) (hd : ∑ y, d y = 0)
    (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hcL : ∀ x, |c x| ≤ L) (hdL : ∀ y, |d y| ≤ L)
    (hf : ∀ X U, |f X U| ≤ if mask X U then (1 : ℝ) else 0)
    (hm : (𝔼 X ∈ powersetCard (a+n) univ, 𝔼 Y ∈ powersetCard k univ,
      if mask X Y then (1 : ℝ) else 0) ≤ R^4) :
    let Z := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let H := N*(1+Z)
    let W := fun X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore c d P X U) (trialPartScore c d P Y V)
    let g := fun (_ : Finset α) (_ : Finset β) => (1:ℝ)
    |trialSized a b (k+n) m (trialContinue n f) g W - trialSized (a+n) b k m f g W| ≤
      n * (((8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2) / P^2 * R^2 + (10*L*H/η)/P^2*R)) := by
  intro Z H W g
  obtain ⟨_,hb₀,_,_,ha₁,hb₁,_,_,hα⟩ := triple_band_room _ _ _ _ _ _ _ _ ha
  obtain ⟨_,hm₀,hk,_,_,_,_,_,hβ⟩ := triple_band_room _ _ _ _ _ _ _ _ hb
  obtain ⟨_,_,_,ha₀,_,hb₂,hb₃,han,han',_⟩ := ha
  obtain ⟨_,_,_,hkn,hkn',hm₂,hm₃,_⟩ := hb
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨hs,hab,hba,hr,hout,_⟩ := hα (a+n) (b+1) a han han' hb₂ hb₃ ha₀
    obtain ⟨_,_,_,_,hout',hdim⟩ := hβ (k+n) m m hkn hkn' hm₂ hm₃ hm₂
    have hpow : R^4 ≤ (R^2)^2 := by exact le_of_eq (by ring)
    have hg (i : ℕ) : (𝔼 X ∈ powersetCard (b+1) univ, 𝔼 Y ∈ powersetCard m univ,
        g X Y ^ i) ≤ (1:ℝ)^i := by
      have hx : (powersetCard (b+1) (univ : Finset α)).Nonempty :=
        powersetCard_nonempty.mpr (by rw [card_univ]; omega)
      have hy : (powersetCard m (univ : Finset β)).Nonempty :=
        powersetCard_nonempty.mpr (by rw [card_univ]; omega)
      simp only [g,expect_const hy,expect_const hx,le_refl]
    have he := triple_private_row_transport p₁ p₂ N hN n a k b m hk hm₀ hs hab hba hr hout'
      f g mask c hc d hd L (R^2) 1 R 1 hL (sq_nonneg _) zero_le_one hR zero_le_one hcL hdL
      (fun X _ U _ => hf X U) (le_min (hm.trans hpow) hm) (hg 2) (hg 4) P hP η hη ha₁ hb₁ hdim
      (fun t => trialPartScore c d P t.1 t.2 • v) u
    simp only [trialPartScore,trialSized,LastTools.smean,trialContinue,Int.natCast_nonneg,↓reduceIte,
      Int.natAbs_natCast,W,tripleProductWeight,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Nat.cast_ofNat,mul_one] at he ⊢
    exact he

end Window.Pairs
