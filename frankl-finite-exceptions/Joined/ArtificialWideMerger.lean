module

public import Joined.FreeDesignatedCappedReference
public import Joined.WideSmallWidth

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_wide_merger (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {m N n r a b : ℕ} (A : ArtificialOrder m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R S : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap),
    (2+(A.M:ℝ)+A.L)/A.K ≤ ε →
    let Ω := GreedyOrderPair m N
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let X (x : Ω) := artificialCappedBlock A R a cap₁ x.1.1 x.2 0 0
    let Y (t : ℤ) (x : Ω) := artificialCappedBlock A S b cap₂ x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+t).toNat (((a*A.g-R.card : ℕ) : ℤ)-t).toNat
    let Z (x : Ω) := artificialCappedBlock A S b cap₂ x.1.2 x.2 0 0
    let risk (U : Ω → ℤ) := finiteEnergy univ W (fun x => (U x:ℝ)) h (1/260)
    let mean (U : Ω → ℤ) := ∑ x, W x*(U x:ℝ)
    let G (x) := X x+Y (X x) x
    let C := 130*completedMergerMeanError 2300000 h
    (∀ x, 0 ≤ W x) ∧ (∑ x, W x) = 1 ∧
    mean X + mean Z ≤ mean G + C/A.K*((risk X + risk Z)/((a+b:ℕ):ℝ)) ∧
      risk G ≤ (13/10)*(risk X+risk Z) := by
  obtain ⟨ε,hε,small⟩ := completed_merger_small_width h hhp
  refine ⟨ε,hε,?_⟩
  intro m N n r a b A hd hsep hD hσ hτ R S hfree ha hb hK hab hba hrows hLM hMK hMg
    hI hO hlarge hrg hR hS cap₁ cap₂ hwidth Ω W X Y Z risk mean G C
  have hw (x : Ω) : 0 ≤ W x :=
    (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).1 x
      (by simp)
  have hn : ∑ x, W x = 1 := by
    simpa only [W,pairedCapWeight,univ_product_univ,card_univ] using
      (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).2
  let d := ((a+b:ℕ):ℝ)
  let L := d*(2+(A.M:ℝ)+A.L)
  let T := 2300000/(d*A.K)
  have hd' : 0 < d := by unfold d; positivity
  have href : WideReference W X Z Y (A.lo a) (A.hi a) (A.lo b) (A.hi b) T :=
    artificial_capped_reference A hd hsep hD hσ hτ R S hfree ha hb hK hab hba hrows
      hLM hMK hMg hI hO hlarge hrg hR hS cap₁ cap₂
  have hfit (t : ℕ) (ht : t ≤ a+b) : 2+(A.hi t:ℝ)-A.lo t ≤ L := by
    have ht' : (t:ℝ) ≤ d := by unfold d; exact_mod_cast ht
    have h₁ : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ a+b by omega)
    unfold ArtificialOrder.hi ArtificialOrder.lo L
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) A.L),
      mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) A.M)]
  have hs := small (d*A.K) L (by positivity) (by unfold L; positivity)
    (by unfold L; rw [mul_div_mul_left _ _ hd'.ne']; exact hwidth)
  obtain ⟨hm,he⟩ := wide_energy_form W X Z Y (A.lo a) (A.hi a) (A.lo b) (A.hi b) T
    (by unfold T; positivity) hw hn (artificial_clip_ordered A a) (artificial_clip_ordered A b)
    (fun x => artificial_capped_block_bounds A R a cap₁ _ _ _ _)
    (fun x => artificial_capped_block_bounds A S b cap₂ _ _ _ _)
    (fun i x => artificial_capped_block_bounds A S b cap₂ _ _ _ _) href h L
    (hfit a (by omega)) (hfit b (by omega)) hh hhp hs
  refine ⟨hw,hn,hm.trans_eq ?_,he⟩
  change mean G + 130*completedMergerMeanError T h*(risk X+risk Z) =
    mean G + C/A.K*((risk X+risk Z)/d)
  unfold T C completedMergerMeanError
  ring

end Window.Pairs
