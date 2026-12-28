module

public import Joined.Tree.PoolNatRepair

@[expose] public section

open Finset LastStretch WindowCompare
open scoped BigOperators

namespace WindowTree

structure NatPoolStep (V W : Finset ℕ) (h k l : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) where
  left : Finset ℕ
  right : Finset ℕ
  targetLeft : Finset ℕ
  targetRight : Finset ℕ
  left_sub : left ⊆ V
  right_sub : right ⊆ W
  targetLeft_sub : targetLeft ⊆ V
  targetRight_sub : targetRight ⊆ W
  left_card : left.card = k
  right_card : right.card = l
  targetLeft_card : targetLeft.card = k
  targetRight_card : targetRight.card = l
  accept : F targetLeft targetRight = 0
  repair_cost : (left \ targetLeft).card + (right \ targetRight).card ≤ 1
  drop : partitionMean (V \ left) (W \ right) k l F ≤
    partitionMean V W k l F - 1/(10*(h : ℝ))

private theorem natPoolStep_flip {V W : Finset ℕ} {h k l : ℕ}
    {F : Finset ℕ → Finset ℕ → ℝ} (s : NatPoolStep W V h l k (fun A B => F B A)) :
    Nonempty (NatPoolStep V W h k l F) := by
  refine ⟨⟨s.right, s.left, s.targetRight, s.targetLeft, s.right_sub, s.left_sub,
    s.targetRight_sub, s.targetLeft_sub, s.right_card, s.left_card, s.targetRight_card,
    s.targetLeft_card, s.accept, by simpa [add_comm] using s.repair_cost, ?_⟩⟩
  unfold partitionMean
  rw [partition_average_commute (V \ s.right) (W \ s.left) k l,
    partition_average_commute V W k l F]
  exact s.drop

private theorem natPoolStep_left {V W : Finset ℕ} {h k l x : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h)
    (hk : 0 < k) (hl : 0 < l) (hx : x ∈ V)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hlink : 1/4 ≤ rejectionLinkLeft V W k l x F)
    (hdensity : partitionMean V W k l F ≤ 1/10000) : Nonempty (NatPoolStep V W h k l F) := by
  obtain ⟨A,hA,B,hB,⟨z,hz,hacc⟩,hdrop⟩ :=
    pool_delete_high_link hV hW hh hk hl hx F hF hlink hdensity
  obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hBW, hBc⟩ := mem_powersetCard.mp hB
  obtain ⟨hzU, hzA⟩ := mem_sdiff.mp hz
  have hxA : x ∉ A := fun h => notMem_erase x V (hAU h)
  have hAV := hAU.trans (erase_subset _ _)
  have hcost : ((insert x A) \ insert z A).card ≤ 1 := by
    rw [← card_singleton x]
    apply card_le_card
    intro a ha
    obtain ⟨ha, hb⟩ := mem_sdiff.mp ha
    exact mem_singleton.mpr ((mem_insert.mp ha).resolve_right
      (fun h => hb (mem_insert_of_mem h)))
  refine ⟨⟨insert x A,B,insert z A,B,insert_subset hx hAV,hBW,
    insert_subset (mem_of_mem_erase hzU) hAV,hBW,?_,hBc,?_,hBc,hacc,?_,hdrop⟩⟩
  · rw [card_insert_of_notMem hxA, hAc, Nat.sub_add_cancel hk]
  · rw [card_insert_of_notMem hzA, hAc, Nat.sub_add_cancel hk]
  · simpa using hcost

/-- A high rejection link in either part permits a deletion at cost one. -/
theorem natPoolStep_of_high {V W : Finset ℕ} {h k l : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h)
    (hk : 0 < k) (hl : 0 < l)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hlink : 1/4 < partitionMaxLink V W k l F)
    (hdensity : partitionMean V W k l F ≤ 1/10000) : Nonempty (NatPoolStep V W h k l F) := by
  have hvne : V.Nonempty := card_pos.mp (by rw [hV]; positivity)
  have hwne : W.Nonempty := card_pos.mp (by rw [hW]; positivity)
  rcases lt_max_iff.mp hlink with hv | hw
  · exact natPoolStep_left hV hW hh hk hl (partition_first_mem hvne) F hF hv.le hdensity
  · have hflip : partitionMean W V l k (fun A B => F B A) ≤ 1 / 10000 := by
      unfold partitionMean at hdensity ⊢
      rwa [partition_average_commute W V l k]
    obtain ⟨s⟩ := natPoolStep_left hW hV hh hl hk (partition_first_mem hwne)
      (fun A B => F B A) (fun A B => hF B A) hw.le hflip
    exact natPoolStep_flip s

private theorem nat_terminal_threshold :
    ∃ B : ℝ, 0 < B ∧
    ∀ (k l : ℕ), 0 < k → 0 < l →
      ∀ (F : Finset ℕ → Finset ℕ → ℝ), (∀ A B, F A B = 0 ∨ F A B = 1) →
        ∀ {h : ℕ} (_hh : 0 < h) (s : RepairState h k l F),
          partitionMean s.left s.right k l F ≤ B → partitionMaxLink s.left s.right k l F ≤ 1/4 →
            PartitionSolved s.left s.right h k l F := by
  obtain ⟨η,C,B,H,hη,hη',hB,hC,hH,hH₁,hH₂,hcut,hsmall,hsmall',hsmall'',hηa,
    hC₁,hC₂,hdensity,hlinks,_⟩ :=
    partition_parameters (3/4) (by norm_num) (by norm_num)
  refine ⟨B,hB,?_⟩
  intro k l hk hl F hF h hh s hδ hmax
  exact partition_core hk hl F hF (a := 3/4) (by norm_num) (by norm_num) hη hη' hB hC hH
    hH₁ hH₂ hcut hsmall hsmall' hsmall'' hηa hC₁ hC₂ hdensity hlinks hh s hδ (by linarith)

/-- Greedy repair of a pool with sufficiently small missing density.
All but at most floor(b/q) of the rows are accepted outright, and the
repaired rows each use one exchange. -/
theorem nat_small_density_repair (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (k l : ℕ), 0 < k → 0 < l →
        ∀ (F : Finset ℕ → Finset ℕ → ℝ), (∀ A B, F A B = 0 ∨ F A B = 1) →
          ∀ {V W : Finset ℕ} {b : ℕ}, 8 ≤ b → V.card = b*k → W.card = b*l →
            PartitionIncreasing V W (fun A B => -F A B) →
            partitionMean V W k l F ≤ κ → natPoolRepairable V W b k l (b/q) F := by
  obtain ⟨B,hB,terminal⟩ := nat_terminal_threshold
  let κ := min B (min (1/10000) (1/(20*(q : ℝ))))
  have hκ : 0 < κ := lt_min hB (lt_min (by norm_num) (by positivity))
  refine ⟨κ,hκ,?_⟩
  intro k l hk hl F hF V W b hb hV hW hshift hdensity
  have hbR : 0 < (b : ℝ) := by positivity
  have hqR : 0 < (q : ℝ) := by positivity
  have decrease (h : ℕ) (hh : 0 < h) (hhb : h ≤ b) :
      1 / (10 * (b : ℝ)) ≤ 1 / (10 * (h : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhb) (by norm_num)
  have iter (budget : ℕ) :
       ∀ {h : ℕ} (s : RepairState h k l F), budget + 4 ≤ h → h ≤ b →
        partitionMean s.left s.right k l F ≤ κ →
        partitionMean s.left s.right k l F < ((budget + 1 : ℕ) : ℝ) / (10 * b) →
        natPoolRepairable s.left s.right h k l budget F := by
    induction budget with
    | zero =>
      intro h s hh hhb hδ hbudget
      have hh₀ : 0 < h := by omega
      by_cases hmax : partitionMaxLink s.left s.right k l F ≤ 1 / 4
      · exact natPoolRepairable_of_solved (terminal k l hk hl F hF hh₀ s (hδ.trans (min_le_left _ _)) hmax)
      · obtain ⟨t⟩ := natPoolStep_of_high s.cardLeft s.cardRight hh hk hl F hF (lt_of_not_ge hmax)
          (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hnonneg : 0 ≤ partitionMean (s.left \ t.left) (s.right \ t.right) k l F :=
          partitionMean_nonneg fun A B => (hF A B).elim (fun h => by rw [h]) (fun h => by rw [h]; norm_num)
        have hstep := decrease h hh₀ hhb
        simp only [Nat.zero_add, Nat.cast_one] at hbudget
        linarith [t.drop]
    | succ budget ih =>
      intro h s hh hhb hδ hbudget
      have hh₄ : 4 ≤ h := by omega
      have hh₀ : 0 < h := by omega
      by_cases hmax : partitionMaxLink s.left s.right k l F ≤ 1 / 4
      · exact natPoolRepairable_of_solved (terminal k l hk hl F hF hh₀ s (hδ.trans (min_le_left _ _)) hmax)
      · obtain ⟨t⟩ := natPoolStep_of_high s.cardLeft s.cardRight hh₄ hk hl F hF (lt_of_not_ge hmax)
          (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
        let s' : RepairState (h - 1) k l F := ⟨s.left \ t.left, s.right \ t.right,
          by rw [card_sdiff_of_subset t.left_sub, s.cardLeft, t.left_card, Nat.sub_mul, one_mul],
          by rw [card_sdiff_of_subset t.right_sub, s.cardRight, t.right_card, Nat.sub_mul, one_mul],
          ⟨fun _ => (s.order.1 _).mono sdiff_subset, fun _ => (s.order.2 _).mono sdiff_subset⟩⟩
        have hstep := decrease h hh₀ hhb
        have hδ' : partitionMean s'.left s'.right k l F ≤ κ := by
          change partitionMean (s.left \ t.left) (s.right \ t.right) k l F ≤ κ
          linarith [t.drop, show 0 ≤ 1 / (10*(h : ℝ)) by positivity]
        have hbudget' : partitionMean s'.left s'.right k l F < ((budget + 1 : ℕ) : ℝ) / (10 * b) := by
          change partitionMean (s.left \ t.left) (s.right \ t.right) k l F < ((budget + 1 : ℕ) : ℝ) / (10 * b)
          rw [show ((budget + 1 : ℕ) : ℝ) / (10*b) =
            ((budget.succ + 1 : ℕ) : ℝ) / (10*b) - 1/(10*b) by push_cast; ring]
          linarith [t.drop]
        have hrest := ih s' (by omega) (by omega) hδ' hbudget'
        simpa only [Nat.sub_add_cancel hh₀, Nat.add_comm 1] using
          natPoolRepairable_cons t.left_sub t.right_sub t.left_card t.right_card
            t.targetLeft_sub t.targetRight_sub t.targetLeft_card t.targetRight_card
            t.accept t.repair_cost hrest
  have hroom : b/q + 4 ≤ b := by
    have hdiv : b/q ≤ b/2 := Nat.div_le_div_left hq (by decide)
    omega
  have hbudget : partitionMean V W k l F < ((b/q+1 : ℕ) : ℝ)/(10*b) := by
    have hround : b < (b/q+1) * q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_self _)
    have hbound : (1 : ℝ)/(20*q) < ((b/q+1 : ℕ) : ℝ)/(10*b) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h' : (b : ℝ) < ((b/q+1 : ℕ) : ℝ) * q := by exact_mod_cast hround
      nlinarith
    exact (hdensity.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt hbound
  exact iter (b/q) ⟨V,W,hV,hW,hshift⟩ hroom le_rfl hdensity hbudget

end WindowTree
