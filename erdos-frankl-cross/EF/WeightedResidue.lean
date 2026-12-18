module

public import EF.WeightedCover

@[expose] public section
open Finset
noncomputable section
namespace EF.Weighted
variable {r n t u : ℕ} {q : ℝ}

abbrev D (q : ℝ) (r n t : ℕ) := best ((n-t)/r) (single q r n t)

theorem residue_weight {F : Family (n+1)} (hd : Downward F) :
    weight q F = weight q (lowRanks F r (u+1)) + weight q (highRanks F r (u+1)) +
      (q-1)*weight q (present F) := by
    have hun : lowRanks F r (u+1) ∪ highRanks F r (u+1) = absent F := by
      ext A
      have := fun h : A ∈ present F => hd.nested h
      simp only [lowRanks,highRanks,keep,mem_union,mem_filter]
      tauto
    have hint : lowRanks F r (u+1) ∩ highRanks F r (u+1) = present F := by
      ext A
      simp only [lowRanks,highRanks,keep,mem_inter,mem_union,mem_filter]
      tauto
    rw [section_weight]
    have e : weight q (lowRanks F r (u+1) ∪ highRanks F r (u+1)) +
        weight q (lowRanks F r (u+1) ∩ highRanks F r (u+1)) =
        weight q (lowRanks F r (u+1)) + weight q (highRanks F r (u+1)) :=
      sum_union_inter
    rw [hun,hint] at e
    linarith

theorem D_residue (hq : 0 < q) (ht : t ≤ n) (hr : 0 < r) (hnd : ¬r ∣ (n+1-t)) :
    D q r (n+1) t = (1+q) * D q r n t := by
  have hu : n+1-t = n-t+1 := by omega
  rw [hu] at hnd
  have eq : (n-t+1)/r = (n-t)/r := by
    apply Nat.div_eq_of_lt_le
    · exact (Nat.div_mul_le_self _ _).trans (by omega)
    · have hh := Nat.lt_mul_div_succ (n-t) hr
      rw [Nat.mul_comm] at hh
      exact lt_of_le_of_ne hh (fun he => hnd ⟨_,he.trans (Nat.mul_comm _ _)⟩)
  have en (a : ℕ) (ha : a ∈ range ((n-t)/r+1)) :
      single q r (n+1) t a = (1+q) * single q r n t a := by
    have hb := (Nat.le_div_iff_mul_le hr).mp (Nat.lt_succ_iff.mp (mem_range.mp ha))
    rw [Nat.mul_comm] at hb
    unfold single
    rw [show n+1-t-r*a = n-t-r*a+1 by omega,pow_succ',mul_assoc]
  have he : (n+1-t)/r = (n-t)/r := by rw [hu,eq]
  unfold D
  rw [he]
  obtain ⟨a,ha⟩ := exists_peak ((n-t)/r) (single q r (n+1) t)
  obtain ⟨b,hb⟩ := exists_peak ((n-t)/r) (single q r n t)
  apply le_antisymm
  · rw [← (mem_filter.mp ha).2,en a (mem_filter.mp ha).1]
    exact mul_le_mul_of_nonneg_left (below (peak_iff.mp ha).1) (by positivity)
  rw [← (mem_filter.mp hb).2,← en b (mem_filter.mp hb).1]
  exact below (peak_iff.mp hb).1

def Diagonal (q : ℝ) (r n t : ℕ) : Prop :=
  ∀ G : Family n, Downward G → Right G → UnionBound (n-t) (fun _ : Fin r => G) →
    weight q G ≤ D q r n t ∧ (weight q G = D q r n t →
      ∃ a, r*a ≤ n-t ∧ single q r n t a = D q r n t ∧
        ∃ C : PointSet n, C.card = t+r*a ∧ G = ball C a)

theorem diagonal_step (hw : 1 ≤ q) (ht : t ≤ n) (htp : 1 ≤ t) (hr : 3 ≤ r)
    (hnd : ¬r ∣ (n+1-t)) (ih : Diagonal q r n t) : Diagonal q r (n+1) t := by
  intro G hd hs hu
  have hrp : 0 < r := by omega
  have eq : n+1-t = n-t+1 := by omega
  have hq : 0 < q := by linarith
  rw [D_residue hq ht hrp hnd]
  rw [eq] at hu hnd ⊢
  obtain ⟨hl,hh,_⟩ := residue_split hd hs hrp hu hnd
  obtain ⟨hll,hel⟩ := ih _ (keep_down hd hs _) (keep_right hs (fun j => j ≤ (n-t+1)/r)) hl
  obtain ⟨hhh,heh⟩ := ih _ (keep_down hd hs _) (keep_right hs (fun j => ¬ j ≤ (n-t+1)/r)) hh
  change weight q (lowRanks G r (n-t+1)) ≤ _ at hll
  change weight q (highRanks G r (n-t+1)) ≤ _ at hhh
  have he := residue_weight (q := q) (r := r) (u := n-t) hd
  have hp : present G ⊆ lowRanks G r (n-t+1) := fun _ hx => mem_union.mpr (.inl hx)
  have w := mul_le_mul_of_nonneg_left ((mono hq hp).trans hll) (sub_nonneg.mpr hw)
  refine ⟨by linarith only [he,w,hll,hhh],?_⟩
  intro hg
  have el : weight q (lowRanks G r (n-t+1)) = D q r n t := by linarith only [he,w,hll,hhh,hg]
  have eh : weight q (highRanks G r (n-t+1)) = D q r n t := by linarith only [he,w,hll,hhh,hg]
  obtain ⟨a,ha,hval,C,hc,hL⟩ := hel el
  obtain ⟨b,_,_,B,hb,hH⟩ := heh eh
  obtain ⟨hfree,hball⟩ := residue_rigid (u := n-t+1) htp hr hd hs hc hb hL hH
  refine ⟨a,by omega,?_,liftSet C,by rw [liftSet,card_map,hc],free_ball hfree hball⟩
  unfold single at hval ⊢
  rw [show n+1-t-r*a = n-t-r*a+1 by clear * - ht ha; omega,pow_succ',mul_assoc,hval]

theorem diagonal_of_divisible (hw : 1 ≤ q) (hr : 3 ≤ r) (ht : 1 ≤ t)
    (base : ∀ m ≥ t, r ∣ (m-t) → Diagonal q r m t) (hn : t ≤ n) : Diagonal q r n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : r ∣ (n+1-t)
    · exact base _ hn h
    have le : t ≤ n := by
      by_contra! hh
      exact h (by rw [show n+1-t = 0 by omega];exact dvd_zero _)
    exact diagonal_step hw le ht hr h (ih le)
end EF.Weighted
