module

public import JoinScan

@[expose] public section

open Finset
noncomputable section
namespace AllColours.Bounded.Grid
variable (G : Grid)

def table : Table where
  early i j := G.cost i j / (G.q:ℝ)
  late t := G.late t / (G.q:ℝ)
  lo k := G.lo k / (G.mass:ℝ)
  hi k := G.hi k / (G.mass:ℝ)

def limit : ℝ := G.cap / (G.q:ℝ)

variable {G} {i j t k : ℕ}
lemma gap (ok : G.check) (hq : 0 < (G.q:ℝ)) (ht : t < G.n) (hit : i ≤ t) (j k : ℕ) :
    G.table.residual G.limit j t k ≤ ((G.cost k j:ℝ) - G.room i)/G.q := by
  have hd := (spec ok (hit.trans_lt ht)).2.2.2.1
  have hs : (G.late t:ℝ) ≤ G.suffix i := by exact_mod_cast suffix_le ok ht hit
  simp only [Table.residual,table,limit,room,Nat.cast_sub (by omega : G.suffix i ≤ G.cap),
    ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hq.le

def term (G : Grid) (i j t k : ℕ) :=
  excess (G.table.lo k) (G.table.hi k) i j k (G.table.residual G.limit j t k)

lemma end_le (ok : G.check) (hq : 0 < (G.q:ℝ)) (hm : 0 < (G.mass:ℝ))
    (ht : t < G.n) (hit : i ≤ t) (h : ¬ (i < k ∧ k < j)) :
    G.term i j t k ≤ G.endpoint i j k / ((G.q:ℝ)*G.mass) := by
  unfold term excess
  split
  · have hx : (G.cost k j:ℝ)-G.room i ≤ ↑(G.cost k j - G.room i) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show G.cost k j ≤ G.cost k j - G.room i + G.room i by omega)
    apply le_trans (mul_le_mul_of_nonneg_right
      ((gap ok hq ht hit j k).trans (div_le_div_of_nonneg_right hx hq.le))
      (by simp only [table]; positivity : 0 ≤ G.table.hi k))
    simp only [endpoint,Nat.cast_mul,table,div_mul_div_comm,le_refl]
  · positivity

lemma mid_le (ok : G.check) (hq : 0 < (G.q:ℝ)) (hm : 0 < (G.mass:ℝ))
    (ht : t < G.n) (hit : i ≤ t) (hj : j < G.n) (hik : i < k) (hkj : k < j) :
    G.term i j t k ≤ ((G.cost k j:ℝ)*G.hi k - G.room i*(G.lo k:ℝ)) / (G.q*(G.mass:ℝ)) := by
  have hh : (G.lo k:ℝ) ≤ G.hi k := by exact_mod_cast (spec ok (hkj.trans hj)).1
  have h := gap ok hq ht hit j k
  unfold term excess
  rw [ite_eq_left (show i < k ∧ k < j from ⟨hik,hkj⟩)]
  split
  · apply le_trans (mul_le_mul_of_nonneg_right h
      (by simp only [table]; positivity : 0 ≤ G.table.hi k))
    simp only [table,div_mul_div_comm,sub_mul]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) _) (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right h
      (by simp only [table]; positivity : 0 ≤ G.table.lo k))
    simp only [table,div_mul_div_comm,sub_mul]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) le_rfl) (by positivity)

theorem accept (ok : G.check) (hq : 0 < (G.q:ℝ)) (hm : 0 < (G.mass:ℝ))
    (M : Mesh) (hn : M.n = G.n) : G.table.Accept M G.limit := by
  unfold Table.Accept
  rw [hn]
  intro i hi j hj hij t ht hit
  have hd := (spec ok hi).2.2.2.1
  have hs := suffix_le ok ht hit
  constructor
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : G.late t ≤ G.cap)) hq.le
  change ∑ k ∈ Ico i (j+1), G.term i j t k ≤ 0
  rcases hij.eq_or_lt with e|h
  · subst j
    rw [sum_eq_sum_Ico_succ_bot (by omega),Ico_self,sum_empty,add_zero]
    have hz : G.table.residual G.limit i t i ≤ 0 := by
      apply (gap ok hq ht hit i i).trans
      apply div_nonpos_of_nonpos_of_nonneg _ hq.le
      exact sub_nonpos.mpr (Nat.cast_le.mpr (by unfold room; omega))
    simp [term,excess,not_lt.mpr hz]
  have hl := end_le ok hq hm ht hit (by omega : ¬ (i < i ∧ i < j))
  have hr := end_le ok hq hm ht hit (by omega : ¬ (i < j ∧ j < j))
  have hm' := sum_le_sum (s := Ico (i+1) j) (fun k hk =>
    mid_le ok hq hm ht hit hj (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
  rw [sum_eq_sum_Ico_succ_bot (by omega),sum_Ico_succ_top h]
  apply (add_le_add hl (add_le_add hm' hr)).trans
  rw [← sum_div,sum_sub_distrib,← mul_sum,← add_div,← add_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hsum : (∑ k ∈ Ico (i+1) j, (G.cost k j:ℝ)*G.hi k) + G.endpoint i j i +
      G.endpoint i j j ≤ (G.room i:ℝ) * ∑ k ∈ Ico (i+1) j, (G.lo k:ℝ) := by
    exact_mod_cast interior ok h hj
  linarith only [hsum]

end AllColours.Bounded.Grid
