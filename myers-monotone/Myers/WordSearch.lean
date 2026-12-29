module

public import Myers.WordGreedy

@[expose] public section

/-! End-to-end search coverage, assuming the k = 2 threshold bound on
distinct-letter words. The numerical certificates only bound lengths;
no information about the words or search paths is trusted. -/
namespace Myers.Word
variable {α : Type*} [LinearOrder α]

def cost (t : ℕ) (l : List α) := (stats (fun x => t.choose 2 - x) l).2
def Threshold (α : Type*) [LinearOrder α] : Prop :=
  ∀ (l : List α), l.Nodup → ∀ t, cost t l ≤ 4 * (t+1).choose 3

theorem growth (l : List α) (t : ℕ) (f : ℕ → ℕ) (hc : (stats f l).1 ≤ t.choose 2) :
    cost (t+1) l = cost t l + l.length * t := by
  induction l with
  | nil => simp [cost, stats]
  | cons x l ih =>
    simp only [stats, max_le_iff] at hc
    specialize ih hc.1
    have he : (t+1).choose 2 = t + t.choose 2 := by
      rw [Nat.choose_succ_succ t 1, Nat.choose_one_right]
    unfold cost at *
    simp only [stats, List.length_cons, Nat.add_mul, one_mul]
    rw [ih, he]
    omega

theorem split_cost (h t : ℕ) (l : List α) :
    (stats (credit h (t+1)) l).2 = (stats (credit h t) l).2 + weight h (t+1) * cost (t+1) l := by
  induction l with
  | nil => simp [cost, stats]
  | cons x l ih =>
    unfold cost at *
    simp only [stats]
    rw [ih, credit, term]
    ring

theorem total_le (ht : Threshold α) (l : List α) (hl : l.Nodup) (h t : ℕ) :
    (stats (credit h t) l).2 ≤ target h t := by
  induction t with
  | zero =>
    induction l with
    | nil => exact le_refl _
    | cons x l ih =>
      simpa [stats, credit] using ih (List.nodup_cons.mp hl).2
  | succ t ih =>
    rw [split_cost, target]
    apply Nat.add_le_add ih
    rw [mul_comm 4, mul_assoc]
    exact Nat.mul_le_mul_left _ (ht _ hl _)

/-- Testing the next supporting line at N+1 suffices for all eight nonzero
charge budgets (the witness slope is λ_(t+1)). -/
def boundOK (h t N budget : ℕ) :=
  budget + weight h t * (4 * (t+2).choose 3) ≤
    weight h t * ((N+1)*t + 4 * (t+1).choose 3)

theorem length_bound (ht : Threshold α) (l : List α) (hl : l.Nodup) (h t N budget : ℕ)
    (hb : boundOK h (t+1) N budget)
    (hc : (stats (credit h (t+1)) l).1 ≤ (t+1).choose 2)
    (hs : target h (t+1) - (stats (credit h (t+1)) l).2 < budget) :
    l.length ≤ N := by
  by_contra! hN
  have hg := ht l hl (t+1+1)
  rw [growth l _ _ hc] at hg
  have hm := Nat.mul_le_mul_left (weight h (t+1))
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (t+1) (show N+1 ≤ l.length from hN))
      (cost (t+1) l)).trans hg)
  rw [target, split_cost, mul_comm 4, mul_assoc] at hs

  unfold boundOK at hb
  rw [mul_add] at hm
  rw [mul_add (weight h (t+1)) ((N+1)*(t+1))] at hb
  have hp := total_le ht l hl h t
  norm_num only [Nat.add_assoc] at hb hm hs
  omega

theorem norm_mem (w : List α) (hw : w.Nodup) :
    norm w ∈ (List.range w.length).permutations' := by
  have hd : (norm w).Nodup := hw.map_on (by
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun h => ((rank_lt hy).mpr h).ne he.symm)
      (le_of_not_gt fun h => ((rank_lt hx).mpr h).ne he))
  have hsub : norm w ⊆ List.range w.length := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    rw [List.mem_range, rank]
    refine lt_of_le_of_ne List.countP_le_length fun he => ?_
    have h := List.countP_eq_length.mp he x hx
    simp at h
  obtain ⟨l,hl,hs⟩ := List.subperm_iff.mp (hd.subperm hsub)
  rw [List.mem_permutations', hs.eq_of_length (by simp [norm, hl.length_eq])]
  exact hl

def start (h N budget : ℕ) (K : Check) :=
  (List.range (N+1)).all fun n => (List.range n).permutations'.all fun p =>
    !(live (credit h 2) 1 (target h 2) budget 0 0 p) || K p

def search (h budget : ℕ) (N : ℕ → ℕ) : ℕ → Check → Bool
  | 0, K => start h (N 2) budget K
  | d+1, K => search h budget N d (level h (d+2) (N (d+3)) budget K)

theorem search_complete (ht : Threshold α) (h budget : ℕ) (N : ℕ → ℕ)
    (d : ℕ) (K : Check) (hb : ∀ t, 2 ≤ t → t ≤ d+2 → boundOK h t (N t) budget)
    (w : List α) (hw : w.Nodup)
    (hc : (stats (credit h (d+2)) w.reverse).1 ≤ (d+2).choose 2)
    (hs : target h (d+2) - (stats (credit h (d+2)) w.reverse).2 < budget)
    (hcheck : search h budget N d K = true) : K (norm w) = true := by
  induction d generalizing w K with
  | zero =>
    have hn := length_bound ht w.reverse (List.nodup_reverse.mpr hw) h 1 _ _ (hb 2 le_rfl le_rfl) hc hs
    rw [List.length_reverse] at hn
    rw [search, start, List.all_eq_true] at hcheck
    have ha := List.all_eq_true.mp (hcheck _ (List.mem_range.mpr (Nat.lt_succ_of_le hn))) _
      (norm_mem w hw)
    change (stats (credit h 2) w.reverse).1 ≤ 1 at hc
    simpa [live, stats_norm, hc, hs] using ha
  | succ d ih =>
    have hn := length_bound ht w.reverse (List.nodup_reverse.mpr hw) h (d+2) _ _ (hb (d+3) (by omega) le_rfl) hc hs
    rw [List.length_reverse] at hn
    obtain ⟨k,hk⟩ := exists_selected ((d+2).choose 2) _ (List.nodup_reverse.mpr hw)
    refine level_complete h (d+2) _ _ K w hw hn hc hs k hk ?_
    have ha := hk.stats _ (credit_anti h (d+2)) (fun i hi => credit_zero _ _ _ hi.le)
    rw [List.filter_reverse] at ha
    apply ih _ (fun t hl hu => hb t hl (by omega)) _ (hw.filter k) ha.1 _ hcheck
    have he := Nat.mul_le_mul_left (weight h (d+3)) (ht _ (List.nodup_reverse.mpr hw) (d+3))
    rw [target, split_cost, mul_comm 4, mul_assoc] at hs

    norm_num only [Nat.add_assoc] at he hs
    omega

def maxSize (h t : ℕ) := 2*t+2 + if (h = 4 ∨ h = 5) ∧ t = h+2 then 1 else 0

def cases5 : List (ℕ × ℕ) := [(1,1),(2,2),(3,2),(4,8),(5,14),(6,8),(7,3),(9,11)]

theorem size_cert : ∀ p ∈ cases5, ∀ t ∈ List.range (p.1 + 3), 2 ≤ t →
    boundOK p.1 t (maxSize p.1 t) p.2 := by
  unfold boundOK
  decide +kernel

theorem full_search (ht : Threshold α) (h budget : ℕ) (hcase : (h,budget) ∈ cases5)
    (K : Check) (w : List α) (hw : w.Nodup)
    (hs : target h (h+2) - (stats (credit h (h+2)) w.reverse).2 < budget)
    (k : α → Bool) (hk : Selected ((h+2).choose 2) k w.reverse)
    (hcheck : search h budget (maxSize h) h K = true) :
    K (norm (w.filter k)) = true := by
  have ha := hk.stats _ (credit_anti h (h+2)) (fun i hi => credit_zero _ _ _ hi.le)
  rw [List.filter_reverse] at ha
  exact search_complete ht h budget _ h K
    (fun t hl hu => size_cert _ hcase t (List.mem_range.mpr (Nat.lt_succ_of_le hu)) hl)
    _ (hw.filter k) ha.1 (lt_of_le_of_lt (Nat.sub_le_sub_left ha.2 _) hs) hcheck

end Myers.Word
