module

public import Myers.WordSearch
public import Myers.Two

@[expose] public section

/-! Bridge from the k=2 theorem on permutations to the word search on
arbitrary totally ordered alphabets. Letters are read in reverse order. -/
namespace Myers.Word
open Finset
variable {α : Type*} [LinearOrder α] {n : ℕ}

private def Down (l : List (Fin n)) :=
  l.Pairwise (· > ·) ∧ ∀ i ∈ l, ∀ j, j < i → j ∈ l

private theorem down_tail {l : List (Fin n)} {i : Fin n} (h : Down (i::l)) :
    Down l ∧ (∀ j, j ∈ l ↔ j < i) ∧ i ∉ l := by
  obtain ⟨hp,hc⟩ := h
  obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hp
  have hm (j) : j ∈ l ↔ j < i := by
    refine ⟨ha j, fun hj => ?_⟩
    exact (List.mem_cons.mp (hc i (by simp) j hj)).resolve_left hj.ne
  exact ⟨⟨hb, fun x hx y hy => (hm y).mpr (hy.trans (ha x hx))⟩, hm, by simp [hm]⟩

variable (u : Fin n → α) (π : Equiv.Perm (Fin n))
    (hu : ∀ i j, u i < u j ↔ π i < π j)
include hu

private theorem mid (i v : Fin n) (l : List (Fin n)) (h : Down (i::l)) :
    contribution (u v) (u i) (l.map u) =
      if π i < π v then deg (Red π) univ i else deg (Blue π) univ i := by
  obtain ⟨hl,hm,_⟩ := down_tail h
  have hd : l.Nodup := hl.1.imp fun h => ne_of_gt h
  simp only [contribution, hu, List.countP_map, deg]
  simp only [List.countP_eq_length_filter]
  split
  · rw [← List.toFinset_card_of_nodup (hd.filter _)]
    congr 1
    ext j
    simp [hm, hu, Red]
  · rw [← List.toFinset_card_of_nodup (hd.filter _)]
    congr 1
    ext j
    simp [hm, hu, Blue]

private theorem sum_mid (v : Fin n) (l : List (Fin n)) (h : Down l) :
    triples (u v) (l.map u) =
      ∑ i ∈ l.toFinset, if π i < π v then deg (Red π) univ i else deg (Blue π) univ i := by
  induction l with
  | nil => simp [triples]
  | cons i l ih =>
    obtain ⟨hl,_,hn⟩ := down_tail h
    rw [List.map_cons, triples, ih hl, mid u π hu i v l h, List.toFinset_cons,
      sum_insert (by simpa using hn), add_comm]

private theorem endpoint (v : Fin n) (l : List (Fin n)) (h : Down (v::l)) :
    triples (u v) (l.map u) =
      ch (Red π) 2 univ v + ch (Blue π) 2 univ v := by
  obtain ⟨hl,hm,_⟩ := down_tail h
  have he : l.toFinset = univ.filter (· < v) := by ext i; simp [hm]
  rw [sum_mid u π hu v l hl, he, ch]
  conv_rhs => rhs; rw [ch]
  simp only [sum_filter, ch_one, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i < v
  · rcases lt_or_gt_of_ne (π.injective.ne hi.ne) with hp | hp
    · simp [Red, Blue, hi, hp, hp.not_gt]
    · simp [Red, Blue, hi, hp, hp.not_gt]
  · simp [Red, Blue, hi]

private theorem stats_eq (f : ℕ → ℕ) (l : List (Fin n)) (h : Down l) :
    (stats f (l.map u)).2 = ∑ v ∈ l.toFinset, f (ch (Red π) 2 univ v + ch (Blue π) 2 univ v) := by
  induction l with
  | nil => simp [stats]
  | cons v l ih =>
    obtain ⟨hl,_,hn⟩ := down_tail h
    rw [List.map_cons, stats, List.toFinset_cons, sum_insert (by simpa using hn)]
    dsimp only
    rw [ih hl, endpoint u π hu v l h, add_comm]

theorem stats_perm (f : ℕ → ℕ) :
    (stats f ((List.finRange n).map u).reverse).2 =
      ∑ v, f (ch (Red π) 2 univ v + ch (Blue π) 2 univ v) := by
  have h : Down (List.finRange n).reverse :=
    ⟨(List.pairwise_lt_finRange n).reverse, fun _ _ _ _ => by simp⟩
  rw [← List.map_reverse, stats_eq u π hu f _ h,
      show (List.finRange n).reverse.toFinset = univ by ext; simp]

omit hu

theorem word_perm (l : List α) (hl : l.Nodup) :
    ∃ π : Equiv.Perm (Fin l.length), ∀ i j, l.get i < l.get j ↔ π i < π j := by
  have hr (i : Fin l.length) : rank l (l.get i) < l.length := by
    refine lt_of_le_of_ne List.countP_le_length fun he => ?_
    have h := List.countP_eq_length.mp he _ (List.get_mem l i)
    simp at h
  let g := fun i => (⟨_,hr i⟩ : Fin l.length)
  have hg (i j) : g i < g j ↔ l.get i < l.get j := rank_lt (List.get_mem l i)
  have hi : Function.Injective g := by
    intro i j e
    apply hl.injective_get
    exact le_antisymm (le_of_not_gt fun h => ((hg j i).mpr h).ne e.symm)
      (le_of_not_gt fun h => ((hg i j).mpr h).ne e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), fun i j => (hg i j).symm⟩

theorem threshold : Threshold α := by
  intro l hl t
  obtain ⟨π,hπ⟩ := word_perm l.reverse (List.nodup_reverse.mpr hl)
  have he := stats_perm l.reverse.get π hπ (fun x => t.choose 2 - x)
  rw [List.map_get_finRange, List.reverse_reverse] at he
  unfold cost
  rw [he]
  by_cases ht : 2 ≤ t
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
    have h := thresh _ _ (lower_two.lines (by decide) π) univ r
    rw [show t = r+2 by omega, show r+2+1 = r+3 by omega]
    simpa only [R, w_choose, show 2^2 = 4 by decide] using h
  · simp [Nat.choose_eq_zero_of_lt (show t < 2 by omega)]

/-- A successful executable search proves K for the relative
order of every greedily selected top-level word from a low-slack input. -/
theorem coverage (h budget : ℕ) (hcase : (h,budget) ∈ cases5)
    (K : Check) (hcheck : search h budget (maxSize h) h K = true)
    (w : List α) (hw : w.Nodup)
    (hs : target h (h+2) - (stats (credit h (h+2)) w.reverse).2 < budget)
    (k : α → Bool) (hk : Selected ((h+2).choose 2) k w.reverse) :
    K (norm (w.filter k)) = true :=
  full_search threshold h budget hcase K w hw hs k hk hcheck

end Myers.Word
