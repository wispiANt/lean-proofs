module

public import Pilot.HobbyRice
public import Shen.Long.Halving.Cuts

@[expose] public section
noncomputable section
namespace BrualdiShen.Rice
open Finset Long.Halving
variable {d N : ℕ}

def mass (l : Fin (d+1) → ℝ) (e : Fin N) (i : Fin (d+1)) :=
  ramp e (left l i + l i) - ramp e (left l i)

def cuts (N : ℕ) (l : Fin (d+1) → ℝ) (k : Fin d) : ℝ :=
  N * (left l k.castSucc + l k.castSucc)

theorem separated {l : Fin (d+1) → ℝ} (hl : ∀ i, 0 ≤ l i)
    {a b : Fin N} {i j : Fin (d+1)} (hij : i < j)
    (ha : 0 < mass l a i) (hb : 0 < mass l b j) : Split (cuts N l) a b := by
  have h : left l i + l i ≤ left l j := by
    rw [← prefix_succ]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hx).2 hij⟩
    · exact fun x _ _ => hl x
  let k : Fin d := ⟨i.val, by omega⟩
  have hk : k.castSucc = i := rfl
  refine ⟨k, ?_, ?_⟩
  · unfold cuts
    rw [hk]
    by_contra! bad
    have hz : ramp a (left l i + l i) = 0 := by
      unfold ramp
      rw [max_eq_left (sub_nonpos.mpr bad), min_eq_right zero_le_one]
    have hn : 0 ≤ ramp a (left l i) := le_min zero_le_one (le_max_left _ _)
    exact (sub_pos.mp ha).not_ge (hz.le.trans hn)
  · unfold cuts
    rw [hk]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)) ?_
    by_contra! bad
    have hz : ramp b (left l j) = 1 := by
      unfold ramp
      rw [min_eq_left (le_max_of_le_right (le_sub_iff_add_le.mpr (by rw [add_comm]; exact bad)))]
    have hn : ramp b (left l j + l j) ≤ 1 := min_le_left _ _
    exact (sub_pos.mp hb).not_ge (hn.trans hz.ge)

theorem same_piece {l : Fin (d+1) → ℝ} (hl : ∀ i, 0 ≤ l i)
    {a b : Fin N} (hab : a ≤ b) (hs : ¬ Split (cuts N l) a b)
    {i j : Fin (d+1)} (ha : 0 < mass l a i) (hb : 0 < mass l b j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hs (separated hl h ha hb))
  · exact h
  · obtain ⟨k,hk,hu⟩ := separated hl h hb ha
    have ab : (a.val : ℝ) ≤ b.val := by exact_mod_cast (show a.val ≤ b.val from hab)
    exact False.elim (hs ⟨k, ab.trans_lt hk, hu.trans_le (add_le_add_left ab _)⟩)

/-- Surviving neighbors and ends choose the same piece, so alternating
trail signs make the two colors opposite. -/
theorem survival (L : Trails N) (ord : ∀ a ∈ L.starts, a ≤ L.last a)
    {l : Fin (d+1) → ℝ} (hl : ∀ i, 0 ≤ l i) (h1 : ∑ i, l i = 1) :
    ∃ (B : Finset (Fin N)) (p : Fin N → Fin (d+1)), B.card ≤ 2*d ∧
      (∀ e ∉ B, ∀ i, mass l e i = if i = p e then 1 else 0) ∧
      (∀ e f : Fin N, f.val = e.val + 1 → e ∉ B → f ∉ B → p e = p f) ∧
      (∀ a ∈ L.starts, a ∉ B → L.last a ∉ B → p a = p (L.last a)) := by
  have pos (e : Fin N) : ∃ i, 0 < mass l e i := by
    by_contra! bad
    have h : ∑ i, mass l e i ≤ 0 := sum_nonpos fun i _ => bad i
    unfold mass at h
    rw [edge_mass l h1] at h
    exact one_pos.not_ge h
  choose p hp using pos
  obtain ⟨B,hB,clean,wrap,adj⟩ := discard (cuts N l) L
  refine ⟨B,p,hB,?_,?_,?_⟩
  · intro e he
    have zero (i) (hi : i ≠ p e) : mass l e i = 0 := by
      apply le_antisymm _ (fraction_nonneg l hl e i)
      apply le_of_not_gt
      intro h
      apply hi
      apply same_piece hl le_rfl _ h (hp e)
      rintro ⟨k,hk,hu⟩
      exact clean e he ⟨k,hk.le,hu⟩
    intro i
    split
    · rename_i h
      subst i
      rw [← sum_eq_single (s := univ) (p e) (fun i _ => zero i) (by simp)]
      exact edge_mass l h1 e
    · exact zero i ‹_›
  · intro e f hef he hf
    exact same_piece hl (by omega) (adj e f hef he hf) (hp e) (hp f)
  · intro a ha he _
    exact same_piece hl (ord a ha) (wrap a ha he) (hp a) (hp _)

end BrualdiShen.Rice
