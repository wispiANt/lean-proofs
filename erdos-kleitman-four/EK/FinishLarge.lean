module

public import EK.FinishFinite
public import EK.LargeMarks
public import EK.LargeSigns

@[expose] public section


open Finset EMC
namespace EK
open EK.Finite EK.Finite.Box EK.GlobalSpec EK.Counting

namespace Large

private theorem cover {top low : ℚ} {b : ℝ} {vs : List Row}
    (hne : low < top) (hadj : adjacent top low vs = true)
    (hl : (low : ℝ) ≤ b) (hu : b ≤ top) :
    ∃ v ∈ vs, (v.lo : ℝ) ≤ b ∧ b ≤ v.hi := by
  induction vs generalizing low with
  | nil =>
    simp [adjacent] at hadj
    exact (hne.ne hadj).elim
  | cons v vs ih =>
    simp only [adjacent, Bool.and_eq_true, decide_eq_true_eq] at hadj
    rcases le_or_gt b (v.hi : ℝ) with h|h
    · exact ⟨v, List.mem_cons_self, hadj.1.1 ▸ hl, h⟩
    obtain ⟨w,hw,hwb⟩ := ih (Rat.cast_lt.mp (h.trans_le hu)) hadj.2 h.le
    exact ⟨w,List.mem_cons_of_mem _ hw,hwb⟩

/-- The final row extends the fourth finite interval from .020 to .030.
The square parameters are unchanged, and its value ignores both endpoints. -/
private def original (v : Row) := {v with hi := min v.hi (20/1000)}

private theorem original_mem {v : Row} (hv : v ∈ rows) : original v ∈ group5 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> simp only [group5,List.mem_cons]
  · refine Or.inl ?_
    simp only [original,row,Row.mk.injEq,true_and,and_true]
    norm_num [min_def]
  · refine Or.inr (Or.inl ?_)
    simp only [original,row,Row.mk.injEq,true_and,and_true]
    norm_num [min_def]
  · refine Or.inr (Or.inr (Or.inl ?_))
    simp only [original,row,Row.mk.injEq,true_and,and_true]
    norm_num [min_def]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simp only [original,row,Row.mk.injEq,true_and,and_true]
    norm_num [min_def]

theorem raw_nonneg {k : ℕ} (hk : 64 ≤ k) {F : Family k} (hf : NoFour F) (hs : Shifted F)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    {v : Row} (hv : v ∈ rows) (hsig : signs k (515/1000) v = true) :
    0 ≤ FinishFinite.rawValue F (515/1000) v := by
  have hr : Finite.rows k 0 = group5 := by
    simp [Finite.rows,show k ≠ 4 by omega,show k ≠ 5 by omega,
      show ¬ k ≤ 8 by omega,show ¬ k ≤ 15 by omega]
  have hg : g k 0 = 515/1000 := by
    simp [g,show k ≠ 4 by omega,show ¬ k ≤ 8 by omega,show ¬ k ≤ 15 by omega]
  have hm : original v ∈ Finite.rows k 0 := hr.symm ▸ original_mem hv
  have hh : signs k (g k 0) (original v) = true := by rw [hg]; exact hsig
  have h := FinishFinite.raw_nonneg (by omega) hf hs hy hm hh
  rw [hg] at h
  exact h

theorem pick_row {k : ℕ} (hk : 64 ≤ k) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ bmax k) :
    ∃ v ∈ rows, (v.lo:ℝ) ≤ b ∧ b ≤ v.hi := by
  have he : bmax k = 30/1000 := by
    simp [bmax,show k ≠ 4 by omega,show k ≠ 5 by omega,
      show ¬ k ≤ 8 by omega,show ¬ k ≤ 15 by omega]
  rw [he] at hu
  exact cover (by norm_num : (0:ℚ) < 30/1000) (by decide +kernel) (by simpa) hu

end Large

theorem sharp_large_of_boxes (k : ℕ) (hk : 64 ≤ k)
    (hy : ∀ F : Family k, ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    (box : ∀ v ∈ Large.rows, ∀ a b t : ℝ, (v.lo:ℝ) ≤ b → b ≤ v.hi →
      0 ≤ t → t ≤ b → (A k:ℝ)+276/100*(b-t)+345/100*t ≤ a → a ≤ 1/2+t →
      corners k (515/1000) v a b t) : Sharp k := by
  apply sharp_of_shifted (by omega)
  intro F hf he hu hs big
  have h4 : 4 ≤ k := by omega
  rcases Marks.large k hk hf hu he hs big (hy F) with H|⟨i,x,hx,hx',h0,hp,h1,h2⟩
  · exact H
  obtain ⟨ht,hb,ha,_⟩ := Cap.count h4 hf hu
  obtain ⟨v,hv,hlo,hhi⟩ := Large.pick_row hk (density_nonneg _ _)
    (Cap.improved h4 hf hu big).2.2.1
  have hsig := List.all_eq_true.mp (Large.signs_all k hk) v hv
  have hc := box v hv _ _ _ hlo hhi ht hb (Slope.large_bound hk hf hu big (hy F)) ha
  have hn := GlobalSpec.negative h4 hf hu (hy F) hsig hc hx hx'
  have hr := FinishFinite.raw_negative h4 (by norm_num : (0:ℚ) ≤ 515/1000) hsig i x hx h0 hp
    (by push_cast; exact h1) (by push_cast; exact h2) hn
  exact (not_lt_of_ge (Large.raw_nonneg hk hf hs (hy F) hv hsig) hr).elim

end EK
