module

public import PachTardos.PrefixOpt

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma fair_rise (hp : capped p) (ht : 2 ≤ t) (hb : t+2*(k+1) ≤ b.val+1)
    (h1 : odds p b = 1) : G p t k < G p t (k+1) := by
  let x : Fin n := ⟨t+2*k,by omega⟩
  let y : Fin n := ⟨t+2*k+1,by omega⟩
  have hh (j : Fin n) (hj : j.val ≤ b.val) : odds p j = 1 :=
    le_antisymm ((odds_order hp hj).trans h1.le) (odds_unit hp j)
  rw [← sub_pos,G_change (a := x) (b := y) hp rfl rfl,
    hh x (by dsimp [x];omega),hh y (by dsimp [y];omega),one_mul,one_mul]
  refine mul_pos (factor_pos hp _) (sub_pos.mpr (rank_gt
    (fun i _ => odds_unit hp i) (h := 1) ?_ ?_))
  · intro i hi
    exact (hh i (by have := first_mem.mp hi;omega)).le
  rw [first_card (by omega)]
  omega

lemma Classifies.odd (hp : capped p) (ht : 2 ≤ t) (hn : m+1 ≤ n)
    (hm : m = t+2*k) (ih : Classifies p t m) : Classifies p t (m+1) := by
  intro X h
  let j : Fin n := ⟨m,hn⟩
  have he : first n (m+1) = insert j (first n m) := first_step j
  have hj : j ∉ first n m := by simp [j]
  apply ih.free hp (by omega) (b := j) rfl h
  rw [he,show m+1-t = 2*k+1 by omega] at h
  obtain ⟨D,hs,hd,hv,hh⟩ := h.odd hp hj (fun _ hi => Fin.lt_def.mpr (first_mem.mp hi))
  apply hh
  intro h1 E e
  have hr : Ready p (first n m) (m-t) D := by
    rw [show m-t = 2*k by omega]
    exact ⟨h.previous hp hj hs hv,hd⟩
  obtain ⟨s,hsl,heq⟩ := ih D hr
  have hsk : s = k := by
    by_contra hn'
    have hle := hr.lower hp (by omega : m ≤ n) (show t+2*(s+1) ≤ m by omega)
    rw [heq,cylinder_score hp (first_sub hsl),← cut_mass hp] at hle
    exact (fair_rise hp ht (k := s) (by dsimp [j];omega) h1).not_ge hle
  rw [heq,hsk,← hm,Height.cylinder_self] at e
  exact (Height.cap_iff.mp e).2

lemma Classifies.even (hp : capped p) (ht : 2 ≤ t) (hn : m+2 ≤ n)
    (hm : m = t+2*k) (ih : Classifies p t (m+1)) : Classifies p t (m+2) := by
  intro X hx
  let i : Fin n := ⟨m,by omega⟩
  let j : Fin n := ⟨m+1,hn⟩
  have hi : i ∉ first n m := by simp [i]
  have hj : j ∉ insert i (first n m) := by simp [i,j]
  have he : first n (m+2) = insert j (insert i (first n m)) := first_two rfl rfl
  have he' : first n (m+1) = insert i (first n m) := first_step i
  have h := hx
  rw [he,show m+2-t = 2*(k+1) by omega] at h
  have hlt : ∀ x ∈ insert i (first n m), x < j := by
    rw [← he']
    exact fun _ e => Fin.lt_def.mpr (first_mem.mp e)
  obtain ⟨D,hs,hv,hh⟩ := h.even hp hi hj hlt (fun _ e => Fin.lt_def.mpr (first_mem.mp e))
    (by rw [first_card (by omega)];omega)
  rw [← he'] at hs
  rw [← he,← he',hm,show t+2*k+2 = t+2*(k+1) by omega] at hv hh
  rw [← show m+1-t = 2*k+1 by omega] at hs
  obtain ⟨s,hsl,hD⟩ := ih.bound hp (by omega : m+1 ≤ n) hs
  have h0 := hx.lower hp hn (show t+2*s ≤ m+2 by omega)
  have h1 := hx.lower hp hn (show t+2*(k+1) ≤ m+2 by omega)
  rw [hm,show t+2*k+2 = t+2*(k+1) by omega] at h0 h1
  rw [hm] at hD
  have eq := le_antisymm hv (by
    change score p _ D + max 0 (G p t (k+1) - G p t k) ≤ _
    rcases le_total (G p t (k+1)) (G p t k) with hl | hl
    · rw [max_eq_left (sub_nonpos.mpr hl),add_zero]
      exact hD.trans h0
    rw [max_eq_right (sub_nonneg.mpr hl)]
    have h2 := (G_earlier hp ht (by omega) hl (show s ≤ k by omega)).1
    linarith only [h1,hD,h2])
  rcases hh eq with hc | hf
  · refine ⟨k+1,by omega,?_⟩
    rwa [show m+2 = t+2*(k+1) by omega,Height.cylinder_self]
  exact ih.free hp (by omega) (b := j) rfl hx hf

theorem classify (hp : capped p) (ht : 2 ≤ t) (hm : t ≤ m) (hn : m ≤ n) :
    Classifies p t m := by
  induction m,hm using Nat.le_induction with
  | base =>
    intro X hx
    rw [Nat.sub_self] at hx
    refine ⟨0,by simp,?_⟩
    simp only [mul_zero,add_zero,Height.cylinder_self]
    have hs : X ⊆ Height.cap (first n t) 0 := by
      intro E e
      have h := hx.budget E e E e
      rw [union_idempotent] at h
      exact Height.cap_iff.mpr ⟨mem_powerset.mp (hx.ground e),h⟩
    have hh := hx.max (Height.cap (first n t) 0) ⟨filter_subset _ _,Height.cap_pair (by simp)⟩
    by_contra e
    obtain ⟨E,he,hn⟩ := not_subset.mp (show ¬ Height.cap (first n t) 0 ⊆ X from
      fun h => e (Subset.antisymm hs h))
    have hp1 (E) := wt_pos (fun i _ => odds_unit hp i) (subset_univ E)
    have hle : weight (odds p) (insert E X) ≤ weight (odds p) (Height.cap (first n t) 0) :=
      sum_le_sum_of_subset_of_nonneg (insert_subset he hs) (fun F _ _ => (hp1 F).le)
    have hv := hle.trans hh
    unfold weight at hv
    rw [sum_insert hn] at hv
    linarith [hp1 E]
  | succ m hm ih =>
    specialize ih (by omega)
    by_cases he : (m-t)%2 = 0
    · exact ih.odd hp ht hn (k := (m-t)/2) (by omega)
    have hh : m = t+2*((m-t)/2)+1 := by omega
    rw [hh] at ih hn ⊢
    exact ih.even hp ht hn rfl
end PT
