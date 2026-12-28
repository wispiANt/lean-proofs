module

public import Joined.WindowHomogeneous.TreeState

@[expose] public section

/-! The gains of the nodes added over the tree, per row. -/

namespace WindowHomogeneous
noncomputable section

/-- The number of pairs of single rows below a node of `n` rows is at least this. -/
def pairShare (n : ℕ) : ℝ := if n = 1 then 0 else if n = 2 then 1 else n/3

/-- **The count of 18.9**: each step adds `D`, each pair of single rows adds `u` more and each
first group of `n` rows adds `nω` more. -/
theorem total_lower {f : ℕ → ℝ} {x D u ω : ℝ} {q B : ℕ} (hq : 8 ≤ q) (hu : 0 ≤ u)
    (h₂ : D+u ≤ f 2) (h : ∀ n, 2 ≤ n → n ≤ B → Admissible q n → n ≠ q → n ≠ q+1 → D ≤ f n)
    (h₁ : ∀ n, n = q ∨ n = q+1 → n ≤ B → D+n*ω ≤ f n) (n : ℕ) (hn : Admissible q n)
    (hB : n ≤ B) :
    n*x+(n-1)*D+pairShare n*u+(if n < q then 0 else n*ω) ≤ total f x n := by
  revert hB
  refine halving_induction (q := q) (by omega) (P := fun n => n ≤ B →
    n*x+(n-1)*D+pairShare n*u+(if n < q then 0 else n*ω) ≤ total f x n) ?_ ?_ n hn
  · intro _
    rw [total_one,if_pos (by omega)]
    simp [pairShare]
  · intro m hm ha hau hal k₁ k₂ hmB
    obtain ⟨p₁,p₂,p₃,p₄⟩ := halves_lt hm
    have hab := halves_add m
    have hnear := halves_near m
    have e₁ := k₁ (by omega)
    have e₂ := k₂ (by omega)
    have hR : ((upHalf m:ℕ):ℝ)+(loHalf m:ℕ) = m := by exact_mod_cast hab
    rw [total_step _ _ hm]
    -- the pairs
    have hshare : pairShare m*u ≤ pairShare (upHalf m)*u+pairShare (loHalf m)*u+
        (if m = 2 then u else 0) := by
      by_cases m2 : m = 2
      · subst m2
        norm_num [pairShare,upHalf,loHalf]
      by_cases m3 : m = 3
      · subst m3
        norm_num [pairShare,upHalf,loHalf]
      by_cases m4 : m = 4
      · subst m4
        norm_num [pairShare,upHalf,loHalf]
        nlinarith
      by_cases m5 : m = 5
      · subst m5
        norm_num [pairShare,upHalf,loHalf]
        nlinarith
      have hl : 3 ≤ loHalf m := by unfold loHalf; omega
      unfold pairShare
      rw [if_neg (by omega),if_neg m2,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg m2,← hR]
      linarith
    by_cases hfirst : m = q ∨ m = q+1
    · have hu' : upHalf m < q := by unfold upHalf; omega
      have hl' : loHalf m < q := by unfold loHalf; omega
      have e₃ := h₁ m hfirst hmB
      rw [if_pos hu'] at e₁; rw [if_pos hl'] at e₂
      rw [if_neg (by omega)]
      rw [if_neg (by omega)] at hshare
      have : (m:ℝ)*x = upHalf m*x+loHalf m*x := by rw [← hR]; ring
      have : ((m:ℝ)-1)*D = (upHalf m-1)*D+(loHalf m-1)*D+D := by rw [← hR]; ring
      linarith
    · have hcount : (if m < q then 0 else (m:ℝ)*ω) = (if upHalf m < q then 0 else upHalf m*ω)+
          (if loHalf m < q then 0 else loHalf m*ω) := by
        by_cases hmq : m < q
        · rw [if_pos hmq,if_pos (by omega),if_pos (by omega),add_zero]
        · have hh : q ≤ upHalf m ∧ q ≤ loHalf m := by
            rcases ha with ha | ⟨j,hj⟩
            · omega
            · cases j with
              | zero => unfold Level at hj; simp at hj; omega
              | succ j => exact ⟨hj.halves.1.le,hj.halves.2.le⟩
          rw [if_neg hmq,if_neg (by omega),if_neg (by omega),← hR]; ring
      have e₃ : D+(if m = 2 then u else 0) ≤ f m := by
        by_cases m2 : m = 2
        · subst m2; rw [if_pos rfl]; exact h₂
        · rw [if_neg m2,add_zero]
          exact h m hm hmB ha (fun h => hfirst (Or.inl h)) fun h => hfirst (Or.inr h)
      rw [hcount]
      have : (m:ℝ)*x = upHalf m*x+loHalf m*x := by rw [← hR]; ring
      have : ((m:ℝ)-1)*D = (upHalf m-1)*D+(loHalf m-1)*D+D := by rw [← hR]; ring
      linarith

end
end WindowHomogeneous
