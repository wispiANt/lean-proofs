module

public import Gram.A
public import Gram.Six

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace Six

theorem ratio : ‖Gram.distinct A 6‖ / ‖Gram.iid A 6‖ =
    (39682070667293543778078255335636665771941 : ℝ) /
      39678884713885993857129435422429775520000 := by
  rw [distinct_norm, iid_norm]
  norm_num [distinctDiag, iidDiag, vec]

end Six

namespace Gram

theorem six_sup : 1 + (80 : ℝ)/1000000 < C 6 6 := by
  have h : ‖distinct Six.A 6‖ / ‖iid Six.A 6‖ ≤ C 6 6 :=
    le_csSup ⟨_,upper (by decide : 2 ≤ 6) le_rfl⟩
      (show _ ∈ ratios 6 6 from ⟨16,Six.A,Six.psd,rfl⟩)
  rw [Six.ratio] at h
  exact lt_of_lt_of_le (by norm_num) h

/-- Excluding the zero input family leaves the same supremum. -/
theorem nonzero_sup {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    C m n = sSup {x : ℝ | ∃ d, ∃ X : Fin n → Mat d, X ≠ 0 ∧
      (∀ i, (X i).PosSemidef) ∧ x = ‖distinct X m‖ / ‖iid X m‖} := by
  let S := {x : ℝ | ∃ d, ∃ X : Fin n → Mat d, X ≠ 0 ∧
    (∀ i, (X i).PosSemidef) ∧ x = ‖distinct X m‖ / ‖iid X m‖}
  have sub : S ⊆ ratios m n := by
    rintro x ⟨d,X,_,ha,h⟩
    exact ⟨d,X,ha,h⟩
  have zero (d : ℕ) : iid (0 : Fin n → Mat d) m = 0 := by
    cases m with
    | zero => omega
    | succ k => simp [iid,gramSum]
  have one : 1 ∈ S := by
    obtain ⟨d,X,ha,h⟩ := one_mem hm hn
    refine ⟨d,X,?_,ha,h⟩
    rintro rfl
    simp [zero] at h
  have hb : BddAbove S := BddAbove.mono sub ⟨_,upper hm hn⟩
  apply le_antisymm
  · apply csSup_le (show (ratios m n).Nonempty from ⟨1,one_mem hm hn⟩)
    rintro x ⟨d,X,ha,h⟩
    by_cases e : X = 0
    · subst X
      simp [zero] at h
      exact h.le.trans (zero_le_one.trans (le_csSup hb one))
    exact le_csSup hb ⟨d,X,e,ha,h⟩
  · exact csSup_le ⟨1,one⟩ fun _ hx => le_csSup ⟨_,upper hm hn⟩ (sub hx)

lemma delta_eq {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    delta m n = 1 - (C m n - 1) / (1/q m n - 1) := by
  obtain ⟨h0,h1⟩ := q_range hm hn
  have hp : 0 < 1-q m n := sub_pos.mpr h1
  rw [delta, div_sub_one h0.ne']
  field_simp
  ring

/-- The two estimates hold simultaneously with an absolute constant. -/
theorem estimates : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    (0 ≤ 1 - (C m n - 1) / (1/q m n - 1) ∧
      1 - (C m n - 1) / (1/q m n - 1) ≤ K * ((√n)⁻¹ + (m:ℝ)/n)) ∧
    (0 ≤ -log (q m n * C m n) ∧ -log (q m n * C m n) ≤
      K * min ((n:ℝ)^(1/3 : ℝ)) (√((n:ℝ)/(n-m+1 : ℕ)))) := by
  obtain ⟨a,ha,ea⟩ := A
  obtain ⟨b,hb,eb⟩ := B
  refine ⟨max a b, by positivity, ?_⟩
  intro m n hm hn
  rw [← delta_eq hm hn]
  obtain ⟨la,ua⟩ := ea m n hm hn
  obtain ⟨lb,ub⟩ := eb m n hm hn
  exact ⟨⟨la,ua.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩,
    lb,ub.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (rate_one hm hn)))⟩
end Gram
