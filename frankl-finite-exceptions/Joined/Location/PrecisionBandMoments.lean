module

public import Joined.Location.RankVarianceBound

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The first two central rank moments are controlled by the signed
mean at the auxiliary width, its full second moment and its tail. -/
theorem precision_band_moments {a : Parameters} (b : Split a)
    (hn : 2 ≤ a.n) (hd : a.d ≤ a.n) (hm : b.m ≤ a.n) {q : ℝ} (hq : 0 ≤ q)
    (E : ℝ) (hE : 0 ≤ E)
    (htail : sprob (univ : Row a.n) a.d (fun X => q < |(prefixCount b.m X:ℝ)-b.K|) ≤ E) :
    let μ := a.p*b.m-b.K
    let V := 2*a.p*b.m+μ^2
    |∑ j ∈ rankBand ⌊q⌋₊, b.W j*(j:ℝ)| ≤ |μ|+√(E*V) ∧
    (∑ j ∈ rankBand ⌊q⌋₊, b.W j*(j:ℝ)^2) ≤ V := by
  intro μ V
  let S := rankSupport b ∪ rankBand ⌊q⌋₊
  let T := rankBand ⌊q⌋₊
  have hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S :=
    fun X hX => mem_union_left _ (rank_offset_mem_support b X hX)
  have hT : T ⊆ S := subset_union_right
  have hw (j : ℤ) (_ : j ∈ S) : 0 ≤ b.W j := by unfold Split.W; positivity
  have h₁ := (rank_signed_moments b S hS (by omega) hd hm).1
  have h₂ := rank_offset_second_moment_le b S hS hn hd hm
  have htail' : ∑ j ∈ S \ T, b.W j ≤ E := by
    have hf : S \ T = S.filter (fun j : ℤ => q < |(j:ℝ)|) := by
      ext j
      simp only [mem_sdiff,mem_filter,T,rank_cast_abs_floor hq j,not_le]
    rw [hf,rank_weight_tail b S hS q]
    exact htail
  have h := central_signed_rank_moments S T b.W (fun j : ℤ => (j:ℝ)) hT hw
  have hV : 0 ≤ ∑ j ∈ S, b.W j*(j:ℝ)^2 := sum_nonneg fun j hj =>
    mul_nonneg (hw j hj) (sq_nonneg _)
  dsimp only at h h₁
  refine ⟨h.1.trans ?_,h.2.trans h₂⟩
  rw [h₁]
  exact add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul htail' h₂ hV hE)) _

end Window.Location
