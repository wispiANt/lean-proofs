module

public import Joined.Location.AuxiliaryNormal
public import Joined.Window.Ranks

@[expose] public section

namespace Window.Location

open Finset

/-- Adjacent prefix cutoffs differ by exactly a single offset atom, even
outside the support. -/
theorem offset_atom_cdf_difference {a : Parameters} (b : Split a) (j : ℤ) :
    b.W j =
      density (slice a.n a.d) (fun X => (prefixCount b.m X:ℝ) ≤ (b.K:ℝ)+j)-
      density (slice a.n a.d) (fun X => (prefixCount b.m X:ℝ) ≤ (b.K:ℝ)+j-1) := by
  let S := slice a.n a.d
  let A := S.filter fun X => (prefixCount b.m X:ℝ) ≤ (b.K:ℝ)+j
  let B := S.filter fun X => (prefixCount b.m X:ℝ) ≤ (b.K:ℝ)+j-1
  have hB : B ⊆ A := by
    intro X hx
    obtain ⟨hx,hCount⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by linarith only [hCount]⟩
  have hRank : b.rank j = A \ B := by
    ext X
    rw [Split.rank,mem_filter,mem_sdiff]
    simp only [A,B,mem_filter,Split.offset]
    have ht : (((b.K:ℤ)+j:ℤ):ℝ) = (b.K:ℝ)+j := by push_cast; rfl
    have ht' : (((b.K:ℤ)+j-1:ℤ):ℝ) = (b.K:ℝ)+j-1 := by push_cast; rfl
    rw [← ht',← ht,← Int.cast_natCast (R := ℝ)]
    simp only [Int.cast_le]
    dsimp only [S]
    by_cases hX : X ∈ slice a.n a.d
    · simp only [hX,true_and]
      omega
    · simp [hX]
  unfold Split.W density
  change ((b.rank j).card:ℝ)/(S.card:ℝ) =
    (A.card:ℝ)/(S.card:ℝ)-(B.card:ℝ)/(S.card:ℝ)
  rw [hRank,card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hB),sub_div]

/-- A uniform normal comparison bounds every individual atom. -/
theorem rank_atom_bound_of_normal {a : Parameters} (b : Split a)
    (μ σ τ C : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (h : ∀ y : ℝ, |density (slice a.n a.d) (fun X => (prefixCount b.m X:ℝ) ≤ y)-
      normalCDF ((y-μ)/(σ*τ))| ≤ C/σ) (j : ℤ) :
    b.W j ≤ 2*C/σ+1/(σ*τ) := by
  let y : ℝ := b.K+j
  have hu := (abs_le.mp (h y)).2
  have hl := (abs_le.mp (h (y-1))).1
  have ht : (y-1-μ)/(σ*τ) ≤ (y-μ)/(σ*τ) :=
    div_le_div_of_nonneg_right (by linarith) (mul_nonneg hσ.le hτ.le)
  have hh := normal_cdf_increment ht
  have he : (y-μ)/(σ*τ)-(y-1-μ)/(σ*τ) = 1/(σ*τ) := by ring
  rw [he] at hh
  rw [offset_atom_cdf_difference]
  change density _ (fun X => (prefixCount b.m X:ℝ) ≤ y)-
    density _ (fun X => (prefixCount b.m X:ℝ) ≤ y-1) ≤ _
  rw [show 2*C/σ = C/σ+C/σ by ring]
  linarith only [hu,hl,hh]

end Window.Location

namespace Window.Location

open Finset Filter

/-- Every auxiliary rank atom is uniformly of order at most 1/P. -/
theorem auxiliary_rank_atom_bound {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K) (B : ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a' := auxiliaryParameters (s.params i) (h i)
      let b' := Split.pure a' (K i)
      ∀ j, b'.W j ≤ C/b'.P := by
  obtain ⟨C,hC,hN⟩ := prefix_count_normal WindowCompare.permutation_bound
  refine ⟨4*C+4,by positivity,?_⟩
  filter_upwards [auxiliary_normal_geometry hs hCase hLoc B hh] with i hi
  let a' := auxiliaryParameters (s.params i) (h i)
  let b' := Split.pure a' (K i)
  let P := b'.P
  let σ := prefixNormalizer a'.n a'.d b'.m
  let τ := √(1-(a'.d:ℝ)/a'.n)
  let μ := (a'.d:ℝ)*(b'.m/(a'.n:ℝ))
  obtain ⟨hd,hd₂,hm₀,hmN',hP,hσ,hστ,_,_⟩ := hi
  have hσ₀ : 0 < σ := by linarith only [hP,hσ]
  have hστ₀ : 0 < σ*τ := by linarith only [hP,hστ]
  have hτ₀ : 0 < τ := pos_of_mul_pos_right hστ₀ hσ₀.le
  change ∀ j : ℤ, b'.W j ≤ (4*C+4)/P
  intro j
  calc
    _ ≤ 2*C/σ+1/(σ*τ) :=
      rank_atom_bound_of_normal b' μ σ τ C hσ₀ hτ₀ (hN a'.n a'.d b'.m hd hd₂ hm₀ hmN') j
    _ ≤ 2*C/(P/2)+1/(P/4) := add_le_add
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hσ)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hστ)
    _ = _ := by ring

end Window.Location
