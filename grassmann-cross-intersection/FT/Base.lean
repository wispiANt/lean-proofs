module

public import FT.BaseEstimate
public import FT.BaseGeometry
public import FT.Rigidity
public import FT.Spectrum

@[expose] public section

/-! Mixed two-family base, with both equality types. -/
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

private theorem self_classify (F : Finset (Gr K V k)) (hk : 0 < k) (hn : 2*k ≤ finrank K V)
    (hne : F.Nonempty) (hw : ind F ∈ points K V k)
    (hc : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val) :
    (∃ P : Gr K V 1, F = star k P.val) ∨
    (∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧ F = inside k D) := by
  by_cases h : k = 1
  · subst k
    exact .inl (self_cross_lines F hne hc)
  have ht : k+k ≤ finrank K V := by omega
  have hp : ∀ A ∈ F, ∃ B : Gr K V k, Disjoint A.val B.val ∧ B ∉ F := by
    intro A hA
    obtain ⟨B,hB⟩ := card_pos.mp (disj_card_pos A ht)
    have hd := (mem_filter.mp hB).2
    exact ⟨B, hd, fun hb => hc A hA B hb hd⟩
  rcases rigidity F (by omega) hn hne hw
      (fun A ha B C hb hc' _ => iff_of_false
        (fun h => hc A ha B h hb) (fun h => hc A ha C h hc')) hp with ⟨P,e⟩|⟨D,hD,e⟩
  · exact .inl ⟨P, Finset.ext fun A => by simpa [star] using e A⟩
  · exact .inr ⟨D, hD, Finset.ext fun A => by simpa [inside] using e A⟩

private theorem two_ordered (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hl : 0 < l) (hlk : l ≤ k) (hn : 2*k ≤ finrank K V)
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val) :
    ratio F * ratio G ≤ 1 ∧ (ratio F * ratio G = 1 →
      (∃ P : Gr K V 1, F = star k P.val ∧ G = star l P.val) ∨
      (k = l ∧ 2*k = finrank K V ∧ ∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧
        F = inside k D ∧ G = inside l D)) := by
  have hk : 0 < k := hl.trans_le hlk
  have ht : k+k ≤ finrank K V := by omega
  have ht' : l+k ≤ finrank K V := by omega
  obtain ⟨h,e⟩ := Base.ordered_estimate F G hl hlk hn hc
    (fun _ hp => disjAvg_centered_point ht hk hp)
    (fun _ => disjAvg_sq_high ht hk hk)
    (fun _ => disjAvg_sq ht' hl hk)
    (fun _ => disjAvg_sq_high ht' hl hk)
    (fun _ hp _ hh => disjAvg_high ht' hl hk hh _ (disjAvg_points ht' hl hk hp))
  refine ⟨h, fun he => ?_⟩
  obtain ⟨hf,hg,ha,hb,hw,hi⟩ := e he
  rcases self_classify F hk hn hf hw hi with ⟨P,rfl⟩|⟨D,hD,rfl⟩
  · exact .inl ⟨P,rfl,star_cross G hg P hk ht' hc
      (hb.trans (dens_star P.val P.property (by omega)).symm)⟩
  · obtain ⟨h1,h2,h3⟩ := inside_cross G hg D hD hlk hn hc ha hb
    exact .inr ⟨h1,h2,D,hD,rfl,h3⟩

/-- The mixed two-family product theorem. Equality in the boundary case
`k = l = n/2` permits every subspace in a common hyperplane. -/
theorem two_family (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hk : 0 < k) (hl : 0 < l) (hnk : 2*k ≤ finrank K V) (hnl : 2*l ≤ finrank K V)
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val) :
    ratio F * ratio G ≤ 1 ∧ (ratio F * ratio G = 1 →
      (∃ P : Gr K V 1, F = star k P.val ∧ G = star l P.val) ∨
      (k = l ∧ 2*k = finrank K V ∧ ∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧
        F = inside k D ∧ G = inside l D)) := by
  rcases le_total l k with h|h
  · exact two_ordered F G hl h hnk hc
  obtain ⟨h,e⟩ := two_ordered G F hk h hnl (fun B hb A ha hd => hc A ha B hb hd.symm)
  rw [mul_comm]
  refine ⟨h, fun he => ?_⟩
  rcases e he with ⟨P,hg,hf⟩|⟨h1,h2,D,hD,hg,hf⟩
  · exact .inl ⟨P,hf,hg⟩
  · exact .inr ⟨h1.symm,by omega,D,hD,hf,hg⟩

end FT
