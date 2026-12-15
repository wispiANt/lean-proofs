module

public import Fusible.CoarseFiniteRankResidual
public import Fusible.OmegaWindowReduction
public import Fusible.FiniteRankHeightFloor

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)

/-- Reflection of infinite rank through a strict canonical window above three.
This assertion does not assume correctness at intervening smaller parents. -/
def InfiniteRankWindowReflection : Prop := ∀ {v x : ℚ} {n : ℕ},
  IsFusible v → 3<x → Theorem6.edge v n<x → x<Theorem6.edge v (n+1) →
  InfiniteLeftRank x → InfiniteLeftRank (ref x v n)

/-- The remaining height comparison restricted to points of infinite rank. -/
def InfiniteRankHeightStep : Prop := ∀ q, 3<q → InfiniteLeftRank q → IH q →
  hmax q≤hmax (T q)+1

/-- A first failure of finite rank forces a strict-window failure of
infinite-rank reflection at its next grid point. -/
theorem first_finite_failure_breaks_rank_reflection {q : ℚ} {p : ℕ}
    (ih : IH q) (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q) (bad : ¬Good q) :
    ¬InfiniteRankWindowReflection := by
  intro reflect
  have qlo : (3073/1024:ℚ)≤q := by
    by_contra! earlier
    exact bad (good_first_band ⟨q,rank.fusible⟩ earlier)
  obtain ⟨p6,m,j,m11,_,_,e,ng⟩ := first_failure_exact_finite_rank_coarse ih rank no bad
  have g : EnxLimit.Grid q (m+1) := ⟨(j:ℤ),by simpa using e⟩
  obtain ⟨_,_,roof,upper,refFinite,_⟩ := finite_rank_failure_requires_coarse_exception
    ih (by linarith : 3<q) (by omega : 1≤m) (by omega : 4≤p) rank no bad g ng
  have iv := strip_spec (by linarith : 1≤q)
  have lower : Theorem6.edge (base q) (idx q)≤q := by
    simpa [Theorem6.edge,S,add_sub_cancel_left] using iv.2.2.2.2.1
  have out := reflect iv.1 (by linarith [bit_pos (m+1)] : 3<q+bit (m+1))
    (by linarith [bit_pos (m+1)]) upper roof
  have eq : ref (q+bit (m+1)) (base q) (idx q)= T q+bit m := by
    rw [T_eq iv]
    unfold ref partner
    rw [Theorem6.bit_succ]
    ring
  exact refFinite (eq ▸ out)

/-- These two assertions, each concerning only infinite-rank input
points, suffice for the unrestricted conjecture and follow from it. -/
theorem infinite_rank_clauses_iff_catalog :
    (InfiniteRankWindowReflection ∧ InfiniteRankHeightStep) ↔ PartnerMembership := by
  constructor
  · rintro ⟨reflect,price⟩
    have all (s : {q : ℚ // IsFusible q}) : Good s.1 := by
      induction s using wellFounded_lt.induction with
      | h s smaller =>
        have ih : IH s.1 := fun q fq lt => smaller ⟨q,fq⟩ lt
        by_cases low : s.1≤3
        · exact good_first_band s (by linarith)
        by_cases infinite : InfiniteLeftRank s.1
        · exact good_of_upper s.2 (by linarith) ih (price s (lt_of_not_ge low) infinite ih)
        by_contra bad
        unfold InfiniteLeftRank at infinite
        push Not at infinite
        obtain ⟨j,nr⟩ := infinite
        have n : ¬HasLeftRank (j+1) s.1 := fun h => nr (rank_weaken (Nat.le_succ _) h)
        obtain ⟨p,_,_,_,_,rank,no,_⟩ := first_failure_bounded_left_rank_coarse s.2 ih n bad
        exact first_finite_failure_breaks_rank_reflection ih rank no bad reflect
    intro x y q n iv fq
    exact (all ⟨q,fq⟩ _ _ _ iv).1
  · intro cat
    have all := good_of_tallest_residual (tallest_of_precision (precision_iff_catalog.mpr cat))
    constructor
    · intro v x n fv _ lo hi omegaRank i
      exact rank_push_reference (P := x) fv (fun q fq _ => all ⟨q,fq⟩) i lo hi le_rfl (omegaRank i)
    · intro q hi inf _
      have iv := strip_spec (by linarith : 1≤q)
      rw [T_eq iv]
      exact (all ⟨q,inf 0⟩ _ _ _ iv).2.le

/-- Rank reflection itself need only be proved at the first infinite
level: the points of infinite rank isolated among such points on the left. -/
theorem exact_omega_reflection_and_height_iff_catalog :
    ((∀ x, ExactOmega x → StrictOmegaPreservedAt x) ∧ InfiniteRankHeightStep) ↔
      PartnerMembership := by
  constructor
  · rintro ⟨exactCase,height⟩
    apply infinite_rank_clauses_iff_catalog.mp
    have reflect := strict_omega_preservation_iff_exact.mpr exactCase
    exact ⟨fun {v x n} fv _ lo hi inf => reflect x v n fv lo hi inf,height⟩
  · intro catalog
    have all := good_of_tallest_residual (tallest_of_precision (precision_iff_catalog.mpr catalog))
    refine ⟨?_,(infinite_rank_clauses_iff_catalog.mpr catalog).2⟩
    intro x _ v n fv lo hi inf i
    exact rank_push_reference (P := x) fv (fun z fz _ => all ⟨z,fz⟩) i lo hi le_rfl (inf i)


/-- The only remaining conditional height inequality is at left
accumulations of infinite-rank points. -/
def InfiniteAccumulationHeightStep : Prop := ∀ q, 3<q → InfiniteLeftAccumulation q → IH q →
  hmax q≤hmax (T q)+1

/-- The full conjecture separates into rank reflection at exact omega
and height at accumulations of omega points. -/
theorem exact_omega_reflection_and_accumulation_height_iff_catalog :
    ((∀ x, ExactOmega x → StrictOmegaPreservedAt x) ∧ InfiniteAccumulationHeightStep) ↔
      PartnerMembership := by
  constructor
  · rintro ⟨reflect,price⟩
    apply exact_omega_reflection_and_height_iff_catalog.mp
    refine ⟨reflect,?_⟩
    intro q q3 rank ih
    by_cases acc : InfiniteLeftAccumulation q
    · exact price q q3 acc ih
    · have good := good_of_exact_omega ih q3 ⟨rank,acc⟩
      have iv := strip_spec (by linarith : 1≤q)
      rw [T_eq iv]
      exact (good _ _ _ iv).2.le
  · intro full
    obtain ⟨reflect,price⟩ := exact_omega_reflection_and_height_iff_catalog.mpr full
    exact ⟨reflect,fun q q3 acc ih => price q q3 acc.infinite ih⟩

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_finite_failure_breaks_rank_reflection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_clauses_iff_catalog
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_reflection_and_height_iff_catalog

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_reflection_and_accumulation_height_iff_catalog
