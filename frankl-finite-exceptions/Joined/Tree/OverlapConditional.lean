module

public import Joined.MergerPoolSampling
public import Joined.OverlapConditional
public import Joined.Tree.MergerL2

@[expose] public section

open Finset Last.Lev WindowSlices Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The conditional operator law in the shared slices package, in the
same coordinates as the greedy merger's position law. -/
theorem occupancy_pair_conditional {m a b j : ℕ} (ha : a ≤ m)
    (F : Row m × Row m → ℝ) :
    (𝔼 P ∈ (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j), F P) =
      𝔼 X ∈ slice m a, 𝔼 Y ∈ overlapSlice X b j, F (X,Y) := by
  simpa only [overlapOrbit,rowOverlapSlice,overlapSlice,slice,product_eq_sprod] using
    overlap_orbit_expect_eq (l := b) (j := j) ha F

/-- Both overlap laws have uniform marginals, so simultaneous
centering of the two tests leaves their difference unchanged. -/
theorem occupancy_product_unchanged_by_centering {m a b : ℕ}
    (X Y U V : Row m) (hX : X ∈ slice m a) (hY : Y ∈ slice m b)
    (hU : U ∈ slice m a) (hV : V ∈ slice m b)
    (hXY : (X ∩ Y).card = 1) (hUV : (U ∩ V).card = 0)
    (f g : Row m → ℝ) (c d : ℝ) :
    let S j := (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j)
    (𝔼 P ∈ S 1, f P.1*g P.2)-(𝔼 P ∈ S 0, f P.1*g P.2) =
      (𝔼 P ∈ S 1, (f P.1-c)*(g P.2-d))-(𝔼 P ∈ S 0, (f P.1-c)*(g P.2-d)) := by
  intro S
  rw [← uniform_permuted_occupancy_pair hX hY hXY (fun P => f P.1*g P.2),
    ← uniform_permuted_occupancy_pair hU hV hUV (fun P => f P.1*g P.2),
    ← uniform_permuted_occupancy_pair hX hY hXY (fun P => (f P.1-c)*(g P.2-d)),
    ← uniform_permuted_occupancy_pair hU hV hUV (fun P => (f P.1-c)*(g P.2-d))]
  have he (X Y : Row m) :
      (𝔼 π : Equiv.Perm (Fin m), (f (π • X)-c)*(g (π • Y)-d)) =
        (𝔼 π : Equiv.Perm (Fin m), f (π • X)*g (π • Y)) -
          d*(𝔼 π : Equiv.Perm (Fin m), f (π • X)) -
          c*(𝔼 π : Equiv.Perm (Fin m), g (π • Y)) + c*d := by
    simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect,Fintype.expect_const]
    ring
  simp only [he]
  rw [uniform_permuted_row hX f,uniform_permuted_row hY g,
    uniform_permuted_row hU f,uniform_permuted_row hV g]
  ring

/-- At a fixed pair of ranks the overlap error is bounded by the
product of the centered slice standard deviations. -/
theorem occupancy_merger_l2_bound {m a b : ℕ}
    (X Y U V : Row m) (hX : X ∈ slice m a) (hY : Y ∈ slice m b)
    (hU : U ∈ slice m a) (hV : V ∈ slice m b)
    (hXY : (X ∩ Y).card = 1) (hUV : (U ∩ V).card = 0)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ)+b ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*b) (hcomp₂ : (b : ℝ) ≤ 6*a)
    (f g : Row m → ℝ) (c d : ℝ) :
    let S j := (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j)
    |(𝔼 P ∈ S 1, f P.1*g P.2)-(𝔼 P ∈ S 0, f P.1*g P.2)| ≤
      (200/((a : ℝ)+b))*Real.sqrt (ms univ a (fun X => f X-c))*
        Real.sqrt (ms univ b (fun X => g X-d)) := by
  intro S
  have ham : a ≤ m := by rw [← (mem_powersetCard.mp hX).2]; exact card_finset_fin_le _
  rw [occupancy_product_unchanged_by_centering X Y U V hX hY hU hV hXY hUV f g c d]
  let G := fun x => g x-d
  let F := fun x => f x-c
  change |(𝔼 P ∈ S 1, F P.1*G P.2)-(𝔼 P ∈ S 0, F P.1*G P.2)| ≤ _
  rw [occupancy_pair_conditional ham,occupancy_pair_conditional ham,← expect_sub_distrib]
  have hzero (X : Row m) : overlapSlice X b 0 = ((univ : Row m) \ X).powersetCard b := by
    ext Y
    simp [overlapSlice,slice,mem_powersetCard,subset_sdiff,disjoint_iff_inter_eq_empty,
      inter_comm X Y,and_comm]
  simp_rw [← mul_expect,← mul_sub]
  change |𝔼 X ∈ slice m a, F X*((𝔼 Y ∈ overlapSlice X b 1, G Y) -
    (𝔼 Y ∈ overlapSlice X b 0, G Y))| ≤ _
  have he (X : Row m) (_ : X ∈ slice m a) :
      F X * ((𝔼 Y ∈ overlapSlice X b 1, G Y) - (𝔼 Y ∈ overlapSlice X b 0, G Y)) =
        F X * (one univ b G X - dis univ b G X) := by
    rw [hzero,dis_apply]
    rfl
  rw [expect_congr rfl he]
  exact merger_overlap_centered_bound ha hb hsize hcomp₁ hcomp₂ F G

end WindowTree
