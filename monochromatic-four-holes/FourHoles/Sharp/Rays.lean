module
public import FourHoles.Sharp.Warp
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n m : Nat} {d : Drawing n} {a b : Drawing m} {z : Point} {s : ℝ}
  {A S B : Finset Point} {i j k : Nat}
def Arc (S A : Finset Point) (z : Point) :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ S, precedes p r z → precedes r q z → r ∈ A

structure Ray (d : Drawing n) (a b : Drawing m) (S A : Finset Point) (z : Point) (s : ℝ) : Prop where
  u : Piece d a A
  w : Warp a b z s
  sub : A ⊆ S
  arc : Arc S A z
  nz : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → area p q z ≠ 0

namespace Ray
variable (g : Ray d a b S A z s)
include g

theorem mem (hi : i < m) : a.p i ∈ S := g.sub (g.u.mem hi)

theorem ne (hi : i < m) (hj : j < m) (neq : i ≠ j) : area (a.p i) (a.p j) z ≠ 0 := by
  apply g.nz _ (g.mem hi) _ (g.mem hj)
  rcases lt_or_gt_of_ne neq with l|l
  · exact a.ne l hj
  exact (a.ne l hi).symm

theorem hy (sn : s ≠ 0) : distinctY b := by
  intro i j hi hj ij eq
  have u := (g.w.height _ _ hi hj).not.mp (not_lt.mpr (ge_of_eq eq))
  have v := (g.w.height _ _ hj hi).not.mp (not_lt.mpr (ge_of_eq eq.symm))
  rw [reverseArea,mul_neg,neg_pos] at v
  exact mul_ne_zero sn (g.ne hi hj ij) (le_antisymm (le_of_not_gt u) (le_of_not_gt v))

theorem red (hi : i < m) : b.red i ↔ a.p i ∈ d.R :=
  (g.w.color _ hi).trans (g.u.color _ hi)

theorem right (sg : s = -1) (hi : i < m) (hj : j < m) :
    b.below i j ↔ precedes (a.p i) (a.p j) z := by
  rw [g.w.height _ _ hi hj,sg,neg_one_mul,neg_pos]
  rfl

theorem left (sg : s = 1) (hi : i < m) (hj : j < m) :
    b.below i j ↔ precedes (a.p j) (a.p i) z := by
  unfold precedes
  rw [g.w.height _ _ hi hj,sg,one_mul,reverseArea,neg_pos]

theorem clearRight (sg : s = -1) (hi : i < m) (hj : j < m) (h : ¬covered b .corner i j) :
    Clear S z (a.p i) (a.p j) := by
  intro p hp u v t
  obtain ⟨k,hk,rfl⟩ := (g.u.cov _).mp (g.arc _ (g.u.mem hi) _ (g.u.mem hj) p hp u v)
  have l := (g.right sg hi hk).mpr u
  have r := (g.right sg hk hj).mpr v
  have ki : k ≠ i := fun e => by subst k; exact lt_irrefl _ l
  have kj : k ≠ j := fun e => by subst k; exact lt_irrefl _ r
  apply h
  refine ⟨k,hk,ki,kj,l,r,?_⟩
  rw [g.w.sign _ _ _ hi hj hk]
  unfold Drawing.up Turn
  rw [swapLast]
  exact not_lt.mpr (neg_nonpos.mpr t.le)

theorem clearLeft (sg : s = 1) (hi : i < m) (hj : j < m) (h : ¬covered b .first i j) :
    Clear S z (a.p j) (a.p i) := by
  intro p hp u v t
  obtain ⟨k,hk,rfl⟩ := (g.u.cov _).mp (g.arc _ (g.u.mem hj) _ (g.u.mem hi) p hp u v)
  have l := (g.left sg hi hk).mpr v
  have r := (g.left sg hk hj).mpr u
  have ki : k ≠ i := fun e => by subst k; exact lt_irrefl _ l
  have kj : k ≠ j := fun e => by subst k; exact lt_irrefl _ r
  apply h
  refine ⟨k,hk,ki,kj,l,r,?_⟩
  rw [g.w.sign _ _ _ hi hj hk]
  unfold Turn at t
  rwa [rotate] at t

theorem corner (sg : s = -1) (pr : Profile S d.R z True) : Face b .corner := by
  refine ⟨g.hy (by rw [sg]; simp),?_,?_⟩
  · intro i j hi hj l p q
    by_contra bad
    exact pr.pair ⟨_,g.mem hi,_,g.mem hj,(g.right sg hi hj).mp l,g.clearRight sg hi hj bad,
      iff_true_intro ((g.red hi).mp p),iff_true_intro ((g.red hj).mp q)⟩
  · intro i j k hi hj hk l r p q t f
    by_contra bad
    have ij : i ≠ j := fun e => by subst j; exact lt_irrefl _ l
    have ik : i ≠ k := fun e => by subst k; exact lt_asymm l r
    have jk : j ≠ k := fun e => by subst k; exact lt_irrefl _ r
    have nz := gpArea a.gp (a.mem hi) (a.mem hj) (a.mem hk)
      (fun e => ij (by simpa [a.idxP hi,a.idxP hj] using congrArg a.index e))
      (fun e => ik (by simpa [a.idxP hi,a.idxP hk] using congrArg a.index e))
      (fun e => jk (by simpa [a.idxP hj,a.idxP hk] using congrArg a.index e))
    have neg := lt_of_le_of_ne (le_of_not_gt (mt (g.w.sign _ _ _ hi hj hk).mpr
      (show ¬b.up i j k from f))) nz
    exact pr.triple False _ (g.mem hi) _ (g.mem hj) _ (g.mem hk)
      ((g.right sg hi hj).mp l) ((g.right sg hj hk).mp r) ((g.right sg hi hk).mp (lt_trans l r)) neg
      (g.clearRight sg hi hj (fun h => bad (.inl h))) (g.clearRight sg hj hk (fun h => bad (.inr h)))
      (iff_false_intro (mt (g.red hi).mpr p)) (iff_false_intro (mt (g.red hj).mpr q))
      (iff_false_intro (mt (g.red hk).mpr t))

theorem first (sg : s = 1) (pr : Profile S d.R z False) : Face b .first := by
  refine ⟨g.hy (by rw [sg]; simp),?_,?_⟩
  · intro i j hi hj l p q
    by_contra bad
    exact pr.pair ⟨_,g.mem hj,_,g.mem hi,(g.left sg hi hj).mp l,g.clearLeft sg hi hj bad,
      iff_false_intro (mt (g.red hj).mpr q),iff_false_intro (mt (g.red hi).mpr p)⟩
  · intro i j k hi hj hk l r p q t f
    by_contra bad
    have neg : area (a.p k) (a.p j) (a.p i) < 0 := by
      rw [rotate (a.p i) (a.p k) (a.p j),swapLast,neg_lt_zero]
      exact (g.w.sign _ _ _ hi hj hk).mp (not_not.mp f)
    exact pr.triple True _ (g.mem hk) _ (g.mem hj) _ (g.mem hi)
      ((g.left sg hj hk).mp r) ((g.left sg hi hj).mp l) ((g.left sg hi hk).mp (lt_trans l r)) neg
      (g.clearLeft sg hj hk (fun h => bad (.inr h))) (g.clearLeft sg hi hj (fun h => bad (.inl h)))
      (iff_true_intro ((g.red hk).mp (not_not.mp t))) (iff_true_intro ((g.red hj).mp (not_not.mp q)))
      (iff_true_intro ((g.red hi).mp (not_not.mp p)))
end Ray
end FourHoles.CornerGeometry
