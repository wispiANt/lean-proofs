module

public import ChanPak.Target
public import ChanPak.Lift
public import ChanPak.Coefficients
public import PaperLib.Geometry.Convex.MixedVolume.Polynomial

import all PaperLib.Geometry.Convex.MixedVolume.Basic

@[expose] public section


open MeasureTheory Set
open scoped Pointwise Classical
noncomputable section
namespace ChanPak
variable {n : ℕ}

/-- The two exceptional slots are interchangeable. -/
theorem mixed_comm (hn : 2 ≤ n) (K L C : Set (E n)) :
    mixed K L C = mixed L K C := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  unfold mixed
  rw [← Convex.mixedVolume_comp_equiv _ (Equiv.swap i j)]
  congr 1
  funext k
  by_cases h : k = i
  · subst k; simp [i, j]
  by_cases g : k = j
  · subst k; simp [i, j]
  have h0 : k.val ≠ 0 := fun hk => h (Fin.ext hk)
  have h1 : k.val ≠ 1 := fun hk => g (Fin.ext hk)
  simp [Equiv.swap_apply_of_ne_of_ne h g, h0, h1]

theorem mixed_add (hn : 2 ≤ n) (K L B C : ConvexBody (E n)) :
    mixed (n := n) (↑(K+L) : Set (E n)) B C = mixed (n := n) K B C + mixed (n := n) L B C := by
  let i : Fin n := ⟨0, by omega⟩
  let T (j : Fin n) := if j.val = 1 then B else C
  have aux (A : ConvexBody (E n)) :
      mixed (n := n) A B C = Convex.mixedVolume (Function.update (fun j => (T j : Set (E n))) i
        (A : Set (E n))) := by
    unfold mixed
    congr 1
    funext k
    by_cases h : k = i
    · subst k; simp [i]
    have h0 : k.val ≠ 0 := fun hk => h (Fin.ext hk)
    rw [Function.update_of_ne h, ite_eq_right h0]
    unfold T
    split <;> rfl
  rw [aux (K+L), aux K, aux L]
  exact Convex.mixedVolume_update_add T i K L

theorem mixed_square (hn : 2 ≤ n) (K L C : ConvexBody (E n)) :
    mixed (n := n) (↑(K+L) : Set (E n)) (↑(K+L) : Set (E n)) C =
    mixed (n := n) K K C + mixed (n := n) K L C + (mixed (n := n) K L C + mixed (n := n) L L C) := by
  rw [mixed_add hn K L (K+L) C, mixed_comm hn (K : Set (E n)) _ _,
      mixed_comm hn (L : Set (E n)) (↑(K+L) : Set (E n)) _,
      mixed_add hn K L K C, mixed_add hn K L L C, mixed_comm hn (L : Set (E n)) K C]

theorem mixed_self (A C : Set (E n)) :
    mixed A A C = Convex.mixedVolumePair 2 A C := by
  unfold mixed Convex.mixedVolumePair
  congr 1
  funext i
  split_ifs <;> first | rfl | omega

variable {P Q : Marked} {m : ℕ}

theorem diagonal (e : Fin n ≃ Idx P Q) (hn : 2 ≤ n) (hv : FiberVolume P Q m)
    {p q d : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    (n.choose 2 : ℝ) * mixed (body e p q d) (body e p q d) (body e 1 1 0) =
      d * slope m (aa P Q m) (bb P Q m) p q := by
  let K := cb e p q d hp.le hq.le hd.le
  let C := cb e 1 1 0 zero_le_one zero_le_one le_rfl
  rw [mixed_self]
  refine quadratic m n hn (aa P Q m) (bb P Q m) p q d (fun k => Convex.mixedVolumePair k (body e p q d) (body e 1 1 0)) ?_
  intro x hx
  have h := Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair K C hx.le
    (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_smul, one_pow, mul_one, ConvexBody.coe_add, ConvexBody.coe_smul,
    K, C, coe_cb] at h
  rw [body_smul e p q d hx,
    body_sum e (mul_pos hx hp) (mul_pos hx hq) (mul_pos hx hd)
      zero_le_one zero_le_one le_rfl, add_zero,
    body_volume e (by positivity) (by positivity) (by positivity),
    hv _ _ _ (by positivity) (by positivity) (by positivity)] at h
  exact h
end ChanPak
