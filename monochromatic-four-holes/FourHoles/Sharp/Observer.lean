module
public import FourHoles.Sharp.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
noncomputable section
def along (z v p : Point) := (v 0-z 0)*(p 0-z 0)+(v 1-z 1)*(p 1-z 1)
def normSq (z v : Point) := (v 0-z 0)^2+(v 1-z 1)^2

def obs (z v : Point) : Chart where
  w := area z v
  num p i := if i = 0 then along z v p else -1
  wl := by
    intro x y a b s
    simp only [area,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a = 1-b by linarith]
    ring
  nl := by
    intro i x y a b s
    split <;> simp only [along,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
      rw [show a = 1-b by linarith] <;> ring

namespace obs
variable {z v p q r : Point}
theorem positive (ne : z ≠ v) : 0 < normSq z v := by
  by_cases a : v 0 = z 0
  · have b : v 1 ≠ z 1 := by
      intro b
      apply ne
      funext i
      have e : i = 0 ∨ i = 1 := by omega
      rcases e with rfl|rfl <;> simp [a,b]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr b))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr a)) (sq_nonneg _)

theorem coordinates (z v p : Point) :
    (obs z v).map p 0 = along z v p / area z v p ∧
    (obs z v).map p 1 = -1 / area z v p := by simp [obs,Chart.map]

theorem injective (ne : z ≠ v) : Set.InjOn (obs z v).map (obs z v).domain := by
  intro x hx y hy eq
  have u := congrFun eq 0
  have w := congrFun eq 1
  rw [(coordinates _ _ _).1,(coordinates _ _ _).1] at u
  rw [(coordinates _ _ _).2,(coordinates _ _ _).2] at w
  change 0 < area z v x at hx
  change 0 < area z v y at hy
  have e : area z v x = area z v y := by field_simp at w; linarith
  rw [e] at u
  have f : along z v x = along z v y := (div_left_inj₀ hy.ne').mp u
  funext i
  apply mul_left_cancel₀ (positive ne).ne'
  unfold area at e
  unfold along at f
  unfold normSq
  have g : i = 0 ∨ i = 1 := by omega
  rcases g with rfl|rfl
  · linear_combination (v 0-z 0)*f - (v 1-z 1)*e
  · linear_combination (v 1-z 1)*f + (v 0-z 0)*e

theorem sorted (ne : z ≠ v) (hp : p ∈ (obs z v).domain) (hq : q ∈ (obs z v).domain) :
    (obs z v).map p 0 < (obs z v).map q 0 ↔ area p q z < 0 := by
  change 0 < area z v p at hp
  change 0 < area z v q at hq
  rw [(coordinates _ _ _).1,(coordinates _ _ _).1,div_lt_div_iff₀ hp hq,← sub_neg]
  have eq : along z v p * area z v q - along z v q * area z v p = normSq z v * area p q z := by
    unfold along normSq area
    ring
  rw [eq]
  exact ⟨fun h => neg_of_mul_neg_right h (positive ne).le,mul_neg_of_pos_of_neg (positive ne)⟩

theorem determinant (hp : p ∈ (obs z v).domain) (hq : q ∈ (obs z v).domain)
    (hr : r ∈ (obs z v).domain) :
    area ((obs z v).map p) ((obs z v).map q) ((obs z v).map r) =
    normSq z v * area p q r / (area z v p * area z v q * area z v r) := by
  change 0 < area z v p at hp
  change 0 < area z v q at hq
  change 0 < area z v r at hr
  rw [area]
  simp only [(coordinates z v p).1,(coordinates z v q).1,(coordinates z v r).1,
    (coordinates z v p).2,(coordinates z v q).2,(coordinates z v r).2]
  field_simp
  unfold along area normSq
  ring
end obs
end
end FourHoles.CornerGeometry
