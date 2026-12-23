module
public import FourHoles.Sharp.Trim
public import FourHoles.Sharp.Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
noncomputable section

def lateral (z : Point) (s : ℝ) : Chart where
  w p := s*(p 0-z 0)
  num p i := if i = 0 then -s else p 1-z 1
  wl := by
    intro x y a b h
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a = 1-b by linarith]
    ring
  nl := by
    intro i x y a b h
    split <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
      rw [show a = 1-b by linarith] <;> ring

namespace lateral
variable {s : ℝ} {z a b c : Point}

theorem coords (z a : Point) (s : ℝ) :
    (lateral z s).map a 0 = -s / (s*(a 0-z 0)) ∧
    (lateral z s).map a 1 = (a 1-z 1) / (s*(a 0-z 0)) := by simp [lateral,Chart.map]

theorem strictX (ne : s ≠ 0) (ha : a ∈ (lateral z s).domain) (hb : b ∈ (lateral z s).domain) :
    (lateral z s).map a 0 < (lateral z s).map b 0 ↔ a 0 < b 0 := by
  change 0 < s*(a 0-z 0) at ha
  change 0 < s*(b 0-z 0) at hb
  rw [(coords _ _ _).1,(coords _ _ _).1,div_lt_div_iff₀ ha hb,← sub_neg]
  have f : -s * (s*(b 0-z 0)) - -s * (s*(a 0-z 0)) = s^2 * (a 0-b 0) := by ring
  rw [f,← sub_neg (a := a 0) (b := b 0)]
  exact ⟨fun t => neg_of_mul_neg_right t (sq_nonneg _), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne)⟩

theorem strictY (ha : a ∈ (lateral z s).domain) (hb : b ∈ (lateral z s).domain) :
    (lateral z s).map a 1 < (lateral z s).map b 1 ↔ 0 < s * area a b z := by
  change 0 < s*(a 0-z 0) at ha
  change 0 < s*(b 0-z 0) at hb
  rw [(coords _ _ _).2,(coords _ _ _).2,div_lt_div_iff₀ ha hb,← sub_pos]
  unfold area
  ring

theorem injective (ne : s ≠ 0) : Set.InjOn (lateral z s).map (lateral z s).domain := by
  intro a ha b hb eq
  have x : a 0 = b 0 := by
    rcases lt_trichotomy (a 0) (b 0) with h|h|h
    · exact False.elim (((strictX ne ha hb).mpr h).ne (congrFun eq 0))
    · exact h
    exact False.elim (((strictX ne hb ha).mpr h).ne (congrFun eq.symm 0))
  have y := congrFun eq 1
  rw [(coords _ _ _).2,(coords _ _ _).2,x,div_left_inj₀ (ne_of_gt (show 0 < s*(b 0-z 0) from hb))] at y
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact x
  exact sub_left_inj.mp y

theorem det (ha : a ∈ (lateral z s).domain) (hb : b ∈ (lateral z s).domain)
    (hc : c ∈ (lateral z s).domain) :
    area ((lateral z s).map a) ((lateral z s).map b) ((lateral z s).map c) =
    s^2 * area a b c / (s*(a 0-z 0) * (s*(b 0-z 0)) * (s*(c 0-z 0))) := by
  change 0 < s*(a 0-z 0) at ha
  change 0 < s*(b 0-z 0) at hb
  change 0 < s*(c 0-z 0) at hc
  rw [area]
  simp only [(coords z a s).1,(coords z b s).1,(coords z c s).1,
    (coords z a s).2,(coords z b s).2,(coords z c s).2]
  have sn : s ≠ 0 := left_ne_zero_of_mul ha.ne'
  have a0 := right_ne_zero_of_mul ha.ne'
  have b0 := right_ne_zero_of_mul hb.ne'
  have c0 := right_ne_zero_of_mul hc.ne'
  field_simp
  unfold area
  ring

theorem orient (ne : s ≠ 0) (ha : a ∈ (lateral z s).domain) (hb : b ∈ (lateral z s).domain)
    (hc : c ∈ (lateral z s).domain) :
    Turn ((lateral z s).map a) ((lateral z s).map b) ((lateral z s).map c) ↔ Turn a b c := by
  have den : 0 < s*(a 0-z 0) * (s*(b 0-z 0)) * (s*(c 0-z 0)) := mul_pos (mul_pos ha hb) hc
  unfold Turn
  rw [det ha hb hc,lt_div_iff₀ den,zero_mul]
  exact ⟨fun p => pos_of_mul_pos_right p (sq_nonneg _),mul_pos (sq_pos_of_ne_zero ne)⟩
end lateral
end
end FourHoles.CornerGeometry
