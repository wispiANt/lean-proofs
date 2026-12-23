module
public import FourHoles.Defs
public import FourHoles.Certificate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
namespace FourHoles
noncomputable section

def pt (p : P) : Point := fun i => if i = 0 then (p.x : ℝ) else (p.y : ℝ)

theorem sign (a b c : P) :
    (side a b c = 1 ∧ area (pt a) (pt b) (pt c) < 0) ∨
    (side a b c = 2 ∧ 0 < area (pt a) (pt b) (pt c)) ∨ side a b c = 0 := by
  have e : area (pt a) (pt b) (pt c) =
      ((a.x*b.y + b.x*c.y + c.x*a.y : ℕ) : ℝ) -
      ((a.y*b.x + b.y*c.x + c.y*a.x : ℕ) : ℝ) := by
    simp [area, pt]
    ring
  rw [e]
  unfold side
  dsimp only
  split
  · exact .inl ⟨rfl, sub_neg.mpr (by exact_mod_cast ‹_ < _›)⟩
  split
  · exact .inr (.inl ⟨rfl, sub_pos.mpr (by exact_mod_cast ‹_ < _›)⟩)
  exact .inr (.inr rfl)

theorem nonzero {a b c : P} (h : side a b c ≠ 0) :
    area (pt a) (pt b) (pt c) ≠ 0 := by
  rcases sign a b c with t | t | t
  · exact t.2.ne
  · exact t.2.ne'
  · contradiction

theorem ratio {a b c x y z : P} (h : side a b c ≠ 0)
    (e : side x y z = side a b c) :
    0 < area (pt x) (pt y) (pt z) / area (pt a) (pt b) (pt c) := by
  rcases sign a b c with ⟨ha,sa⟩ | ⟨ha,sa⟩ | ha <;>
    rcases sign x y z with ⟨hx,sx⟩ | ⟨hx,sx⟩ | hx <;>
    first | exact div_pos sx sa | exact div_pos_of_neg_of_neg sx sa | omega

/-- Barycentric coordinates from signed areas, for either orientation. -/
theorem triangle {a b c q : Point} {S : Set Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (d : area a b c ≠ 0)
    (u : 0 < area b c q / area a b c)
    (v : 0 < area c a q / area a b c)
    (w : 0 < area a b q / area a b c) :
    q ∈ convexHull ℝ S := by
  let x := area b c q / area a b c
  let y := area c a q / area a b c
  let z := area a b q / area a b c
  have pos : 0 < x + y := add_pos u v
  have sum : x + y + z = 1 := by
    unfold x y z
    rw [← add_div, ← add_div, div_eq_iff d]
    unfold area
    ring
  have cv := convex_convexHull ℝ S
  have ab := cv (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
    (div_nonneg u.le pos.le) (div_nonneg v.le pos.le)
    (by rw [← add_div]; exact div_self pos.ne')
  have t := cv ab (subset_convexHull ℝ S hc) pos.le w.le sum
  have eq : (x+y) • ((x/(x+y)) • a + (y/(x+y)) • b) + z • c = q := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y, z]
    field_simp
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> unfold area <;> ring
  exact eq ▸ t

theorem strict_inside {a b c q : P} (h : inside a b c q = true) :
    pt q ≠ pt a ∧ pt q ≠ pt b ∧ pt q ≠ pt c ∧
    ∀ S : Set Point, pt a ∈ S → pt b ∈ S → pt c ∈ S → pt q ∈ convexHull ℝ S := by
  simp [inside] at h
  obtain ⟨⟨⟨d,ab⟩,bc⟩,ca⟩ := h
  have diff : ∀ x y : P, side x y q = side a b c → pt q ≠ pt x := by
    intro x y e he
    have ne := nonzero (e ▸ d : side x y q ≠ 0)
    rw [he] at ne
    apply ne
    simp [area]
  exact ⟨diff a b ab, diff b c bc, diff c a ca,
    fun _ ha hb hc => triangle ha hb hc (nonzero d) (ratio d bc) (ratio d ca) (ratio d ab)⟩

end
end FourHoles
