module

public import DebSokal.Foundation.FirstOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Transporting positivity to the left

Take the supremum of the points where the function is nonpositive. Left control and a
negative right slope at zeros exclude such a last point when the right endpoint is
positive. This supplies the sign argument used to locate roots.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate
open Triangles

lemma keeps {f : ℝ → ℝ} (h : Controlled f) {b : ℝ} (h0 : b < f 0) :
    ∃ r > 0, ∀ t, 0 ≤ t → t < r → b < f t := by
  obtain ⟨c,hc,u⟩ := h
  refine ⟨min 1 ((f 0-b)/c),lt_min zero_lt_one (div_pos (sub_pos.mpr h0) hc),?_⟩
  intro t ht e
  have a := (lt_min_iff.mp e)
  have d := lt_of_le_of_lt (u t ht a.1.le) (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp a.2 : c*t < f 0-b)
  rw [abs_sub_comm] at d
  exact (sub_lt_sub_iff_left _).mp ((le_abs_self _).trans_lt d)

lemma drops {f : ℝ → ℝ} (h : Controlled f) {b : ℝ} (h0 : f 0 < b) :
    ∃ r > 0, ∀ t, 0 ≤ t → t < r → f t < b := by
  have a := (Controlled.const (-1)).mul h
  simpa only [neg_one_mul,neg_lt_neg_iff] using
    keeps (b:= -b) a (by simpa only [neg_one_mul,neg_lt_neg_iff])

lemma negative_right {f : ℝ → ℝ} {d : ℝ} (h : Slope f d)
    (p : f 0 ≤ 0) (z : f 0 = 0 → d < 0) :
    ∃ r > 0, ∀ t, 0 < t → t < r → f t < 0 := by
  rcases p.eq_or_lt with e|lt
  · obtain ⟨u,hu,e',q⟩ := h
    obtain ⟨r,hr,h'⟩ := drops (b:=0) hu (by rw [e']; exact z e)
    exact ⟨r,hr,fun t ht t' => by rw [q,e,zero_add]; exact mul_neg_of_pos_of_neg ht (h' t ht.le t')⟩
  obtain ⟨r,hr,h'⟩ := drops h.control lt
  exact ⟨r,hr,fun t ht => h' t ht.le⟩

theorem backward {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (hb : 0 < f b)
    (left : ∀ x, a ≤ x → x ≤ b → Controlled (fun h => f (x-h)))
    (right : ∀ x, a ≤ x → x ≤ b →
      ∃ d, Slope (fun h => f (x+h)) d ∧ (f x = 0 → d < 0)) :
    0 < f a := by
  by_contra! ha
  let S := {x : ℝ | a ≤ x ∧ x ≤ b ∧ f x ≤ 0}
  have sa : a ∈ S := ⟨le_rfl,ab,ha⟩
  have ne : S.Nonempty := ⟨a,sa⟩
  have ub : ∀ x ∈ S, x ≤ b := fun _ hx => hx.2.1
  have bd : BddAbove S := ⟨b,ub⟩
  let x := sSup S
  have ax : a ≤ x := le_csSup bd sa
  have xb : x ≤ b := csSup_le ne ub
  have hx : f x ≤ 0 := by
    by_contra! pos
    obtain ⟨r,hr,u⟩ := keeps (b:=0) (left x ax xb) (by simpa)
    have q : x ≤ x-r := by
      apply csSup_le ne
      intro y hy
      by_contra! e
      have t : x-r < y := e
      have w := u (x-y) (sub_nonneg.mpr (le_csSup bd hy)) (by exact (sub_lt_comm.mp t))
      rw [sub_sub_cancel] at w
      exact w.not_ge hy.2.2
    exact (sub_lt_self _ hr).not_ge q
  have lt := xb.lt_of_ne (by intro e; rw [e] at hx; exact hb.not_ge hx)
  obtain ⟨d,p,q⟩ := right x ax xb
  obtain ⟨r,hr,u⟩ := negative_right p (by simpa) (by simpa)
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hr (sub_pos.mpr lt))
  have xt := lt_add_of_pos_right x ht
  exact xt.not_ge (le_csSup bd (show x+t ∈ S from
    ⟨ax.trans xt.le,(by rw [add_comm]; exact (lt_sub_iff_add_lt.mp (lt_min_iff.mp h).2).le),
      (u _ ht (lt_min_iff.mp h).1).le⟩))

end DebSokal.Translate
