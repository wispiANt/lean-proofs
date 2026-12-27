module

public import KnotGuard
public import Grid

@[expose] public section

/-! Rational guard for a whole interval of ranks (not trial counts). -/
namespace TwoColours
open Reduced

structure KnotBox where
  F : Fr
  E : Fr
  L : Fr
  c : Fr
  lam : Fr

namespace KnotBox

def lt (a b : Fr) := !(b.le a)

private lemma vlt (a b : Fr) : lt a b = true ↔ a.val < b.val := by
  rw [← not_le,← Fr.vle]
  unfold lt
  cases b.le a <;> simp

def check (w : KnotBox) (l H : ℕ) :=
  let one := Fr.nat 1
  let two := Fr.nat 2
  let x := (two.mul w.E).sub one
  let q := one.sub w.E
  let y := one.sub (w.c.pow 2)
  let n := (Fr.nat l).sub one
  let p := (Fr.nat H).mul (((x.pow 2).mul w.E).div q |>.add ((w.c.pow 2).div y))
  let z := w.lam.mul ((one.sub (two.mul w.F)).sub w.c)
  decide (2 ≤ l) && lt (Fr.nat 0) w.c && lt w.c one &&
    lt (Fr.nat 0) w.F && lt ((two.mul w.F).add w.c) one &&
    lt one (two.mul w.E) && w.E.le (Fr.frac 7 10) &&
    lt (Fr.nat 0) w.L && w.lam.le one &&
    w.lam.le (((two.mul (Fr.nat l)).mul w.c).div y) &&
    lt (((Fr.nat H).mul x).div q) n &&
    lt (w.L.add (w.lam.hi (((two.mul (Fr.nat H)).mul w.c).div (one.add w.c)))) n &&
    ((one.add w.F).mul w.L).le n &&
    ((p.add z).add (w.L.mul (w.F.add (one.div (two.mul w.F))))).le (w.L.mul two)

theorem sound {w : KnotBox} {l r H : ℕ} (hlo : l ≤ r) (hhi : r ≤ H)
    (ok : w.check l H = true) :
    Knots r w.F.val w.E.val w.L.val w.c.val w.lam.val := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,vlt,Fr.vle,Fr.frac,Fr.vdiv,
    Fr.vmul,Fr.vsub,Fr.vpow,Fr.vadd,Fr.vhi,Fr.vnat,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_zero] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr,hc0⟩,hc1⟩,hf0⟩,hf⟩,he⟩,he'⟩,hl⟩,ha⟩,ht⟩,hu⟩,hL⟩,hcap⟩,hg⟩ := ok
  have h2 : 2 ≤ (l:ℝ) := by exact_mod_cast hr
  have h1 : 0 ≤ 1-w.c.val^2 := by nlinarith
  have hn : 0 ≤ (l:ℝ)-1 := by linarith
  have hq : 0 ≤ 1-w.E.val := by linarith
  have hd : 0 ≤ 2*w.E.val-1 := by linarith
  have ha0 : 0 ≤ 1-2*w.F.val := by linarith
  have ha1 : 0 ≤ 1-2*w.F.val-w.c.val := by linarith
  simp only [max_eq_right h1,max_eq_right hn,max_eq_right hq,max_eq_right hd,
    max_eq_right ha0,max_eq_right ha1] at ht hu hL hcap hg
  refine Knots.of_guard hr hlo hhi ⟨hf0,by linarith⟩ ⟨by linarith,he'⟩
    hl ⟨hc0,hc1⟩ w.lam.nn ha ht hu hL hcap ?_
  unfold Knots.reserve
  linarith only [hg]

def checkList (stop : ℕ) : ℕ → List (ℕ × KnotBox) → Bool
  | l, [] => decide (stop < l)
  | l, (H,w)::ws => w.check l H && checkList stop (H+1) ws

theorem list_sound {l r stop : ℕ} {ws : List (ℕ × KnotBox)}
    (hl : l ≤ r) (hr : r ≤ stop) (ok : checkList stop l ws = true) :
    ∃ pair ∈ ws, r ≤ pair.1 ∧
      Knots r pair.2.F.val pair.2.E.val pair.2.L.val pair.2.c.val pair.2.lam.val := by
  induction ws generalizing l with
  | nil => simp only [checkList,decide_eq_true_eq] at ok; omega
  | cons x xs ih =>
    rcases x with ⟨H,w⟩
    rw [checkList,Bool.and_eq_true] at ok
    rcases le_or_gt r H with h|h
    · exact ⟨(H,w),by simp,h,sound hl h ok.1⟩
    obtain ⟨p,hp,hk⟩ := ih (show H+1 ≤ r by omega) ok.2
    exact ⟨p,List.mem_cons_of_mem _ hp,hk⟩

end KnotBox
end TwoColours
