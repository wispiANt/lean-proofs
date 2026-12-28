module

public import LeastPrice
public import CurveCheck
public import ClockRange

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block
open PricePilot

/-- A cell may span several odds intervals. Each leaf either quotes the
entropy estimate or cites rows verified independently of the clock. -/
inductive Plan where
  | entropy (scale root : Fr)
  | point (q : Quote)
  | mix (q u : Quote)
  | cut (odds : Fr) (left right : Plan)

structure Bid where
  tau : Fr
  price : Fr
  plan : Plan

namespace Plan

def odds (q : Quote) : Span := ⟨q.lo,q.hi⟩
def slack (t : Fr) := (Fr.nat 1).sub t

def harmonic (q u : Quote) (g : Fr) : Fr :=
  (u.slack.sub q.slack).div
    (((u.slack.sub g).div q.cap).add ((g.sub q.slack).div u.cap))

def check (n : ℕ) (t k : Fr) (s : Span) : Plan → Bool
  | .entropy N z =>
    ((Fr.nat n).mul ((Fr.nat 1).hi s.hi)).le N && priceQ N t z k
  | .point q =>
    decide (n ≤ q.trials) && s.inside (odds q) && q.slack.le (slack t) &&
    (t.mul q.cap).le k
  | .mix q u =>
    decide (n ≤ q.trials) && decide (u.trials = q.trials) &&
    s.inside (odds q) && s.inside (odds u) &&
    !(u.slack.le q.slack) && q.slack.le (slack t) && (slack t).le u.slack &&
    !(q.cap.le (Fr.nat 0)) && !(u.cap.le (Fr.nat 0)) &&
    (t.mul (harmonic q u (slack t))).le k
  | .cut ρ left right =>
    check n t k ⟨s.lo,ρ⟩ left && check n t k ⟨ρ,s.hi⟩ right

variable {r n : ℕ} {C : Clock r} {p : ℝ} {s : Span} {t k : Fr}

lemma bound (hp : p ∈ Ioo (0:ℝ) 1) (ht : C.τ p ≤ t.val) {K : Fr}
    (hc : Ceiling (r-1) (p/(1-p)) (1-C.τ p) K.val) (hk : t.val * K.val ≤ k.val) :
    least C p ≤ k.val :=
  (least_fee C hp K.nn hc).trans ((mul_le_mul_of_nonneg_right ht K.nn).trans hk)

theorem sound (hn : 0 < r-1) (hr : r-1 ≤ n) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : C.τ p ≤ t.val) (hs : s.Has (p/(1-p)))
    {a : Plan} (ok : check n t k s a) : least C p ≤ k.val := by
  have hf : (slack t).val ≤ 1-C.τ p := by
    rw [slack,Fr.vsub,Fr.vnat,Nat.cast_one]
    exact max_le (sub_nonneg.mpr (C.budget p hp).2) (sub_le_sub_left ht _)
  induction a generalizing s with
  | entropy N z =>
    simp only [check,Bool.and_eq_true,Fr.vle,Fr.vmul,Fr.vnat,Fr.vhi,Nat.cast_one] at ok
    have hN : Entropy.scale (r-1) p ≤ N.val := by
      exact (mul_le_mul (Nat.cast_le.mpr hr) (max_le_max le_rfl hs.2)
        (zero_le_one.trans (le_max_left _ _)) (by positivity)).trans ok.1
    have pos : 0 < Entropy.scale (r-1) p :=
      mul_pos (by exact_mod_cast hn) (zero_lt_one.trans_le (le_max_left _ _))
    exact (least_entropy C (by omega) hp).trans (priceQ_ok hp hN (pos.trans_le hN) ht ok.2)
  | point q =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,Fr.vle,Fr.vmul] at ok
    obtain ⟨⟨⟨h,d⟩,g⟩,c⟩ := ok
    exact bound hp ht (K := q.cap) (q.get hn (hr.trans h) (hs.widen (b := odds q) d) (g.trans hf)) c
  | mix q u =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      ← Bool.not_eq_true,Fr.vle,Fr.vmul,Fr.vnat,Nat.cast_zero,not_le] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h,e⟩,d⟩,d'⟩,l⟩,g⟩,g'⟩,x⟩,y⟩,c⟩ := ok
    apply bound hp ht (K := harmonic q u (slack t)) _ c
    simp only [harmonic,Fr.vdiv,Fr.vadd,Fr.vsub,max_eq_right (sub_nonneg.mpr l.le),
      max_eq_right (sub_nonneg.mpr g),max_eq_right (sub_nonneg.mpr g')]
    exact q.mix u hn (hr.trans h) e (hs.widen (b := odds q) d) (hs.widen (b := odds u) d') ⟨g,g'⟩ hf l x y
  | cut ρ left right ih jh =>
    rw [check,Bool.and_eq_true] at ok
    rcases le_total (p/(1-p)) ρ.val with h|h
    · exact ih (s := ⟨s.lo,ρ⟩) ⟨hs.1,h⟩ ok.1
    exact jh (s := ⟨ρ,s.hi⟩) ⟨h,hs.2⟩ ok.2

end Plan
end AllColours.Bounded.Block
