module

public import PricePilotCore

@[expose] public section

open Set TwoColours TwoColours.Reduced
namespace AllColours.PricePilot

/-- A checked row can be reused at any smaller trial count.
The tree is needed only to build the row, never at a lookup. -/
structure Quote where
  trials : ℕ
  lo : Fr
  hi : Fr
  slack : Fr
  cap : Fr
  positive : 0 < lo.val
  valid : ∀ ρ ∈ Icc lo.val hi.val, FreeBound trials ρ slack.val cap.val

namespace Quote
def make (m : ℕ) (l u : Fr) (t : PriceTree) (hm : 0 < m)
    (hl : 0 < l.val) (hu : 0 < u.val) (h : t.check m l u) : Quote :=
  ⟨m,l,u,t.slack,t.ceiling,hl,PriceTree.sound hm hl hu h⟩

variable {n : ℕ} {ρ f g : ℝ}

theorem get (q : Quote) (hn : 0 < n) (hm : n ≤ q.trials)
    (ho : ρ ∈ Icc q.lo.val q.hi.val) (hs : q.slack.val ≤ f) :
    Ceiling n ρ f q.cap.val :=
  (q.valid ρ ho).ceiling hn hm (q.positive.trans_le ho.1) q.slack.nn hs

theorem mix (q u : Quote) (hn : 0 < n) (hm : n ≤ q.trials) (he : u.trials = q.trials)
    (ho : ρ ∈ Icc q.lo.val q.hi.val) (ho' : ρ ∈ Icc u.lo.val u.hi.val)
    (hg : g ∈ Icc q.slack.val u.slack.val) (hs : g ≤ f)
    (hl : q.slack.val < u.slack.val) (ha : 0 < q.cap.val) (hb : 0 < u.cap.val) :
    Ceiling n ρ f ((u.slack.val-q.slack.val) /
      ((u.slack.val-g)/q.cap.val+(g-q.slack.val)/u.cap.val)) := by
  have ht := u.valid ρ ho'
  rw [he] at ht
  have hr := q.positive.trans_le ho.1
  exact ((q.valid ρ ho).interpolate ht (hn.trans_le hm) hr q.slack.nn hg.1 hg.2 hl ha hb).ceiling
    hn hm hr (q.slack.nn.trans hg.1) hs

end Quote
end AllColours.PricePilot
