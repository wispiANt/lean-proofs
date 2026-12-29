module

public import GeneralPosition.Tail

@[expose] public section

open Finset
namespace Cascade.Scalar

abbrev Moves := List (ℕ × List ℕ)
abbrev Stages := List (ℕ × ℕ × Bool × Moves)

-- Either rule out the entire tail, or test just ranks c through e.
def testStage (a b e n T P c t : ℕ) (band : Bool) (ps : Moves) : Bool :=
  let u := if band then T else 0
  let p := if band then 0 else P
  let cost := p+(e+1)*(t-u+1)
  decide (1 ≤ c ∧ c ≤ e ∧ e*t+P < 2*a) &&
    (decide (cap b c < (n-c)*c*(c+1)) ||
      (decide (u ≤ t ∧ cost ≤ a+1 ∧ cost ≤ n) &&
        plan b c ps (t-u+1) (n-cost) (cap b c+1)))

def stages (a b : ℕ) (finish : ℕ → ℕ → ℕ → ℕ → Bool) :
    Stages → ℕ → ℕ → ℕ → ℕ → Bool
  | [], e,n,T,P => finish e n T P
  | (c,t,band,ps)::rest, e,n,T,P =>
    testStage a b e n T P c t band ps &&
      stages a b finish rest (c-1) (max n (2*a+1-c*(c-1)/2)) t (P+(e-c+1)*t)

def start (a b B : ℕ) (ss : Stages) (finish : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let n := a+up (707*a) 1000+1
  decide (cap b (B+1) < (n-(B+1))*(B+1)*(B+2)) &&
    stages a b finish ss B (max n (2*a+1-tri B)) 0 0

end Cascade.Scalar

namespace Cascade.Failure
open Scalar
variable {d r k : ℕ} (f : Failure d r k) {a b e n T P c t : ℕ}

theorem stage_bound (ha : a ≤ transverse f.X f.x) (hb : transverse f.X f.x ≤ b)
    (hn : n ≤ f.U.ncard) (ht : (f.above (e+1)).card ≤ T) (hp : f.tail e ≤ P)
    {band : Bool} {ps : Moves} (h : testStage a b e n T P c t band ps = true) :
    (f.above c).card ≤ t ∧ f.tail (c-1) ≤ P+(e-c+1)*t ∧
      max n (2*a+1-c*(c-1)/2) ≤ f.U.ncard := by
  simp only [testStage,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,he,hx⟩,h⟩ := h
  have hbnd : (f.above c).card ≤ t := by
    by_contra! hT
    rcases h with h|⟨⟨hu,hl,hm⟩,hplan⟩
    · obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le t) hT)
      have hle := (mem_filter.mp hi).2
      have hi := f.rank_limit (B := c-1) hb hn (by
        rw [Nat.sub_add_cancel hc,show c-1+2=c+1 by omega]
        exact h) i
      omega
    let u := if band then T else 0
    let p := if band then 0 else P
    let K := if band then f.above (e+1) else ∅
    change u ≤ t at hu
    change p+(e+1)*(t-u+1) ≤ a+1 at hl
    change p+(e+1)*(t-u+1) ≤ n at hm
    have hk : K.card ≤ u := by cases band <;> simp [K,u,ht]
    have hcard : t-u+1 ≤ (f.above c \ K).card := by
      have := le_card_sdiff K (f.above c)
      omega
    obtain ⟨J,hj,hjcard⟩ := exists_subset_card_eq hcard
    have hcst : ∑ i ∈ J, (f.rank i+1) ≤ p+(e+1)*J.card := by
      cases band
      · exact (f.cost_bound J e).trans (Nat.add_le_add_right hp _)
      · have hh : ∑ i ∈ J, (f.rank i+1) ≤ ∑ _i ∈ J, (e+1) := by
          apply sum_le_sum
          intro i hi
          have hni := (mem_sdiff.mp (hj hi)).2
          simp [K,above] at hni
          omega
        simpa [p,mul_comm] using hh
    rw [hjcard] at hcst
    change plan _ _ _ (t-u+1) (n-(p+(e+1)*(t-u+1))) _ = true at hplan
    generalize hM : n-(p+(e+1)*(t-u+1)) = M at hplan
    rw [← hjcard] at hplan
    apply f.no_plan hb J (card_pos.mp (by omega)) (hj.trans sdiff_subset) (by omega) _ ps hplan
    omega
  refine ⟨hbnd,f.update_tail hc he hp hbnd,max_le hn (f.exit_supply ha ?_)⟩
  have hcost := f.cost_bound (f.above c) e
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul,one_mul] at hcost
  have := Nat.mul_le_mul_left e hbnd
  omega

theorem start_sound {B : ℕ} {ss : Stages} {finish : ℕ → ℕ → ℕ → ℕ → Bool}
    (ha : a ≤ transverse f.X f.x) (hb : transverse f.X f.x ≤ b)
    (h : start a b B ss finish = true) :
    ∃ e n T P, n ≤ f.U.ncard ∧ (f.above (e+1)).card ≤ T ∧ f.tail e ≤ P ∧
      finish e n T P = true := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := f.supply_start ha
  obtain ⟨hp,hn'⟩ := f.tail_start ha hb hn h.1
  have ht : (f.above (B+1)).card ≤ 0 := by
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (f.rank_limit hb hn h.1 i).not_gt (mem_filter.mp hi).2
  suffices ∀ e n T P, n ≤ f.U.ncard → (f.above (e+1)).card ≤ T → f.tail e ≤ P →
      stages a b finish ss e n T P = true →
      ∃ e n T P, n ≤ f.U.ncard ∧ (f.above (e+1)).card ≤ T ∧ f.tail e ≤ P ∧
        finish e n T P = true from this _ _ _ _ hn' ht hp h.2
  clear h
  induction ss with
  | nil => exact fun e n T P hn ht hp hs => ⟨e,n,T,P,hn,ht,hp,hs⟩
  | cons x xs ih =>
    obtain ⟨c,t,band,ps⟩ := x
    intro e n T P hn ht hp hs
    rw [stages,Bool.and_eq_true] at hs
    obtain ⟨ht',hp',hn''⟩ := f.stage_bound ha hb hn ht hp hs.1
    have hc : 1 ≤ c := by
      have := hs.1
      simp only [testStage,Bool.and_eq_true,decide_eq_true_eq] at this
      exact this.1.1
    exact ih _ _ _ _ hn'' (by rw [Nat.sub_add_cancel hc]; exact ht') hp' hs.2

end Cascade.Failure
