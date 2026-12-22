module

public import EH26.BandSource
public import EH26.MarkerPowers

/-! A valid configuration has at most two labels on any proper
line. Every light sublist of the thinned minimizer therefore admits
the polynomial marker observation. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core Geo Geo.Words.Game.Marker EH25.Geo.Cutting
open EH25.Opt (mBase)

private theorem chord {a b : Point} {f : EH25.Geo.Cutting.Line} (ha : f.val a = 0) (hb : f.val b = 0)
    (lt : a.x < b.x) : f.b ≠ 0 ∧ f.b * slope a b = -f.a := by
  have dif : b.x - a.x ≠ 0 := by grind
  have eq : f.b * (b.y-a.y) = -f.a * (b.x-a.x) := by
    unfold EH25.Geo.Cutting.Line.val at ha hb
    grind
  have e : f.b * slope a b = -f.a := by
    unfold slope
    rw [Rat.div_def,← Rat.mul_assoc,eq,Rat.mul_assoc,Rat.mul_inv_cancel _ dif,Rat.mul_one]
  have := f.proper
  exact ⟨by grind,e⟩

theorem few {xs : List Point} (h : Valid xs) : FewOnLines xs := by
  intro f
  let ys := xs.filter fun p => decide (f.val p = 0)
  have v : Valid ys := h.sub List.filter_sublist
  have all (p) (hp : p ∈ ys) : f.val p = 0 := of_decide_eq_true (List.mem_filter.mp hp).2
  change ys.length ≤ 2
  clear_value ys
  match ys with
  | [] | [_] | [_,_] => simp
  | a::b::c::zs =>
    obtain ⟨ha,t⟩ := List.pairwise_cons.mp v.order
    have ab := ha b (by simp)
    have bc := (List.pairwise_cons.mp t).1 c (by simp)
    obtain ⟨n,e⟩ := chord (all a (by simp)) (all b (by simp)) ab
    have w := (chord (all b (by simp)) (all c (by simp)) bc).2
    have u := congrArg (fun z : Rat => f.b⁻¹*z) (e.trans w.symm)
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ n,Rat.one_mul,
      ← Rat.mul_assoc,Rat.inv_mul_cancel _ n,Rat.one_mul] at u
    exact False.elim ((v.general a (by simp) b (by simp) c (by simp) ab bc) u)

namespace Source
variable {k d : Nat} (S : Source k d)

theorem observation {xs : List Point} (sub : xs.Sublist S.F.pts) (μ : Point → Rat)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ maxAtom d) (mass : total xs μ ≤ 1) :
    Nonempty (Observation xs μ (d^48*((H k d+H k d)*(H k d+H k d))+1)
      (loss d) (error d)) := by
  have h := S.F.valid.sub sub
  have hd := (ready (m:=mBase k) (Nat.le_max_left ..) S.big).1
  have a : 16*mBase k ≤ d := by
    have b : 16*mBase k*mBase k ≤ d := Nat.le_trans (Nat.le_add_right ..) S.big
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by unfold mBase; omega)) b
  have width : 2*(H k d+H k d) ≤ d^2 := by
    unfold H
    have := Nat.mul_le_mul_right d a
    grind
  exact polynomial xs μ _ _ d h.order.nd (few h)
    (fun _ s => S.budget .cup _ (s.trans sub)) (fun _ s => S.budget .cap _ (s.trans sub))
    (by omega) width (Nat.le_trans (Nat.succ_le_succ sub.length_le) S.labels) light mass

end Source
end EH26.Band
