module

public import EH26.LayoutPush

/-! Select a maximizing transferred destination at each position with any successful transfers. The resulting list is a strict chain by the empirical theorem. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

open Lean.Grind.OrderedRing
open Analytic (nnProd leSum subSum constSum mapSum label avg cell unit castLe invEq reduce)
open EH25.Opt (cap)
variable {k d t i T r : Nat} {F : Frame k d} {P : Posterior F}

variable {B : Assignment P (P.Separated t i)} {δ : R}

namespace Packet
variable (D : Packet B T δ)

theorem action_zero {e} (he : e ∈ B.pool) (f : Point → R)
    (m : ∀ z ∈ D.zs, z.1 ≠ e) : D.action e f ≤ 0 := by
  have h := D.mono_on he f (fun _ => 0) (fun z hz u => False.elim (m z hz u))
  have z : D.action e (fun _ => 0) = 0 := by
    have a := D.scale e 0 (fun _ => 1)
    have u (x : R) : 0*x = 0 := by grind
    simpa only [u] using a
  rw [z] at h
  exact h

theorem pick {e} (he : e ∈ B.pool) (f : Point → R) (nn : ∀ x ∈ P.xs, 0 ≤ f x) :
    D.action e f ≤ 0 ∨ ∃ z ∈ D.zs, z.1 = e ∧ D.action e f ≤ f z.2 := by
  by_cases h : ∃ z ∈ D.zs, z.1 = e
  · obtain ⟨z,hz,a⟩ := h
    let l := D.zs.filter fun v => decide (v.1 = e)
    have in_iff (v) : v ∈ l ↔ v ∈ D.zs ∧ v.1 = e := by simp [l]
    obtain ⟨w,b,c⟩ := peak l (fun v => f v.2) (List.ne_nil_of_mem ((in_iff _).mpr ⟨hz,a⟩))
    obtain ⟨m,t⟩ := (in_iff _).mp b
    have u := D.mono_on he f (fun _ => f w.2)
      (fun v hv q => c _ ((in_iff _).mpr ⟨hv,q⟩))
    have v := D.scale e (f w.2) (fun _ => 1)
    have q := mul_le_mul_of_nonneg_left (D.one he) (nn _ (D.finish w m))
    have y (x : R) : x*1 = x := by grind
    simp only [y] at v q
    exact .inr ⟨w,m,t,by grind⟩
  exact .inl (D.action_zero he f (fun z hz m => h ⟨z,hz,m⟩))

theorem select {j} (hj : j ∈ B.ids) (f : Point → R) (nn : ∀ x ∈ P.xs, 0 ≤ f x)
    {ys : List Point} (s : ys ⊆ B.path j) :
    ∃ vs : List Transfer, vs ⊆ D.zs ∧ (vs.map (fun z => z.1.1)).Sublist ys ∧
      (∀ z ∈ vs, z.1.2 = P.priority (B.path j) t i z.1.1) ∧
      sumR ys (fun x => D.action (B.source j x) f) ≤ sumR (vs.map Prod.snd) f := by
  induction ys with
  | nil => exact ⟨[],by simp,by simp,by simp,by rw [List.map_nil,snil,snil]; grind⟩
  | cons x ys ih =>
    obtain ⟨v,m,u,a,b⟩ := ih (fun _ h => s (List.mem_cons_of_mem _ h))
    rcases D.pick (B.pool_mem hj (s (a:=x) List.mem_cons_self)) f nn with h|h
    · exact ⟨v,m,u.cons _,a,by rw [scons]; grind⟩
    obtain ⟨z,hz,e,g⟩ := h
    refine ⟨z::v,?_,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|q
      · exact hz
      exact m q
    · rw [List.map_cons]
      rw [e]
      exact u.cons_cons _
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|q
      · rw [e]; rfl
      exact a _ q
    · rw [List.map_cons,scons,scons]
      grind

theorem fits {j} (hj : j ∈ B.ids) (A : Layout P T i) :
    sumR (B.path j) (fun x => D.action (B.source j x) (cell A)) ≤ 1 := by
  have nn (x) (hx : x ∈ P.xs) : 0 ≤ cell A x := by
    have h : 0 < cell A x := (unit A.windows hx).1
    grind
  obtain ⟨vs,s,e,g,u⟩ := D.select hj (cell A) nn (ys:=B.path j) (fun _ h => h)
  have a : vs.map Prod.snd ⊆ P.xs := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact D.finish _ (s hz)
  have pair : (vs.map Prod.snd).Pairwise (P.Cross T i) := by
    apply List.pairwise_map.mpr
    have v := List.pairwise_map.mp (D.order _ (B.legal _ hj) (B.order _ hj) _ s e g)
    exact v
  have b := (end_bound A.windows (cell A) (fun x _ => by
    unfold cell Analytic.width; grind) a pair 0 (by have := R.pos_one; grind)
      (fun _ m => A.windows.lower _ (a m))).1
  grind

end Packet

end EH26.Slack.Construction
