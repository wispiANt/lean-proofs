module

public import EH26.AnalyticTransport
public import EH26.BandChain
public import EH26.LayoutReal

/-! Group selected positions by label and displacement exponent. This is the real input to the existing empirical displacement result. -/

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

theorem isolate {X : Type} {xs : List X} (f : X → R) (nd : xs.Nodup) {x : X}
    (m : x ∈ xs) : sumR xs (fun y => rat (bit (x = y))*f y) = f x :=
  limits (Approaches.sum (f:=fun n y => bit (x=y)*near (f y) n)
      (fun _ _ => (Approaches.fixed _).mul (Approaches.approx _)))
    (Approaches.approx (f x)) (fun n => delta nd m (fun y => near (f y) n))

namespace Assignment
variable (B : Assignment P (P.Separated t i))

def source (j : Nat) (x : Point) : Entry := (x,P.priority (B.path j) t i x)
def pool := (Cutting.dedup (B.ids.flatMap fun j => (B.path j).map (B.source j))).choose
def test (f : Entry → R) :=
  sumR B.ids fun j => B.q j * sumR (B.path j) (fun x => label B.W x * f (B.source j x))
def mass (e : Entry) := B.test (fun z => rat (bit (z = e)))

theorem pool_nd : B.pool.Nodup := (Cutting.dedup _).choose_spec.2.1

theorem pool_mem {j} (hj : j ∈ B.ids) {x} (hx : x ∈ B.path j) :
    B.source j x ∈ B.pool :=
  (Cutting.dedup _).choose_spec.2.2 _ (List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)

theorem unpack {e} (he : e ∈ B.pool) :
    ∃ j ∈ B.ids, ∃ x ∈ B.path j, B.source j x = e := by
  have a := (Cutting.dedup (B.ids.flatMap fun j => (B.path j).map (B.source j))).choose_spec.1.subset he
  simpa only [List.mem_flatMap,List.mem_map] using a

theorem origin {e} (he : e ∈ B.pool) : P.FromChain t i e := by
  obtain ⟨j,hj,x,hx,rfl⟩ := B.unpack he
  exact ⟨_,B.legal j hj,B.order j hj,hx,rfl⟩

theorem known {e} (he : e ∈ B.pool) : e.1 ∈ P.xs := by
  obtain ⟨j,hj,x,hx,rfl⟩ := B.unpack he
  exact B.legal j hj hx

theorem positive {e} (he : e ∈ B.pool) : 0 < B.mass e := by
  let f := fun j x => label B.W x * rat (bit (B.source j x = e))
  have nn (j) (hj : j ∈ B.ids) (x) (hx : x ∈ B.path j) : 0 ≤ f j x := by
    have h : 0 < label B.W x := (unit B.W (B.legal j hj hx)).1
    exact nnProd (by grind) (castLe (bit_nn _))
  obtain ⟨j,hj,x,hx,a⟩ := B.unpack he
  have p : 0 < f j x := by
    unfold f
    rw [bit_yes a]
    exact R.mul_pos (unit B.W (B.legal j hj hx)).1 R.pos_one
  have s : 0 < sumR (B.path j) (f j) := by have := item (nn _ hj) hx; grind
  have u := R.mul_pos (B.pos j hj) s
  have v := item (f:=fun l => B.q l * sumR (B.path l) (f l))
    (fun l hl => nnProd (by have := B.pos l hl; grind) (snn _ _ (nn _ hl))) hj
  change 0 < sumR B.ids (fun l => B.q l * sumR (B.path l) (f l))
  grind

theorem grouped (g : Entry → R) :
    sumR B.pool (fun e => B.mass e * g e) = B.test g := by
  unfold mass test
  simp only [← sright]
  rw [swap]
  apply seq_sum
  intro j hj
  rw [← smul]
  have eq (e : Entry) :
      B.q j * sumR (B.path j) (fun x => label B.W x * rat (bit (B.source j x = e))) * g e =
      B.q j * sumR (B.path j) (fun x => label B.W x * (rat (bit (B.source j x = e)) * g e)) := by
    have u (a b : R) : a * (b * g e) = (a * b) * g e := by grind
    simp only [u,sright]
  rw [seq_sum _ _ _ (fun e _ => eq e),smul,smul]
  congr 1
  rw [swap]
  apply seq_sum
  intro x hx
  rw [smul,isolate _ B.pool_nd (B.pool_mem hj hx)]

theorem projected (f : Point → R) :
    sumR B.pool (fun e => B.mass e * f e.1) = avg P f :=
  (B.grouped (fun e => f e.1)).trans (B.mean f)

theorem sum_mass : sumR B.pool B.mass = 1 := by
  have h := B.projected (fun _ => 1)
  rw [Analytic.avgConst] at h
  have e (u : R) : u * 1 = u := by grind
  simpa only [e] using h

end Assignment

end EH26.Slack.Construction
