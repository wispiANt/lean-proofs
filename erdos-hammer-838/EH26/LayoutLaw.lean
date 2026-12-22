module

public import EH26.LayoutProduct

/-! A rational simplex on a finite cover of the labels. Paths may overlap. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X : Type} {xs : List X}

structure Cover (xs : List X) where
  ids : List Nat
  nd : ids.Nodup
  ne : ids ≠ []
  path : Nat → List X
  contains : ∀ x ∈ xs, ∃ i ∈ ids, x ∈ path i

namespace Cover
variable (D : Cover xs)

def Valid (q : Nat → Rat) := (∀ i ∈ D.ids, 0 ≤ q i) ∧ total D.ids q = 1
def prob (q : Nat → Rat) (x : X) := total D.ids fun i => q i * bit (x ∈ D.path i)
def inclusion (q : Nat → R) (x : X) := sumR D.ids fun i => q i * rat (bit (x ∈ D.path i))

theorem positive :
    ∃ q, D.Valid q ∧ ∀ x ∈ xs, 0 < D.prob q x := by
  have p : 0 < (D.ids.length:Rat) := Rat.natCast_pos.mpr (by have := D.ne; cases h : D.ids <;> simp_all)
  have a := Rat.inv_pos.mpr p
  let q := fun _ : Nat => (D.ids.length:Rat)⁻¹
  refine ⟨q,⟨fun _ _ => Rat.le_of_lt a,?_⟩,?_⟩
  · unfold q
    rw [total_const,Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]
  · intro x hx
    obtain ⟨i,hi,z⟩ := D.contains x hx
    have u := Cutting.item_le (w:=fun j => q j * bit (x ∈ D.path j))
      (fun _ _ => Rat.mul_nonneg (Rat.le_of_lt a) (bit_nn _)) hi
    rw [bit_yes z,Rat.mul_one] at u
    unfold prob
    have : 0 < q i := a
    grind

theorem bounds {q} (h : D.Valid q) (x : X) : 0 ≤ D.prob q x ∧ D.prob q x ≤ 1 := by
  refine ⟨total_nonneg _ _ fun i hi => Rat.mul_nonneg (h.1 i hi) (bit_nn _),?_⟩
  unfold prob
  rw [← h.2]
  apply total_le
  intro i hi
  have := Rat.mul_le_mul_of_nonneg_left (bit_le (x ∈ D.path i)) (h.1 i hi)
  grind

theorem toward {q} (h : D.Valid q) {j} (hj : j ∈ D.ids)
    (t : Rat) (ht : 0 ≤ t) (ut : t ≤ 1) :
    ∃ r, D.Valid r ∧ D.prob r = move t (D.prob q) (fun x => bit (x ∈ D.path j)) := by
  let r := fun i => (1-t)*q i + t*bit (j = i)
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro i hi
    have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) (h.1 i hi)
    have := Rat.mul_nonneg ht (bit_nn (j=i))
    unfold r
    grind
  · unfold r
    rw [total_add,total_mul,total_mul,single D.nd hj,h.2]
    grind
  · funext x
    let f := fun i => bit (x ∈ D.path i)
    have e (i : Nat) : r i * f i = (1-t)*(q i * f i) + t*(bit (j=i) * f i) := by
      unfold r
      grind
    change total D.ids (fun i => r i * f i) =
      total D.ids (fun i => q i * f i) + t * (f j - total D.ids (fun i => q i * f i))
    simp only [e,total_add,total_mul,delta D.nd hj]
    grind

theorem cluster (q : Nat → Nat → Rat) (h : ∀ n, D.Valid (q n)) :
    ∃ s : Nat → Nat, (∀ n, n ≤ s n) ∧ ∃ r : Nat → R,
      (∀ i ∈ D.ids, 0 ≤ r i) ∧ sumR D.ids r = 1 ∧
      ∀ x, Approaches (fun n => D.prob (q (s n)) x) (D.inclusion r x) := by
  obtain ⟨s,d,c⟩ := Joint.vector_cluster D.ids (fun i n => q n i) (by
    intro i hi n
    refine ⟨(h n).1 _ hi,?_⟩
    have e := Cutting.item_le (w:=q n) (h n).1 hi
    rwa [(h n).2] at e)
  let r := fun i => if m : i ∈ D.ids then R.ofSeq ⟨_,c i m⟩ else 0
  have lim (i) (hi : i ∈ D.ids) : Approaches (fun n => q (s n) i) (r i) :=
    ⟨⟨_,c i hi⟩,rfl,by simp only [r,dif_pos hi]⟩
  refine ⟨s,d,r,fun i hi => closed (Approaches.fixed 0) (lim i hi) (fun _ => (h _).1 i hi),
    limits (Approaches.sum (f:=fun n => q (s n)) lim) (Approaches.fixed 1) (fun _ => (h _).2),?_⟩
  intro x
  exact Approaches.sum (f:=fun n i => q (s n) i * bit (x ∈ D.path i))
    (fun i hi => (lim i hi).mul (Approaches.fixed _))

end Cover

end EH26.Slack.Construction
