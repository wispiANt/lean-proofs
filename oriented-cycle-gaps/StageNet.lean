module

public import Weighted
public import SparseSpec

@[expose] public section

/-! Unit-cost interpretation of an existing oriented stage. -/
namespace YK3.Base.Stage
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {B : Base k} (S : B.Stage)

/-- Keep exactly the arcs present in the stage. Marking uses the frozen projection. -/
def net : Net k where
  V := Fin S.size
  E := {e : Fin S.size × Fin S.size // S.graph.Adj e.1 e.2}
  pos := ⟨⟨0,S.pos⟩⟩
  src := fun e => e.val.1
  dst := fun e => e.val.2
  loopless := by
    intro e he
    have h := e.property
    rw [he] at h
    exact S.oriented.1 _ h
  w := fun _ => 1
  x := fun e => B.label (S.proj e.val.1, S.proj e.val.2)
  hw := fun _ => zero_lt_one
  hx := fun _ => B.nonneg _
  mark := fun z => (∀ i, (z i).val.2 = (z (finRotate k i)).val.1) ∧
    B.marked (fun i => S.proj (z i).val.1)
  simple := fun _ hz _ _ he => hz.2.1.1 (congrArg S.proj he)
  follows := fun _ hz => hz.1
  high := by
    intro z hz
    have he (i : Fin k) :
        B.label (S.proj (z i).val.1, S.proj (z i).val.2) =
          B.label (edge (fun a => S.proj (z a).val.1) i) := by
      rw [hz.1 i]
      rfl
    simp_rw [he]
    exact hz.2.2

lemma net_charge : (∑ e, S.net.w e * S.net.x e) = ∑ e, S.label e := by
  unfold label
  rw [← sum_filter]
  refine sum_bij (fun e _ => e.val) ?_ ?_ ?_ ?_
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _,e.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · exact fun e he => ⟨⟨e,(mem_filter.mp he).2⟩,mem_univ _,rfl⟩
  · intro e _
    exact one_mul _

/-- Every unit-cost network cover projects injectively to a stage cover. -/
theorem net_expensive {C : ℝ} (h : S.expensive C) : S.net.Expensive C := by
  intro U cover
  let forget : S.net.E → Fin S.size × Fin S.size := fun e => e.val
  have inj : Function.Injective forget := fun _ _ he => Subtype.ext he
  have hc : (∑ e ∈ U, S.net.w e) = ((U.image forget).card : ℝ) := by
    rw [card_image_of_injective U inj]
    change ∑ _ ∈ U, (1 : ℝ) = _
    simp
  rw [net_charge,hc]
  apply h
  intro z hz hm
  let a : Fin k → S.net.E := fun i => ⟨edge z i,hz.2 i⟩
  obtain ⟨i,hi⟩ := cover a ⟨fun _ => rfl,hm⟩
  exact ⟨i,mem_image.mpr ⟨a i,hi,rfl⟩⟩

end
end YK3.Base.Stage
