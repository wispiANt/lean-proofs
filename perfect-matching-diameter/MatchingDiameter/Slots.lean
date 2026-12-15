module

public import MatchingDiameter.Basic

@[expose] public section
open Equiv Equiv.Perm Finset
namespace MatchingDiameter
variable {α : Type} [Fintype α] [DecidableEq α]

def halves (m : Multiset ℕ) := (m.map (· / 2)).sum
def capacity {n} (μ : Nat.Partition n) := halves μ.parts

lemma halves_partition (s : Perm α) : halves s.partition.parts = halves s.cycleType := by
  simp [halves,parts_partition]

def Slots (s : Perm α) (u : Finset α) := ∀ x ∈ u, s x ∉ u

omit [Fintype α] [DecidableEq α] in
lemma Slots.moves {s : Perm α} {u} (h : Slots s u) {x} (hx : x ∈ u) : s x ≠ x :=
  fun e => h x hx (e.symm ▸ hx)

lemma cycle_slots (s : Perm α) (hs : IsCycle s) :
    ∃ u, Slots s u ∧ u.card = halves s.cycleType := by
  have hc := hs
  obtain ⟨x,hx,_⟩ := hs
  let l := s.toList x
  have hn : l.Nodup := nodup_toList _ _
  have he : l.formPerm = s := (formPerm_toList _ _).trans (hc.cycleOf_eq hx)
  let f : Fin (l.length / 2) → α := fun i => l[2*i.val]'(by omega)
  refine ⟨univ.image f, ?_, ?_⟩
  · intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    unfold f at hj
    have hj := hj.trans (congrArg (fun p : Perm α => p (f i)) he.symm)
    change _ = l.formPerm (l[2*i.val]'(by omega)) at hj
    rw [List.formPerm_apply_getElem _ hn] at hj
    have := hn.getElem_inj_iff.mp hj
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have hi : Function.Injective f := by
      intro i j h
      have := hn.getElem_inj_iff.mp h
      exact Fin.ext (by omega)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,hc.cycleType]
    simp [halves,l,Perm.length_toList,hc.cycleOf_eq hx]

omit [Fintype α] in
lemma Slots.combine {s t : Perm α} {u v : Finset α} (hu : Slots s u) (hv : Slots t v)
    (hd : s.Disjoint t) : Slots (s*t) (u ∪ v) ∧ _root_.Disjoint u v := by
  have aux {a b : Perm α} {w z : Finset α} (ha : Slots a w) (hb : Slots b z)
      (d : a.Disjoint b) (x) (h : x ∈ w) : (a*b) x ∉ w ∪ z := by
    have e := (d x).resolve_left (ha.moves h)
    rw [mul_apply,e,mem_union]
    exact not_or.mpr ⟨ha x h, fun hz => hb.moves hz ((d (a x)).resolve_left
      (fun he => ha.moves h (a.injective he)))⟩
  refine ⟨?_,disjoint_left.mpr fun {x} h k => hv.moves k ((hd x).resolve_left (hu.moves h))⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact aux hu hv hd x h
  · rw [hd.commute.eq, union_comm]; exact aux hv hu hd.symm x h

theorem slots_max (s : Perm α) : ∃ u, Slots s u ∧ u.card = halves s.cycleType := by
  induction s using cycle_induction_on with
  | base_one => exact ⟨∅,by simp [Slots],by simp [halves]⟩
  | base_cycles s hs => exact cycle_slots s hs
  | induction_disjoint s t hd _ ih ih' =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := ih'
    obtain ⟨h,d⟩ := hu.combine hv hd
    exact ⟨_,h,by rw [card_union_of_disjoint d,eu,ev,hd.cycleType_mul]; simp [halves]⟩

theorem slots_of_le (s : Perm α) {k} (h : k ≤ halves s.partition.parts) :
    ∃ u, Slots s u ∧ u.card = k := by
  obtain ⟨u,hu,e⟩ := slots_max s
  rw [halves_partition,← e] at h
  obtain ⟨v,hv,he⟩ := exists_subset_card_eq h
  exact ⟨v,fun x hx hy => hu x (hv hx) (hv hy),he⟩
end MatchingDiameter
