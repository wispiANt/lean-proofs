module
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Find

@[expose] public noncomputable section
namespace Shore
open List
variable {X : Type*} (P : List X → Prop)

/-- Split a word after its first successful prefix, or at the end if there is none. -/
def Cut (l a b : List X) : Prop :=
  l = a ++ b ∧ (P a ∨ b = []) ∧ ∀ c, c <+: a → P c → a.length ≤ c.length

lemma cut_exists (l : List X) : ∃ a b, Cut P l a b := by
  classical
  by_cases h : ∃ n, ∃ a, a <+: l ∧ P a ∧ a.length = n
  · obtain ⟨a,ha,pa,ea⟩ := Nat.find_spec h
    obtain ⟨b,hb⟩ := ha
    refine ⟨a,b,hb.symm,.inl pa,fun c hc pc => ?_⟩
    rw [ea]
    exact Nat.find_min' h ⟨c,hc.trans ⟨b,hb⟩,pc,rfl⟩
  · exact ⟨l,[],by simp,.inr rfl,fun c hc pc => (h ⟨_,c,hc,pc,rfl⟩).elim⟩

lemma cut_unique {l a b c d : List X} (ha : Cut P l a b) (hc : Cut P l c d) :
    a = c ∧ b = d := by
  have aux {u v r s : List X} (hu : Cut P l u r) (hv : Cut P l v s)
      (hp : u <+: v) : u = v := by
    apply hp.eq_of_length
    apply le_antisymm hp.length_le
    rcases hu.2.1 with h|h
    · exact hv.2.2 u hp h
    · have hvl : v <+: l := ⟨s,hv.1.symm⟩
      simpa [hu.1,h] using hvl.length_le
  have e : a = c := (prefix_or_prefix_of_prefix (show a <+: l from ⟨b,ha.1.symm⟩)
    (show c <+: l from ⟨d,hc.1.symm⟩)).elim (aux ha hc) (fun h => (aux hc ha h).symm)
  subst c
  exact ⟨rfl,append_cancel_left (ha.1.symm.trans hc.1)⟩

/-- Reverse the unexamined tail after the first successful prefix. -/
def flipTail (l : List X) : List X :=
  (cut_exists P l).choose ++ (cut_exists P l).choose_spec.choose.reverse

lemma flipTail_cut {l a b : List X} (h : Cut P l a b) :
    flipTail P l = a ++ b.reverse := by
  obtain ⟨ea,eb⟩ := cut_unique P (cut_exists P l).choose_spec.choose_spec h
  unfold flipTail
  rw [eb,ea]

lemma flipTail_involutive : Function.Involutive (flipTail P) := by
  intro l
  obtain ⟨a,b,h⟩ := cut_exists P l
  have h' : Cut P (flipTail P l) a b.reverse :=
    ⟨flipTail_cut P h, h.2.1.imp_right (by simp), h.2.2⟩
  rw [flipTail_cut P h', reverse_reverse, ← h.1]

lemma flipTail_perm (l : List X) : (flipTail P l).Perm l := by
  obtain ⟨a,b,h⟩ := cut_exists P l
  rw [flipTail_cut P h,h.1]
  exact (reverse_perm b).append_left a

/-- Apply the cut to the reversed word. This moves the reversed shortest
successful suffix to the front, or reverses the entire word on failure. -/
def splitOrder (s : List X) : {l : List X // l.Perm s} ≃ {l : List X // l.Perm s} where
  toFun l := ⟨flipTail P l.val.reverse, (flipTail_perm P _).trans
    ((reverse_perm _).trans l.property)⟩
  invFun l := ⟨(flipTail P l.val).reverse, (reverse_perm _).trans
    ((flipTail_perm P _).trans l.property)⟩
  left_inv l := Subtype.ext (by simp [flipTail_involutive P _])
  right_inv l := Subtype.ext (by simp [flipTail_involutive P _])

end Shore
