module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Orders
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Permutation

@[expose] public noncomputable section
namespace Shore
open List
variable {X : Type*} (P Q R : List X → Prop)

theorem bounded (l : List X) :
    ∃ n : ℕ, l.length + 1 = n ∨ ∃ a, a <+: l ∧ P a ∧ a.length = n :=
  ⟨_,Or.inl rfl⟩

open Classical in
def waitLen (l : List X) := Nat.find (bounded P l)

lemma wait_spec (l : List X) :
    l.length + 1 = waitLen P l ∨ ∃ a, a <+: l ∧ P a ∧ a.length = waitLen P l := by
  classical
  exact Nat.find_spec (bounded P l)

lemma wait_le {l a : List X} (ha : a <+: l) (hp : P a) :
    waitLen P l ≤ a.length := by
  classical
  exact Nat.find_min' (bounded P l) (.inr ⟨a,ha,hp,rfl⟩)

lemma wait_bound (l : List X) : waitLen P l ≤ l.length + 1 := by
  classical
  exact Nat.find_min' (bounded P l) (.inl rfl)

lemma wait_split (glue : ∀ a b, (a ++ b).Nodup → Q a → P b → R (a ++ b))
    (l : List X) (hn : l.Nodup) :
    waitLen R (flipTail Q l.reverse) ≤ waitLen P l + waitLen Q l.reverse := by
  obtain ⟨a,b,h⟩ := cut_exists Q l.reverse
  rw [flipTail_cut Q h]
  have e : l = b.reverse ++ a.reverse := by
    simpa using congrArg List.reverse h.1
  have len : l.length = b.length + a.length := by
    exact (congrArg List.length e).trans (by simp)
  have top := wait_bound R (a ++ b.reverse)
  simp only [length_append,length_reverse] at top
  by_cases big : l.length < waitLen P l + waitLen Q l.reverse
  · omega
  rcases wait_spec Q l.reverse with bad|⟨u,hu,qu,eu⟩
  · rw [length_reverse] at bad; omega
  have ea : u = a := by
    rcases prefix_or_prefix_of_prefix hu (show a <+: l.reverse from ⟨b,h.1.symm⟩) with ha|ha
    · exact ha.eq_of_length (le_antisymm ha.length_le (h.2.2 u ha qu))
    · apply Eq.symm
      apply ha.eq_of_length
      refine le_antisymm ha.length_le ?_
      rcases h.2.1 with qa|eb
      · rw [eu]; exact wait_le Q ⟨b,h.1.symm⟩ qa
      · have := hu.length_le
        rw [length_reverse] at this
        simp [eb] at len
        omega
  subst u
  rcases wait_spec P l with bad|⟨v,hv,pv,ev⟩
  · omega
  have hvb : v <+: b.reverse := by
    rw [prefix_iff_eq_take.mp hv, e, take_append_of_le_length (by rw [length_reverse]; omega)]
    exact take_prefix _ _
  have hp : a ++ v <+: a ++ b.reverse := by
    obtain ⟨d,hd⟩ := hvb
    exact ⟨d,by rw [append_assoc,hd]⟩
  have nd : (a ++ b.reverse).Nodup := by
    rw [← flipTail_cut Q h]
    exact ((flipTail_perm Q _).trans (reverse_perm l)).nodup_iff.mpr hn
  refine (wait_le R hp (glue a v (nd.sublist hp.sublist) qu pv)).trans ?_
  rw [length_append,eu,ev,Nat.add_comm]

@[instance_reducible] def words (s : List X) : Fintype {l : List X // l.Perm s} := by
  classical
  exact Fintype.subtype s.permutations.toFinset (by simp [mem_permutations])

attribute [local instance] words

def totalWait (s : List X) := ∑ l : {l : List X // l.Perm s}, waitLen P l.val

theorem total_split (glue : ∀ a b, (a ++ b).Nodup → Q a → P b → R (a ++ b))
    (s : List X) (hs : s.Nodup) :
    totalWait R s ≤ totalWait P s + totalWait Q s := by
  let rev : {l : List X // l.Perm s} ≃ {l : List X // l.Perm s} :=
    { toFun := fun l => ⟨l.val.reverse,(reverse_perm _).trans l.property⟩
      invFun := fun l => ⟨l.val.reverse,(reverse_perm _).trans l.property⟩
      left_inv := fun _ => Subtype.ext (reverse_reverse _)
      right_inv := fun _ => Subtype.ext (reverse_reverse _) }
  unfold totalWait
  rw [← (splitOrder Q s).sum_comp, ← rev.sum_comp (fun l => waitLen Q l.val),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => wait_split P Q R glue l.val (l.property.nodup_iff.mpr hs)

open Classical in
lemma wait_count (mono : ∀ a b, a <+: b → P a → P b) (l : List X) :
    (Finset.filter (fun i => ¬P (l.take i)) (Finset.range (l.length+1))).card = waitLen P l := by
  suffices (Finset.filter (fun i => ¬P (l.take i)) (Finset.range (l.length+1))) =
      Finset.range (waitLen P l) by rw [this,Finset.card_range]
  ext i
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  constructor
  · rintro ⟨hi,hp⟩
    by_contra! h
    rcases wait_spec P l with hbad|⟨a,ha,pa,ea⟩
    · omega
    apply hp
    apply mono a _ _ pa
    rw [prefix_iff_eq_take, take_take, min_eq_left (ea.trans_le h)]
    exact prefix_iff_eq_take.mp ha
  · intro hi
    refine ⟨hi.trans_le (wait_bound P l),fun hp => ?_⟩
    exact hi.not_ge ((wait_le P (take_prefix i l) hp).trans (length_take_le _ _))

end Shore
