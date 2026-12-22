module

public import EH26.PruneBound

/-!
Use the largest arity in the pack instead of the global cap when
calculating the precision and the sample. Unused trailing coordinates
have zero mass, and all prior labels on the shorter alphabet stay in it.
-/

@[expose] public section
namespace EH26.Speed
open Erdos838.Core EH25.Opt EH26.Compress

def maxLast : List Code → Nat
  | [] => 0
  | a :: xs => max a.last (maxLast xs)

def size (b : Pack) : Nat := maxLast b.family.types + 1

/-- Build the short menu directly. No call to the ambient menu or cap. -/
def compact (b : Pack) : Menu where
  d := {
    entries := b.keep
    letters := List.range (size b - 1)
    prior := fun i => (b.family.entry i).prior
    chains := fun i => (b.family.entry i).chains }
  active i j := decide (j < (b.family.entry i).last)

variable {b : Pack} {k : Nat}

private theorem last_le {xs : List Code} {a : Code} (h : a ∈ xs) :
    a.last ≤ maxLast xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [maxLast]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem size_le (hb : b.Valid k) : size b ≤ cap b.family.k := by
  obtain ⟨e,s,_⟩ := (Family.all_iff _ _).mp hb.1
  have h : ∀ xs : List Code, xs.Sublist (Code.codes k (cap k)) → maxLast xs < cap k := by
    intro xs
    induction xs with
    | nil => exact fun _ => cap_pos k
    | cons a xs ih =>
      intro u
      have ha := ((Code.codes_iff _ _ _).mp (u.subset (List.mem_cons_self ..))).1.1
      have hr := ih (List.sublist_of_cons_sublist u)
      rw [maxLast]
      omega
  rw [e]
  exact h _ s

theorem reg (hb : b.Valid k) : (compact b).Regular (size b) := by
  have r := b.family.regularAt (B:=size b) (by unfold size;omega)
    (fun _ ha => Nat.lt_succ_of_le (last_le ha))
  have s := hb.2.2.1
  exact ⟨s.nodup r.entries,r.letters,fun i hi => r.labels i (s.subset hi),
    fun i hi => r.lengths i (s.subset hi),r.size,r.pos⟩

private theorem initial {m n : Nat} (h : m ≤ n) :
    ((List.range n).filter fun i => decide (i < m)) = List.range m := by
  induction h with
  | refl => exact List.filter_eq_self.mpr fun _ hi => decide_eq_true (List.mem_range.mp hi)
  | @step n hn ih =>
    rw [List.range_succ,List.filter_append,ih]
    simp [Nat.not_lt.mpr hn]

theorem available_eq (hb : b.Valid k) (i : Nat) (hi : i ∈ b.keep) :
    Prune.available (compact b) i = Prune.available b.menu i := by
  have e := b.family.entry_mem i (List.mem_range.mp (hb.2.2.1.subset hi))
  have l : (b.family.entry i).last ≤ size b - 1 := last_le e
  have u := Nat.le_trans l (Nat.sub_le_sub_right (size_le hb) 1)
  exact (initial l).trans (initial u).symm

theorem domain (hb : b.Valid k) (p : Point) :
    (compact b).Domain p ↔ b.menu.Domain p := by
  constructor <;> intro h <;> refine ⟨h.1,?_,h.2.2⟩ <;> intro i hi
  · apply Prune.available_iff.mp
    rw [← available_eq hb i hi]
    exact Prune.available_iff.mpr (h.2.1 i hi)
  · apply Prune.available_iff.mp
    rw [available_eq hb i hi]
    exact Prune.available_iff.mpr (h.2.1 i hi)

private theorem extend_total {α : Type} {I J : List α} (s : I.Sublist J)
    (nd : J.Nodup) {f : α → Rat} (z : ∀ i ∈ J, i ∉ I → f i = 0) :
    total I f = total J f := by
  induction s with
  | slnil => rfl
  | @cons I J i s ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    rw [total,z i (by simp) (fun hi => h (s.subset hi)),Rat.zero_add]
    exact ih nd (fun j hj => z j (List.mem_cons_of_mem _ hj))
  | @cons_cons I J i s ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    rw [total,total]
    rw [ih nd (fun j hj hj' => z j (List.mem_cons_of_mem _ hj) (by grind))]

private theorem partition_same {I J : List Nat} (s : I.Sublist J) (nd : (padded J).Nodup)
    {x : Nat → Rat} (z : ∀ i, i ∉ I → x i = 0)
    {h : Rat → Rat} (hz : h 0 = 0) {g : Option Nat → Option Nat}
    (hg : ∀ i ∈ padded I, g i ∈ padded I) :
    partitionH I (padded I) g h x = partitionH J (padded J) g h x := by
  have sub : (padded I).Sublist (padded J) := (s.map some).cons_cons none
  have nd' := List.Pairwise.of_map some (fun i j e h => e (congrArg some h))
    (List.nodup_cons.mp nd).2
  have eq : pad I x = pad J x := by
    funext i
    cases i with
    | none => exact congrArg (1 - ·) (extend_total s nd' (fun i _ => z i))
    | some _ => rfl
  have off : ∀ i, i ∉ padded I → pad I x i = 0 := by
    intro i hi
    cases i with
    | none => simp [padded] at hi
    | some i => exact z i (by simpa [padded] using hi)
  have sums : merge (padded I) g (pad I x) = merge (padded J) g (pad J x) := by
    rw [← eq]
    funext y
    apply extend_total sub nd
    intro i _ hi
    simp [off i hi]
  unfold partitionH entropy
  rw [← sums]
  apply extend_total sub nd
  intro y _ hy
  have zero : merge (padded I) g (pad I x) y = 0 := by
    unfold merge
    rw [total_eq (g:=fun _ => 0) (by
      intro i hi
      exact if_neg (fun e : g i = y => hy (e ▸ hg i hi))),total_const,Rat.mul_zero]
  rw [zero,hz]

theorem sample_same (hb : b.Valid k) (p : Point) (hp : (compact b).Domain p)
    (h : Rat → Rat) (hz : h 0 = 0) :
    (compact b).d.sample h p = b.menu.d.sample h p := by
  have s : (compact b).d.letters.Sublist b.menu.d.letters := by
    change (List.range (size b - 1)).Sublist (List.range (cap b.family.k - 1))
    rw [List.range_eq_range',List.range_eq_range']
    exact List.range'_sublist_right.mpr (Nat.sub_le_sub_right (size_le hb) 1)
  have eq : (compact b).d.charge h p = b.menu.d.charge h p := by
    funext j
    apply total_eq
    intro i hi
    have z := (hp.2.1 i hi).1.2.2
    have e := partition_same s (Pack.regular hb).letters z hz (g:=id) (fun _ ha => ha)
    have v := partition_same s (Pack.regular hb).letters z hz ((reg hb).labels i hi j)
    simp only [Design.suffixH,Design.finalH,Design.priorH,e,v]
    rfl
  unfold Design.sample
  rw [eq]
  rfl

theorem sample_eq (hb : b.Valid k) (p : Point) (hp : (compact b).Domain p)
    (n : Nat) (hn : 0 < n) :
    (compact b).d.sample (atom n) p = b.menu.d.sample (atom n) p :=
  sample_same hb p hp _ (anchors n hn 0 0 (by simp)).zero

end EH26.Speed
