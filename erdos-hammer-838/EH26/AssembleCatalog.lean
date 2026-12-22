module

public import EH26.AssembleCompact

/-! A bounded slice of the screened catalog. Check the largest letter
index by bit length without constructing the global cap or its range. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt EH26.Compress

def capCheck (k r : Nat) := decide (r.log2 < 10+2*(mBase k)^3)

theorem capCheck_iff (k r : Nat) : capCheck k r = true ↔ r+1 ≤ cap k := by
  by_cases e : r = 0
  · subst r
    exact iff_of_true (decide_eq_true (by simp; omega)) (cap_pos k)
  exact decide_eq_true_iff.trans (Nat.log2_lt e)

def slice (k r : Nat) := Speed.families (fun j => Speed.codes j (r+1)) k

theorem subcodes (k r B : Nat) (h : r ≤ B) :
    (Speed.codes k r).Sublist (Speed.codes k B) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step h ih =>
    unfold Speed.codes at *
    rw [List.range_succ,List.flatMap_append]
    exact ih.trans (List.sublist_append_left _ _)

theorem slice_in {k r : Nat} {a : Family} (h : capCheck k r = true) (m : a ∈ slice k r) :
    a ∈ Speed.families Speed.screened k := by
  obtain ⟨e,s,n,l⟩ := Speed.families_iff.mp m
  exact Speed.families_iff.mpr ⟨e,s.trans (subcodes k _ _ ((capCheck_iff ..).mp h)),n,l⟩

theorem slice_full {k : Nat} {a : Family} (m : a ∈ Speed.families Speed.screened k) :
    capCheck k (Speed.maxLast a.types) = true ∧ a ∈ slice k (Speed.maxLast a.types) := by
  obtain ⟨eq,sub,ne,len⟩ := Speed.families_iff.mp m
  have h : (Pack.mk a []).Valid k := ⟨legal m,len,List.nil_sublist _,Nat.zero_le _⟩
  have b : Speed.maxLast a.types + 1 ≤ cap a.k := Speed.size_le h
  rw [eq] at b
  have high {xs : List Code} {x : Code} (e : x ∈ xs) : x.last ≤ Speed.maxLast xs := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [Speed.maxLast]
      rcases List.mem_cons.mp e with rfl|e
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)
  refine ⟨(capCheck_iff ..).mpr b,Speed.families_iff.mpr ⟨eq,?_,ne,len⟩⟩
  refine common_sublist ((Speed.screened_sound k).nodup (Code.codes_nodup ..)) sub
    (subcodes k _ _ b) ?_
  intro x hx
  obtain ⟨ok,t⟩ := (Speed.codes_iff ..).mp (sub.subset hx)
  obtain ⟨⟨_,f⟩,c⟩ := (Code.codes_iff ..).mp ok
  exact (Speed.codes_iff ..).mpr ⟨(Code.codes_iff ..).mpr ⟨⟨Nat.lt_succ_of_le (high hx),f⟩,c⟩,t⟩

def slots (a : Family) (k : Nat) := short k (List.range a.slots.length)

theorem valid {k : Nat} {a : Family} (m : a ∈ Speed.families Speed.screened k)
    {js : List Nat} (e : js ∈ slots a k) : (Pack.mk a js).Valid k :=
  ⟨legal m,(Speed.families_iff.mp m).2.2.2,short_iff.mp e⟩

end EH26.Cofinal
