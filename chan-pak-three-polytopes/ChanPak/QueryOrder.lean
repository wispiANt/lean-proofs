module

public import ChanPak.QueryTime

@[expose] public section


/-! All vertex copies precede all edges. Edges are labelled by rank in
the bitmap, so there is no need to compute a sorting permutation. -/
open Computability
noncomputable section
namespace ChanPak.Counting
namespace Rank
open Node
variable {k : ℕ} {H : ThreeDMHypergraph} {t : ℕ}

def loc : Slots k → ℕ
  | .inl i => i.val
  | .inr (.inl i) => k+i.val
  | .inr (.inr i) => 2*k+i.val

theorem loc_inj : Function.Injective (loc (k := k)) := by
  rintro (i|i|i) (j|j|j) h <;> simp only [loc] at h <;> simp <;> omega

def code (x : Slots k × Fin t) := t * loc x.1 + x.2.val

theorem code_lt (x : Slots k × Fin t) : code x < 3*k*t := by
  have hl : loc x.1 < 3*k := by rcases x with ⟨(i|i|i),j⟩ <;> simp only [loc] <;> omega
  have h := Nat.mul_le_mul_left t hl
  rw [Nat.mul_succ, Nat.mul_comm t (3*k)] at h
  unfold code
  omega

theorem code_div (x : Slots k × Fin t) : code x / t = loc x.1 := by
  rw [code,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem code_inj : Function.Injective (code (k := k) (t := t)) := by
  intro x y h
  have hl := congrArg (· / t) h
  rw [code_div, code_div] at hl
  exact Prod.ext (loc_inj hl) (Fin.ext (Nat.add_left_cancel (by unfold code at h; rwa [hl] at h)))

theorem before_lt {i j : ℕ} (hi : i ∈ slots H) (h : i < j) :
    before H i < before H j := by
  apply Finset.card_lt_card
  exact ⟨fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans h⟩,
    fun he => lt_irrefl i (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hi,h⟩))).2⟩

theorem eq_before {i j : ℕ} (hi : i ∈ slots H) (hj : j ∈ slots H)
    (h : before H i = before H j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact absurd h (before_lt hi a).ne
  · exact a
  · exact absurd h.symm (before_lt hj a).ne

theorem slot_mem (a : ↥H.edges) : idx a.val ∈ slots H := Finset.mem_image_of_mem idx a.property

def num : Query H t → ℕ
  | edge a => 3*H.k*t + before H (idx a.val)
  | vertex v => code v

theorem num_lt (x : Query H t) : num x < 3*H.k*t + H.edges.card := by
  cases x with
  | edge a =>
    rw [num,← last]
    exact Nat.add_lt_add_left (before_lt (slot_mem a) (idx_spec _).1) _
  | vertex v =>
    rw [num]
    exact (code_lt v).trans_le (Nat.le_add_right _ _)

theorem num_inj : Function.Injective (num (H := H) (t := t)) := by
  rintro (a|a) (b|b) h <;> simp only [num] at h
  · exact congrArg edge (Subtype.ext (inj (eq_before (slot_mem a) (slot_mem b)
      (Nat.add_left_cancel h))))
  · have := code_lt b; omega
  · have := code_lt a; omega
  · exact congrArg vertex (code_inj h)

def indexEquiv (H : ThreeDMHypergraph) (t : ℕ) : Query H t ≃ Fin (3*H.k*t + H.edges.card) :=
  Equiv.ofBijective (fun x => ⟨num x,num_lt x⟩) <| by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => num_inj (congrArg Fin.val h),by rw [query_card,Fintype.card_fin,add_comm]⟩

theorem num_mono {x y : Query H t} (h : x ≤ y) : num x ≤ num y := by
  change rel _ _ x y at h
  cases x with
  | edge a =>
    cases y with
    | edge b => cases (show a=b from h); exact le_rfl
    | vertex b => exact False.elim h
  | vertex a =>
    cases y with
    | vertex b => cases (show a=b from h); exact le_rfl
    | edge b => exact (code_lt a).le.trans (Nat.le_add_right _ _)
end Rank

def queryPresentation (H : ThreeDMHypergraph) (t : ℕ) : Presentation (Query H t) :=
  ⟨_,(Rank.indexEquiv H t).symm⟩

theorem querySorted (H : ThreeDMHypergraph) (t : ℕ) :
    (queryPresentation H t).Sorted := by
  unfold Presentation.Sorted queryPresentation
  dsimp only
  intro i j h
  have hh := Rank.num_mono h
  change (Rank.indexEquiv H t ((Rank.indexEquiv H t).symm i)).val ≤
    (Rank.indexEquiv H t ((Rank.indexEquiv H t).symm j)).val at hh
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh

end ChanPak.Counting
