module
public import Ekns.Middle
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace EKNS
open Finset
variable {k : ℕ}

def supp (a : Fin k) (x : Word 8 k) : Mask := univ.filter fun i => x i = a

@[simp] theorem mem_supp {a : Fin k} {x : Word 8 k} {i : I} :
    i ∈ supp a x ↔ x i = a := by simp [supp]

def cell (a b : Fin k) (s t : Mask) : Finset (Word 8 k) :=
  Fintype.piFinset fun i => if i ∈ s then {a} else if i ∈ t then {b} else univ.erase a

theorem mem_cell {a b : Fin k} {s t : Mask} {x : Word 8 k}
    (ok : t = ∅ ∨ (a ≠ b ∧ Disjoint s t)) :
    x ∈ cell a b s t ↔ supp a x = s ∧ ∀ i ∈ t, x i = b := by
  rw [cell, Fintype.mem_piFinset]
  have ab (i) (hi : i ∈ t) : b ≠ a ∧ i ∉ s := by
    rcases ok with rfl|⟨ne,d⟩
    · simp at hi
    exact ⟨ne.symm,fun h => disjoint_left.mp d h hi⟩
  constructor
  · intro h
    constructor
    · ext i
      specialize h i
      rw [mem_supp]
      by_cases hi : i ∈ s
      · simpa [hi] using h
      by_cases ht : i ∈ t
      · simp [hi, ht] at h
        simp [hi,h,(ab i ht).1]
      simpa [hi,ht] using h
    intro i hi
    simpa [(ab i hi).2,hi] using h i
  rintro ⟨hx,ht⟩ i
  have iff := (mem_supp (a := a) (x := x) (i := i)).symm
  rw [hx] at iff
  by_cases hi : i ∈ s
  · simp [hi, iff]
  by_cases hit : i ∈ t
  · simp [hi, hit, ht i hit]
  simp [hi,hit,iff]

theorem cell_card (a b : Fin k) (s t : Mask) :
    (cell a b s t).card = (k-1) ^ (8 - (s ∪ t).card) := by
  rw [cell, Fintype.card_piFinset]
  have eq (i : I) :
      (if i ∈ s then ({a} : Finset (Fin k)) else if i ∈ t then {b} else univ.erase a).card =
      if i ∈ s ∪ t then 1 else k-1 := by
    by_cases h : i ∈ s <;> by_cases g : i ∈ t <;> simp [h,g]
  simp_rw [eq]
  rw [prod_ite (fun _ => 1) (fun _ => k-1),filter_notMem_eq_sdiff,← compl_eq_univ_sdiff]
  rw [prod_const,prod_const,card_compl,Fintype.card_fin,one_pow,one_mul]

def high : Finset Mask := univ.powerset.filter fun s => 5 ≤ s.card

@[simp] theorem mem_high {s : Mask} : s ∈ high ↔ 5 ≤ s.card := by simp [high]

def weight (q : ℕ) (s : Mask) := q ^ (8 - s.card)

def L (q : ℕ) := 24*q^4 + 56*q^3 + 28*q^2 + 8*q + 1

theorem formula (q : ℕ) : 24*q^4 + ∑ s ∈ high, weight q s = L q := by
  unfold high
  rw [sum_filter]
  change 24*q^4 + (∑ s ∈ (univ : Mask).powerset,
    (fun m => if 5 ≤ m then q^(8-m) else 0) s.card) = _
  rw [sum_powerset_apply_card (fun m => if 5 ≤ m then q^(8-m) else 0)]
  simp [I,sum_range_succ,Nat.choose,L]
  ring

theorem lift_bound {A : Finset (Word 8 k)} (h : OneSymbol A) : A.card ≤ L (k-1) := by
  obtain ⟨a,U,inter,sym,gen⟩ := h
  let V := A.image (supp a)
  obtain ⟨low,bound⟩ := mask_bound U V inter sym (by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨t,ht,sub⟩ := (gen x).mp hx
    exact ⟨t,ht,fun i hi => mem_supp.mpr (sub i hi)⟩)
  let R := V.filter fun s => s.card = 4
  let q := k-1
  have sub : V ⊆ R ∪ high := by
    intro s hs
    have := low s hs
    simp [R,hs]
    omega
  have dis : Disjoint R high := by
    exact disjoint_left.mpr fun s hs ht => by
      have := (mem_filter.mp hs).2
      have := mem_high.mp ht
      omega
  calc
    A.card = ∑ s ∈ V, (A.filter fun x => supp a x = s).card :=
      card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)
    _ ≤ ∑ s ∈ V, weight q s := by
      refine sum_le_sum fun s _ => ?_
      have eq : weight q s = (cell a a s ∅).card := by simp [cell_card,weight,q]
      rw [eq]
      exact card_le_card fun x hx => (mem_cell (.inl rfl)).mpr
        ⟨(mem_filter.mp hx).2, by simp⟩
    _ ≤ ∑ s ∈ R ∪ high, weight q s := sum_le_sum_of_subset sub
    _ = R.card * q^4 + ∑ s ∈ high, weight q s := by
      rw [sum_union dis]
      congr 1
      calc
        _ = ∑ _s ∈ R, q^4 := sum_congr rfl fun s hs => by simp [weight, (mem_filter.mp hs).2]
        _ = _ := by simp
    _ ≤ 24*q^4 + ∑ s ∈ high, weight q s := Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _
    _ = L q := formula q
