module

public import PachTardos.Sorted

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

@[simp] lemma mem_binary : i ∈ binary b ↔ b i = 2 := by simp [binary]
@[simp] lemma mem_bits : i ∈ bits x ↔ b i = 2 ∧ (x i).val = 1 := by simp [bits]

lemma bits_sub (x : Word b) : bits x ⊆ binary b := filter_subset _ _

lemma bits_opp (h : y ∈ opp x) : bits x = binary b \ bits y := by
  ext j
  have e := mem_opp.mp h j
  simp; omega

lemma same_bits (h : bits x = bits y) (j) (hj : b j = 2) : x j = y j := by
  have he : j ∈ bits x ↔ j ∈ bits y := by rw [h]
  simp only [mem_bits,hj,true_and] at he
  omega

def copies (b : Sizes n) := ∏ j, if b j = 2 then 1 else b j

lemma count_bits (hb : ∀ j, 2 ≤ b j) (hs : I ⊆ binary b) :
    (univ.filter fun x : Word b => bits x = I).card = copies b := by
  let d : Word b := fun j => ⟨if j ∈ I then 1 else 0,by have := hb j;split <;> omega⟩
  let T := fun j => if b j = 2 then {d j} else univ
  have he : (univ.filter fun x : Word b => bits x = I) = Fintype.piFinset T := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h j
      have hh : j ∈ bits x ↔ j ∈ I := by rw [h]
      simp only [mem_bits] at hh
      by_cases e : b j = 2
      · rw [show T j = {d j} from if_pos e,mem_singleton,Fin.ext_iff]
        dsimp [d]
        by_cases f : j ∈ I
        · rw [if_pos f];exact (hh.mpr f).2
        rw [if_neg f]
        have hn : (x j).val ≠ 1 := fun h => f (hh.mp ⟨e,h⟩)
        omega
      simp [T,e]
    · intro h
      ext j
      specialize h j
      have hh : j ∈ I → b j = 2 := fun e => mem_binary.mp (hs e)
      by_cases e : b j = 2
      · simp [T,e,Fin.ext_iff,d] at h
        simp [e,h]
      simp [e,mt hh e]
  rw [he,Fintype.card_piFinset,copies]
  refine prod_congr rfl fun j _ => ?_
  by_cases e : b j = 2 <;> simp [T,e]

def patterns (b : Sizes n) (D : Family n) := univ.filter fun x : Word b => bits x ∈ D

lemma pattern_card (hb : ∀ j, 2 ≤ b j) {D : Family n} (hs : D ⊆ (binary b).powerset) :
    (patterns b D).card = D.card * copies b := by
  have hm : Set.MapsTo (bits (b := b)) ↑(patterns b D) ↑D := fun _ h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _I ∈ D, copies b := by
      refine sum_congr rfl fun I hi => ?_
      rw [← count_bits hb (mem_powerset.mp (hs hi))]
      congr 1
      ext x
      simp [patterns]
      exact fun e => e.symm ▸ hi
    _ = _ := by simp

lemma pattern_half (hb : ∀ j, 2 ≤ b j) {D : Family n} (hs : D ⊆ (binary b).powerset) :
    2*(patterns b D).card = Fintype.card (Word b) ↔ 2*D.card = (binary b).powerset.card := by
  have he := pattern_card hb (Subset.refl (binary b).powerset)
  have hh : patterns b (binary b).powerset = univ :=
    eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,mem_powerset.mpr (bits_sub x)⟩
  rw [hh,card_univ] at he
  have hp : 0 < copies b := prod_pos fun i _ => by have := hb i;split <;>omega
  rw [pattern_card hb hs,he,← mul_assoc]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hp h,fun h => by rw [h]⟩
end PT.W
