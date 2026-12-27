module

public import PachTardos.Parity

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}


lemma ordinary_sub : ordinary b i j ⊆ binary b := (erase_subset _ _).trans (erase_subset _ _)
@[simp] lemma not_left : i ∉ ordinary b i j := by simp [ordinary]
@[simp] lemma not_right : j ∉ ordinary b i j := notMem_erase _ _

lemma Bits.feasible (h : Bits b i j) (hc : (binary b).card = t+2*s+1)
    (he : e+f = 1) (z : Word b) :
    agree t (parity i j z s e) (parity i j z s f) := by
  intro x hx y hy
  let J := ordinary b i j
  have hn : J.card + 2 = t+2*s+1 := h.size.trans hc
  change t ≤ (same x y).card
  have hx' : (err J x z).card + fee i j x e ≤ s := mem_parity.mp hx
  have hy' : (err J y z).card + fee i j y f ≤ s := mem_parity.mp hy
  let D := J \ (err J x z ∪ err J y z)
  have hd : D ⊆ same x y := by
    intro l hl
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    simp only [mem_union,mem_err,hl,true_and,not_or,not_not] at hn
    exact mem_same.mpr (hn.1.trans hn.2.symm)
  have hc' : D.card = J.card - (err J x z ∪ err J y z).card :=
    card_sdiff_of_subset (union_subset err_sub err_sub)
  have hh := card_union_le (err J x z) (err J y z)
  by_cases het : color i j x = e ∧ color i j y = f
  · obtain ⟨l,hl,hl'⟩ : ∃ l ∉ J, l ∈ same x y := by
      rcases h.one_same (show color i j x ≠ color i j y by omega) with h | h
      · exact ⟨i,not_left,mem_same.mpr h.1⟩
      exact ⟨j,not_right,mem_same.mpr h.2⟩
    have hv := card_le_card (insert_subset hl' hd)
    rw [card_insert_of_notMem (show l ∉ D from fun e => hl (mem_sdiff.mp e).1)] at hv
    omega
  have hle := card_le_card hd
  unfold fee at hx' hy'
  split at hx' <;> split at hy' <;> omega

lemma bit_best (hb : valid b) (hs : I ⊆ binary b) (hc : I.card = m) :
    best (prob b) I m := by
  rw [← fair_binary hb] at hs
  exact ⟨hc,fun x hx y _ => ((prob_capped hb).2 y).2.trans (mem_fair.mp (hs hx)).ge⟩

lemma Bits.attain (h : Bits b i j) (hb : valid b) (hw : winsPair (prob b) t (t+2*s))
    (hc : (binary b).card = t+2*s+1) (he : e+f = 1) (z : Word b) :
    agree t (parity i j z s e) (parity i j z s f) ∧
      value (parity i j z s e) (parity i j z s f) = Q b ^ 2 * P (prob b) t (t+2*s) := by
  have hI := bit_best hb (erase_subset j (binary b))
    (show ((binary b).erase j).card = t+2*s by
      rw [card_erase_of_mem (mem_binary.mpr h.right),hc];omega)
  have hv := (ball_pair hb hw.1 hw.2.1 hI z).2
  rw [show lo t (t+2*s) = s by unfold lo;omega,
    show hi t (t+2*s) = s by unfold hi lo;omega] at hv
  rw [value,h.card_parity z s (show e < 2 by omega),h.card_parity z s (show f < 2 by omega)]
  exact ⟨h.feasible hc he z,hv⟩

lemma listed_value (hb : valid b) (hw : winsPair (prob b) t m) (ha : wordShape t A B) :
    agree t A B ∧ value A B = Q b ^ 2 * P (prob b) t m := by
  rcases ha with ⟨k,K,v,hk,hK,hh⟩ | ⟨r,i,j,v,hr,hc,hi,hj,hij,hh⟩
  · rw [hw.eq hk]
    obtain ⟨hg,hv⟩ := ball_pair hb hk.1 hk.2.1 hK v
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hg,hv⟩
    exact ⟨symm hg,by rw [value,mul_comm];exact hv⟩
  rw [hw.eq hr]
  have h : Bits b i j := ⟨mem_binary.mp hi,mem_binary.mp hj,hij⟩
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h.attain hb hr hc rfl v

lemma twisted (h : Bits b i j) (hw : winsPair (prob b) t (t+2*s))
    (hc : (binary b).card = t+2*s+1) (he : e+f = 1)
    (ha : A = parity i j z s e) (hd : B = parity i j z s f) : wordShape t A B := by
  refine .inr ⟨s,i,j,z,hw,hc,mem_binary.mpr h.left,mem_binary.mpr h.right,h.ne,?_⟩
  rcases (show e = 0 ∧ f = 1 ∨ e = 1 ∧ f = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨ha,hd⟩
  exact .inr ⟨ha,hd⟩
end PT.W
