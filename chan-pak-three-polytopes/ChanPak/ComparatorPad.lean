module

public import ChanPak.ComparatorFast

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section

open Computability PaperLib.Computability
open scoped Classical
noncomputable section
namespace ChanPak.Comparator
variable {P : Marked}

def access (F : Presentation P.carrier) (i : ℕ) :=
  if h : i < F.n then F.label ⟨i,h⟩ else P.mark

theorem length_eq (F : Presentation P.carrier) : size P = F.n :=
  (Fintype.card_congr F.label.symm).trans (Fintype.card_fin _)

theorem first_eq (F : Presentation P.carrier)
    (hm : ∃ i : Fin F.n, i.val = 0 ∧ F.label i = P.mark) : access F 0 = P.mark := by
  obtain ⟨⟨i,h⟩,rfl,he⟩ := hm
  exact (dite_eq_left h).trans he

theorem rel_iff (F : Presentation P.carrier) {i j : ℕ} (hi : i < F.n) (hj : j < F.n) :
    F.rel i j = true ↔ access F i ≤ access F j := by
  simp [Presentation.rel,access,hi,hj]

theorem pad_data (F : Presentation P.carrier) (hz : access F 0 = P.mark) (k : ℕ) :
    ∃ (Q : Marked) (f : ℕ → Q.carrier), size Q = F.n + k ∧ ratio Q = ratio P ∧
      f 0 = Q.mark ∧ (∀ a, ∃ i < F.n+k, f i = a) ∧
      ∀ i j, i < F.n+k → j < F.n+k →
        ((if decide (j < F.n) then F.rel i j else decide (i ≤ j)) = true ↔ f i ≤ f j) := by
  induction k with
  | zero =>
    refine ⟨P,access F,length_eq F,rfl,hz,?_,?_⟩
    · intro a
      obtain ⟨i,rfl⟩ := F.label.surjective a
      exact ⟨i,i.isLt,by simp [access,i.isLt]⟩
    · intro i j hi hj
      change j < F.n at hj; simpa [hj] using rel_iff F hi hj
  | succ k ih =>
    obtain ⟨Q,f,hq,hr,hz',hs,hc⟩ := ih
    let n := F.n+k
    let g (i : ℕ) : WithTop Q.carrier := if i < n then ↑(f i) else ⊤
    have hn : 0 < n := (Gadget.size_pos Q).trans_eq hq
    refine ⟨adjoinTop Q,g,by rw [size_adjoinTop,hq]; omega,?_,?_,?_,?_⟩
    · rw [ratio,count_adjoinTop,deleted_adjoinTop]
      exact hr
    · change g 0 = (Q.mark : WithTop Q.carrier)
      simp [g,hn,hz']
    · intro a
      change WithTop Q.carrier at a
      cases a using WithTop.recTopCoe with
      | top => exact ⟨n,by unfold n;omega, by simp [g]; rfl⟩
      | coe a =>
        obtain ⟨i,hi,rfl⟩ := hs a
        exact ⟨i,by omega,ite_eq_left hi⟩
    · intro i j hi hj
      change _ ↔ g i ≤ g j
      change i < n+1 at hi
      change j < n+1 at hj
      by_cases hj' : j < n
      · by_cases hi' : i < n
        · simpa only [g,ite_eq_left hi',ite_eq_left hj',WithTop.coe_le_coe] using hc i j hi' hj'
        · have hh : ¬i < F.n := by unfold n at *; omega
          have hne : ¬i ≤ j := by omega
          simp [g,hi',hj',Presentation.rel,hh,hne]
      · have hh : ¬j < F.n := by unfold n at *; omega
        have hle : i ≤ j := by omega
        simp [g,hj',hh,hle]

variable {α Γ : Type} {ea : α → List Γ} {T : α → Type} [∀ x, PartialOrder (T x)]
  {F : ∀ x, Presentation (T x)}

theorem cmp_at {β Δ : Type} {eb : β → List Δ} {f : β → α} {i j : β → ℕ} [Finite Γ]
    (h : Fast ea F) (hf : ComputableInPolyTime eb ea f)
    (hi : ComputableInPolyTime eb unaryUnit i) (hj : ComputableInPolyTime eb unaryUnit j) :
    ComputableInPolyTime eb encodeBool (fun x => (F (f x)).rel (i x) (j x)) :=
  ((hf.prodMk hi).prodMk hj).comp h.cmp

theorem fast_pad [Finite Γ] {U : α → Marked} {k : α → ℕ} (h : FastMarked ea U)
    (hk : ComputableInPolyTime ea unaryUnit k) :
    ∃ V : α → Marked, FastMarked ea V ∧
      ∀ x, size (V x) = size (U x) + k x ∧ ratio (V x) = ratio (U x) := by
  obtain ⟨G,hg,hm⟩ := h
  choose V f hs hr hz hsurj hc using fun x => pad_data (G x) (first_eq (G x) (hm x)) (k x)
  refine ⟨V,?_,fun x => ⟨by rw [hs,length_eq (G x)],hr x⟩⟩
  refine fast_of_test ea V (fun x => (G x).n + k x) hs f hz hsurj
    (fun x i j => if decide (j < (G x).n) then (G x).rel i j else decide (i ≤ j))
    hc (polyTime_add hg.len hk) ?_
  let b := encodeProdList ea unaryUnit
  have a := computableInPolyTime_fst b unaryUnit
  have x := a.comp (computableInPolyTime_fst ea unaryUnit)
  have i := a.comp (computableInPolyTime_snd ea unaryUnit)
  have j := computableInPolyTime_snd b unaryUnit
  exact (polyTime_lt j (x.comp hg.len)).ite hg.cmp (polyTime_le i j)
end ChanPak.Comparator
