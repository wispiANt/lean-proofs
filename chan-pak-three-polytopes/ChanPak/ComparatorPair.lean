module

public import ChanPak.ComparatorPad

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section

noncomputable section
open Computability PaperLib.Computability
open scoped Classical
namespace ChanPak.Comparator
open Gadget Gadget.Node
variable {H J : Marked} (F : Presentation H.carrier) (G : Presentation J.carrier)

def slot : Node H J Unit → ℕ
  | mark _ => 0
  | pivot => 1
  | bridge => 2
  | left i => (F.label.symm i.val).val + 2
  | right j => (G.label.symm j.val).val + (F.n + 1)

def pairTest (i j : ℕ) : Bool :=
  if decide (F.n+2 ≤ j) then
    if decide (F.n+2 ≤ i) then G.rel (i-(F.n+1)) (j-(F.n+1))
    else if decide (i = 2) then G.rel 0 (j-(F.n+1)) else true
  else if decide (j = 1) then !(decide (i = 2)) && decide (i < F.n+2)
  else if decide (j = 0) then decide (i = 0)
  else decide (2 ≤ i) && decide (i < F.n+2) && F.rel (j-2) (i-2)

theorem pos_idx (hz : access F 0 = H.mark) (i : Rest H) : 0 < (F.label.symm i.val).val := by
  have he : access F (F.label.symm i.val).val = i.val := by simp [access]
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,hz] at he
  exact i.property he.symm

theorem rel_idx (i j : H.carrier) :
    F.rel (F.label.symm i).val (F.label.symm j).val = true ↔ i ≤ j := by
  simp [Presentation.rel]

theorem rel_zero (hz : access F 0 = H.mark) (i : H.carrier) :
    F.rel 0 (F.label.symm i).val = true ↔ H.mark ≤ i := by
  rw [rel_iff F ((Gadget.size_pos H).trans_eq (length_eq F)) (Fin.isLt _),hz]
  simp [access]

theorem rel_zero_rev (hz : access F 0 = H.mark) (i : H.carrier) :
    F.rel (F.label.symm i).val 0 = true ↔ i ≤ H.mark := by
  rw [rel_iff F (Fin.isLt _) ((Gadget.size_pos H).trans_eq (length_eq F)),hz]
  simp [access]

theorem slot_test (hf : access F 0 = H.mark) (hg : access G 0 = J.mark)
    (a b : Node H J Unit) : pairTest F G (slot F G a) (slot F G b) = true ↔ a ≤ b := by
  have hn : 0 < F.n := (Gadget.size_pos H).trans_eq (length_eq F)
  have h0 : F.rel 0 0 = true := (rel_iff F hn hn).mpr le_rfl
  have hl (i : Rest H) := pos_idx F hf i
  have hr (j : Rest J) := pos_idx G hg j
  have hr' (j : Rest J) : F.n + 2 ≤ (G.label.symm j.val).val + (F.n+1) := by
    have := hr j
    omega
  have hl' (i : Rest H) : (F.label.symm i.val).val + 2 < F.n + 2 := by omega
  have hnr (j : Rest J) : ¬j.val ≤ J.mark := fun h => j.property (J.minimal.eq_of_le h)
  have hnl (i : Rest H) : ¬i.val ≤ H.mark := fun h => i.property (H.minimal.eq_of_le h)
  cases a <;> cases b <;>
    simp only [Gadget.le_iff,before,after,slot,pairTest,decide_eq_true_eq,
      hr',not_le.mpr (hl' _),ite_true,ite_false] <;>
    simp [rel_idx,rel_zero F hf,rel_zero_rev F hf,rel_zero G hg,h0,hnr,hnl] <;>
    grind


theorem pair_data (hf : access F 0 = H.mark) (hg : access G 0 = J.mark) :
    ∃ f : ℕ → (pair H J).carrier, f 0 = (pair H J).mark ∧
      (∀ a, ∃ i < F.n+G.n+1, f i = a) ∧
      ∀ i j, i < F.n+G.n+1 → j < F.n+G.n+1 →
        (pairTest F G i j = true ↔ f i ≤ f j) := by
  have h : size (pair H J) = F.n+G.n+1 := by rw [size_pair,length_eq F,length_eq G]
  have hp : 0 < F.n := (Gadget.size_pos H).trans_eq (length_eq F)
  have hq : 0 < G.n := (Gadget.size_pos J).trans_eq (length_eq G)
  let g (a : Node H J Unit) : Fin (F.n+G.n+1) := ⟨slot F G a,by
    cases a <;> simp only [slot] <;> omega⟩
  have htest := slot_test F G hf hg
  have inj : Function.Injective g := by
    intro a b he
    have he' : slot F G a = slot F G b := congrArg Fin.val he
    apply le_antisymm
    · rw [← htest,he',htest]
    · rw [← htest,he',htest]
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,h.trans (Fintype.card_fin _).symm⟩
  let e := Equiv.ofBijective g hb
  let f (i : ℕ) := if hi : i < F.n+G.n+1 then e.symm ⟨i,hi⟩ else mark ()
  have hfg (a : Node H J Unit) : f (slot F G a) = a := by
    change f (e a).val = a
    exact (dite_eq_left (e a).isLt).trans (e.symm_apply_apply a)
  refine ⟨f,hfg (mark ()),fun a => ⟨_,(g a).isLt,hfg a⟩,?_⟩
  intro i j hi hj
  obtain ⟨a,ha⟩ := e.surjective ⟨i,hi⟩
  obtain ⟨b,hb'⟩ := e.surjective ⟨j,hj⟩
  have ea : slot F G a = i := congrArg Fin.val ha
  have eb : slot F G b = j := congrArg Fin.val hb'
  change _ ↔ f i ≤ f j
  rw [← ea,← eb,hfg,hfg,htest]

variable {α Γ : Type} [Finite Γ] {ea : α → List Γ}
theorem fast_pair {A B : α → Marked} (ha : FastMarked ea A) (hb : FastMarked ea B) :
    FastMarked ea (fun x => pair (A x) (B x)) := by
  obtain ⟨U,hU,hu⟩ := ha
  obtain ⟨V,hV,hv⟩ := hb
  choose f hf hs ht using fun x => pair_data (U x) (V x) (first_eq _ (hu x)) (first_eq _ (hv x))
  refine fast_of_test ea _ (fun x => (U x).n + (V x).n + 1)
    (fun x => by rw [size_pair,length_eq (U x),length_eq (V x)]) f hf hs
    (fun x => pairTest (U x) (V x)) ht ?_ ?_
  · exact polyTime_add (polyTime_add hU.len hV.len) (computableInPolyTime_const ea unaryUnit 1)
  let b := encodeProdList ea unaryUnit
  have a := computableInPolyTime_fst b unaryUnit
  have x := a.comp (computableInPolyTime_fst ea unaryUnit)
  have i := a.comp (computableInPolyTime_snd ea unaryUnit)
  have j := computableInPolyTime_snd b unaryUnit
  have c := computableInPolyTime_const (query ea) unaryUnit
  have n := x.comp hU.len
  have m := polyTime_add n (c 2)
  have r := polyTime_add n (c 1)
  exact (polyTime_le m j).ite
    ((polyTime_le m i).ite (cmp_at hV x (polyTime_sub i r) (polyTime_sub j r))
      ((polyTime_eq i (c 2)).ite (cmp_at hV x (c 0) (polyTime_sub j r))
        (computableInPolyTime_const (query ea) encodeBool true)))
    ((polyTime_eq j (c 1)).ite ((polyTime_eq i (c 2)).not.and (polyTime_lt i m))
      ((polyTime_eq j (c 0)).ite (polyTime_eq i (c 0))
        (((polyTime_le (c 2) i).and (polyTime_lt i m)).and
          (cmp_at hU x (polyTime_sub j (c 2)) (polyTime_sub i (c 2))))))

end ChanPak.Comparator
