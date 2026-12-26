module

public import ChanPak.Complexity
public import ChanPak.ComparatorBasic
public import ChanPak.Logic

@[expose] public section


open Computability PaperLib.Computability
open scoped Classical
noncomputable section
namespace ChanPak.Wire
open Kind

def DecidesBits (c : Dst → List Bool) (A : Set (List Bool)) : Prop :=
  ∀ {n : ℕ} (T : Out n), promise T → ((encode T).flatMap c ∈ A ↔ equalAF T)

def line (c : Dst → List Bool) (n : ℕ) (k : Kind) (a b : ℕ) :=
  c (emit (.inl k)) ++ (List.range n).flatMap fun j =>
    c (emit (.inr (k,decide (a = j),decide (b = j))))

variable {P Q : Marked} {n : ℕ} {c : Dst → List Bool} {e : Fin n ≃ Idx P Q}
def Writes (c : Dst → List Bool) (e : Fin n ≃ Idx P Q)
    (s : List Bool) (p : Inc (Idx P Q) → Prop) : Prop :=
  ∃ L : List (Inc (Idx P Q)), (∀ r, r ∈ L ↔ p r) ∧ (encode (L.map (bundle e))).flatMap c = s

theorem Writes.append {s t p q} (a : Writes c e s p) (b : Writes c e t q) :
    Writes c e (s ++ t) (fun r => p r ∨ q r) := by
  obtain ⟨L,hL,rfl⟩ := a
  obtain ⟨M,hM,rfl⟩ := b
  exact ⟨L ++ M,by simp [hL,hM],by simp [encode]⟩

theorem Writes.whenTrue {s p} (a : Writes c e s p) (b : Bool) :
    Writes c e (if b then s else []) (fun r => b = true ∧ p r) := by
  cases b
  · exact ⟨[],by simp,rfl⟩
  · simpa

theorem valRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp

theorem Writes.loop {m : ℕ} (f : ℕ → List Bool) (p : Fin m → Inc (Idx P Q) → Prop)
    (h : ∀ i : Fin m, Writes c e (f i.val) (p i)) :
    Writes c e ((List.range m).flatMap f) (fun r => ∃ i, p i r) := by
  unfold Writes at h
  choose L hL hE using h
  refine ⟨(List.finRange m).flatMap L,by simp [hL],?_⟩
  rw [← valRange, List.flatMap_map]
  simp only [encode,List.map_flatMap,List.flatMap_assoc] at *
  exact List.flatMap_congr fun i _ => hE i

theorem single (c : Dst → List Bool) (e : Fin n ≃ Idx P Q) (k : Kind)
    (a : Idx P Q) (b : Option (Idx P Q)) :
    Writes c e (line c n k (e.symm a).val ((b.map fun i => (e.symm i).val).getD n))
      (fun r => r = ⟨k,a,b⟩) := by
  refine ⟨[⟨k,a,b⟩],by simp,?_⟩
  rw [← transduce]
  simp only [List.flatMap_nil,List.append_nil,inputRow,List.map_cons,List.map_ofFn,List.flatMap_cons,line]
  congr 1
  rw [← valRange,List.flatMap_map, List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases b <;> simp [bit,Fin.ext_iff,ne_of_gt i.isLt]

theorem numbering {m : ℕ} (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m)
    (a : Fin (m-1) ≃ Rest P) (b : Fin (m-1) ≃ Rest Q) :
    ∃ e : Fin (2*m) ≃ Idx P Q,
      (∀ i, (e.symm (u (a i))).val = i.val) ∧
      (∀ i, (e.symm (v (b i))).val = m + i.val) ∧
      (e.symm w).val = m-1 ∧ (e.symm z).val = 2*m-1 := by
  let f : Idx P Q → Fin (2*m)
    | .inl (.inl p) => ⟨(a.symm p).val, by omega⟩
    | .inl (.inr q) => ⟨m+(b.symm q).val, by omega⟩
    | .inr false => ⟨m-1,by omega⟩
    | .inr true => ⟨2*m-1,by omega⟩
  have hf : Function.Injective f := by
    rintro ((p|q)|(_|_)) ((r|s)|(_|_)) <;> simp [f,Fin.ext_iff] <;> try omega
    · exact fun h => a.symm.injective (Fin.ext h)
    · exact fun h => b.symm.injective (Fin.ext h)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [card_idx P Q m hm hp hq,Fintype.card_fin]⟩
  exact ⟨(Equiv.ofBijective f hb).symm, fun i => by change (a.symm (a i)).val = _; simp,
    fun i => by change m+(b.symm (b i)).val = _; simp,rfl,rfl⟩

theorem suffix {m : ℕ} (F : Presentation P.carrier) (h : size P = m)
    (h0 : ∃ i : Fin F.n, i.val = 0 ∧ F.label i = P.mark) :
    ∃ a : Fin (m-1) ≃ Rest P,
      (∀ i : Fin (m-1), F.rel 0 (i.val+1) = true ↔ P.mark < (a i).val) ∧
      (∀ i j : Fin (m-1), F.rel (i.val+1) (j.val+1) = true ↔ a i ≤ a j) := by
  have hn : F.n = m := by simpa [size] using (Fintype.card_congr F.label).trans h
  obtain ⟨k,hk,he⟩ := h0
  let f : Fin (m-1) → Rest P := fun i => ⟨F.label ⟨i.val+1,by omega⟩, by
    rw [← he]; intro e; have : i.val + 1 = k.val := congrArg Fin.val (F.label.injective e); omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have := congrArg Fin.val (F.label.injective (congrArg Subtype.val e))
    exact Fin.ext (Nat.succ.inj this)
  let a := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [Fintype.card_fin,card_rest,h]⟩)
  refine ⟨a,fun i => ?_,fun i j => ?_⟩
  · have hlt : P.mark < (a i).val ↔ P.mark ≤ (a i).val :=
      ⟨le_of_lt, fun hh => lt_of_le_of_ne hh (Ne.symm (a i).property)⟩
    rw [hlt,← hk]
    simp only [Presentation.rel,dite_eq_left k.isLt,Fin.eta,he,dite_eq_left (show i.val+1 < F.n by omega),
      decide_eq_true_eq]
    rfl
  · simp only [Presentation.rel,dite_eq_left (show i.val+1 < F.n by omega),
      dite_eq_left (show j.val+1 < F.n by omega),decide_eq_true_eq]
    rfl
end ChanPak.Wire
