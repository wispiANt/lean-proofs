module
public import Gadget
@[expose] public section
namespace Stiebitz
variable {n r : ℕ} (H : SimpleGraph (Fin n))

def IsoV (i : Fin n) := ∀ j, ¬ H.Adj i j
inductive Spoke : I n → I n → Prop
| old (i j : Fin n) : H.Adj i j → Spoke i.succ j.succ
| new (i : Fin n) : IsoV H i → Spoke i.succ 0
| rev (i : Fin n) : IsoV H i → Spoke 0 i.succ

def aug : SimpleGraph (I n) where
  Adj := Spoke H
  symm := ⟨by
    intro i j he
    cases he with
    | old i j h => exact .old _ _ h.symm
    | new i h => exact .rev _ h
    | rev i h => exact .new _ h⟩
  loopless := ⟨by
    intro i he
    have ne : ∀ {x y}, Spoke H x y → x ≠ y := by
      intro x y h
      cases h with
      | old i j h => simpa using h.ne
      | new i h => exact i.succ_ne_zero
      | rev i h => exact i.succ_ne_zero.symm
    exact ne he rfl⟩

theorem old_iff (i j : Fin n) : (aug H).Adj i.succ j.succ ↔ H.Adj i j := by
  refine ⟨fun h => ?_, Spoke.old _ _⟩
  generalize hi : i.succ = x, hj : j.succ = y at h
  cases h <;> simp_all

theorem covered (i : Fin n) : ∃ j, (aug H).Adj i.succ j := by
  by_cases h : IsoV H i
  · exact ⟨0,.new i h⟩
  · unfold IsoV at h
    push Not at h
    obtain ⟨j,h⟩ := h
    exact ⟨j.succ,.old _ _ h⟩

def Witness {V : Type} (G : SimpleGraph V) (q : ℕ) (i j : V) :=
  ∃ c : V → Fin q, c i = c j ∧ ∀ ⦃x y⦄, G.Adj x y → c x = c y → PairOf i j x y

theorem starWitness (a : I r) (ha : a ≠ 0) (paint : Paint H (r+1))
    (wit : ∀ i j, H.Adj i j → Witness H (r+1) i j)
    (i : Fin n) (j : I n) (he : (aug H).Adj i.succ j) :
    Witness (aug H) (r+1) i.succ j := by
  classical
  have no {x y} (h : H.Adj x y) : ¬ IsoV H x := fun hn => hn y h
  generalize hgen : i.succ = z at he ⊢
  cases he with
  | rev x _ => exact (i.succ_ne_zero hgen).elim
  | old i j h =>
    obtain ⟨c,eq,hc⟩ := wit _ _ h
    let d : I n → I r := Fin.cases 0 (fun x => if IsoV H x then a else c x)
    refine ⟨d,by simp [d,no h,no h.symm,eq],fun {x y} hxy heq => ?_⟩
    cases hxy with
    | old x y h' =>
      simp [d,no h',no h'.symm] at heq
      simpa [PairOf] using hc h' heq
    | new x hx => simp [d,hx,ha] at heq
    | rev x hx => simp [d,hx,Ne.symm ha] at heq
  | new i hi =>
    obtain ⟨c,hc⟩ := paint
    let d : I n → I r := Fin.cases 0 (fun x => if IsoV H x then (if x = i then 0 else a) else c x)
    refine ⟨d,by simp [d,hi],fun {x y} hxy heq => ?_⟩
    cases hxy with
    | old x y h' => simp [d,no h',no h'.symm,hc h'] at heq
    | new x hx =>
      by_cases h : x = i
      · exact Or.inl ⟨congrArg Fin.succ h,rfl⟩
      · simp [d,hx,h,ha] at heq
    | rev x hx =>
      by_cases h : x = i
      · exact Or.inr ⟨rfl,congrArg Fin.succ h⟩
      · simp [d,hx,h,Ne.symm ha] at heq
end Stiebitz
