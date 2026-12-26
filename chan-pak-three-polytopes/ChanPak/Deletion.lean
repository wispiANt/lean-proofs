module

public import ChanPak.DeletionCheck

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! From PH verification of ratios to PH verification of extension counts. -/
open Computability PaperLib.Computability Order
open scoped Classical
noncomputable section
namespace ChanPak
namespace Deletion
variable {α Γ β Δ : Type} [Finite Γ] [Finite Δ]
  {ea : α → List Γ} {eb : β → List Δ} {T : α → Type} [∀ x, PartialOrder (T x)]
  {F : ∀ x, Presentation (T x)}

theorem fast_suffix (h : Fast ea F) (hs : ∀ x, (F x).Sorted)
    {a : β → α} {i : β → ℕ} (ha : ComputableInPolyTime eb ea a)
    (hi : ComputableInPolyTime eb unaryUnit i) (hlt : ∀ x, i x < (F (a x)).n) :
    FastMarked eb (fun x => marked (F (a x)) (hs _) (i x) (hlt x)) := by
  refine ⟨fun x => presentation (F (a x)) (hs _) (i x) (hlt x),
    ⟨polyTime_sub (ha.comp h.len) hi,?_⟩,?_⟩
  · let b := encodeProdList eb unaryUnit
    have u := computableInPolyTime_fst b unaryUnit
    have x := u.comp (computableInPolyTime_fst eb unaryUnit)
    have j := u.comp (computableInPolyTime_snd eb unaryUnit)
    have k := computableInPolyTime_snd b unaryUnit
    exact (Comparator.cmp_at h (x.comp ha) (polyTime_add (x.comp hi) j)
      (polyTime_add (x.comp hi) k)).of_eq fun y => (rel _ _ _ _ _ _).symm
  · intro x
    exact ⟨⟨0,Nat.sub_pos_of_lt (hlt x)⟩,rfl,rfl⟩

variable [∀ x, Fintype (T x)]

theorem check_ph (hr : EasyRatio) (h : Fast ea F) (hs : ∀ x, (F x).Sorted)
    {v : α → ℕ} (hv : ComputableInPolyTime ea encodeBinaryNat v) :
    PH (encodeProdList ea encodeBinaryNatList) (fun y => check (F y.1) (v y.1) y.2) := by
  let b := encodeProdList ea encodeBinaryNatList
  have x := computableInPolyTime_fst ea encodeBinaryNatList
  have w := computableInPolyTime_snd ea encodeBinaryNatList
  have n := x.comp h.len
  have zero := computableInPolyTime_const b unaryUnit 0
  have one := computableInPolyTime_const b encodeBinaryNat 1
  have start := (w.prodMk zero).comp computableInPolyTime_getD_binNatList
  have last := (w.prodMk n).comp computableInPolyTime_getD_binNatList
  refine PH.and (PH.test ((start.prodMk (x.comp hv)).comp computableInPolyTime_eq_binNat)
    (fun _ => decide_eq_true_iff.symm)) ?_
  refine PH.and (PH.test ((last.prodMk one).comp computableInPolyTime_eq_binNat)
    (fun _ => decide_eq_true_iff.symm)) ?_
  refine PH.all n (R := fun y i => (num (F y.1) i : ℚ) / num (F y.1) (i+1) =
    (y.2.getD i 0 : ℚ) / y.2.getD (i+1) 0) ?_
  let p (y : (α × List ℕ) × ℕ) := y.2 < (F y.1.1).n
  have u : ComputableInPolyTime (encodeProdList b unaryUnit ∘ Subtype.val (p:=p))
      (encodeProdList b unaryUnit) Subtype.val :=
    .reencode (computableInPolyTime_id id) (fun _ => rfl)
  have z := u.comp (computableInPolyTime_fst b unaryUnit)
  have i := u.comp (computableInPolyTime_snd b unaryUnit)
  have a := z.comp x
  have s := z.comp w
  have hf := fast_suffix h hs a i (fun t => t.property)
  have ha := (s.prodMk i).comp computableInPolyTime_getD_binNatList
  have hb := (s.prodMk (i.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_getD_binNatList
  exact (hr hf ha hb).iff fun t => by rw [ratio_suffix]; rfl

end Deletion

theorem easyLE_of_easyRatio (h : EasyRatio) : EasyLE := by
  intro α Γ _ ea T _ _ F hf hs v hv
  have c := computableInPolyTime_const ea unaryUnit
  have n := hf.len
  have boundTime := polyTime_mul (polyTime_add n (c 1))
    (polyTime_add (polyTime_mul (c 2) (polyTime_add (polyTime_mul n n) (c 1))) (c 2))
  exact PH.guess computableInPolyTime_decodeBinaryNatList decodeBinaryNatList_encodeBinaryNatList
    boundTime (R := fun x w => Deletion.check (F x) (v x) w) (Deletion.check_ph h hf hs hv)
    (fun x _ => Deletion.sound (F x)) (fun x => Deletion.complete (F x))

end ChanPak
