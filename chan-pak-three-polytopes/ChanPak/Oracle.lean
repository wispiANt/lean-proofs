module

public import ChanPak.Request
public import ChanPak.EmitTime
public import ChanPak.Comparator
public import ChanPak.RatioTime
public import ChanPak.EasyRatio

import all PaperLib.Computability.CountingComplexity.OracleClasses

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


open Computability PaperLib.Computability
namespace ChanPak.Wire
open Kind
variable {c : Dst → List Bool} {A : Set (List Bool)}

theorem fast_crle (h : DecidesBits c A) (g : InPH id A)
    {α Γ : Type} [Finite Γ] {ea : α → List Γ} {P Q : α → Marked}
    (hp : FastMarked ea P) (hq : FastMarked ea Q)
    (hm : ∀ x, 2 ≤ size (P x)) (he : ∀ x, size (P x) = size (Q x)) :
    PH ea (fun x => CRLE (P x) (Q x)) := by
  have m := hp.size
  obtain ⟨F,hF,f⟩ := hp
  obtain ⟨G,hG,j⟩ := hq
  obtain ⟨k,hk⟩ := g
  have b : PH id (fun x => x ∈ A) := ⟨k,inSigmaP_iff_inSigmaPAlt.mp hk⟩
  have n := polyTime_mul (computableInPolyTime_const ea unaryUnit 2) m
  have one := computableInPolyTime_const ea unaryUnit 1
  have m1 := lineTime c mark n (polyTime_sub m one) n
  have m2 := lineTime c extra n (polyTime_sub n one) n
  have u := sideTime c left fromP leP m (computableInPolyTime_const ea unaryUnit 0) hF
  have v := sideTime c right fromQ leQ m m hG
  exact (b.pull (polyTime_list_append m1 (polyTime_list_append m2 (polyTime_list_append u v)))).iff
    fun x => request_spec h (hm x) rfl (he x).symm (F x) (G x) (f x) (j x)

theorem easy_pair (h : DecidesBits c A) (g : InPH id A) : EasyPair := by
  intro α Γ _ ea H J K L hH hJ hK hL
  obtain ⟨P,Q,hP,hQ,hx⟩ := fast_compare hH hJ hK hL
  exact (fast_crle h g hP hQ (fun x => (hx x).1) (fun x => (hx x).2.1)).iff
    fun x => (hx x).2.2

theorem easy_ratio (h : DecidesBits c A) (g : InPH id A) : EasyRatio := by
  intro α Γ _ ea P hp a b ha hb
  exact easyPair_ratio (easy_pair h g) hp ha hb

end ChanPak.Wire
