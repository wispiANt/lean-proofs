module

public import FK.SquareCorner
public import FK.SquareScalar
import all Mathlib.Basic.Real.Basic

@[expose] public section

namespace FK.Cert
open Bi
namespace Tail
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
private theorem check0 : lt (H4 K) 0 := by decide +kernel
private theorem check1 : lt 0 (H22 K) := by decide +kernel
private theorem check2 : lt 0 row4.b := by decide +kernel
private theorem check3 : lt (q row4 K) 1 := by decide +kernel
private theorem check4 : lt 0 (σ row4 K) := by decide +kernel
private theorem check5 : lt 0 (R row4 K) := by decide +kernel
private theorem check6 : lt 0 (P3 row4 K + 2*P4 row4 K*cap) := by decide +kernel
private theorem check7 : lt (total L LL) 0 := by decide +kernel
private theorem check8 : lt (total L LH) 0 := by decide +kernel
private theorem check9 : lt (total U HL) 0 := by decide +kernel
private theorem check10 : lt (total U HH) 0 := by decide +kernel
private theorem check11 : lt (25*B1 K A L) (17*LL) := by decide +kernel
private theorem check12 : lt (25*B1 K A U) (17*HL) := by decide +kernel

private theorem okL : L.ok := by decide +kernel
private theorem okU : U.ok := by decide +kernel
private theorem okLL : LL.ok := by decide +kernel
private theorem okLH : LH.ok := by decide +kernel
private theorem okHL : HL.ok := by decide +kernel
private theorem okHH : HH.ok := by decide +kernel

private theorem cert {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    Signs (param row4 z) (K.val z) (A.val z) (2*K.val z/(3*K.val z+1)-1639/10000)
      (Cert.mLo (K.val z) (A.val z)) (Cert.mHi (K.val z) (A.val z)) ∧
    ∀ m w, Cert.mLo (K.val z) (A.val z) ≤ m → m ≤ Cert.mHi (K.val z) (A.val z) →
      Cert.wLo (K.val z) (A.val z) m ≤ w → 25*Cert.B1 (K.val z) (A.val z) m < 17*w := by
  constructor
  · constructor
    · exact lt_sound check0 hz
    · exact lt_sound check1 hz
    · exact lt_sound check2 hz
    · exact lt_sound check3 hz
    · exact lt_sound check4 hz
    · exact lt_sound check5 hz
    · exact lt_sound check6 hz
    · exact corner (m := L) (w := LL) hz okL okLL check7
    · exact corner (m := L) (w := LH) hz okL okLH check8
    · exact corner (m := U) (w := HL) hz okU okHL check9
    · exact corner (m := U) (w := HH) hz okU okHH check10
  intro m w
  exact Square.weight (k := K.val z) (a := A.val z) (lo := Cert.mLo (K.val z) (A.val z))
    (hi := Cert.mHi (K.val z) (A.val z)) (lt_sound check11 hz) (lt_sound check12 hz)

end Tail

/-- The substitution for the second certificate variable covers all
density losses in the half-open interval [0,1/80000). -/
theorem largeSigns {k a : ℝ} (hk : 20 ≤ k) (hlo : EMC.Cert.a k - 1/80000 < a)
    (hhi : a ≤ EMC.Cert.a k) :
    (∃ p, Signs p k a (2*k/(3*k+1) - 1639/10000) (mLo k a) (mHi k a)) ∧
    (∀ m w, mLo k a ≤ m → m ≤ mHi k a → wLo k a m ≤ w → 25 * B1 k a m < 17*w) := by
  let e := EMC.Cert.a k - a
  let y := 80000*e/(1-80000*e)
  have he : 0 ≤ e := sub_nonneg.mpr hhi
  have hd : 0 < 1-80000*e := by unfold e; linarith
  have hy : 0 ≤ y := div_nonneg (by positivity) hd.le
  have hy' : y/(80000*(1+y)) = e := by
    apply (div_eq_iff (by positivity : 80000*(1+y) ≠ 0)).mpr
    unfold y
    field_simp
    ring
  have hs := Tail.cert (z := (k-20,y)) ⟨sub_nonneg.mpr hk,hy⟩
  have hK : Tail.K.val (k-20,y) = k := by change 20 + (k-20) = k; ring
  have hA : Tail.A.val (k-20,y) = a := by
    change EMC.Cert.a (Tail.K.val (k-20,y)) - y/(80000*(1+y)) = a
    rw [hK,hy']
    unfold e
    ring
  rw [hK,hA] at hs
  exact ⟨⟨_,hs.1⟩,hs.2⟩

end FK.Cert
