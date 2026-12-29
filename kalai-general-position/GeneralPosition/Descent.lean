module

public import GeneralPosition.Take
public import GeneralPosition.Plans

@[expose] public section

namespace Cascade.Failure
variable {d r k c an ad U V : ℕ} (f : Failure d r k)

theorem descend (hd : 400000 ≤ transverse f.X f.x) (hs : f.Tree)
    (hu : 1999*transverse f.X f.x ≤ 1000*f.U.ncard) (hb : MiddleBound c an ad U)
    (h : 1000000*f.tail c ≤ U*transverse f.X f.x)
    (hv : (U+30)*an+1000000*ad ≤ V*an) :
    1000000*f.tail (c-1) ≤ V*transverse f.X f.x := by
  have hc := hb.1.1
  have hh := f.bucket_bound hd hs hu hb (f.bucket_above h)
  have ht : f.tail (c-1) ≤ f.tail c + (f.above c).card := by
    simpa using f.update_tail (c := c) (e := c) (by omega) le_rfl le_rfl le_rfl
  apply Nat.le_of_mul_le_mul_left _ hb.1.2.2.1
  linarith only [Nat.mul_le_mul_left an h,Nat.mul_le_mul_right (transverse f.X f.x) hv,
    Nat.mul_le_mul_left an ht,hh,Nat.mul_le_mul_left an hd]

theorem large_contra (hd : 400000 ≤ transverse f.X f.x) (hs : f.Tree) : False := by
  obtain ⟨ht,hc,hu⟩ := f.far_exit hd hs
  have h23 : 1000000*f.tail 23 ≤ 80000*transverse f.X f.x := by omega
  have h22 := f.descend (V := 82436) hd hs hu plan23 h23 (by decide)
  have h21 := f.descend (V := 85112) hd hs hu plan22 h22 (by decide)
  have h20 := f.descend (V := 88066) hd hs hu plan21 h21 (by decide)
  have h19 := f.descend (V := 91345) hd hs hu plan20 h20 (by decide)
  have h18 := f.descend (V := 95007) hd hs hu plan19 h19 (by decide)
  have h17 := f.descend (V := 99122) hd hs hu plan18 h18 (by decide)
  have h16 := f.descend (V := 103782) hd hs hu plan17 h17 (by decide)
  have h15 := f.descend (V := 109104) hd hs hu plan16 h16 (by decide)
  have h14 := f.descend (V := 115240) hd hs hu plan15 h15 (by decide)
  have h13 := f.descend (V := 122393) hd hs hu plan14 h14 (by decide)
  have h12 := f.descend (V := 130841) hd hs hu plan13 h13 (by decide)
  have h11 := f.descend (V := 140973) hd hs hu plan12 h12 (by decide)
  have h10 := f.descend (V := 153349) hd hs hu plan11 h11 (by decide)
  have h9 := f.descend (V := 168812) hd hs hu plan10 h10 (by decide)
  have h8 := f.descend (V := 193842) hd hs hu plan9 h9 (by decide)
  have h7 := f.descend (V := 236000) hd hs hu plan8 h8 (by decide)
  have b7 := f.bucket_seven
  have b8 := f.bucket_above h8
  have c7 := f.bucket_bound hd hs hu plan7 b7
  have c8 := f.bucket_bound hd hs hu plan8 b8
  change 1000000*f.tail 7 ≤ 236000*transverse f.X f.x at h7
  change 24*(f.above 8).card ≤ 12*24+1*transverse f.X f.x at c8
  apply f.groups hd hc (by omega)
  · change 16*f.sevens.card ≤ _
    omega
  · omega
  · exact f.bucket_group hd hs hu plan7 b7 (by decide)
  exact f.bucket_group hd hs hu plan8 b8 (by decide)

theorem large_raw (hd : 400000 ≤ transverse f.X f.x)
    (hm : transverse f.X f.x ≤ 10^36*7^8) : False := by
  apply f.large_contra hd
  intro c hc hu
  exact False.elim (hu.not_ge (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))))

end Cascade.Failure
