module

public import GeneralPosition.Select

@[expose] public section

open Finset
namespace Cascade.Failure
variable {d r k c an ad U : ℕ} (f : Failure d r k) {J : Finset (Fin r)}

theorem bucket_bound (hd : 400000 ≤ transverse f.X f.x) (hs : f.Tree)
    (hu : 1999*transverse f.X f.x ≤ 1000*f.U.ncard) (hb : MiddleBound c an ad U)
    (h : f.Bucket J c U) :
    an*J.card ≤ 12*an+ad*transverse f.X f.x := by
  obtain ⟨_,_,ha,had,hh,_⟩ := hb.1
  by_contra! hJ
  let D := transverse f.X f.x
  let t : ℝ := (ad:ℝ)*D/an
  have ht : 0 ≤ t := by unfold t; positivity
  have he : (ad:ℝ)*D = an*t := by unfold t;field_simp
  have hJ' : 12*(an:ℝ)+ad*D < (an:ℝ)*J.card := by unfold D;exact_mod_cast hJ
  have hlt : 12+t < (J.card:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) an)
    linarith
  have he' := Nat.floor_le ht
  have hj : ⌊t⌋₊+12 < J.card := by
    exact_mod_cast (show (⌊t⌋₊:ℝ)+12 < J.card by linarith)
  obtain ⟨I,hi,hI⟩ := exists_subset_card_eq hj
  have hcard : (I.card:ℝ) = (⌊t⌋₊:ℝ)+12+1 := by exact_mod_cast hI
  have hlow : t+12 ≤ (I.card:ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hhi : (I.card:ℝ) ≤ 13+t := by linarith
  have ht' : (an:ℝ)*I.card ≤ 13*an+ad*D := by
    linarith only [he,mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) an)]
  unfold D at ht'
  have hc := f.bucket_cost hd hb h hi (by exact_mod_cast ht')
  obtain ⟨L,hl,hE⟩ := f.fixed_lists I (hc.2.trans (Nat.le_succ _))
  obtain ⟨i,hii⟩ := card_pos.mp (show 0 < I.card by omega)
  have hx : (D:ℝ) ≤ 64*(c:ℝ)^2*t := by
    apply le_of_mul_le_mul_left _ (show 0 < (ad:ℝ) by positivity)
    have hh' : (an:ℝ) ≤ 64*c*c*(ad:ℝ) := by exact_mod_cast hh
    linarith only [he,mul_le_mul_of_nonneg_right hh' ht]
  exact (f.middle_apply hd hs hu hb h hi he ht (Nat.cast_nonneg D) le_rfl (fun _ => rfl)
    hx hlow hhi (empty_subset _) (by simp) (by simpa using hl) hii (hE i hii).1).2.false

theorem bucket_group (hd : 400000 ≤ transverse f.X f.x) (hs : f.Tree)
    (hu : 1999*transverse f.X f.x ≤ 1000*f.U.ncard) (hb : MiddleBound c an 1 U)
    (h : f.Bucket J c U) (hc : c ≤ 8) : f.Group J an := by
  intro I hi D hD hres hI L hL i hj hE
  have ha := hb.1.2.2.1
  have hh := f.bucket_bound hd hs hu hb h
  have hsize : 12 ≤ I.card := by omega
  have ht : an*(I.card-12) ≤ transverse f.X f.x := by
    have := Nat.mul_le_mul_left an (card_le_card hi)
    rw [Nat.mul_sub]
    omega
  let t : ℝ := ↑(I.card-12)
  have ht' : t = (I.card:ℝ)-12 := by unfold t;rw [Nat.cast_sub hsize];norm_num
  have hn : 0 ≤ t := Nat.cast_nonneg _
  have he : (↑(1:ℕ):ℝ)*((an:ℝ)*t) = an*t := by simp
  have hm : (an:ℝ)*t ≤ transverse f.X f.x := by unfold t;exact_mod_cast ht
  have hq : (transverse f.X f.x:ℝ) ≤ 64*(c:ℝ)^2*t := by
    have h : 3000*12+(transverse f.X f.x:ℝ) < 3000*I.card := by exact_mod_cast hI
    have hc' : (7:ℝ) ≤ c := by exact_mod_cast hb.1.1
    have hh' : (3000:ℝ) ≤ 64*(c:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh' hn,h,ht']
  have hh' := f.middle_apply hd hs hu hb h hi he hn (by positivity) hm (by intro;omega)
    hq (by linarith) (by linarith) hD hres hL hj hE
  have he' := hh'.1
  unfold t at he'
  exact_mod_cast he'

end Cascade.Failure
