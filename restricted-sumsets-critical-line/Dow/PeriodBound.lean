module

public import Dow.PeriodLift
public import Dow.PeriodArc
public import Dow.Projection

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow
variable {p L : ℕ} [Fact p.Prime]

theorem lift_count (H : Finset (ZMod p)) (t : ZMod p) (ht : t ≠ 0)
    (hL : 0 < L) (hp : 1000*L ≤ p) (w : ℕ)
    (h : loss H ((L:ZMod p)*t) ≤ w) (T : Finset (ZMod L))
    (hT : ∀ x ∈ T, ∃ z : ℤ, (z:ZMod L) = x ∧ z.natAbs ≤ 64*L ∧
      loss H ((z:ZMod p)*t) ≤ 64*w) :
    129*T.card ≤ (nearPeriods H (128*w)).card := by
  choose! z hz hl hc using hT
  let A := Icc (-64 : ℤ) 64
  let f (x : ℤ × ZMod L) := z x.2 + x.1 * (L:ℤ)
  have hf (x) (hx : x ∈ A ×ˢ T) : (f x).natAbs ≤ 128 * L := by
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    have hb : x.1.natAbs ≤ 64 := by unfold A at hi; rw [mem_Icc] at hi; omega
    have he := Nat.mul_le_mul_right L hb
    unfold f
    apply le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hl _ hj
    omega
  have hcard : (A ×ˢ T).card = 129*T.card := by
    rw [card_product]
    congr 1
  rw [← hcard]
  apply card_le_card_of_injOn (fun x => (f x:ZMod p)*t)
  · intro x hx
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    have hb : x.1.natAbs ≤ 64 := by unfold A at hi; rw [mem_Icc] at hi; omega
    apply mem_nearPeriods.mpr
    dsimp only [f]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc]
    have h' := (loss_int_mul H ((L:ZMod p)*t) x.1).trans (Nat.mul_le_mul hb h)
    exact (loss_add H _ _).trans ((Nat.add_le_add (hc _ hj) h').trans (by omega))
  · intro x hx y hy he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (f x) (f y) p).mp (mul_right_cancel₀ ht he)
    have hg : f y = f x := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by have := hf x hx; have := hf y hy; omega))
    have hs : y.2 = x.2 := by
      have hi := congrArg (fun a : ℤ => (a:ZMod L)) hg
      simpa [f, hz _ (mem_product.mp hy).2, hz _ (mem_product.mp hx).2] using hi
    unfold f at hg
    rw [hs] at hg
    exact Prod.ext (mul_right_cancel₀ (by omega : (L:ℤ) ≠ 0) (add_left_cancel hg)).symm hs.symm

theorem correct_all (H : Finset (ZMod p)) (t : ZMod p) (L w n : ℕ) [NeZero L]
    (hm : loss H ((L:ZMod p)*t) ≤ w) (T : Finset (ZMod L)) (htall : T = univ)
    (hT : ∀ x ∈ T, ∃ z : ℤ, (z:ZMod L) = x ∧ z.natAbs ≤ n*L ∧
      loss H ((z:ZMod p)*t) ≤ n*w) (i : ℕ) (hi : i < L) :
    loss H (i • t) ≤ 2*n*w := by
  obtain ⟨z,hz,hz',hz''⟩ := hT (i:ZMod L) (by rw [htall]; exact mem_univ _)
  rw [nsmul_eq_mul]
  exact correct_lift_scaled n H t L w hm i hi z hz hz' hz''

theorem near_scale (H V : Finset (ZMod p)) (hv : 2 ≤ V.card)
    (hlo : 10^25*V.card ≤ H.card) (hhi : 10^25*V.card + H.card ≤ p)
    (h : ∀ x ∈ V, ∀ y ∈ V, 1000 * loss H (x-y) ≤ 1002 * (V.card-1)) :
    ∃ (t : ZMod p) (L : ℕ), t ≠ 0 ∧ 998*(V.card-1) ≤ 1000*L ∧ L ≤ 10*V.card ∧
      1000 * loss H (L • t) ≤ 1002 * (V.card-1) ∧
      ∀ i : ℕ, i < L → loss H (i • t) ≤ 130 * V.card := by
  obtain ⟨W,x,u,l,hw,hc,hs,hl,hu⟩ := short_arc H V hv hlo hhi h
  obtain ⟨t,L,S,ht,hL,hp,h0,h1,hS,hsz,hd,hgen⟩ := project_arc hv hw hc hs hl hu
  let w := 1002 * (V.card-1) / 1000
  have hw' : 0 < w := by unfold w; omega
  have hw'' : 1000*w ≤ 1002*(V.card-1) := by unfold w; omega
  have hb (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      loss H ((i:ZMod p)*t - (j:ZMod p)*t) ≤ w := by
    obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (hd i hi j hj)
    rw [← he]
    specialize h a ha b hb
    unfold w
    omega
  have hm : loss H ((L:ZMod p)*t) ≤ w := by simpa using hb L h1 0 h0
  let R := S.image (fun i : ℕ => (i:ZMod L))
  let T := 64 • (R-R)
  have hT := residue_lift H t w S hS hb 64
  have htcard : 129*T.card ≤ 1 + 8*(128*w) := by
    exact (lift_count H t ht hL hp w hm T hT).trans
      (card_nearPeriods H (by omega) (by omega) (by omega))
  have hR : S.card - 1 ≤ R.card := by
    rw [← card_erase_of_mem h1]
    apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod L))
    · exact fun i hi => mem_image_of_mem _ (mem_erase.mp hi).2
    · intro i hi j hj he
      obtain ⟨hi',hi''⟩ := mem_erase.mp hi
      obtain ⟨hj',hj''⟩ := mem_erase.mp hj
      have := hS i hi''
      have := hS j hj''
      have hu' := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (by omega : i < L),
        ZMod.val_natCast_of_lt (by omega : j < L)] using hu'
  have : NeZero L := ⟨by omega⟩
  have htall : T = univ := by
    by_contra hn
    have hr0 : 0 ∈ R := mem_image.mpr ⟨0,h0,by simp⟩
    have hf : 32*R.card ≤ T.card := quotient_growth R hr0 hgen 32 hn
    omega
  have htL : T.card = L := by rw [htall,card_univ,ZMod.card]
  have hRL : R.card ≤ L := by simpa [ZMod.card] using card_le_univ R
  refine ⟨t,L,ht,by omega,by omega,by rw [nsmul_eq_mul]; omega,?_⟩
  intro i hi
  have hcorr := correct_all H t L w 64 hm T htall hT i hi
  omega

end Dow
