module

public import Dow.PeriodBound
public import Dow.PeriodLift
public import Dow.PeriodArc
public import Dow.Projection

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow
variable {p L : ℕ} [Fact p.Prime]

theorem lift_count_scaled (K : ℕ) (H : Finset (ZMod p)) (t : ZMod p) (ht : t ≠ 0)
    (hL : 0 < L) (hp : 1000*K*L ≤ p) (w : ℕ)
    (h : loss H ((L:ZMod p)*t) ≤ w) (T : Finset (ZMod L))
    (hT : ∀ x ∈ T, ∃ z : ℤ, (z:ZMod L) = x ∧ z.natAbs ≤ (128*K)*L ∧
      loss H ((z:ZMod p)*t) ≤ (128*K)*w) :
    (256*K+1)*T.card ≤ (nearPeriods H ((256*K)*w)).card := by
  choose! z hz hl hc using hT
  let A := Icc (-((128*K:ℕ):ℤ)) ((128*K:ℕ):ℤ)
  let f (x : ℤ × ZMod L) := z x.2 + x.1 * (L:ℤ)
  have hf (x) (hx : x ∈ A ×ˢ T) : (f x).natAbs ≤ (256*K) * L := by
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    have hb : x.1.natAbs ≤ (128*K) := by unfold A at hi; rw [mem_Icc] at hi; omega
    have he := Nat.mul_le_mul_right L hb
    unfold f
    apply le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hl _ hj
    rw [show 256*K*L = 2*(128*K*L) by ring]
    omega
  have hcard : (A ×ˢ T).card = (256*K+1)*T.card := by
    rw [card_product]
    unfold A
    rw [Int.card_Icc]
    congr 1
    omega
  rw [← hcard]
  apply card_le_card_of_injOn (fun x => (f x:ZMod p)*t)
  · intro x hx
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    have hb : x.1.natAbs ≤ (128*K) := by unfold A at hi; rw [mem_Icc] at hi; omega
    apply mem_nearPeriods.mpr
    dsimp only [f]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc]
    have h' := (loss_int_mul H ((L:ZMod p)*t) x.1).trans (Nat.mul_le_mul hb h)
    exact (loss_add H _ _).trans ((Nat.add_le_add (hc _ hj) h').trans (by rw [show 256*K*w = 2*(128*K*w) by ring]; omega))
  · intro x hx y hy he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (f x) (f y) p).mp (mul_right_cancel₀ ht he)
    have hg : f y = f x := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by have hp0 := (Fact.out : p.Prime).pos; have := hf x hx; have := hf y hy; simp only [mul_assoc] at *; omega))
    have hs : y.2 = x.2 := by
      have hi := congrArg (fun a : ℤ => (a:ZMod L)) hg
      simpa [f, hz _ (mem_product.mp hy).2, hz _ (mem_product.mp hx).2] using hi
    unfold f at hg
    rw [hs] at hg
    exact Prod.ext (mul_right_cancel₀ (by omega : (L:ℤ) ≠ 0) (add_left_cancel hg)).symm hs.symm

theorem long_shift_of_arc (X Y V : Finset (ZMod p)) (K : ℕ) (hk : 10^6 ≤ K)
    (hlo : K^10 ≤ #X) (hhi : K^10 + #X ≤ p) (hv : 2 ≤ #V)
    (h : ∀ i ∈ V, ∀ j ∈ V, loss X (i-j) ≤ K ∧ loss Y (i-j) ≤ K)
    (ha : ∃ (x t : ZMod p) (l : ℕ), V ⊆ arc x t (l+1) ∧ 1000*K*l ≤ p ∧ t ≠ 0) :
    ∃ (t : ZMod p) (L : ℕ), t ≠ 0 ∧ 0 < L ∧ 999 * #V ≤ 1000 * (L+1) ∧
      L ≤ 100*K ∧ loss X (L • t) ≤ K ∧ loss Y (L • t) ≤ K ∧
      ∀ i : ℕ, i < L → loss X (i • t) ≤ 1000*K^2 ∧ loss Y (i • t) ≤ 1000*K^2 := by
  obtain ⟨x,u,l,hs,hl,hu⟩ := ha
  obtain ⟨t,L,S,ht,hL,hp,h0,h1,hS,hsz,hd,hgen⟩ :=
    project_arc_scaled hv (Subset.refl V) (by omega) hs hl hu (by omega)
  have hb (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      loss X ((i:ZMod p)*t - (j:ZMod p)*t) ≤ K ∧
      loss Y ((i:ZMod p)*t - (j:ZMod p)*t) ≤ K := by
    obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (hd i hi j hj)
    rw [← he]
    exact h a ha b hb
  have hm : loss X ((L:ZMod p)*t) ≤ K ∧ loss Y ((L:ZMod p)*t) ≤ K := by
    simpa using hb L h1 0 h0
  let R := S.image (fun i : ℕ => (i:ZMod L))
  let T := (128*K) • (R-R)
  have hX := residue_lift X t K S hS (fun i hi j hj => (hb i hi j hj).1) (128*K)
  have hY := residue_lift Y t K S hS (fun i hi j hj => (hb i hi j hj).2) (128*K)
  have hk' : 4*(256*K*K) ≤ K^10 := by
    have he : 1024 ≤ K^8 := le_trans (by omega : 1024 ≤ K)
      (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    calc
      _ = 1024 * K^2 := by ring
      _ ≤ K^8 * K^2 := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have htcard : (256*K+1)*T.card ≤ 1 + 8*(256*K*K) :=
    (lift_count_scaled K X t ht hL hp K hm.1 T hX).trans
      (card_nearPeriods X (by positivity) (by omega) (by omega))
  have htlim : T.card ≤ 10*K := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left (256*K+1) hh]
  have : NeZero L := ⟨by omega⟩
  have htall : T = univ := by
    by_contra hn
    have hr0 : 0 ∈ R := mem_image.mpr ⟨0,h0,by simp⟩
    have hEq : 2*(64*K) = 128*K := by omega
    have hf := quotient_growth R hr0 hgen (64*K) (by rw [hEq]; exact hn)
    rw [hEq] at hf
    change 64*K*R.card ≤ T.card at hf
    have := Nat.mul_le_mul_left (64*K) (show 1 ≤ R.card from card_pos.mpr ⟨_,hr0⟩)
    omega
  have htL : T.card = L := by rw [htall,card_univ,ZMod.card]
  have hsz' : S.card ≤ L+1 := by
    rw [← card_range (L+1)]
    exact card_le_card (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hS i hi)))
  refine ⟨t,L,ht,hL,by omega,by omega,by simpa [nsmul_eq_mul] using hm.1,
    by simpa [nsmul_eq_mul] using hm.2,?_⟩
  intro i hi
  have he : 2*(128*K)*K ≤ 1000*K^2 := by nlinarith
  exact ⟨(correct_all X t L K _ hm.1 T htall hX i hi).trans he,
    (correct_all Y t L K _ hm.2 T htall hY i hi).trans he⟩

end Dow
