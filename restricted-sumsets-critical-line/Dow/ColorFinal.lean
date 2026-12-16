module

public import Dow.PeriodHigh
public import Dow.ColorFourier
public import Dow.ColorHigh

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

set_option exponentiation.threshold 1600 in
private lemma high_params {r h g : ℕ} (hg : 10^1550*(r+1)^2 ≤ g)
    (hh : h ≤ 10^10*(r+1)*g) :
    let K := 10^6 + 17*(r+1)*h
    K ≤ g^2 ∧ 20*(1000*K^2)+2 ≤ g^20 ∧ 10^6 * (r+1) ≤ g := by
  have ha : 10^15*(r+1)^2 ≤ g :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 15 ≤ 1550))).trans hg
  have hb : 10^15*(r+1) ≤ g := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans ha
  have hc : 10^15 ≤ g := by omega
  have hd : 10^6 + 17*(r+1)*h ≤ g^2 := by
    nlinarith [Nat.mul_le_mul_right g ha, Nat.mul_le_mul_left (17*(r+1)) hh]
  refine ⟨hd, ?_, by omega⟩
  have he : g^5 ≤ g^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have hf : 10^15*g^4 ≤ g^5 := by rw [pow_succ g 4, mul_comm]; gcongr
  have hi := Nat.pow_le_pow_left hd 2
  rw [← pow_mul] at hi
  have hj : 0 < g^4 := Nat.pow_pos (by omega)
  rw [show 2 * 2 = 4 by rfl] at hi
  omega

private lemma high_calc {r h g L d : ℕ} (hg : 10^6*(r+1) ≤ g)
    (hl : 10^11*(r+1)^2 ≤ L)
    (hd : 3*L*d ≤ (3*L+10*(10^6+17*(r+1)*h))*2*r) :
    100000*d ≤ h + g := by
  have ha : 10^11 * r ≤ L := by nlinarith
  have hb : 10^11 * r*(r+1) ≤ L := by nlinarith
  have hc : 1 ≤ r+1 := by omega
  have hl' : 0 < L := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*L by omega)
  linarith [Nat.mul_le_mul_right L hg, Nat.mul_le_mul_right h hb, Nat.zero_le (r*L), Nat.zero_le (r*h), Nat.zero_le (r^2*h)]

private lemma rev_fiber (X Y : Finset (ZMod p)) (i : ZMod p) :
    #(fiber Y X (-i)) ≤ #(fiber X Y i) := by
  apply card_le_card_of_injOn (fun y => y+i) _ (add_left_injective _).injOn
  intro y hy
  simp only [mem_coe, mem_fiber, sub_neg_eq_add] at hy
  simpa using And.intro hy.2 hy.1

/-- A large family of low or moderate multiplicity forces few very high labels. -/
theorem high_count {X Y D : Finset (ZMod p)} {r h g : ℕ}
    (hg : 10^1550*(r+1)^2 ≤ g) (hh : h ≤ 10^10*(r+1)*g)
    (hxy : #X ≤ #Y) (hp : #X + #Y + h = p) (hd : Degree X Y D r)
    (hs : 10^12*(r+1)^2 ≤ #(D.filter fun i => #(fiber X Y i) ≤ 8*r*h)) :
    100000*#(D.filter fun i => g^20 < #(fiber X Y i)) ≤ h + g := by
  let V := D.filter fun i => #(fiber X Y i) ≤ 8*r*h
  let A := D.filter fun i => g^20 < #(fiber X Y i)
  change 100000 * #A ≤ h+g
  rcases A.eq_empty_or_nonempty with ha | ⟨a,ha⟩
  · simp [ha]
  let K := 10^6 + 17*(r+1)*h
  obtain ⟨hk,hg',hg''⟩ := high_params hg hh
  have hx : g^20 < #X := (mem_filter.mp ha).2.trans_le (card_filter_le ..)
  have hk' : K^10 ≤ #X := (Nat.pow_le_pow_left hk 10).trans (by rw [← pow_mul]; exact hx.le)
  have hk'' : K^10 + #X ≤ p := by omega
  have hbig : 10^6 ≤ K := by unfold K; omega
  have hs' : 10^12*(r+1)^2 ≤ #V := hs
  have hs1 : 1 ≤ (r+1)^2 := by nlinarith
  have hv : 2 ≤ #V := by omega
  have hboth (i) (hi : i ∈ V) (j) (hj : j ∈ V) : loss X (i-j) ≤ K ∧ loss Y (i-j) ≤ K := by
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hx' := loss_sub (X := X) (Y := Y) (h := h) (by rw [ZMod.card]; omega) i j
    have hy' := loss_sub (X := Y) (Y := X) (h := h) (by rw [ZMod.card]; omega) (-j) (-i)
    rw [show -j - -i = i-j by abel] at hy'
    unfold K
    constructor <;> linarith [rev_fiber X Y i, rev_fiber X Y j, Nat.zero_le (r*h)]
  obtain ⟨t,L,ht,hl,hv',_,hxt,hyt,hsub⟩ := long_shift_of_arc X Y V K hbig hk' hk'' hv hboth
    (high_short_arc X V K hbig hk' hk'' hv (fun i hi j hj => (hboth i hi j hj).1))
  change 20*(1000*K^2)+2 ≤ g^20 at hg'
  apply high_calc hg'' (show 10^11*(r+1)^2 ≤ L by omega)
  refine high_smoothed (W := 1000*K^2) (hd.mono (filter_subset ..)) ht hl
    (by omega) hxt hyt (fun i hi => (hsub i hi).1) (fun i hi => (hsub i hi).2) ?_
  exact fun i hi => hg'.trans (mem_filter.mp hi).2.le

end Dow
