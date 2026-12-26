module

public import ChanPak.QuotientRun

@[expose] public section


open Finset
open scoped Classical
noncomputable section
namespace ChanPak.Quotients

/-- Once the sign of the residue is fixed, it determines b modulo N/gcd(N,u). -/
theorem fiber_card {N u : ℕ} (hN : 0 < N) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ b c, p b → p c → u*b ≡ u*c [MOD N]) :
    #((Icc 1 N).filter p) ≤ N.gcd u := by
  let m := N / N.gcd u
  have he : N.gcd u * m = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hN)
  refine (card_le_card_of_injOn (s := (Icc 1 N).filter p) (t := range (N.gcd u))
    (fun b => (b-1)/m) ?_ ?_).trans_eq (card_range _)
  · intro b hb
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hb).1
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hm, he]
    omega
  · intro b hb c hc heq
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    obtain ⟨h3,h4⟩ := mem_filter.mp hc
    have hbc : b ≡ c [MOD m] := Nat.ModEq.cancel_left_div_gcd hN (hp b c h2 h4)
    have hmod : (b-1)%m = (c-1)%m := by
      change Nat.ModEq m (b-1) (c-1)
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel (mem_Icc.mp h1).1, Nat.sub_add_cancel (mem_Icc.mp h3).1]
    change (b-1)/m = (c-1)/m at heq
    have h := Nat.mod_add_div (b-1) m
    rw [heq,hmod,Nat.mod_add_div] at h
    have := (mem_Icc.mp h1).1
    have := (mem_Icc.mp h3).1
    omega

theorem hits_card {N : ℕ} (hN : 0 < N) (u r : ℕ) :
    #((Icc 1 N).filter (hits N u r)) ≤ 2 * N.gcd u := by
  let p := fun b => u*b ≡ r [MOD N]
  let q := fun b => u*b+r ≡ 0 [MOD N]
  have hp := fiber_card (u := u) hN p (fun _ _ h k => h.trans k.symm)
  have hq := fiber_card (u := u) hN q
    (fun _ _ h k => Nat.ModEq.add_right_cancel' r (h.trans k.symm))
  rw [two_mul]
  refine (card_le_card (t := ((Icc 1 N).filter p ∪ (Icc 1 N).filter q)) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add hp hq))
  intro b hb
  obtain ⟨h,hb'⟩ := mem_filter.mp hb
  exact mem_union.mpr (hb'.imp (fun k => mem_filter.mpr ⟨h,k⟩) (fun k => mem_filter.mpr ⟨h,k⟩))

theorem cost_sum {N : ℕ} (hN : 0 < N) (u k : ℕ) (hu : 0 < u) (hk : 0 < k) :
    ∑ b ∈ Icc 1 N, cost N b (u,k) ≤ 2 * (N : ℝ) * (1 / u) * (1 / k) := by
  unfold cost
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hits_card hN u (N.gcd u*k)))
    (show 0 ≤ weight N (u,k) by unfold weight; positivity)).trans_eq ?_
  have hg := Nat.gcd_pos_of_pos_left u hN
  unfold weight
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp

end ChanPak.Quotients
