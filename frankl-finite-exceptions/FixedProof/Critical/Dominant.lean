module

public import FixedProof.Critical.Envelope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! One share above 8/9, and the bound for all cases in the form used by the comparison. -/
open Finset
namespace Critical
noncomputable section
variable {ι : Type*} [Fintype ι] {L τ : ℝ} {x : ι → ℝ}

theorem sqrt_step {c d : ℝ} (hd : 0 < d) (hc : c ≤ d^2) (hc0 : 0 ≤ c) (h0 : 0 ≤ τ) (h1 : τ ≤ 1/2) :
    c^τ ≤ 1 + 2*τ*(d-1) := by
  calc c^τ ≤ (d^2)^τ := Real.rpow_le_rpow hc0 hc h0
    _ = (1+(d-1))^(2*τ) := by
      rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]; norm_num
    _ ≤ _ := rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)

/-- The two exponentials in the case of one large share. -/
theorem two_powers (hL : 2 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1/2) :
    (5/4*L)^τ + (L-1)*(5/32:ℝ)^τ ≤ L := by
  have a1 := sqrt_step (c := 5/4*L) (d := (5/4*L+6241/2500)/(79/25)) (by positivity)
    (by
      have e : ((5/4*L+6241/2500)/(79/25))^2 = 5/4*L + ((5/4*L-6241/2500)/(79/25))^2 := by ring
      rw [e]; have := sq_nonneg ((5/4*L-6241/2500)/(79/25)); linarith) (by positivity) h0 h1
  have a2 := sqrt_step (c := 5/32) (d := 1977/5000) (by norm_num) (by norm_num) (by norm_num) h0 h1
  have a3 : (L-1)*(5/32:ℝ)^τ ≤ (L-1)*(1+2*τ*(1977/5000-1)) := mul_le_mul_of_nonneg_left a2 (by linarith)
  have a4 : 0 ≤ τ * (-(((5/4*L+6241/2500)/(79/25)-1) + (L-1)*(1977/5000-1))) := mul_nonneg h0 (by ring_nf; linarith)
  linarith

theorem one_large [DecidableEq ι] (hι : (Fintype.card ι : ℝ) = L+1) (hL : 2 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1/2)
    (hx : ∀ i, 0 < x i) (k : ι) (hk : 8/9 ≤ x k) (hk1 : x k < 1) {δ : ℝ} (hs : ∑ i, x i = 1 + δ)
    (hδ : 5*δ ≤ ∑ i ∈ univ.erase k, x i) (hi : ∀ i ≠ k, δ + x i ≤ ∑ i ∈ univ.erase k, x i) :
    ∑ i, share L τ (x i) ≤ 1 := by
  set A := ∑ i ∈ univ.erase k, x i with hA
  have e2 := add_sum_erase univ x (mem_univ k)
  have hL0 : 0 < L := by linarith
  have hk0 := hx k
  set u := 1 - x k with hu
  have u0 : 0 < u := by linarith
  have Au : A ≤ 5/4*u := by linarith
  have ck : ((univ.erase k).card : ℝ) = L := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩), hι]; simp
  have A0 : 0 ≤ A := sum_nonneg fun i _ => (hx i).le
  -- abbreviations
  set K := L^(1-τ) with hK
  set l := L^τ with hl
  set R := (u/x k)^τ with hR
  set g := (5/4:ℝ)^τ with hg
  have K0 : 0 < K := Real.rpow_pos_of_pos hL0 _
  have l0 : 0 < l := Real.rpow_pos_of_pos hL0 _
  have R0 : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have g0 : 0 < g := Real.rpow_pos_of_pos (by norm_num) _
  have X0 : 0 < x k^τ := Real.rpow_pos_of_pos hk0 _
  have Kl : K*l = L := by rw [hK,hl,← Real.rpow_add hL0]; simp
  set m := g*R/l with hm
  have m0 : 0 < m := by positivity
  -- the other shares
  have each (i) (hne : i ∈ univ.erase k) :
      share L τ (x i) ≤ m/(m+K) + K*((x i^τ/x k^τ) - m)/(m+K)^2 := by
    have xi := Real.rpow_pos_of_pos (hx i) τ
    have h := hi i (ne_of_mem_erase hne)
    have c : x k^τ ≤ (1-x i)^τ := Real.rpow_le_rpow hk0.le (by linarith) h0
    have s1 : share L τ (x i) ≤ (x i^τ/x k^τ)/((x i^τ/x k^τ)+K) := by
      have : (x i^τ/x k^τ)/((x i^τ/x k^τ)+K) = x i^τ/(x i^τ + K*x k^τ) := by field_simp
      rw [this]
      unfold share
      gcongr
    refine s1.trans ?_
    set v := x i^τ/x k^τ
    have v0 : 0 < v := by positivity
    have : m/(m+K) + K*(v-m)/(m+K)^2 - v/(v+K) = K*(v-m)^2/((v+K)*(m+K)^2) := by field_simp; ring
    have : 0 ≤ K*(v-m)^2/((v+K)*(m+K)^2) := by positivity
    linarith
  have total : ∑ i ∈ univ.erase k, x i^τ/x k^τ ≤ L*m := by
    rw [← sum_div, div_le_iff₀ X0]
    refine (power_mean _ x (fun i _ => (hx i).le) ck hL0 h0 (by linarith)).trans ?_
    have : A^τ ≤ g*(R*x k^τ) := by
      rw [hR, ← Real.mul_rpow (by positivity) hk0.le, div_mul_cancel₀ _ hk0.ne', hg, ← Real.mul_rpow (by norm_num) u0.le]
      exact Real.rpow_le_rpow A0 Au h0
    calc _ ≤ K*(g*(R*x k^τ)) := by gcongr
      _ = _ := by rw [hm]; field_simp; rw [← Kl]
  have rest : ∑ i ∈ univ.erase k, share L τ (x i) ≤ L*(m/(m+K)) := by
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ck, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ck]
    have : K*(∑ i ∈ univ.erase k, x i^τ/x k^τ - L*m)/(m+K)^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos K0.le (by linarith)) (by positivity)
    linarith
  have big : share L τ (x k) = 1/(1+K*R) := by
    unfold share
    rw [hR, Real.div_rpow u0.le hk0.le, ← hK, ← hu]; field_simp
  have fin : g*l + (L-1)*(g*R) ≤ L := by
    have t := two_powers hL h0 h1
    rw [Real.mul_rpow (by norm_num) hL0.le] at t
    have : g*R ≤ (5/32:ℝ)^τ := by
      rw [hg,hR,← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ h0
      have : u/x k ≤ 1/8 := by rw [div_le_iff₀ hk0]; linarith
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ L-1 by linarith)
    linarith
  rw [← add_sum_erase univ (fun i => share L τ (x i)) (mem_univ k), big]
  have fin2 : L*(m/(m+K)) ≤ 1 - 1/(1+K*R) := by
    have e1 : L*(m/(m+K)) = L*(g*R)/(g*R+L) := by rw [hm, ← Kl]; field_simp
    have e2 : 1 - 1/(1+K*R) = L*R/(l+L*R) := by rw [← Kl]; field_simp; ring
    rw [e1,e2,div_le_div_iff₀ (by positivity) (by positivity)]
    have : L*R*(g*l + (L-1)*(g*R)) ≤ L*R*L := by gcongr
    linarith
  linarith

/-- The polynomial in the barrier. -/
def bpoly (τ : ℝ) : ℝ := τ*(8/3 - 16/3*τ + 5/3*τ^2)

/-- All cases together. -/
theorem share_total [DecidableEq ι] (hι : (Fintype.card ι : ℝ) = L+1) (hL : 2 ≤ L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    {S D : ℝ} (hS : 0 < S) {N : ι → ℝ} (hN : ∀ i, 5/3-2/3*τ ≤ N i) (hN1 : ∀ i, N i < S)
    (hs : ∑ i, N i = S + D) (hD : D ≤ L/3*(1-2*τ)) :
    ∑ i, share L τ (N i/S) ≤ 1 + L/(3*S)*bpoly τ := by
  have hL0 : 0 < L := by linarith
  have Np (i) : 0 < N i := by linarith [hN i]
  have xp (i) : 0 < N i/S := div_pos (Np i) hS
  have xs : ∑ i, N i/S = 1 + D/S := by rw [← sum_div, hs]; field_simp
  have conv {c : ℝ} (h : c*D ≤ L/3*bpoly τ) : 1 + c*(D/S) ≤ 1 + L/(3*S)*bpoly τ := by
    have : c*D/S ≤ L/3*bpoly τ/S := by gcongr
    calc _ = 1 + c*D/S := by ring
      _ ≤ 1 + L/3*bpoly τ/S := by linarith
      _ = _ := by field_simp
  have low : 0 ≤ L/3*(5/3*τ*(1-τ)^2) := by have := sq_nonneg (1-τ); positivity
  have expand : L/3*bpoly τ = τ*(L/3*(1-2*τ)) + L/3*(5/3*τ*(1-τ)^2) := by unfold bpoly; ring
  rcases le_or_gt D 0 with hD0 | hD0
  · have := sum_low hι (by linarith) h0 h1 xp (by rw [xs]; have := div_nonpos_of_nonpos_of_nonneg hD0 hS.le; linarith)
    rw [xs, add_sub_cancel_left] at this
    refine this.trans (conv ?_)
    have := mul_le_mul_of_nonneg_left hD h0
    linarith
  have ht : τ ≤ 1/2 := by
    by_contra! h
    have : L/3*(1-2*τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hE : 8/3*τ*D ≤ L/3*bpoly τ := by
    have e : L/3*bpoly τ = 8/3*τ*(L/3*(1-2*τ)) + L/3*(5/3*τ^3) := by unfold bpoly; ring
    have := mul_le_mul_of_nonneg_left hD (show 0 ≤ 8/3*τ by positivity)
    have : 0 ≤ L/3*(5/3*τ^3) := by positivity
    linarith
  by_cases h9 : ∀ i, N i/S ≤ 8/9
  · have := sum_high hι (by linarith) h0 h1 xp h9 (by rw [xs]; have := div_pos hD0 hS; linarith)
    rw [xs, add_sub_cancel_left] at this
    exact this.trans (conv hE)
  push Not at h9
  obtain ⟨k,hk⟩ := h9
  have ck : ((univ.erase k).card : ℝ) = L := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k⟩), hι]; simp
  have lowsum (s : Finset ι) : (s.card : ℝ)*(5/3-2/3*τ) ≤ ∑ i ∈ s, N i := by
    rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun i _ => hN i
  have hτL : 0 ≤ L*τ := by positivity
  have := one_large (x := fun i => N i/S) hι hL h0 ht xp k hk.le ((div_lt_one hS).mpr (hN1 k)) xs
    (by rw [← sum_div, ← mul_div_assoc]
        gcongr
        have := lowsum (univ.erase k)
        rw [ck] at this
        linarith)
    (fun i hne => by
      rw [← sum_div, ← add_div]
      gcongr
      have hm : i ∈ univ.erase k := mem_erase.mpr ⟨hne,mem_univ _⟩
      have a := add_sum_erase _ N hm
      have b := lowsum ((univ.erase k).erase i)
      rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨i,hm⟩), ck] at b
      push_cast at b
      nlinarith)
  refine this.trans ?_
  have : 0 ≤ 8/3*τ*D := by positivity
  have : 0 ≤ L/(3*S)*bpoly τ := by
    have : 0 ≤ (L/3*bpoly τ)/S := div_nonneg (by linarith) hS.le
    calc 0 ≤ _ := this
      _ = _ := by field_simp
  linarith
end
end Critical
