module

public import RangeSumDegreeGap.Families
public import RangeSumDegreeGap.Cubic

@[expose] public section

/-!
# No cutoff for the two-thirds bound

A prime factor congruent to 2 modulo 3 of 3·N!−1 supplies a prime above N.
We use only natural-number arithmetic and the elementary prime divisor lemma.
-/
open Polynomial
namespace RangeGap

private theorem factor_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hq2 : q % 3 = 2
    · exact ⟨q,hq,hqn,hq2⟩
    obtain ⟨r,rfl⟩ := hqn
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hn)
    have hs : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hr
    rw [Nat.mul_mod] at hn
    have h1 : q % 3 = 1 := by
      by_contra h
      rw [show q % 3 = 0 by omega] at hn
      simp at hn
    rw [h1,one_mul,Nat.mod_mod] at hn
    obtain ⟨p,hp,hd,h2⟩ := ih r hs hn
    exact ⟨p,hp,dvd_mul_of_dvd_right hd q,h2⟩

theorem arbitrarily_large_two_mod_three (N : ℕ) :
    ∃ p, Nat.Prime p ∧ N < p ∧ p % 3 = 2 := by
  have h := Nat.factorial_pos N
  obtain ⟨p,hp,hd,h2⟩ := factor_two_mod_three (3*N.factorial-1) (by omega)
  refine ⟨p,hp,?_,h2⟩
  by_contra! hs
  have hx : p ∣ 3*N.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hs) 3
  have := Nat.dvd_sub hx hd
  rw [show 3*N.factorial-(3*N.factorial-1) = 1 by omega] at this
  exact hp.not_dvd_one this

/-- For every proposed cutoff we supply an odd prime beyond it and a reduced
nonconstant polynomial outside both families, exactly at the rounded-down
two-thirds threshold and strictly below the rational one. -/
theorem no_two_thirds_cutoff (N : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, N < p ∧ Odd p ∧
      (letI : Fact p.Prime := ⟨hp⟩
       ∃ h : (ZMod p)[X], (∑ a : ZMod p, (h.eval a).val) = p ∧
         (p-1)/2 < h.natDegree ∧ h.natDegree ≤ p-1 ∧ ¬ Exceptional h ∧
         h.natDegree = 2*(p-1)/3 ∧ 3*h.natDegree < 2*(p-1)) := by
  obtain ⟨p,hp,hn,hm⟩ := arbitrarily_large_two_mod_three (N+10)
  let _ : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨h,hs,hd⟩ := cubic_counterexample (p := p) (k := p/3) (by omega) (by omega)
  refine ⟨p,hp,by omega,ho,h,hs,by omega,by omega,?_,by omega,by omega⟩
  intro he
  have := ((exceptional_iff h ho).mp he).1
  omega
end RangeGap
