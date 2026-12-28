module

public import Joined.PairProjectionWindow

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- Both central sampling fractions are comparable to 1/r in the
short window, with separate inside and outside factors. -/
theorem pair_window_part_rates (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) : ∀ᶠ i in atTop,
    let a := D.s.params i
    let b := Split.pure a (D.K i)
    (a.r : ℝ)*b.a ∈ Set.Icc (1/2) 1 ∧ (a.r : ℝ)*b.e ∈ Set.Icc 1 2 := by
  let a (i : ℕ) := D.s.params i
  let b (i : ℕ) := Split.pure (a i) (D.K i)
  have hRate : ∀ᶠ i in atTop, (b i).α+(b i).β < (1/2 : ℝ) :=
    hD.2.2.1.2.2.1.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hD.2.1,pair_window_room D c₁ hc hD 1,hRate] with i hw hRoom hi
  obtain ⟨hm,hK,hg,hKi,hgi,_,_⟩ := hRoom
  let m := (b i).m
  let N := (b i).N
  change 9*(b i).K ≤ m at hKi
  change 9*(b i).g ≤ N at hgi
  change 0 < (b i).K at hK
  change 0 < (b i).g at hg
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hInNat : (a i).r*(b i).K ≤ m := by
    change (a i).r*D.K i ≤ (a i).t+(a i).r*D.K i
    omega
  have hg' : (b i).K+(b i).g = (a i).d := by
    change (b i).K+((a i).d-(b i).K) = (a i).d
    exact Nat.add_sub_of_le hw.1
  have hN : m+N = (a i).n := Nat.add_sub_of_le hm
  have hT : m = (a i).t+(a i).r*(b i).K := rfl
  have hU : (a i).n ≤ (a i).r*(a i).d := by
    have H := (hD.1.1 i).2.2.1
    unfold Parameters.u at H
    exact_mod_cast (sub_nonneg.mp H)
  have hOutNat : N ≤ (a i).r*(b i).g := by
    have H := congrArg (fun x : ℕ => (a i).r*x) hg'
    rw [Nat.mul_add] at H
    omega
  have hIn : ((a i).r : ℝ)*(b i).a ≤ 1 := by
    rw [Split.a,← mul_div_assoc]
    exact (div_le_iff₀ hm').mpr (by simpa only [one_mul,Nat.cast_mul] using
      (show (((a i).r*(b i).K : ℕ) : ℝ) ≤ m by exact_mod_cast hInNat))
  have hOut : 1 ≤ ((a i).r : ℝ)*(b i).e := by
    rw [Split.e,← mul_div_assoc]
    exact (le_div_iff₀ hN').mpr (by simpa only [one_mul,Nat.cast_mul] using
      (show (N : ℝ) ≤ (((a i).r*(b i).g : ℕ) : ℝ) by exact_mod_cast hOutNat))
  change 1-((a i).r : ℝ)*(b i).a+(((a i).r : ℝ)*(b i).e-1) < (1/2 : ℝ) at hi
  exact ⟨⟨by linarith only [hOut,hi],hIn⟩,⟨hOut,by linarith only [hIn,hi]⟩⟩

end WindowRanks
