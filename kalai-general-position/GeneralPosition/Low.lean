module

public import GeneralPosition.Mixed

@[expose] public section

open Finset
namespace Cascade.Failure
open Scalar
variable {d r k : ℕ} (f : Failure d r k)
  {a b q n B T P F Z num den : ℕ}

theorem low_mass (ha : a ≤ transverse f.X f.x) (hn : n ≤ f.U.ncard)
    (ht : (f.above (q+1)).card ≤ T) (hp : f.tail q ≤ P) (hg : q*T+P < n+a-1) :
    n+a-1-q*T-P + q*(T-(f.above (q+1)).card) ≤ ∑ j ∈ low f.rank q 1, f.rank j := by
  have hc : n+a-1 ≤ ∑ j, f.rank j := by
    rw [f.count] at hn
    unfold rank
    have := f.double
    omega
  have he := sum_filter_add_sum_filter_not univ (fun j => q+1 ≤ f.rank j) f.rank
  have hl : ∑ j ∈ univ.filter (fun j => ¬ q+1 ≤ f.rank j), f.rank j =
      ∑ j ∈ low f.rank q 1, f.rank j := by
    symm
    apply sum_subset
    · intro j hj
      simp at hj ⊢
      omega
    intro j hj h
    simp at hj h
    omega
  rw [hl] at he
  have hh := f.cost_bound (f.above (q+1)) q
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul,one_mul] at hh
  have := Nat.mul_le_mul_left q ht
  rw [Nat.mul_sub]
  unfold above at *
  omega

theorem low_contra (ha : a ≤ transverse f.X f.x) (hb : transverse f.X f.x ≤ b)
    (hn : n ≤ f.U.ncard) (ht : (f.above (q+1)).card ≤ T) (hp : f.tail q ≤ P)
    (hr : ∀ i, f.rank i ≤ B) (hf : Factor q num den) (hg : q*T+P < n+a-1)
    (hZ : Z*num ≤ scale*(n+a-1-q*T-P)*den)
    (hd : ∀ z, Profile f.rank q Z z → f.Depth q z 1 F)
    (hfirst : ∀ i, 1 ≤ i → i ≤ q → i ≤ B → i*(i+1)*(n-i) ≤ cap b i →
      ∃ E, first a b q n B T P F Z i 0 E num den = true ∧
        first a b q n B T P F Z i T E num den = true) : False := by
  have hm := f.low_mass ha hn ht hp hg
  obtain ⟨z,i,hz,hi,_,hs⟩ := scaled hf (by omega) ((Nat.le_add_right _ _).trans hm) hZ
  obtain ⟨hl,hu⟩ := (mem_low _ _).mp hi
  have hle := Nat.sub_le_sub_right hb (f.rank i)
  obtain ⟨E,h0,hT⟩ := hfirst (f.rank i) hl hu (hr i)
    ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn _)).trans
      ((f.common i).trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle _))))
  have hh := first_endpoints h0 hT ht
  simp only [first,decide_eq_true_eq] at hh
  obtain ⟨_,_,h1,h2,he,hh⟩ := hh
  obtain ⟨N,hN,hW⟩ := f.mixed ha hb hn hr hz (hd z hz) hi h1 h2 he
  apply first_contra _ hW rfl hN hh
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm) (by positivity)) (by positivity)) hs

end Cascade.Failure
