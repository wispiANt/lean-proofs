module

public import EF.WeightedExtra

@[expose] public section
open Finset
namespace EF.Weighted
open ThreeWise.General (width scale scale_pos base base_ge)
variable {q α R : ℝ} {n k r : ℕ}

/-- Data used for the numerical estimates. R is the product of the other
families' weights relative to their balls. -/
structure RankData (r n k : ℕ) (q α R : ℝ) : Prop where
  hw : 1 ≤ q
  hk : 2 ≤ k
  hn : width r*k < n
  small : Small r q α
  nonneg : 0 ≤ α
  mean : ((k:ℝ)-α*n)*(q*((n:ℝ)-2*k+3)) ≤ k*R
  cap : ∀ ρ : ℝ, (r = 3 → 191/1000 ≤ ρ ∨ 1 ≤ (q^2+3*q+1)*ρ) →
    (4 ≤ r → 1 ≤ scale r*ρ) → 0 < 1-width r*ρ → R ≤ (1/(1-width r*ρ))^(r-1)
  extra : ∀ d v x : ℝ, d ≤ (n:ℝ)+1-k → 0 < d → 0 ≤ v → ((k:ℝ)-1)*k ≤ v*d^2 →
    0 ≤ x → (k:ℝ) ≤ x*d → q*x < 1 → R ≤ (1+q*v/(1-q*x))^(r-1)

theorem rank_data (hw : 1 ≤ q) (hr : 3 ≤ r) {G : Fin r → Family (n+1)} {K : Fin r → ℕ}
    (hs : ∀ i, Right (G i)) (he : ∀ i, (G i).Nonempty)
    (prod : (∏ i, S q (n+1) (K i)) ≤ N q G)
    (ref : ∀ i, ThreeWise.Reflection (G i) (K i))
    (hf : ∀ i, Small r q (freq q (G i)))
    (pe : ∀ i, ThreeWise.Peak (G i) (width r) (K i))
    (i : Fin r) (hi : ∀ j, K j ≤ K i) (hk : 2 ≤ K i) :
    RankData r (n+1) (K i) q (freq q (G i)) (∏ j ∈ univ.erase i, rel q (G j) (K j)) := by
  have hq : 0 < q := by linarith
  have hn : width r*K i < n+1 := by
    obtain ⟨X,_,hx,hsp⟩ := (pe i).attained
    rw [← hx]
    exact ThreeWise.sparse_rank (by omega) hsp
  have le : 2*K i ≤ n+1 := by
    have := Nat.mul_le_mul_right (K i) (show 2 ≤ width r by unfold width; omega)
    omega
  have aux (a : ℝ) (h : ∀ j, rel q (G j) (K j) ≤ a) :
      (∏ j ∈ univ.erase i, rel q (G j) (K j)) ≤ a^(r-1) := by
    simpa using prod_le_prod₀ (s := univ.erase i) (fun j _ => rel_nn hq (G j) (K j))
      (fun j _ => h j)
  refine ⟨hw,hk,hn,hf i,freq_nonneg hq _,by simpa using master hw i hk le (hs i) (he i) prod,?_,?_⟩
  · intro ρ h3 h4 hpos
    apply aux
    intro j
    have h : freq q (G j) ≤ ρ := by
      rcases hr.eq_or_lt with e|e
      · rcases h3 e.symm with h|h
        · exact (hf j).1.1.le.trans h
        exact le_of_mul_le_mul_left ((hf j).1.2.le.trans h) (by positivity)
      have hh := ((hf j).2 e).2.1
      change scale r*q*freq q (G j) < 1 at hh
      apply le_of_mul_le_mul_left _ (scale_pos r)
      linarith only [hh,h4 e,mul_le_mul_of_nonneg_right hw
        (mul_nonneg (scale_pos r).le (freq_nonneg hq (G j)))]
    rw [le_div_iff₀ hpos,mul_comm]
    exact (cap_ratio hw (hs j) (he j) (pe j) h).trans (sub_le_self _
      (mul_nonneg (Nat.cast_nonneg _) (ThreeWise.z_nonneg _ _)))
  intro d v x hd hp hv0 hv hx hm hlt
  exact aux _ fun j => reflected_ratio hq (ref j) (hi j) (by omega) hd hp hv0 hv hx hm hlt

namespace RankData
theorem lower (H : RankData r n k q α R) (hr : 3 ≤ r) {c : ℝ}
    (h : R ≤ (q-c)*((n:ℝ)-2*k+3)) : c*k ≤ q*α*n := by
  have le := H.hn
  have hh := Nat.mul_le_mul_right k (show 2 ≤ width r by unfold width;omega)
  have hn : 2*(k:ℝ) ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n-2*(k:ℝ)+3 by linarith)
  linarith only [H.mean,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem lower' (H : RankData r n k q α R) (hr : 3 ≤ r) {c : ℝ}
    (h : R ≤ q*(1-c)*((n:ℝ)-2*k+3)) : c*k ≤ α*n := by
  apply le_of_mul_le_mul_left _ (by linarith [H.hw] : 0 < q)
  linarith only [H.lower hr (c := q*c) (by linarith)]
end RankData
end EF.Weighted
