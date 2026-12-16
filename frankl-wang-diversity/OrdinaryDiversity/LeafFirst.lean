module

public import OrdinaryDiversity.LeafMixed
public import OrdinaryDiversity.Moments

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [Fintype α] [DecidableEq α] {k t n : ℕ}
variable {u g : ℕ → Vec α t} {v : Vec α k} {z : Vec α t}
variable {a b : ℝ} {d h : α → ℝ}

theorem mixed_one (hn : Fintype.card α = n) (hk : 1 ≤ k) (hkt : k ≤ t)
    (ht : 2 ≤ t) (htn : t < n)
    (hu : ∀ i ≤ k, Level i (u i)) (hs : ∑ i ∈ range (k+1), u i = avg t v)
    (hg : ∀ i ≤ t, Level i (g i)) (hz : ∑ i ∈ range (t+1), g i = z)
    (hv : ∑ A, v A = a*n.choose k) (hb : ∑ B, z B = b*n.choose t)
    (hd : ∀ i, v ⬝ᵥ avoidVec {i} k = d i * (n-1).choose k)
    (hh : ∀ i, z ⬝ᵥ point t i = (b+(1-(t:ℝ)/n)*h i)*(n-1).choose (t-1))
    (hh0 : ∑ i, h i = 0) :
    mixed u g 1 = (1-(t:ℝ)/n)*(1-1/(n:ℝ))*∑ i, (a-d i)*h i := by
  have e : (avg t v) ⬝ᵥ g 1 = u 1 ⬝ᵥ g 1 := by
    rw [← hs,sum_dotProduct]
    exact sum_eq_single_of_mem 1 (by simp; omega) fun j hj hne =>
      (hu j (Nat.le_of_lt_succ (mem_range.mp hj))).orthogonal (hg 1 (by omega)) hne
  have ea := avg_total hkt (f := v) (b := a) (by rwa [hn])
  rw [hn] at ea
  have eq (i : α) : avg t v ⬝ᵥ point t i =
      a*n.choose t - d i * (n-1).choose t := by
    have g := avg_avoid_one hkt i (f := v) (d := d i) (by rw [hn]; exact hd i)
    rw [avoid_one,ea,hn] at g
    linarith
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htn.le
  have hc : ((n-1).choose t : ℝ) = (1-(t:ℝ)/n)*n.choose t := by
    have q := Nat.choose_mul_succ_eq (n-1) t
    rw [Nat.sub_add_cancel (by omega)] at q
    have g : ((n-1).choose t : ℝ)*n = (n.choose t : ℝ)*(n-t:ℕ) := by exact_mod_cast q
    rw [Nat.cast_sub htn.le] at g
    field_simp
    linarith
  rw [mixed,← e,first_level hn ht htn.le hg hz hb hh hh0,hn,dotProduct_smul,
    smul_eq_mul,dotProduct_sum]
  simp_rw [dotProduct_smul,smul_eq_mul,eq,hc]
  rw [show ∑ i, h i * (a*n.choose t - d i*((1-(t:ℝ)/n)*n.choose t)) =
      (1-(t:ℝ)/n)*n.choose t*(∑ i, (a-d i)*h i) by
        rw [mul_sum]
        have he : ∑ i, ((t:ℝ)/n*a*n.choose t)*h i = 0 := by rw [← mul_sum,hh0,mul_zero]
        rw [← add_zero (∑ i, (1-(t:ℝ)/n)*n.choose t*((a-d i)*h i)), ← he,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring]
  field_simp
end FranklWang.Slice
