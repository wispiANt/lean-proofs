module

public import Many.Prefix
public import Many.WeightedBall

@[expose] public section

open Finset
namespace EF
variable {r n u d : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}

-- A mixture of c-sparse and 2r-sparse witnesses still respects the union budget.
theorem mixed_budget (hr : 0 < r) (hs : ∀ i, Right (G i)) (hc : UnionBound u G)
    (X : Fin r → PointSet n) (hx : ∀ i, X i ∈ G i) (D : Finset (Fin r))
    (he : ∀ i ∈ D, Sparse (2*D.card) (X i))
    (hb : ∀ i ∉ D, Sparse (2*r) (X i)) : (∑ i, (X i).card) ≤ u := by
  obtain ⟨h,hn,hh⟩ := prefix_of_right hs hc X hx
  let f := fun i => (X i ∩ suffix n h).card
  have part (I : Finset (Fin r)) (c : ℕ) (hi : I.card ≤ c)
      (sp : ∀ i ∈ I, Sparse (2*c) (X i)) : 2*(∑ i ∈ I, f i) ≤ h := by
    by_cases hz : h = 0
    · have h0 : suffix n h = ∅ := card_eq_zero.mp ((card_suffix hn).trans hz)
      simp [f,h0]
    by_cases cz : c = 0
    · have := card_eq_zero.mp (show I.card = 0 by omega)
      simp [this]
    apply le_of_mul_le_mul_left _ (show 0 < c by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm c 2,mul_sum]
    exact (sum_le_sum (g := fun _ => h) (fun i hi => (sp i hi h (by omega) hn).le)).trans
      (by simpa using Nat.mul_le_mul_right h hi)
  have e := part D D.card le_rfl he
  have b := part (univ \ D) r (by simpa using card_le_univ (univ \ D))
    (fun i hi => hb i (mem_sdiff.mp hi).2)
  have cut := sum_sdiff (f := f) (subset_univ D)
  have eq (i) : (X i).card = f i + (X i \ suffix n h).card :=
    (card_inter_add_card_sdiff _ _).symm
  simp_rw [eq,sum_add_distrib]
  omega

theorem exception_count (hr : 0 < r) (hs : ∀ i, Right (G i)) (hc : UnionBound u G)
    (hw : ∀ i, ∃ X ∈ G i, Sparse (2*r) X ∧ X.card = K i)
    (hd : (∑ i, K i) + d = u) (E : Finset (Fin r))
    (he : ∀ i ∈ E, ∃ X ∈ G i, Sparse (2*(d+1)) X ∧ K i < X.card) :
    E.card ≤ d := by
  by_contra! hh
  obtain ⟨D,sub,eq⟩ := exists_subset_card_eq (show d+1 ≤ E.card from hh)
  have aux (i) : ∃ X ∈ G i, (i ∈ D → Sparse (2*D.card) X) ∧
      (i ∉ D → Sparse (2*r) X) ∧ K i + (if i ∈ D then 1 else 0) ≤ X.card := by
    by_cases h : i ∈ D
    · obtain ⟨X,hx,hsp,ht⟩ := he i (sub h)
      exact ⟨X,hx,fun _ => by simpa [eq] using hsp,by simp [h],by rw [if_pos h]; exact ht⟩
    obtain ⟨X,hx,hsp,ht⟩ := hw i
    exact ⟨X,hx,by simp [h],fun _ => hsp,by simp [h,ht]⟩
  choose X hx ha hb hk using aux
  have b := (sum_le_sum (s := univ) (fun i _ => hk i)).trans (mixed_budget hr hs hc X hx D ha hb)
  rw [sum_add_distrib,← sum_filter] at b
  simp [eq] at b
  omega
end EF

namespace EF.Weighted
variable {w N : ℝ} {r n k : ℕ}

theorem designated_gain (hr : (6:ℝ) ≤ r) (hw : 0 < w) (hc : 5 ≤ 2*(r:ℝ)*w)
    (hk : 0 < k) (hn : 2*r*k < n)
    (hN : N*(46/100) ≤ S w n k*(1-2*r*z w n k)) :
    4*N < S w n (k+1) := by
  have rp : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have kn : k < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hn
  have np : 0 < n := by omega
  have kz := z_bound hw np k
  have hz := z_nonneg hw n k
  have hrk : 2*(r:ℝ)*k < n := by exact_mod_cast hn
  have he : 2*r*z w n k < 1 := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [hrk,mul_le_mul_of_nonneg_left kz (show (0:ℝ) ≤ 2*r by positivity)]
  have z12 : z w n k < 1/12 := by nlinarith
  have sz := z_step hw np kn
  have h2 : z w n (k+1) ≤ 2*z w n k := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by positivity)
    have kh : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h3 : 8*z w n k*(1-2*r*z w n k) < 46/100*w*(1-z w n k) := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*r by positivity)
    linarith only [sq_nonneg (1-4*r*z w n k),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ 1-z w n k by linarith),z12]
  apply lt_of_mul_lt_mul_right _ (z_nonneg hw n (k+1))
  apply lt_of_mul_lt_mul_right _ (by norm_num : (0:ℝ) ≤ 46/100)
  linarith only [mul_le_mul_of_nonneg_right hN (z_nonneg hw n (k+1)),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (S_pos hw n k).le (sub_nonneg.mpr he.le)),
    mul_lt_mul_of_pos_right h3 (S_pos hw n k),z_identity hw np k]

theorem zero_gain (hc : 5 < (n:ℝ)*w) : 6*1 < S w n (0+1) := by
  rw [S_succ]
  simp [S]
  linarith
end EF.Weighted
