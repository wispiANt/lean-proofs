module

public import EF.Restricted

@[expose] public section

/-! ThreeWise.missing_cube is the finite double count. It uses a
reciprocal count of outside sets, with no conditional independence. -/
open Finset EMC
namespace ThreeWise.General
variable {n r k j s : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ} {i : Fin r}

theorem eleven (hr : 4 ≤ r) (hk : (scale r-1)*k ≤ (n:ℝ)) : 11*k ≤ n := by
  have hh : 11*(k:ℝ) ≤ n := by
    nlinarith only [hk,mul_le_mul_of_nonneg_right (scale_twelve hr) (Nat.cast_nonneg (α := ℝ) k)]
  exact_mod_cast hh

private theorem local_loss (hr : 4 ≤ r) (hk : (scale r-1)*k ≤ (n:ℝ))
    (hj : (scale r-1)*j ≤ (n:ℝ)) (hs : s < k) {f : ℝ}
    (hf : f * ((n-(k+s):ℕ):ℝ) ≤ ((r-1:ℕ):ℝ)*j) :
    (1-(s:ℝ)/k)/10 ≤ 1-3*f := by
  have kn := eleven hr hk
  have hn : k+s < n := by omega
  rw [Nat.cast_sub hn.le,Nat.cast_add] at hf
  let m := ((r-1 : ℕ):ℝ)
  have hm : 3 ≤ m := by unfold m;exact_mod_cast (show 3 ≤ r-1 by omega)
  have hL : 4*m ≤ scale r := by
    have h := scale_bound hr
    unfold width at h
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    unfold m;linarith
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let x := (s:ℝ)/k
  have x0 : 0 ≤ x := by unfold x; positivity
  have x1 : x ≤ 1 := (div_le_one kp).mpr (by exact_mod_cast hs.le)
  have xk : x*k = s := div_mul_cancel₀ _ kp.ne'
  have aux : (scale r-2-x)*j ≤ (n:ℝ)-(k+s) := by
    rcases le_total (j:ℝ) k with h|h
    · have := mul_le_mul_of_nonneg_left h (show 0 ≤ scale r-2-x by linarith)
      linarith
    · have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+x by linarith)
      linarith
  have aux' : (10-x)*m ≤ 3*(scale r-2-x) := by nlinarith
  have b : (10-x)*f ≤ 3 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n-(k+s) by
      exact sub_pos.mpr (by exact_mod_cast hn))
    linarith only [aux,mul_le_mul_of_nonneg_right aux' (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left hf (show 0 ≤ 10-x by linarith)]
  change (1-x)/10 ≤ 1-3*f
  apply le_of_mul_le_mul_right _ (show 0 < 10-x by linarith)
  nlinarith

private theorem cube_sum {α : Type} (T : Finset α) (f : α → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∑ i ∈ T, f i ^ 3 ≤ (∑ i ∈ T, f i)^3 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have h1 := h a
    have h2 := sum_nonneg (s := T) (fun i _ => h i)
    linarith only [ih,mul_nonneg (mul_nonneg h1 h2) (add_nonneg h1 h2)]

noncomputable def others (G : Fin r → Family n) (K : Fin r → ℕ) (i : Fin r) :=
  ∑ j ∈ univ.erase i, missing (G j) (K j)

theorem extra_layer (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hk : ∀ j, (scale r-1)*K j ≤ (n:ℝ))
    (hp : 0 < s) (hlt : s < K i) :
    (count (G i) (K i+s):ℝ) / bin n (K i+s) * ((1-(s:ℝ)/K i)/10) ≤ (others G K i)^3 := by
  let J := univ.erase i
  let L := layer (K i+s) (univ : Finset (Fin n))
  let g := fun j H => ind (G i) H * max (1-3*EMC.K (K j) univ (ind (G j)) H) 0
  have h11 j := eleven hr (hk j)
  have mn j := missing_nonneg (G j) (show K j ≤ n by have := h11 j;omega)
  have step (j : Fin r) : avg L (g j) ≤ missing (G j) (K j)^3 := by
    unfold missing
    rw [← layer_density]
    exact missing_cube (by rw [card_fin]; have := h11 i; have := h11 j;omega) _ _
  have he : (∑ j ∈ J, avg L (g j)) = avg L (fun H => ∑ j ∈ J, g j H) := by
    unfold avg
    rw [← sum_div,sum_comm]
  refine le_trans ?_ ((sum_le_sum (s := J) (fun j _ => step j)).trans
    (cube_sum J (fun j => missing (G j) (K j)) mn))
  unfold bin
  rw [← layer_density,he,← avg_mul_right]
  refine avg_mono fun H hh => ?_
  by_cases hH : H ∈ G i
  · have ch := (mem_powersetCard.mp hh).2
    obtain ⟨j,hj,hbad⟩ := no_fit hr hu hs hH (by omega)
    have cw : ((univ : Finset (Fin n)) \ H).card = n-(K i+s) := by
      rw [card_sdiff_of_subset (subset_univ _),card_fin,ch]
    have h1 := h11 i
    have h2 := h11 j
    have hf := density_loss (hs j) (by rw [cw];omega) (by rw [cw];omega) hbad
    rw [cw] at hf
    have nn (z) (_ : z ∈ J) : 0 ≤ g z H := by simp [g,ind,hH]
    refine le_trans ?_ (single_le_sum nn hj)
    unfold g
    rw [show ind (G i) H = 1 from if_pos hH,one_mul,one_mul]
    exact (local_loss hr (hk i) (hk j) hlt hf).trans (le_max_left _ _)
  simp [ind,hH,g]
end ThreeWise.General
