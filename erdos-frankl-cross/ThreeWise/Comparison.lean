module

public import ThreeWise.Charge

@[expose] public section

open Finset EMC
noncomputable section
namespace ThreeWise
variable {n k j b : ℕ}

theorem size_layers (E : Family n) (h : n ≤ k) :
    E.card = ∑ i ∈ range (k+1), count E i := by
  let L := fun i => layer i univ ∩ E
  have eq : E = (range (k+1)).biUnion L := by
    ext X
    rw [mem_biUnion]
    refine ⟨fun hx => ⟨X.card,mem_range.mpr (by have := card_finset_fin_le X; omega),
      mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hx⟩⟩,
      fun ⟨_,_,hi⟩ => (mem_inter.mp hi).2⟩
  conv_lhs => rw [eq]
  exact card_biUnion (fun i _ j _ hij => disjoint_left.mpr fun X hi hj =>
    hij ((mem_powersetCard.mp (mem_inter.mp hi).1).2.symm.trans
      (mem_powersetCard.mp (mem_inter.mp hj).1).2))

private theorem top_weight (hk : 5*k ≤ n) : (3/4:ℝ)*(S n k) ≤ bin n k := by
  induction k with
  | zero => simp [S,bin]; norm_num
  | succ k ih =>
    have h1 := downward (show k+1 < n by omega) (show 1 ≤ k+1 by omega)
    rw [Nat.add_sub_cancel,pow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left (odds_le hk (by omega)) (bin_pos (show k+1 ≤ n by omega)).le
    have eq : (S n (k+1):ℝ) = (S n k:ℝ) + bin n (k+1) := by
      unfold S bin
      rw [sum_range_succ,Nat.cast_add]
    linarith only [eq,h1,h2,ih (by omega)]

private theorem S_pos (n k : ℕ) : 0 < (S n k:ℝ) := by
  have : 0 < S n k := sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩
  positivity

def relative (E : Family n) (k : ℕ) : ℝ := (E.card:ℝ) / S n k

theorem compare_size (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) (hr : Reflection E k) :
    relative E k ≤ 1 - 3/4 * missing E k + 10/27 * (missing F j + missing G b) := by
  have h0 := bin_pos (show k ≤ n by omega)
  have h1 : (E.card:ℝ) ≤ (S n k:ℝ) - bin n k * missing E k +
      ∑ i ∈ range n, (count E (k+(i+1)):ℝ) := by
    have eq : bin n k * missing E k = bin n k - count E k := by
      change bin n k * (1 - (count E k:ℝ)/bin n k) = _
      rw [mul_sub,mul_one,mul_div_cancel₀ _ h0.ne']
    have hlow : ∑ i ∈ range k, count E i ≤ ∑ i ∈ range k, n.choose i := by
      apply sum_le_sum
      intro i _
      have := card_le_card (show layer i univ ∩ E ⊆ layer i univ from inter_subset_left)
      rwa [card_powersetCard,card_fin] at this
    have hs := size_layers E (show n ≤ k+n by omega)
    rw [show k+n+1 = k+1+n by omega,sum_range_add,sum_range_succ] at hs
    rw [eq,hs]
    unfold S bin
    rw [sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_sum,add_assoc,add_comm 1]
    have hh : (∑ i ∈ range k, (count E i : ℝ)) ≤ ∑ i ∈ range k, (n.choose i:ℝ) := by
      exact_mod_cast hlow
    linarith only [hh]
  unfold relative
  rw [div_le_iff₀ (S_pos n k)]
  linarith only [h1,charge E F G hc hk hj hb hr n,
    mul_le_mul_of_nonneg_right (top_weight hk) (missing_nonneg E (show k ≤ n by omega))]

private theorem three_means {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 1 ≤ x*y*z) (hs : x+y+z ≤ 3) : x = 1 ∧ y = 1 ∧ z = 1 := by
  have h1 : 4 ≤ (x+y)^2*z := by linarith only [hp,mul_nonneg (sq_nonneg (x-y)) hz]
  have h2 : (x+y)^2*z ≤ (3-z)^2*z :=
    mul_le_mul_of_nonneg_right (by nlinarith) hz
  have h3 : (z-1)^2*(4-z) ≤ 0 := by linarith only [h1,h2]
  have he : z = 1 := by
    by_contra hn
    exact (not_lt.mpr h3) (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (by linarith))
  subst z
  have : (x-y)^2 ≤ 0 := by nlinarith
  have he : x = y := by nlinarith
  subst x
  exact ⟨by nlinarith,by nlinarith,rfl⟩

private theorem full_ball (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) (hr : Reflection E k)
    (hs : relative E k = 1) (hf : missing F j = 0) (hg : missing G b = 0) :
    E = ball univ k := by
  apply eq_of_subset_of_card_le
  · intro X hx
    rw [mem_ball,inter_univ]
    by_contra! ht
    let i := X.card - k - 1
    have hi : X.card = k+(i+1) := by unfold i; omega
    have h1 : 0 < count E (k+(i+1)) := card_pos.mpr
      ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,hx⟩⟩
    have h2 := charge E F G hc hk hj hb hr (i+1)
    rw [hf,hg,add_zero,mul_zero,zero_mul] at h2
    exact (not_lt.mpr h2) (sum_pos' (fun _ _ => by positivity)
      ⟨i,by simp,by exact_mod_cast h1⟩)
  · rw [card_ball,card_fin,Nat.sub_self,pow_zero,one_mul]
    unfold relative at hs
    rw [div_eq_iff (S_pos n k).ne',one_mul] at hs
    exact_mod_cast hs.ge

/-- Section 5 conclusion. Any triple with the witness budget, reflected
counts and at least the product of the corresponding balls is that triple of balls. -/
theorem reflection_rigidity (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n)
    (hr : Reflection E k) (hf : Reflection F j) (hg : Reflection G b)
    (hp : S n k * S n j * S n b ≤ E.card * F.card * G.card) :
    E = ball univ k ∧ F = ball univ j ∧ G = ball univ b := by
  have hc' : Cross (j+b+k) F G E := by
    intro X hx Y hy Z hz
    simpa [union_assoc,union_comm,union_left_comm,add_assoc,add_comm,add_left_comm]
      using hc Z hz X hx Y hy
  have hc'' : Cross (b+k+j) G E F := by
    intro X hx Y hy Z hz
    simpa [union_assoc,union_comm,union_left_comm,add_assoc,add_comm,add_left_comm]
      using hc Y hy Z hz X hx
  have he := compare_size E F G hc hk hj hb hr
  have h1 := compare_size F G E hc' hj hb hk hf
  have h2 := compare_size G E F hc'' hb hk hj hg
  have d₁ := missing_nonneg E (show k ≤ n by omega)
  have d₂ := missing_nonneg F (show j ≤ n by omega)
  have d₃ := missing_nonneg G (show b ≤ n by omega)
  have pp : 1 ≤ relative E k * relative F j * relative G b := by
    unfold relative
    rw [div_mul_div_comm,div_mul_div_comm,
      le_div_iff₀ (mul_pos (mul_pos (S_pos _ _) (S_pos _ _)) (S_pos _ _)),one_mul]
    exact_mod_cast hp
  obtain ⟨e,f,g⟩ := three_means (by unfold relative; positivity)
    (by unfold relative; positivity) (by unfold relative; positivity) pp (by linarith)
  have d : missing E k + missing F j + missing G b ≤ 0 := by linarith
  exact ⟨full_ball E F G hc hk hj hb hr e (by linarith) (by linarith),
    full_ball F G E hc' hj hb hk hf f (by linarith) (by linarith),
    full_ball G E F hc'' hb hk hj hg g (by linarith) (by linarith)⟩

end ThreeWise
