module

public import EF.Charge

@[expose] public section

/-! Summing the deficits. Layer decomposition adapted from ThreeWise.Comparison. -/
open Finset EMC
namespace ThreeWise.General
variable {n r k : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}

private theorem top (hk : 11*k ≤ n) : (9/10:ℝ)*(S n k) ≤ bin n k := by
  induction k with
  | zero => simp [S,bin];norm_num
  | succ k ih =>
    have h1 := downward (show k+1 < n by omega) (show 1 ≤ k+1 by omega)
    rw [Nat.add_sub_cancel,pow_one] at h1
    have hq : odds n (k+1) ≤ 1/10 := by
      have hh : 11*((k:ℝ)+1) ≤ n := by exact_mod_cast hk
      unfold odds
      rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hq (bin_pos (show k+1 ≤ n by omega)).le
    have eq : (S n (k+1):ℝ) = (S n k:ℝ) + bin n (k+1) := by
      unfold S bin
      rw [sum_range_succ,Nat.cast_add]
    linarith only [eq,h1,h2,ih (by omega)]

private theorem size_loss (E : Family n) (hk : 11*k ≤ n) :
    (E.card:ℝ) ≤ (S n k:ℝ) - 9/10 * S n k * missing E k +
      ∑ i ∈ range n, (count E (k+(i+1)):ℝ) := by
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
  linarith only [h1,mul_le_mul_of_nonneg_right (top hk) (missing_nonneg E (show k ≤ n by omega))]

private theorem means {α : Type} (T : Finset α) (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hp : 1 ≤ ∏ i ∈ T, f i) : (T.card:ℝ) ≤ ∑ i ∈ T, f i := by
  classical
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    by_cases all : ∀ i ∈ T, 1 ≤ f i
    · simpa using sum_le_sum all
    push Not at all
    obtain ⟨i,hi,hi'⟩ := all
    have ex : ∃ j ∈ T, 1 ≤ f j := by
      by_contra! hn
      have hpos (k) (hk : k ∈ T) : 0 < f k :=
        lt_of_le_of_ne (hf k) (Ne.symm (prod_ne_zero_iff.mp ((by norm_num : (0:ℝ) < 1).trans_le hp).ne' k hk))
      have hlt := prod_lt_prod_of_nonempty₀ hpos hn ⟨i,hi⟩
      simp at hlt
      linarith
    obtain ⟨j,hj,hj'⟩ := ex
    have hji : j ≠ i := by rintro rfl; linarith
    let g := Function.update f j (f i*f j)
    have gj : g j = f i*f j := Function.update_self ..
    have gn (k) : 0 ≤ g k := by
      by_cases e : k = j
      · subst k;rw [gj];exact mul_nonneg (hf _) (hf _)
      simpa [g,e] using hf k
    have hmem := mem_erase.mpr ⟨hji,hj⟩
    have off (k) (hk : k ∈ (T.erase i).erase j) : g k = f k :=
      Function.update_of_ne (mem_erase.mp hk).1 _ _
    have hp' : 1 ≤ ∏ k ∈ T.erase i, g k := by
      rw [← mul_prod_erase _ g hmem,gj,prod_congr rfl off,mul_assoc,
        mul_prod_erase _ f hmem,mul_prod_erase _ f hi]
      exact hp
    have hh := ih _ (erase_ssubset hi) g gn hp'
    rw [← add_sum_erase _ g hmem,gj,sum_congr rfl off] at hh
    rw [← add_sum_erase _ f hi,← add_sum_erase _ f hmem,← card_erase_add_one hi,
      Nat.cast_add,Nat.cast_one]
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hi'.le) (sub_nonneg.mpr hj')]

theorem no_deficit (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hK : ∀ j, (scale r-1)*K j ≤ (n:ℝ))
    (ref : ∀ i, Reflection (G i) (K i)) (hp : (∏ i, S n (K i)) ≤ ∏ i, (G i).card) :
    ∀ i, missing (G i) (K i) = 0 := by
  let f := fun i => relative (G i) (K i)
  let d := fun i => missing (G i) (K i)
  let D := ∑ i, d i
  have prod : 1 ≤ ∏ i, f i := by
    unfold f relative
    rw [prod_div_distrib,le_div_iff₀ (prod_pos fun i _ => S_pos _ _),one_mul]
    exact_mod_cast hp
  have lower := means univ f (fun i => relative_nn _ _) prod
  rw [card_univ,Fintype.card_fin] at lower
  have le (i) (_ : i ∈ univ) : f i ≤ 1 - 9/10*d i + coeff r*(D-d i) := by
    have eq : D - d i = others G K i := by
      unfold D
      rw [← add_sum_erase _ d (mem_univ i),add_sub_cancel_left]
      rfl
    rw [eq]
    unfold f d relative
    rw [div_le_iff₀ (S_pos _ _)]
    linarith only [size_loss (G i) (eleven hr (hK i)),charge hr hu hs hK (ref i) n]
  have hh := lower.trans (sum_le_sum le)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  have dn (i) : 0 ≤ d i := missing_nonneg _ (by have := eleven hr (hK i);omega)
  have nonpos : D ≤ 0 := by
    by_contra! pos
    unfold D at *
    linarith only [hh,mul_lt_mul_of_pos_right (coeff_lt hr) pos]
  exact fun i => le_antisymm ((single_le_sum (f := d) (fun j _ => dn j) (mem_univ i)).trans nonpos) (dn i)

theorem covered_by_balls (hr : 4 ≤ r) (hu : EF.UnionBound (∑ j, K j) G)
    (hs : ∀ j, EF.Right (G j)) (hK : ∀ j, (scale r-1)*K j ≤ (n:ℝ))
    (ref : ∀ i, Reflection (G i) (K i)) (hp : (∏ i, S n (K i)) ≤ ∏ i, (G i).card) :
    ∀ i, G i ⊆ ball univ (K i) := by
  have he := no_deficit hr hu hs hK ref hp
  intro i X hx
  rw [mem_ball,inter_univ]
  by_contra! ht
  let s := X.card - K i - 1
  have hi : X.card = K i+(s+1) := by unfold s;omega
  have h1 : 0 < count (G i) (K i+(s+1)) := card_pos.mpr
    ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,hx⟩⟩
  have h2 := charge hr hu hs hK (ref i) (s+1)
  simp only [others,he,sum_const_zero,mul_zero,zero_mul] at h2
  exact (not_lt.mpr h2) (sum_pos' (fun _ _ => by positivity) ⟨s,by simp,by exact_mod_cast h1⟩)
end ThreeWise.General
