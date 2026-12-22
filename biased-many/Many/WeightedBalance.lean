module

-- Adapted from EF.WeightedBalance (Apache-2.0). Local dependencies, only biased interfaces.
public import Many.Models

@[expose] public section

noncomputable section
open Finset
namespace EF.Weighted
variable {r m a b n t l : ℕ} {q : ℝ}

theorem z_strict (hq : 0 < q) (ha : a < m) : z q m a < z q m (a+1) := by
  have hm : 0 < m := by omega
  have nn : (0:ℝ) < m := by exact_mod_cast hm
  have h := z_bound hq hm a
  have hc : (0:ℝ) < m.choose (a+1) := by exact_mod_cast Nat.choose_pos ha
  have hS := S_pos hq m a
  have add : moment q m (a+1) 1 = moment q m a 1 + m.choose (a+1)*q^(a+1)*((a:ℝ)+1) := by
    unfold moment
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,pow_one]
  have he : z q m a * (m*S q m a:ℝ) = moment q m a 1 := div_mul_cancel₀ _ (by positivity)
  unfold z at ⊢
  rw [lt_div_iff₀ (mul_pos nn (S_pos hq _ _)),add,S_succ]
  change z q m a * _ < _
  linarith only [he,mul_lt_mul_of_pos_right (h.trans_lt (show (a:ℝ) < a+1 by linarith))
    (show (0:ℝ) < m.choose (a+1)*q^(a+1) by positivity)]

theorem balance_pair (hq : 0 < q) (hab : a+1 < b) (hb : b ≤ m) :
    S q m a * S q m b < S q m (a+1) * S q m (b-1) := by
  obtain _|b := b
  · omega
  rw [Nat.add_sub_cancel]
  have hm : 0 < m := by omega
  have h1 := (z_strict hq (show a < m by omega)).trans_le
    (z_mono hq hm (show a+1 ≤ b by omega))
  have h2 := z_mono hq hm (show a+1 ≤ b+1 by omega)
  have hp : 0 < z q m (a+1) :=
    (z_nonneg hq m a).trans_lt (z_strict hq (by omega))
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ ≤ z q m (b+1)*(S q m a*S q m (b+1)) :=
      mul_le_mul_of_nonneg_right h2 (mul_pos (S_pos hq _ _) (S_pos hq _ _)).le
    _ < _ := by
      rw [mul_left_comm,z_identity hq hm,← mul_assoc (z q m (a+1)),z_identity hq hm]
      linarith only [mul_lt_mul_of_pos_right h1
        (mul_pos hq (mul_pos (S_pos hq m a) (S_pos hq m b)))]

private theorem two_out {R : Type} [CommMonoid R] (f : Fin r → R)
    {i j : Fin r} (hne : i ≠ j) :
    (∏ k, f k) = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [mul_assoc,mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ _)]

private theorem sum_two (f : Fin r → ℕ) {i j : Fin r} (hne : i ≠ j) :
    (∑ k, f k) = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem improve_caps (hq : 0 < q) (a : Fin r → ℕ) (hm : ∑ i, a i ≤ m)
    (h : ¬ Balanced (∑ i, a i) a) :
    ∃ b : Fin r → ℕ, (∑ i, b i) = ∑ i, a i ∧
      (∑ i, b i * b i) < (∑ i, a i * a i) ∧
      (∏ i, S q m (a i)) < ∏ i, S q m (b i) := by
  simp only [Balanced,true_and,not_forall,not_le] at h
  obtain ⟨j,i,hij⟩ := h
  have hn : i ≠ j := by rintro rfl; omega
  let b := Function.update (Function.update a i (a i+1)) j (a j-1)
  have bi : b i = a i+1 := by simp [b,hn]
  have bj : b j = a j-1 := by simp [b]
  have rest (k) (hk : k ∈ (univ.erase i).erase j) : b k = a k := by
    simp only [mem_erase] at hk
    simp [b,hk.1,hk.2.1]
  refine ⟨b,?_,?_,?_⟩
  · rw [sum_two b hn,sum_two a hn,bi,bj,sum_congr rfl rest]
    exact congrArg (fun z => z + ((univ.erase i).erase j).sum a) (by omega)
  · rw [sum_two (fun k => b k * b k) hn,sum_two (fun k => a k * a k) hn,bi,bj,
      sum_congr rfl (fun k hk => congrArg (fun x => x*x) (rest k hk))]
    have e : a j * a j = (a j-1+1)*(a j-1+1) := by rw [Nat.sub_add_cancel (by omega)]
    rw [e]
    simp only [add_mul,mul_add,one_mul,mul_one]
    omega
  · rw [two_out (fun k => S q m (a k)) hn,two_out (fun k => S q m (b k)) hn,bi,bj,
      prod_congr rfl (fun k hk => congrArg (S q m) (rest k hk))]
    rw [sum_two a hn] at hm
    apply mul_lt_mul_of_pos_right (balance_pair hq hij (by omega))
    exact prod_pos fun _ _ => S_pos hq _ _

theorem balanced_domination (hq : 0 < q) (hr : 0 < r) (a : Fin r → ℕ) (hm : ∑ i, a i ≤ m) :
    ∃ b : Fin r → ℕ, Balanced (∑ i, a i) b ∧
      (∏ i, S q m (a i)) ≤ (∏ i, S q m (b i)) ∧
      ((∏ i, S q m (a i)) = (∏ i, S q m (b i)) → Balanced (∑ i, a i) a) := by
  by_cases h : Balanced (∑ i, a i) a
  · exact ⟨a,h,le_rfl,fun _ => h⟩
  obtain ⟨b,hs,hd,hlt⟩ := improve_caps hq a hm h
  obtain ⟨c,hc,hbc,_⟩ := balanced_domination hq hr b (hs.trans_le hm)
  rw [hs] at hc
  exact ⟨c,hc,(hlt.trans_le hbc).le,fun he => False.elim ((hlt.trans_le hbc).ne he)⟩
termination_by ∑ i, a i * a i



abbrev M (q : ℝ) (r n t : ℕ) := best (n-t) (score q r n t)

theorem balance_score (hq : 0 < q) (hr : 0 < r) (hl : l ≤ n-t) (a : Fin r → ℕ)
    (hs : (∑ i, a i) = n-t-l) :
    (∏ i, (1+q)^l * S q (n-l) (a i)) ≤ M q r n t ∧
    ((∏ i, (1+q)^l * S q (n-l) (a i)) = M q r n t →
      Balanced (n-t-l) a ∧ score q r n t l = M q r n t) := by
  obtain ⟨b,hb,hle,he⟩ := balanced_domination hq hr a (show ∑ i, a i ≤ n-l by omega)
  rw [hs] at hb he
  have hval : (1+q)^(l*r) * (∏ i, S q (n-l) (b i)) = score q r n t l := by
    rw [hb.prod hr (S q (n-l)), ← mul_assoc,Nat.mul_comm l r]
    rfl
  have hbnd : score q r n t l ≤ M q r n t :=
    below hl
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
  have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1+q)^(l*r))
  refine ⟨h1.trans (hval.trans_le hbnd), fun eq => ?_⟩
  have h2 := le_antisymm h1 (hval.trans_le (hbnd.trans eq.ge))
  exact ⟨he (mul_left_cancel₀ (by positivity : (1+q)^(l*r) ≠ 0) h2),
    hval.symm.trans (h2.symm.trans eq)⟩

end EF.Weighted
