module

public import StarProof.LargeK.Prefix
public import StarProof.LargeK.Weights
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

open Finset
namespace StarProofLargeK
variable {n h : ℕ}

theorem geo_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (T : Finset ℕ) : ∑ j ∈ T, x^j ≤ 1/(1-x) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum T fun _ _ => by positivity

/-- the first `n - m` points -/
def start (n m : ℕ) : PointSet n := (suffix n m)ᶜ

theorem card_start {m : ℕ} (hm : m ≤ n) : (start n m).card = n - m := by
  rw [start, card_compl, Fintype.card_fin, card_suffix hm]

theorem walk {d t s : ℕ} {G : Fin h → Family n} (hr : ∀ i, Right (G i)) (hn : t + s ≤ n)
    (hc : UnionBound (n-(t+s)) G) (hd : ∀ i, ∀ Y ∈ G i, Y.card = d) {x g W : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hg : g = 1 - (1-x)*((d:ℝ)/n)) (hg0 : 0 ≤ g)
    (hth : g^h/x < 1) (hW : ∀ T : PointSet n, T.card = t → wt d x T ≤ W) :
    ((∏ i, (G i).card : ℕ) : ℝ) ≤ W^h * g^(h*s) * (1/(1 - g^h/x)) := by
  classical
  let P := powersetCard d (univ : PointSet n)
  let J : ℕ → PointSet n := fun e => start n (n-(t+s)-e)
  have hW0 : 0 ≤ W := (wt_nonneg hx.le _).trans (hW (start n (n-t)) (by
    rw [card_start (by omega)]; omega))
  have hJ (e : ℕ) (he : e ∈ range (n-(t+s)+1)) : wt d x (J e) ≤ g^(s+e) * W := by
    rw [mem_range] at he
    have h1 := wt_steps (d := d) hx.le hx1 (hg ▸ hg0) (I := start n (n-t)) (J := J e) (by
      unfold J start
      exact compl_subset_compl.mpr (suffix_mono (by omega)))
    rw [← hg, card_start (by omega), card_start (by omega),
      show n-(n-(t+s)-e)-(n-(n-t)) = s+e by omega] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (hW _ ?_) (by positivity))
    rw [card_start (by omega)]; omega
  have h1 : ∀ X ∈ Fintype.piFinset G,
      (1:ℝ) ≤ ∑ e ∈ range (n-(t+s)+1), (∏ i, x^(X i ∩ J e).card) / x^e := by
    intro X hX
    obtain ⟨m, hm, hs⟩ := prefix_of_right hr hc X (Fintype.mem_piFinset.mp hX)
    have h2 : (1:ℝ) ≤ (∏ i, x^(X i ∩ J (n-(t+s)-m)).card) / x^(n-(t+s)-m) := by
      rw [prod_pow_eq_pow_sum, one_le_div (by positivity)]
      refine pow_le_pow_of_le_one hx.le hx1 ?_
      have h3 : J (n-(t+s)-m) = (suffix n m)ᶜ := by
        unfold J start; congr 2; omega
      simp_rw [h3, ← sdiff_eq_inter_compl]
      omega
    exact h2.trans (single_le_sum (f := fun e => (∏ i, x^(X i ∩ J e).card) / x^e)
      (fun _ _ => by positivity) (mem_range.mpr (by omega)))
  calc ((∏ i, (G i).card : ℕ) : ℝ) = ∑ X ∈ Fintype.piFinset G, (1:ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset]
    _ ≤ ∑ X ∈ Fintype.piFinset G, ∑ e ∈ range (n-(t+s)+1), (∏ i, x^(X i ∩ J e).card) / x^e :=
        sum_le_sum h1
    _ ≤ ∑ X ∈ Fintype.piFinset (fun _ : Fin h => P),
          ∑ e ∈ range (n-(t+s)+1), (∏ i, x^(X i ∩ J e).card) / x^e :=
        sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ fun i Y hY =>
          mem_powersetCard.mpr ⟨subset_univ _, hd i Y hY⟩) fun _ _ _ =>
            sum_nonneg fun _ _ => by positivity
    _ = ∑ e ∈ range (n-(t+s)+1), (wt d x (J e))^h / x^e := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_div]
        congr 1
        have := prod_univ_sum (fun _ : Fin h => P) (fun _ Y => x^(Y ∩ J e).card)
        rw [← this, prod_const, card_univ, Fintype.card_fin]; rfl
    _ ≤ ∑ e ∈ range (n-(t+s)+1), W^h * g^(h*s) * (g^h/x)^e := by
        refine sum_le_sum fun e he => ?_
        calc _ ≤ (g^(s+e) * W)^h / x^e := by
              gcongr
              · exact wt_nonneg hx.le _
              · exact hJ e he
          _ = _ := by rw [mul_pow, ← pow_mul, div_pow, ← pow_mul]; ring
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geo_le (by positivity) hth _) (by positivity)

end StarProofLargeK
