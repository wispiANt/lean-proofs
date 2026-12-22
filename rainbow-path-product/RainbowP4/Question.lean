module

public import RainbowP4.Product
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The published question, in the paper's own terms.

Frankl, Győri, He, Lv, Salia, Tompkins, Varga and Zhu (arXiv:2204.07567v3, p. 10,
second open problem) take an independent set of size n(2k-1)/(4k-1) and 2k cliques
of size n/(4k-1), one per color, each joined to the independent set in its color.
They suggest that this may be asymptotically optimal among 2k graphs without a
rainbow path on four vertices. The objective in the preceding results is the
product of the numbers of edges.

* `maxEdgeProduct_tendsto` gives the limit of the maximum product over n^(2m).
* `question` shows that the suggested construction is optimal exactly for k ≥ 4. -/

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace RainbowP4

variable {m n : ℕ}

lemma proposed_eq (i : Fin m) :
    proposed m n i = joinGraph (clique m n i) (independent m n) := by
  ext u v
  simp only [proposed, SimpleGraph.fromRel_adj, joinGraph]
  tauto

lemma clique_disjoint (i : Fin m) : ∀ u ∈ clique m n i, u ∉ independent m n := by
  intro u hu ht
  have h := (mem_filter.mp hu).2.2
  have h' := (mem_filter.mp ht).2
  have := Nat.mul_le_mul_right (n/(2*m-1)) (show i.val+1 ≤ m from i.isLt)
  omega

lemma clique_unique {i j : Fin m} {u : Fin n} (hi : u ∈ clique m n i)
    (hj : u ∈ clique m n j) : i = j := by
  have aux {a b : Fin m} (ha : u ∈ clique m n a) (hb : u ∈ clique m n b) : b.val ≤ a.val := by
    by_contra! h
    have h1 := (mem_filter.mp ha).2.2
    have h2 := (mem_filter.mp hb).2.1
    have := Nat.mul_le_mul_right (n/(2*m-1)) (show a.val+1 ≤ b.val from h)
    omega
  exact Fin.ext (le_antisymm (aux hj hi) (aux hi hj))

/-- The suggested construction never has a rainbow path on four vertices. -/
theorem proposed_free (m n : ℕ) : Free (proposed m n) := by
  intro i j k ij jk _ a b c d e f g _ _ _
  rw [proposed_eq] at e f g
  have left (hb : b ∈ clique m n j) : False := by
    have := clique_disjoint j b hb
    rcases e.2 with h|h|h
    · exact ij (clique_unique h.2 hb)
    · exact this h.2
    · exact ij (clique_unique h.2 hb)
  have right (hc : c ∈ clique m n j) : False := by
    have := clique_disjoint j c hc
    rcases g.2 with h|h|h
    · exact jk (clique_unique hc h.1)
    · exact jk (clique_unique hc h.1)
    · exact this h.1
  rcases f.2 with h|h|h
  · exact left h.1
  · exact left h.1
  · exact right h.2

lemma clique_card (i : Fin m) : (clique m n i).card = n/(2*m-1) := by
  have hi := i.isLt
  have fit : (i.val+1) * (n/(2*m-1)) ≤ n :=
    (Nat.mul_le_mul_right _ (show i.val+1 ≤ 2*m-1 by omega)).trans (Nat.mul_div_le n _)
  have bound : ∀ a ∈ Ico (i.val * (n/(2*m-1))) ((i.val+1) * (n/(2*m-1))), a < n :=
    fun _ ha => lt_of_lt_of_le (mem_Ico.mp ha).2 fit
  rw [show clique m n i = (Ico _ _).attachFin bound by
    ext; simp [clique, mem_attachFin], card_attachFin, Nat.card_Ico, add_mul, one_mul,
    Nat.add_sub_cancel_left]

lemma independent_card (m n : ℕ) :
    (independent m n).card = n - m * (n/(2*m-1)) := by
  have bound : ∀ a ∈ Ico (m * (n/(2*m-1))) n, a < n := fun _ ha => (mem_Ico.mp ha).2
  rw [show independent m n = (Ico _ _).attachFin bound by
    ext; simp [independent, mem_attachFin], card_attachFin, Nat.card_Ico]

/-- Each color of the suggested construction has limiting density 1/(2m-1). -/
theorem proposed_tendsto (hm : 1 ≤ m) (i : Fin m) :
    Tendsto (fun n => density (proposed m n i)) atTop (𝓝 (1 / (2*(m : ℝ)-1))) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have l0 : (0 : ℝ) < 2*(m : ℝ)-1 := by linarith
  have inv : Tendsto (fun n : ℕ => (1 : ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have part : Tendsto (fun n : ℕ => (↑(n/(2*m-1)) : ℝ)/n) atTop (𝓝 (1 / (2*(m : ℝ)-1))) := by
    have low : Tendsto (fun n : ℕ => 1 / (2*(m : ℝ)-1) - (1 : ℝ)/n) atTop
        (𝓝 (1 / (2*(m : ℝ)-1))) := by simpa using inv.const_sub (1 / (2*(m : ℝ)-1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n hn <;>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    · have h : (n : ℝ) ≤ (2*(m : ℝ)-1) * ↑(n/(2*m-1)) + (2*(m : ℝ)-1) := by
        have h1 := Nat.mod_add_div n (2*m-1)
        have h2 := Nat.mod_lt n (show 0 < 2*m-1 by omega)
        have h3 : (n : ℝ) ≤ ↑(2*m-1) * ↑(n/(2*m-1)) + ↑(2*m-1) := by
          exact_mod_cast (show n ≤ (2*m-1) * (n/(2*m-1)) + (2*m-1) by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h3
      rw [div_sub_div _ _ l0.ne' hn'.ne', div_le_div_iff₀ (by positivity) hn']
      nlinarith [mul_le_mul_of_nonneg_left h hn'.le]
    · have h : (2*(m : ℝ)-1) * ↑(n/(2*m-1)) ≤ n := by
        have h3 : (↑(2*m-1) : ℝ) * ↑(n/(2*m-1)) ≤ n := by exact_mod_cast Nat.mul_div_le n (2*m-1)
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h3
      rw [div_le_div_iff₀ hn' l0]
      linarith
  have whole := ((part.pow 2).add ((part.const_mul 2).mul ((part.const_mul (m : ℝ)).const_sub 1))).sub
    (part.mul inv)
  have eq : (1 / (2*(m : ℝ)-1))^2 + 2 * (1 / (2*(m : ℝ)-1)) * (1 - m * (1 / (2*(m : ℝ)-1))) -
      1 / (2*(m : ℝ)-1) * 0 = 1 / (2*(m : ℝ)-1) := by
    field_simp
    ring
  rw [eq] at whole
  refine whole.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have fit : m * (n/(2*m-1)) ≤ n :=
    (Nat.mul_le_mul_right _ (show m ≤ 2*m-1 by omega)).trans (Nat.mul_div_le n _)
  unfold density
  rw [proposed_eq, join_count (clique_disjoint i), clique_card, independent_card,
    Nat.cast_sub fit, Nat.cast_mul]
  field_simp

lemma edgeProduct_eq (hn : 0 < n) (G : Fin m → SimpleGraph (Fin n)) :
    (edgeProduct G : ℝ) / ((n : ℝ)^2)^m = (∏ i, density (G i)) / 2^m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq (i) : density (G i) = 2 / (n : ℝ)^2 * ((G i).edgeFinset.card : ℝ) := by
    unfold density; ring
  simp_rw [eq]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, edgeProduct, Nat.cast_prod,
    div_pow]
  field_simp

lemma maxEdgeProduct_eq {G : Fin m → SimpleGraph (Fin n)} (hn : 0 < n) (hG : Free G)
    (max : ∀ H : Fin m → SimpleGraph (Fin n), Free H →
      ∏ i, density (H i) ≤ ∏ i, density (G i)) : maxEdgeProduct m n = edgeProduct G := by
  apply le_antisymm
  · apply Finset.sup_le
    intro H hH
    have h := div_le_div_of_nonneg_right (max H (mem_filter.mp hH).2)
      (by positivity : (0 : ℝ) ≤ 2^m)
    rw [← edgeProduct_eq hn, ← edgeProduct_eq hn] at h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp h
  · exact le_sup (f := edgeProduct) (mem_filter.mpr ⟨mem_univ _, hG⟩)

/-- The sharp limit for every even m ≥ 2 and every m ≥ 7. -/
theorem maxEdgeProduct_tendsto (range : (Even m ∧ 2 ≤ m) ∨ 7 ≤ m) :
    Tendsto (fun n => (maxEdgeProduct m n : ℝ) / ((n : ℝ)^2)^m) atTop
      (𝓝 ((limitDensity m / 2)^m)) := by
  have err : Tendsto (fun n : ℕ => (4 : ℝ)*m/n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have finite (n : ℕ) (hn : 0 < n) : ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin m → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - limitDensity m ^ m| ≤ (4 : ℝ)*m/n := by
    by_cases h7 : m = 7
    · subst h7
      have h := seven hn
      rw [show limitDensity 7 = 1/13 by norm_num [limitDensity]]
      simpa only [Nat.cast_ofNat] using h
    have hr : rate m = limitDensity m := by
      unfold limitDensity
      split_ifs with h
      · exact rate_small (by omega) (by omega)
      · exact rate_large (by omega)
    rw [← hr]
    exact product_theorem (by omega) hn (by
      rcases range with h|h
      · exact .inl h.1
      · exact .inr (by omega))
  rw [div_pow]
  have key : Tendsto (fun n => (maxEdgeProduct m n : ℝ) / ((n : ℝ)^2)^m * 2^m) atTop
      (𝓝 (limitDensity m ^ m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨G,hG,hmax,hd⟩ := finite n hn
    rw [maxEdgeProduct_eq hn hG hmax, edgeProduct_eq hn, div_mul_cancel₀ _ (by positivity)]
    rw [Real.dist_eq]
    exact hd
  refine (key.div_const (2^m)).congr fun n => ?_
  rw [mul_div_cancel_right₀ _ (by positivity)]

/-- The suggested construction for 2k colors is asymptotically optimal exactly when k ≥ 4. -/
theorem question {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => (edgeProduct (proposed (2*k) n) : ℝ) / maxEdgeProduct (2*k) n) atTop (𝓝 1)
      ↔ 4 ≤ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have top := maxEdgeProduct_tendsto (m := 2*k) (.inl ⟨even_two_mul k, by omega⟩)
  have dpos : 0 < limitDensity (2*k) := by
    unfold limitDensity
    push_cast
    split_ifs
    · positivity
    · exact one_div_pos.mpr (by linarith)
  have cpos : 0 < 1 / (2*(↑(2*k) : ℝ)-1) := by
    push_cast; exact one_div_pos.mpr (by linarith)
  have bottom : Tendsto (fun n => (edgeProduct (proposed (2*k) n) : ℝ) / ((n : ℝ)^2)^(2*k)) atTop
      (𝓝 ((1 / (2*(↑(2*k) : ℝ)-1) / 2)^(2*k))) := by
    have h := (tendsto_finsetProd (univ : Finset (Fin (2*k)))
      fun i _ => proposed_tendsto (by omega) i).div_const (2^(2*k))
    rw [prod_const, card_univ, Fintype.card_fin, ← div_pow] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (edgeProduct_eq hn _).symm
  have ratio := bottom.div top (pow_pos (half_pos dpos) _).ne'
  have ratio' : Tendsto (fun n => (edgeProduct (proposed (2*k) n) : ℝ) / maxEdgeProduct (2*k) n)
      atTop (𝓝 ((1 / (2*(↑(2*k) : ℝ)-1) / 2)^(2*k) / (limitDensity (2*k) / 2)^(2*k))) := by
    refine ratio.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact div_div_div_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ hn')) _ _
  constructor
  · intro h
    have e := tendsto_nhds_unique h ratio'
    rw [eq_div_iff (by positivity), one_mul] at e
    have e' := (pow_left_inj₀ (by positivity) (by positivity) (by omega)).mp e
    by_contra hk4
    rw [limitDensity, ite_eq_left (show 2*k ≤ 6 by omega)] at e'
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num at e'
  · intro h
    have e : limitDensity (2*k) = 1 / (2*(↑(2*k) : ℝ)-1) := by
      rw [limitDensity, ite_eq_right (show ¬2*k ≤ 6 by omega)]
    rw [e, div_self (by positivity)] at ratio'
    exact ratio'

end RainbowP4
