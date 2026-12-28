module

public import FixedProof.LargeT.First
public import FixedProof.Corner.CubeNear

@[expose] public section

/-! Proposition 19, part (a): the accepted share at rank `K + (r-1) l + 1` is quadratically small in the missing shares at
rank `K - l`. Adapted from `LargeT.Colour` (`no_witness`) and `LargeT.First` (`good_prob`, `step1`): different rows, `l > 0`,
and shares that differ from `1/r` by about `h` only. -/
open Finset
namespace Corner.Cube
open LargeT Near
variable {r n t d m K : ℕ}

/-- compatible sets of all classes have no witness: their union is too large -/
theorem no_witness {l : ℕ} (hl : l ≤ K) (hm : m = t + r * K) (hmn : m ≤ n) (χ : Fin n → Fin r) (i₀ : Fin r)
    {A : Fin r → Finset ℕ} (h0 : A i₀ ∈ comp n d m (K + ((r - 1) * l + 1)) (cl χ i₀))
    (hA : ∀ i, i ≠ i₀ → A i ∈ comp n d m (K - l) (cl χ i)) {j : ℕ} (hj : j ≤ n) : ¬ ∑ i, sz j (A i) + t ≤ j := by
  have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i₀.elim0
  have hin : ∀ i, A i ∩ range m ⊆ cl χ i ∩ range m ∧ cl χ i ∩ Ico m n ⊆ A i ∩ Ico m n := fun i => by
    by_cases h : i = i₀
    · subst h; exact (mem_comp.mp h0).2
    · exact (mem_comp.mp (hA i h)).2
  have hsum : ∑ i, sz m (A i) = r * K + 1 := by
    rw [← add_sum_erase univ _ (mem_univ i₀), (mem_layer.mp (mem_comp.mp h0).1).2,
      sum_congr rfl (g := fun _ => K - l) (fun i hi => (mem_layer.mp (mem_comp.mp (hA i (ne_of_mem_erase hi))).1).2),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, K = k + l := ⟨K - l, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
  rcases Nat.le_total j m with h | h
  · have h1 : ∑ i, sz m (A i) = ∑ i, sz j (A i) + ∑ i, (A i ∩ Ico j m).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sz_add h _
    have h2 : ∑ i, (A i ∩ Ico j m).card ≤ m - j := by
      rw [← Nat.card_Ico, ← cl_count χ (W := Ico j m) fun x hx => mem_range.mpr (by have := (mem_Ico.mp hx).2; omega)]
      refine sum_le_sum fun i _ => card_le_card fun x hx => ?_
      obtain ⟨h3, h4⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_inter.mp ((hin i).1 (mem_inter.mpr ⟨h3, mem_range.mpr (mem_Ico.mp h4).2⟩))).1, h4⟩
    omega
  · have h1 : ∑ i, sz j (A i) = ∑ i, sz m (A i) + ∑ i, (A i ∩ Ico m j).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sz_add h _
    have h2 : j - m ≤ ∑ i, (A i ∩ Ico m j).card := by
      rw [← Nat.card_Ico, ← cl_count χ (W := Ico m j) fun x hx => mem_range.mpr (by have := (mem_Ico.mp hx).2; omega)]
      refine sum_le_sum fun i _ => card_le_card fun x hx => ?_
      obtain ⟨h3, h4⟩ := mem_inter.mp hx
      have h5 := mem_Ico.mp h4
      exact mem_inter.mpr ⟨(mem_inter.mp ((hin i).2 (mem_inter.mpr ⟨h3, mem_Ico.mpr ⟨h5.1, by omega⟩⟩))).1, h4⟩
    omega

theorem good_prob {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 256 * r ≤ A)
    {l : ℕ} (hl : l * h ≤ 1) :
    1 / 2 ≤ Ex r n (fun χ => if Good d m (K + (r - 1) * l) χ then (1:ℝ) else 0) := by
  obtain ⟨r3, hr, -, h3, x0, y0, x1, y1, q0, q3, x2, y2⟩ := P.basic he
  obtain ⟨m0, hmm, -, -, ht⟩ := P.sizes he (by linarith)
  have h0 := P.h0
  have mn := P.mn
  have r0 : (0:ℝ) < r := by linarith
  have cN : (((Ico m n).card : ℕ) : ℝ) = n - m := by rw [Nat.card_Ico, Nat.cast_sub mn.le]
  have cM : (((range m).card : ℕ) : ℝ) = m := by rw [card_range]
  have mm := P.mm
  have a1 := P.a1
  -- the shift by `(r-1) l` is small
  have il : (r - 1 : ℝ) * l ≤ h * m / 256 := by
    have h4 : (l:ℝ) ≤ 1 / h := (le_div_iff₀ h0).mpr hl
    have h5 : (r:ℝ) / h ≤ h * m / 256 := by
      rw [div_le_div_iff₀ h0 (by norm_num)]; linarith
    have h6 : (r:ℝ) * l ≤ r * (1 / h) := mul_le_mul_of_nonneg_left h4 r0.le
    have h7 : (r:ℝ) * (1 / h) = r / h := by ring
    have : (0:ℝ) ≤ l := by positivity
    linarith
  have Kr : ((K + (r - 1) * l : ℕ) : ℝ) = K + (r - 1) * l := by
    have := P.r3; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  have E : ∀ M : ℝ, m ≤ 4 * M → Real.exp (-((h / 2) ^ 2 / 4 * M)) ≤ 1 / (4 * r) := fun M hM => by
    have h4 : 4 * (r:ℝ) ≤ (h / 2) ^ 2 / 4 * M := by
      have := mul_le_mul_of_nonneg_right hM (show 0 ≤ h ^ 2 / 64 by positivity)
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp ((h / 2) ^ 2 / 4 * M)])
  have eh : ε * h ≤ h / 1000 := by
    have := mul_le_mul_of_nonneg_right (show ε ≤ 1 / 1000 by linarith [P.basic he |>.2.2.1]) h0.le; linarith
  have r1 : 1 ≤ r := by have := P.r3; omega
  have p1 : ∀ i : Fin r, Ex r n (fun χ => if (cl χ i ∩ range m).card ≤ K + (r - 1) * l then (1:ℝ) else 0) ≤ 1 / (4 * r) :=
    fun i => by
      refine (Ex_tail r1 i (range_subset_range.mpr mn.le) (s := h / 2) (by positivity) (by linarith) (σ := -1) (by simp) fun χ hχ => ?_).trans ?_
      · rw [cM]
        have h4 : ((cl χ i ∩ range m).card : ℝ) ≤ K + (r - 1) * l := by rw [← Kr]; exact_mod_cast hχ
        have h5 := mul_le_mul_of_nonneg_right (show h * (999 / 1000) ≤ 1 / r - x by linarith [(abs_le.mp P.hx).1]) m0.le
        have h6 := P.xm
        have h7 : (m:ℝ) / r = 1 / r * m := by ring
        have : 0 < h * m := by positivity
        rw [h7]; linarith
      · rw [cM]; exact E m (by linarith)
  have p2 : ∀ i : Fin r, Ex r n (fun χ => if d ≤ (cl χ i ∩ Ico m n).card + (K + (r - 1) * l) then (1:ℝ) else 0) ≤ 1 / (4 * r) :=
    fun i => by
      refine (Ex_tail (W := Ico m n) r1 i (fun x hx => mem_range.mpr (mem_Ico.mp hx).2) (s := h / 2) (by positivity) (by linarith)
        (σ := 1) (by simp) fun χ hχ => ?_).trans ?_
      · rw [cN]
        have h4 : (d:ℝ) ≤ (cl χ i ∩ Ico m n).card + (K + (r - 1) * l) := by rw [← Kr]; exact_mod_cast hχ
        have h5 := mul_le_mul_of_nonneg_right (show h * (999 / 1000) ≤ y - 1 / r by linarith [(abs_le.mp P.hy).1])
          (show (0:ℝ) ≤ n - m by linarith)
        have h6 := P.ym
        have h7 : ((n:ℝ) - m) / r = 1 / r * (n - m) := by ring
        have h8 : 0 < h * m := by positivity
        have h9 := mul_le_mul_of_nonneg_left mm h0.le
        rw [h7]; linarith
      · rw [cN]; exact E _ mm
  have cover : ∀ χ : Fin n → Fin r, 1 ≤ (if Good d m (K + (r - 1) * l) χ then (1:ℝ) else 0) +
      ∑ i, ((if (cl χ i ∩ range m).card ≤ K + (r - 1) * l then (1:ℝ) else 0) +
        if d ≤ (cl χ i ∩ Ico m n).card + (K + (r - 1) * l) then (1:ℝ) else 0) := by
    intro χ
    have nn : ∀ i, (0:ℝ) ≤ (if (cl χ i ∩ range m).card ≤ K + (r - 1) * l then (1:ℝ) else 0) +
        if d ≤ (cl χ i ∩ Ico m n).card + (K + (r - 1) * l) then (1:ℝ) else 0 := fun i => by positivity
    by_cases hg : Good d m (K + (r - 1) * l) χ
    · rw [ite_eq_left hg]; linarith [sum_nonneg fun i (_ : i ∈ univ) => nn i]
    · rw [ite_eq_right hg, zero_add]
      unfold Good at hg; push Not at hg
      obtain ⟨i, hi⟩ := hg
      refine le_trans ?_ (single_le_sum (fun i _ => nn i) (mem_univ i))
      by_cases h : (cl χ i ∩ range m).card ≤ K + (r - 1) * l
      · rw [ite_eq_left h]; split <;> norm_num
      · have := hi (by omega)
        rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num
  have add : ∀ H H' : (Fin n → Fin r) → ℝ, Ex r n (fun χ => H χ + H' χ) = Ex r n H + Ex r n H' := fun H H' => by
    unfold Ex; rw [sum_add_distrib, add_div]
  have h3 := Ex_mono cover
  rw [Ex_one (by omega), add, Ex_sum] at h3
  have h4 : ∑ i : Fin r, Ex r n (fun χ => (if (cl χ i ∩ range m).card ≤ K + (r - 1) * l then (1:ℝ) else 0) +
      if d ≤ (cl χ i ∩ Ico m n).card + (K + (r - 1) * l) then (1:ℝ) else 0) ≤ ∑ _i : Fin r, 2 * (1 / (4 * (r:ℝ))) :=
    sum_le_sum fun i _ => by rw [add]; linarith [p1 i, p2 i]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : (r:ℝ) * (2 * (1 / (4 * r))) = 1 / 2 := by field_simp; norm_num
  linarith

/-- **Proposition 19 (a)** -/
theorem pairs {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 256 * r ≤ A)
    {l : ℕ} (hl : l * h ≤ 1) {D : Fin r → Finset (Finset ℕ)} (hF : Rows n t d D) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hδ : ∀ i, (((layer n d m (K-l)).filter fun A => A ∉ D i).card : ℝ) ≤ δ * (layer n d m (K-l)).card) (i₀ : Fin r) :
    (((layer n d m (K+((r-1)*l+1))).filter fun A => A ∈ D i₀).card : ℝ) ≤
      (2 * (r - 1)) ^ 4 * δ ^ 2 * (layer n d m (K+((r-1)*l+1))).card := by
  classical
  have hr := P.r3
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hG := good_prob P he hA hl
  obtain ⟨hlK, hdl, -⟩ := P.low_layers he (by linarith) hl
  obtain ⟨-, -, -, hdN, -⟩ := P.sizes he (by linarith)
  have hmn := P.mn.le
  obtain ⟨k, hk⟩ : ∃ k, k = K + (r-1)*l := ⟨_, rfl⟩
  rw [← hk] at hG
  have hkK : K ≤ k := by rw [hk]; exact Nat.le_add_right _ _
  have nw := fun (χ : Fin n → Fin r) (A : Fin r → Finset ℕ) (h0 : A i₀ ∈ comp n d m (k+1) (cl χ i₀)) => no_witness (n := n) (d := d) hlK.le P.mK hmn χ i₀ (A := A)
    (by rw [← add_assoc, ← hk]; exact h0)
  rw [show K + ((r-1)*l+1) = k + 1 by omega]
  set Q1 := (layer n d m (k+1)).filter fun A => A ∈ D i₀ with hQ1
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : Fin r → Finset (Finset ℕ), ∀ i, Q0 i = (layer n d m (K-l)).filter fun A => A ∉ D i := ⟨_, fun i => rfl⟩
  have Q0s : ∀ i, Q0 i ⊆ layer n d m (K-l) := fun i => by rw [hQ0]; exact filter_subset _ _
  have ne1 : ∀ χ : Fin n → Fin r, Good d m k χ → ∀ i, (comp n d m (k+1) (cl χ i)).Nonempty := fun χ hχ i =>
    comp_nonempty hmn (by have := (hχ i).2; omega) (by omega) (hχ i).1 (hχ i).2
  have ne0 : ∀ χ : Fin n → Fin r, Good d m k χ → ∀ i, (comp n d m (K-l) (cl χ i)).Nonempty := fun χ hχ i =>
    comp_nonempty hmn (by have := P.Kd; omega) hdl.le (by have := (hχ i).1; omega) (by have := (hχ i).2; omega)
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ : Fin n → Fin r, Good d m k χ := by
    by_contra hcon; push Not at hcon
    have : Ex r n (fun χ => if Good d m k χ then (1:ℝ) else 0) = 0 := by
      unfold Ex; rw [sum_eq_zero fun χ _ => ite_eq_right (hcon χ), zero_div]
    linarith
  have L1 : (0:ℝ) < (layer n d m (k+1)).card := by
    exact_mod_cast card_pos.mpr ((ne1 χ₀ hχ₀ i₀).mono (filter_subset _ _))
  have L0 : (0:ℝ) < (layer n d m (K-l)).card := by
    exact_mod_cast card_pos.mpr ((ne0 χ₀ hχ₀ i₀).mono (filter_subset _ _))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Q1.card / (layer n d m (k+1)).card := ⟨_, rfl⟩
  rw [← div_le_iff₀ L1, ← he]
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (Nat.cast_nonneg _) L1.le
  have f1 : Ex r n (fun χ => shr n d m (k+1) Q1 (cl χ i₀)) ≤ e := by
    rw [he]; exact avg_le i₀ (by omega) (filter_subset _ _) L1
  have f0 : ∀ i, Ex r n (fun χ => shr n d m (K-l) (Q0 i) (cl χ i)) ≤ δ := fun i => by
    refine (avg_le i (by omega) (Q0s i) L0).trans ?_
    rw [div_le_iff₀ L0, hQ0]; exact hδ i
  -- the average over good colourings
  have favg : 1 / 2 * e ≤ Ex r n (fun χ => (if Good d m k χ then (1:ℝ) else 0) * shr n d m (k+1) Q1 (cl χ i₀)) := by
    have h1 := sym_avg (fun χ : Fin n → Fin r => if Good d m k χ then (1:ℝ) else 0)
      (fun σ e hk he χ => by simp only [Good.perm hk he]) i₀ (filter_subset _ _ : Q1 ⊆ layer n d m (k+1))
    have h2 : (fun χ : Fin n → Fin r => (if Good d m k χ then (1:ℝ) else 0) * shr n d m (k+1) (layer n d m (k+1)) (cl χ i₀)) =
        fun χ => if Good d m k χ then (1:ℝ) else 0 := by
      funext χ
      split
      · next hg => rw [shr_full (ne1 χ hg i₀) fun A hA => (mem_comp.mp hA).1, mul_one]
      · rw [zero_mul]
    rw [h2] at h1
    have h3 := (eq_div_iff L1.ne').mpr h1
    rw [h3, mul_div_right_comm, ← he, mul_comm]
    exact mul_le_mul_of_nonneg_left hG e0
  have point : ∀ χ : Fin n → Fin r, (if Good d m k χ then (1:ℝ) else 0) * shr n d m (k+1) Q1 (cl χ i₀) ≤
      ∑ i ∈ univ.erase i₀, shr n d m (k+1) Q1 (cl χ i₀) * shr n d m (K-l) (Q0 i) (cl χ i) := by
    intro χ
    have nn := fun i (_ : i ∈ univ.erase i₀) => mul_nonneg (shr_nonneg (n := n) (d := d) (m := m) (k := k+1) Q1 (cl χ i₀))
      (shr_nonneg (n := n) (d := d) (m := m) (k := K-l) (Q0 i) (cl χ i))
    split
    swap
    · rw [zero_mul]; exact sum_nonneg nn
    next hg =>
    rw [one_mul]
    by_cases h0 : ∃ A ∈ comp n d m (k+1) (cl χ i₀), A ∈ Q1
    swap
    · push Not at h0
      have : shr n d m (k+1) Q1 (cl χ i₀) = 0 := by
        unfold shr; rw [filter_false_of_mem h0, card_empty, Nat.cast_zero, zero_div]
      rw [this]; simp
    obtain ⟨A₀, hA₀, hA₀Q⟩ := h0
    obtain ⟨i, hi, hfull⟩ : ∃ i, i ≠ i₀ ∧ ∀ A ∈ comp n d m (K-l) (cl χ i), A ∈ Q0 i := by
      by_contra hcon; push Not at hcon
      choose! B hB hBQ using hcon
      let A : Fin r → Finset ℕ := fun i => if i = i₀ then A₀ else B i
      have a0 : A i₀ = A₀ := ite_eq_left rfl
      have a1 : ∀ i, i ≠ i₀ → A i = B i := fun i hi => ite_eq_right hi
      have hAF : ∀ i, A i ∈ D i := fun i => by
        by_cases hi : i = i₀
        · rw [hi, a0]; exact (mem_filter.mp hA₀Q).2
        · rw [a1 i hi]
          by_contra hn
          exact hBQ i hi (by rw [hQ0]; exact mem_filter.mpr ⟨(mem_comp.mp (hB i hi)).1, hn⟩)
      obtain ⟨j, hj, hw⟩ := hF.2 A hAF
      exact nw χ A (by rw [a0]; exact hA₀) (fun i hi => by rw [a1 i hi]; exact hB i hi) hj hw
    refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_erase.mpr ⟨hi, mem_univ i⟩))
    rw [shr_full (ne0 χ hg i) hfull, mul_one]
  have hsum := favg.trans (Ex_mono point)
  rw [Ex_sum] at hsum
  -- one of the terms is large
  have R0 : (0:ℝ) < 2 * (r - 1) := by linarith
  obtain ⟨i, hi, hT⟩ : ∃ i ∈ univ.erase i₀, e / (2 * (r - 1)) ≤
      Ex r n (fun χ => shr n d m (k+1) Q1 (cl χ i₀) * shr n d m (K-l) (Q0 i) (cl χ i)) := by
    have hc : ((univ.erase i₀).card : ℝ) = r - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
    refine exists_le_of_sum_le (card_pos.mp ?_) (le_trans (le_of_eq ?_) hsum)
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    · rw [sum_const, nsmul_eq_mul, hc]
      have : (r:ℝ) - 1 ≠ 0 := by linarith
      field_simp
  have hyp := hyper hr (ne_of_mem_erase hi).symm n (shr n d m (k+1) Q1) (shr n d m (K-l) (Q0 i))
    (fun A => ⟨shr_nonneg _ _, shr_le _ _⟩) fun A => ⟨shr_nonneg _ _, shr_le _ _⟩
  have h1 : (e / (2 * (r - 1))) ^ 4 ≤ e ^ 3 * δ ^ 2 := by
    refine (pow_le_pow_left₀ (div_nonneg e0 R0.le) hT 4).trans (hyp.trans ?_)
    refine mul_le_mul (pow_le_pow_left₀ (Ex_nonneg fun _ => shr_nonneg _ _) f1 _)
      (pow_le_pow_left₀ (Ex_nonneg fun _ => shr_nonneg _ _) (f0 i) _) (pow_nonneg (Ex_nonneg fun _ => shr_nonneg _ _) _)
      (pow_nonneg e0 _)
  rcases e0.eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [div_pow, div_le_iff₀ (by positivity)] at h1
    refine le_of_mul_le_mul_left ?_ (show 0 < e ^ 3 by positivity)
    calc e ^ 3 * e = e ^ 4 := by ring
      _ ≤ _ := h1
      _ = _ := by ring

end Corner.Cube
