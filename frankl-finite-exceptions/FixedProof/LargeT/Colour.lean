module

public import FixedProof.LargeT.Couple
public import FixedProof.LargeT.Count

@[expose] public section

/-! Sizes of the classes of a uniform colouring. -/
open Finset
namespace LargeT
variable {r n : ℕ}

/-- exponential moment of a class -/
theorem Ex_mgf (hr : 1 ≤ r) (i : Fin r) (l : ℝ) (W : Finset ℕ) (n : ℕ) :
    Ex r n (fun χ => Real.exp (l * (cl χ i ∩ W).card)) =
      (1 - 1 / r + 1 / r * Real.exp l) ^ (range n ∩ W).card := by
  induction n with
  | zero =>
    unfold Ex
    simp [cl]
  | succ n ih =>
    rw [Ex_succ1 hr i (fun A => Real.exp (l * (A ∩ W).card)), ih]
    have hn : ∀ χ : Fin n → Fin r, n ∉ cl χ i ∩ W := fun χ h => by
      have := mem_range.mp (cl_sub χ i (mem_inter.mp h).1); omega
    by_cases hW : n ∈ W
    · have e1 : ∀ χ : Fin n → Fin r, Real.exp (l * (insert n (cl χ i) ∩ W).card) =
          Real.exp l * Real.exp (l * (cl χ i ∩ W).card) := fun χ => by
        rw [insert_inter_of_mem hW, card_insert_of_notMem (hn χ), ← Real.exp_add]; congr 1; push_cast; ring
      have e2 : (range (n+1) ∩ W).card = (range n ∩ W).card + 1 := by
        rw [range_add_one, insert_inter_of_mem hW, card_insert_of_notMem (by simp)]
      simp only [e1]
      rw [Ex_mul, ih, e2]; ring
    · have e1 : ∀ χ : Fin n → Fin r, insert n (cl χ i) ∩ W = cl χ i ∩ W := fun χ => insert_inter_of_notMem hW
      have e2 : range (n+1) ∩ W = range n ∩ W := by rw [range_add_one, insert_inter_of_notMem hW]
      simp only [e1]
      rw [ih, e2]; ring

/-- deviation of the size of a class inside `W` -/
theorem Ex_tail (hr : 1 ≤ r) (i : Fin r) {W : Finset ℕ} (hW : W ⊆ range n) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    {σ : ℝ} (hσ : |σ| = 1) {p : (Fin n → Fin r) → Prop} [DecidablePred p]
    (hp : ∀ χ, p χ → s * W.card ≤ σ * ((cl χ i ∩ W).card - W.card / r)) :
    Ex r n (fun χ => if p χ then 1 else 0) ≤ Real.exp (-(s ^ 2 / 4 * W.card)) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have hl : |s / 2 * σ| ≤ 1 := by rw [abs_mul, hσ, abs_of_nonneg (by positivity)]; linarith
  have h1 := one_label (p := 1 / r) (l := s / 2 * σ) (by positivity) (by rw [div_le_one hr0]; exact hr1) hl
  have h2 : Ex r n (fun χ => if p χ then 1 else 0) ≤
      Ex r n fun χ => Real.exp (-(s / 2 * σ * (W.card / r) + s / 2 * (s * W.card))) * Real.exp (s / 2 * σ * (cl χ i ∩ W).card) := by
    refine Ex_mono fun χ => ?_
    split
    · next h =>
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left (hp χ h) (show 0 ≤ s / 2 by positivity)
      linarith
    · positivity
  refine h2.trans ?_
  rw [Ex_mul, Ex_mgf hr i, inter_eq_right.mpr hW]
  have h3 : 0 ≤ 1 - 1 / (r:ℝ) := by rw [sub_nonneg, div_le_one hr0]; exact hr1
  calc _ ≤ Real.exp (-(s / 2 * σ * (W.card / r) + s / 2 * (s * W.card))) *
        Real.exp (1 / r * (s / 2 * σ) + (s / 2 * σ) ^ 2) ^ W.card := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, mul_pow, hσ2]; congr 1; ring

theorem cl_count (χ : Fin n → Fin r) {W : Finset ℕ} (hW : W ⊆ range n) : ∑ i, (cl χ i ∩ W).card = W.card := by
  rw [← card_biUnion]
  · congr 1; ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_cl]
    constructor
    · rintro ⟨i, _, h⟩; exact h
    · intro h; have := mem_range.mp (hW h); exact ⟨χ ⟨x, this⟩, ⟨this, rfl⟩, h⟩
  · intro i _ l _ hil
    refine disjoint_left.mpr fun x h1 h2 => hil ?_
    obtain ⟨h, e⟩ := mem_cl.mp (mem_inter.mp h1).1
    obtain ⟨h', e'⟩ := mem_cl.mp (mem_inter.mp h2).1
    rw [← e, ← e']

variable {m k t d K : ℕ}

/-- compatible sets of all classes have no witness: their union is too large -/
theorem no_witness (hr : 1 ≤ r) (hm : m = t + r * K) (hmn : m ≤ n) (χ : Fin n → Fin r) (i₀ : Fin r)
    {A : Fin r → Finset ℕ} (h0 : A i₀ ∈ comp n d m (K+1) (cl χ i₀)) (hA : ∀ i, i ≠ i₀ → A i ∈ comp n d m K (cl χ i))
    {j : ℕ} (hj : j ≤ n) : ¬ ∑ i, sz j (A i) + t ≤ j := by
  have hin : ∀ i, A i ∩ range m ⊆ cl χ i ∩ range m ∧ cl χ i ∩ Ico m n ⊆ A i ∩ Ico m n := fun i => by
    by_cases h : i = i₀
    · subst h; exact (mem_comp.mp h0).2
    · exact (mem_comp.mp (hA i h)).2
  have hsum : ∑ i, sz m (A i) = r * K + 1 := by
    rw [← add_sum_erase univ _ (mem_univ i₀), (mem_layer.mp (mem_comp.mp h0).1).2,
      sum_congr rfl (g := fun _ => K) (fun i hi => (mem_layer.mp (mem_comp.mp (hA i (ne_of_mem_erase hi))).1).2),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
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

end LargeT
