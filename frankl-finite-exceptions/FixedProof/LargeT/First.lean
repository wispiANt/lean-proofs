module

public import FixedProof.LargeT.Colour
public import FixedProof.LargeT.Shares
public import FixedProof.LargeT.Small
public import FixedProof.LargeT.Absorb

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m K k : ℕ} {ρ a b w : ℝ}

/-- all classes leave room for compatible sets with `K` and with `K+1` labels below `m` -/
def Good (d m K : ℕ) (χ : Fin n → Fin r) : Prop :=
  ∀ i, K + 1 ≤ (cl χ i ∩ range m).card ∧ (cl χ i ∩ Ico m n).card + (K + 1) ≤ d

instance (d m K : ℕ) (χ : Fin n → Fin r) : Decidable (Good d m K χ) := by unfold Good; infer_instance

theorem Good.perm {σ : Equiv.Perm (Fin n)} {e : Equiv.Perm ℕ} (hk : Keeps n m e) (he : ∀ x : Fin n, e x = σ x)
    (χ : Fin n → Fin r) : Good d m K (χ ∘ σ) ↔ Good d m K χ := by
  unfold Good
  refine forall_congr' fun i => ?_
  rw [← cl_perm hk he χ i, hk.lo, hk.hi, card_map, card_map]

theorem good_prob (r : ℕ) {c : ℝ} (hc : 0 < c) : Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, m = t + r * K → |(m:ℝ) - w| ≤ κ * t →
    m ≤ n ∧ K + 1 ≤ d ∧ d - K ≤ n - m ∧ 1 / 2 ≤ Ex r n (fun χ => if Good d m K χ then (1:ℝ) else 0) := by
  by_cases hrc : 3 ≤ r ∧ c < 1
  swap
  · exact Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd ⟨P.r3, P.c1⟩ hrc⟩
  obtain ⟨hr3, hc1⟩ := hrc
  have hr : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have hr0 : (0:ℝ) < r := by linarith
  refine ((Sm.pos.and (Sm.lin (8 * r) (show 0 < c ^ 2 by positivity))).and (Sm.lin 4 hc)).imp ?_
  rintro κ ⟨⟨hκ, e1⟩, e2⟩
  obtain ⟨s, hs⟩ : ∃ s, s = c / (2 * r) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  obtain ⟨T, hT, hA⟩ := absorb (show 0 < s ^ 2 / 4 * (c / 2) by positivity) (2 * r) 0 (show (0:ℝ) < 1 / 2 by norm_num)
  refine ⟨T + ⌈2 / c⌉₊, fun n t d ρ a b w P ht m K hmK hm => ?_⟩
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have hK := cap_of_m P hκ.le hmK hm
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := shares P hκ (by linarith) hm hK
  have ct : 2 ≤ c * t := by
    have : 2 / c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ t))
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hmn : m ≤ n := by
    have : (m:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have cN : (((Ico m n).card : ℕ) : ℝ) = n - m := by rw [Nat.card_Ico, Nat.cast_sub hmn]
  have cM : (((range m).card : ℕ) : ℝ) = m := by rw [card_range]
  have bhi := P.bhi; have bc := P.bc; have b0 := P.b0; have blo := P.blo
  obtain ⟨h1, h2⟩ := abs_le.mp g5
  have κN : 2 * κ * t ≤ s * (n - m) := by
    have h3 : 4 * κ / c ≤ s := by
      rw [hs, div_le_div_iff₀ hc (by positivity)]; nlinarith
    calc 2 * κ * t = 4 * κ / c * (c / 2 * t) := by field_simp; ring
      _ ≤ _ := mul_le_mul h3 g3 (by positivity) s0.le
  have N0 : (0:ℝ) < n - m := by linarith
  have sc : s ≤ c / 2 := by rw [hs]; gcongr; linarith
  have hKd : K + 1 ≤ d := by
    have h3 : c * (n - m) ≤ b * (n - m) := by gcongr
    have h4 : s * (n - m) ≤ c / 2 * (n - m) := by gcongr
    have : (K:ℝ) < d := by nlinarith
    have : K < d := by exact_mod_cast this
    omega
  have hdN : d - K ≤ n - m := by
    have h3 : b * (n - m) ≤ (1 - c) * (n - m) := by gcongr
    have h4 : s * (n - m) ≤ c * (n - m) := by gcongr; linarith
    have h5 : (d:ℝ) + m ≤ n + K := by linarith
    have : d + m ≤ n + K := by exact_mod_cast h5
    omega
  refine ⟨hmn, hKd, hdN, ?_⟩
  have hA := hA t (by omega)
  rw [pow_zero, mul_one] at hA
  have hA2 : 2 * r * Real.exp (-(s ^ 2 / 4 * (c / 2) * t)) ≤ 1 / 2 := hA.trans (by rw [div_le_iff₀ ht0]; linarith)
  have mt : (m:ℝ) = t + r * K := by exact_mod_cast hmK
  have p1 : ∀ i : Fin r, Ex r n (fun χ => if (cl χ i ∩ range m).card ≤ K then (1:ℝ) else 0) ≤ Real.exp (-(s ^ 2 / 4 * (c / 2) * t)) :=
    fun i => by
      refine (Ex_tail (by omega) i (range_subset_range.mpr hmn) s0.le s1 (σ := -1) (by simp) fun χ h => ?_).trans ?_
      · rw [cM]
        have h3 : ((cl χ i ∩ range m).card : ℝ) ≤ K := by exact_mod_cast h
        have h4 : s * m ≤ t / r := by
          calc s * m ≤ s * (2 / c * t) := by gcongr
            _ = t / r := by rw [hs]; field_simp
        have h5 : (m:ℝ) / r = t / r + K := by rw [mt]; field_simp
        linarith
      · rw [cM]; apply Real.exp_le_exp.mpr
        have : c / 2 * t ≤ m := by nlinarith
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ s ^ 2 / 4 by positivity)
        linarith
  have p2 : ∀ i : Fin r, Ex r n (fun χ => if d ≤ (cl χ i ∩ Ico m n).card + K then (1:ℝ) else 0) ≤ Real.exp (-(s ^ 2 / 4 * (c / 2) * t)) :=
    fun i => by
      refine (Ex_tail (W := Ico m n) (by omega) i (fun x hx => mem_range.mpr (mem_Ico.mp hx).2) s0.le s1 (σ := 1) (by simp) fun χ h => ?_).trans ?_
      · rw [cN]
        have h3 : (d:ℝ) ≤ (cl χ i ∩ Ico m n).card + K := by exact_mod_cast h
        have h4 : (1 / r + 2 * s) * (n - m) ≤ b * (n - m) := by
          refine mul_le_mul_of_nonneg_right ?_ N0.le
          have e : 1 / r + 2 * s = (1 + c) / r := by rw [hs]; field_simp
          rw [e, div_le_iff₀ hr0]; linarith
        have h5 : ((n:ℝ) - m) / r = 1 / r * (n - m) := by ring
        rw [h5]; linarith
      · rw [cN]; apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left g3 (show 0 ≤ s ^ 2 / 4 by positivity)
        linarith
  have cover : ∀ χ : Fin n → Fin r, 1 ≤ (if Good d m K χ then (1:ℝ) else 0) +
      ∑ i, ((if (cl χ i ∩ range m).card ≤ K then (1:ℝ) else 0) + if d ≤ (cl χ i ∩ Ico m n).card + K then (1:ℝ) else 0) := by
    intro χ
    have nn : ∀ i, (0:ℝ) ≤ (if (cl χ i ∩ range m).card ≤ K then (1:ℝ) else 0) + if d ≤ (cl χ i ∩ Ico m n).card + K then (1:ℝ) else 0 :=
      fun i => by positivity
    by_cases hg : Good d m K χ
    · rw [ite_eq_left hg]; linarith [sum_nonneg fun i (_ : i ∈ univ) => nn i]
    · rw [ite_eq_right hg, zero_add]
      unfold Good at hg; push Not at hg
      obtain ⟨i, hi⟩ := hg
      refine le_trans ?_ (single_le_sum (fun i _ => nn i) (mem_univ i))
      by_cases h : (cl χ i ∩ range m).card ≤ K
      · rw [ite_eq_left h]; split <;> norm_num
      · have := hi (by omega)
        rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num
  have add : ∀ H H' : (Fin n → Fin r) → ℝ, Ex r n (fun χ => H χ + H' χ) = Ex r n H + Ex r n H' := fun H H' => by
    unfold Ex; rw [sum_add_distrib, add_div]
  have h3 := Ex_mono cover
  rw [Ex_one (by omega), add, Ex_sum] at h3
  have h4 : ∑ i : Fin r, Ex r n (fun χ => (if (cl χ i ∩ range m).card ≤ K then (1:ℝ) else 0) +
      if d ≤ (cl χ i ∩ Ico m n).card + K then (1:ℝ) else 0) ≤ ∑ _i : Fin r, 2 * Real.exp (-(s ^ 2 / 4 * (c / 2) * t)) :=
    sum_le_sum fun i _ => by rw [add]; linarith [p1 i, p2 i]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  linarith

theorem shr_full {Q : Finset (Finset ℕ)} {X : Finset ℕ} (h : (comp n d m k X).Nonempty)
    (hQ : ∀ A ∈ comp n d m k X, A ∈ Q) : shr n d m k Q X = 1 := by
  unfold shr; rw [filter_true_of_mem hQ]
  exact div_self (by exact_mod_cast (card_pos.mpr h).ne')

theorem avg_le (i : Fin r) {Q : Finset (Finset ℕ)} (hr : 0 < r) (hQ : Q ⊆ layer n d m k) (hL : (0:ℝ) < (layer n d m k).card) :
    Ex r n (fun χ => shr n d m k Q (cl χ i)) ≤ Q.card / (layer n d m k).card := by
  have h := sym_avg (fun _ => 1) (fun _ _ _ _ _ => rfl) i hQ
  simp only [one_mul] at h
  rw [le_div_iff₀ hL, h]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  rw [← Ex_one (r := r) (n := n) hr]
  exact Ex_mono fun χ => shr_le _ _

/-- **Proposition 17, Step 1** -/
theorem step1 (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : Sm fun κ => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ m K : ℕ, m = t + r * K → |(m:ℝ) - w| ≤ κ * t →
    ∀ F : Finset (Finset ℕ), Rows n t d (fun _ : Fin r => F) →
    (((layer n d m (K+1)).filter fun A => A ∈ F).card : ℝ) / (layer n d m (K+1)).card ≤
      (2 * (r - 1)) ^ 4 * ((((layer n d m K).filter fun A => A ∉ F).card : ℝ) / (layer n d m K).card) ^ 2 := by
  refine (good_prob r hc).imp ?_
  rintro κ ⟨T, h⟩
  refine ⟨T, fun n t d ρ a b w P ht m K hmK hm F hF => ?_⟩
  obtain ⟨hmn, hKd, hdN, hG⟩ := h n t d ρ a b w P ht m K hmK hm
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  classical
  set Q1 := (layer n d m (K+1)).filter fun A => A ∈ F with hQ1
  set Q0 := (layer n d m K).filter fun A => A ∉ F with hQ0
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have ne1 : ∀ χ : Fin n → Fin r, Good d m K χ → ∀ i, (comp n d m (K+1) (cl χ i)).Nonempty := fun χ hχ i =>
    comp_nonempty hmn hKd (by omega) (hχ i).1 (hχ i).2
  have ne0 : ∀ χ : Fin n → Fin r, Good d m K χ → ∀ i, (comp n d m K (cl χ i)).Nonempty := fun χ hχ i =>
    comp_nonempty hmn (by omega) hdN (by have := (hχ i).1; omega) (by have := (hχ i).2; omega)
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ : Fin n → Fin r, Good d m K χ := by
    by_contra hcon; push Not at hcon
    have : Ex r n (fun χ => if Good d m K χ then (1:ℝ) else 0) = 0 := by
      unfold Ex; rw [sum_eq_zero fun χ _ => ite_eq_right (hcon χ), zero_div]
    linarith
  have L1 : (0:ℝ) < (layer n d m (K+1)).card := by
    exact_mod_cast card_pos.mpr ((ne1 χ₀ hχ₀ i₀).mono (filter_subset _ _))
  have L0 : (0:ℝ) < (layer n d m K).card := by
    exact_mod_cast card_pos.mpr ((ne0 χ₀ hχ₀ i₀).mono (filter_subset _ _))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Q1.card / (layer n d m (K+1)).card := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Q0.card / (layer n d m K).card := ⟨_, rfl⟩
  rw [← he, ← hδ]
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (Nat.cast_nonneg _) L1.le
  have δ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (Nat.cast_nonneg _) L0.le
  have f1 : Ex r n (fun χ => shr n d m (K+1) Q1 (cl χ i₀)) ≤ e := by
    rw [he]; exact avg_le i₀ (by omega) (filter_subset _ _) L1
  have f0 : ∀ i, Ex r n (fun χ => shr n d m K Q0 (cl χ i)) ≤ δ := fun i => by
    rw [hδ]; exact avg_le i (by omega) (filter_subset _ _) L0
  -- the average over good colourings
  have favg : 1 / 2 * e ≤ Ex r n (fun χ => (if Good d m K χ then (1:ℝ) else 0) * shr n d m (K+1) Q1 (cl χ i₀)) := by
    have h1 := sym_avg (fun χ : Fin n → Fin r => if Good d m K χ then (1:ℝ) else 0)
      (fun σ e hk he χ => by simp only [Good.perm hk he]) i₀ (filter_subset _ _ : Q1 ⊆ layer n d m (K+1))
    have h2 : (fun χ : Fin n → Fin r => (if Good d m K χ then (1:ℝ) else 0) * shr n d m (K+1) (layer n d m (K+1)) (cl χ i₀)) =
        fun χ => if Good d m K χ then (1:ℝ) else 0 := by
      funext χ
      split
      · next hg => rw [shr_full (ne1 χ hg i₀) fun A hA => (mem_comp.mp hA).1, mul_one]
      · rw [zero_mul]
    rw [h2] at h1
    have h3 := (eq_div_iff L1.ne').mpr h1
    rw [h3, mul_div_right_comm, ← he, mul_comm]
    exact mul_le_mul_of_nonneg_left hG e0
  have point : ∀ χ : Fin n → Fin r, (if Good d m K χ then (1:ℝ) else 0) * shr n d m (K+1) Q1 (cl χ i₀) ≤
      ∑ i ∈ univ.erase i₀, shr n d m (K+1) Q1 (cl χ i₀) * shr n d m K Q0 (cl χ i) := by
    intro χ
    have nn := fun i (_ : i ∈ univ.erase i₀) => mul_nonneg (shr_nonneg (n := n) (d := d) (m := m) (k := K+1) Q1 (cl χ i₀))
      (shr_nonneg (n := n) (d := d) (m := m) (k := K) Q0 (cl χ i))
    split
    swap
    · rw [zero_mul]; exact sum_nonneg nn
    next hg =>
    rw [one_mul]
    by_cases h0 : ∃ A ∈ comp n d m (K+1) (cl χ i₀), A ∈ Q1
    swap
    · push Not at h0
      have : shr n d m (K+1) Q1 (cl χ i₀) = 0 := by
        unfold shr; rw [filter_false_of_mem h0, card_empty, Nat.cast_zero, zero_div]
      rw [this]; simp
    obtain ⟨A₀, hA₀, hA₀Q⟩ := h0
    obtain ⟨i, hi, hfull⟩ : ∃ i, i ≠ i₀ ∧ ∀ A ∈ comp n d m K (cl χ i), A ∈ Q0 := by
      by_contra hcon; push Not at hcon
      choose! B hB hBQ using hcon
      let A : Fin r → Finset ℕ := fun i => if i = i₀ then A₀ else B i
      have a0 : A i₀ = A₀ := ite_eq_left rfl
      have a1 : ∀ i, i ≠ i₀ → A i = B i := fun i hi => ite_eq_right hi
      have hAF : ∀ i, A i ∈ F := fun i => by
        by_cases hi : i = i₀
        · rw [hi, a0]; exact (mem_filter.mp hA₀Q).2
        · rw [a1 i hi]
          by_contra hn
          exact hBQ i hi (mem_filter.mpr ⟨(mem_comp.mp (hB i hi)).1, hn⟩)
      obtain ⟨j, hj, hw⟩ := hF.2 A hAF
      exact no_witness (by omega) hmK hmn χ i₀ (by rw [a0]; exact hA₀) (fun i hi => by rw [a1 i hi]; exact hB i hi) hj hw
    refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_erase.mpr ⟨hi, mem_univ i⟩))
    rw [shr_full (ne0 χ hg i) hfull, mul_one]
  have hsum := favg.trans (Ex_mono point)
  rw [Ex_sum] at hsum
  -- one of the terms is large
  have R0 : (0:ℝ) < 2 * (r - 1) := by linarith
  obtain ⟨i, hi, hT⟩ : ∃ i ∈ univ.erase i₀, e / (2 * (r - 1)) ≤
      Ex r n (fun χ => shr n d m (K+1) Q1 (cl χ i₀) * shr n d m K Q0 (cl χ i)) := by
    refine exists_le_of_sum_le ⟨i₁, mem_erase.mpr ⟨fun h => by simp [i₀, i₁] at h, mem_univ _⟩⟩ (le_trans (le_of_eq ?_) hsum)
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    have : (r:ℝ) - 1 ≠ 0 := by linarith
    push_cast; field_simp
  have hyp := hyper hr (ne_of_mem_erase hi).symm n (shr n d m (K+1) Q1) (shr n d m K Q0)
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

end LargeT
