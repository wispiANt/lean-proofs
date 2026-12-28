module

public import FixedProof.LastTools.HypRatio

@[expose] public section

/-!
# Two-sided comparison of the hypergeometric tail with the normal tail
-/

open Finset

namespace LastTools

/-- The upper tail `Pr(Y ≥ a)` of the hypergeometric law. -/
noncomputable def hT (l k s a : ℕ) : ℝ := ∑ b ∈ Icc a s, hyp l k s b

lemma hT_nonneg (l k s a : ℕ) : 0 ≤ hT l k s a := sum_nonneg fun _ _ => hyp_nonneg _ _ _ _

variable {α : Type*} [DecidableEq α] {M S : Finset α}

lemma sprob_ge (hS : S ⊆ M) (s a : ℕ) :
    sprob M s (fun X => a ≤ (X ∩ S).card) = hT M.card S.card s a := by
  classical
  rw [sprob_dec, smean_card_inter hS s fun j => if a ≤ j then 1 else 0]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hT]
  congr 1; ext j; simp only [mem_filter, mem_range, mem_Icc]; omega

lemma card_low {l k : ℕ} (hk : k ≤ l) : (univ.filter fun i : Fin l => i.1 < k).card = k := by
  rw [Fin.card_filter_val_lt]; exact min_eq_right hk

/-- The far tail (Hoeffding). -/
lemma hT_far {l k s a : ℕ} (hk : k ≤ l) (hk0 : 0 < k) (hs : s ≤ l) {u : ℝ} (hu : 0 ≤ u)
    (ha : u ≤ a - s * ((k : ℝ) / l)) : hT l k s a ≤ 2 * Real.exp (-(2 * u ^ 2 / l)) := by
  have h1 := sprob_ge (M := (univ : Finset (Fin l))) (S := univ.filter fun i : Fin l => i.1 < k)
    (filter_subset _ _) s a
  rw [card_low hk, card_univ, Fintype.card_fin] at h1
  rw [← h1]
  have h2 := sprob_inter (M := (univ : Finset (Fin l))) (S := univ.filter fun i : Fin l => i.1 < k)
    (filter_subset _ _) (k := s) (by simpa using hs) hu
  rw [card_low hk, card_univ, Fintype.card_fin] at h2
  refine (sprob_mono fun X _ _ hX => ?_).trans (h2.trans ?_)
  · have : (a : ℝ) ≤ (X ∩ univ.filter fun i : Fin l => i.1 < k).card := by exact_mod_cast hX
    refine le_trans ?_ (le_abs_self _)
    rw [mul_div_assoc]; linarith
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkl : (k : ℝ) ≤ l := by exact_mod_cast hk
    have : 2 * u ^ 2 / l ≤ 2 * u ^ 2 / k := by gcongr
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith

/-- The centre: `Pr(Y ≥ EY)` is `1/2` up to `O(1/√l)`. -/
lemma hT_centre {μ : ℝ} {l s k : ℕ} (h : Bulk μ l s k) {a : ℕ} (ha : a = ⌈(s : ℝ) * (k / l)⌉₊) :
    |hT l k s a - 1 / 2| ≤ 10 / (μ * √l) := by
  classical
  have hl := h.l_pos
  have hμ := h.pos
  set p : ℝ := (k : ℝ) / l with hp
  have hdk := h.dk
  have hds := h.ds
  rw [← hp] at hdk
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0] at hds; simp at hds; linarith
    · exact h0
  have hsl : s < l := by
    rcases h.hs.eq_or_lt with h0 | h0
    · rw [h0, div_self hl.ne'] at hds; simp at hds; linarith
    · exact h0
  set S : Finset (Fin l) := univ.filter fun i : Fin l => i.1 < k with hS
  have hSc : S.card = k := card_low h.hk
  have hne : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have c1 := sum_centred (M := (univ : Finset (Fin l))) (S := S) (filter_subset _ _) hne
  have c2 := sum_centred_sq (M := (univ : Finset (Fin l))) (S := S) (filter_subset _ _) hne
  rw [hSc, card_univ, Fintype.card_fin, ← hp] at c1 c2
  set V : ℝ := (k : ℝ) * (l - k) / l with hV
  have hV' : V = l * (p * (1 - p)) := by rw [hV, hp]; field_simp
  have hVge : μ * l ≤ V := by rw [hV', mul_comm]; exact mul_le_mul_of_nonneg_left hdk hl.le
  have hV0 : 0 < V := h.ml_pos.trans_le hVge
  have hr := Real.sqrt_pos.2 hV0
  set c : Fin l → ℝ := fun x => -(((if x ∈ S then 1 else 0) - p) / √V) with hc
  have key := slice_kolmogorov (M := (univ : Finset (Fin l))) (k := s) hs0 (by simpa using hsl)
    (c := c) (γ := 1 / √V) (by simp only [hc]; rw [sum_neg_distrib, ← sum_div, c1]; simp)
    (by simp only [hc, neg_sq, div_pow]; rw [← sum_div, c2, Real.sq_sqrt hV0.le, div_self hV0.ne'])
    (fun x _ => by
      rw [hc]; dsimp only
      rw [abs_neg, abs_div, abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      have : 0 ≤ p := by positivity
      have := h.pi_le
      rw [abs_le]; split_ifs <;> constructor <;> linarith) 0
  rw [Phi_zero, card_univ, Fintype.card_fin, mul_zero] at key
  have e : sprob (univ : Finset (Fin l)) s (fun X => ∑ x ∈ X, c x ≤ 0) = hT l k s a := by
    have h1 := sprob_ge (M := (univ : Finset (Fin l))) (S := S) (filter_subset _ _) s a
    rw [hSc, card_univ, Fintype.card_fin] at h1
    rw [← h1]
    have : ∀ X ⊆ (univ : Finset (Fin l)), X.card = s → (∑ x ∈ X, c x ≤ 0 ↔ a ≤ (X ∩ S).card) := by
      intro X _ hX
      have h2 := card_inter_sub (M := (univ : Finset (Fin l))) (S := S) X
      rw [hSc, card_univ, Fintype.card_fin, hX, ← hp] at h2
      simp only [hc]
      rw [sum_neg_distrib, ← sum_div, ← h2, neg_nonpos, ha, Nat.ceil_le, mul_div_assoc, ← hp]
      rw [le_div_iff₀ hr, zero_mul, sub_nonneg]
    refine le_antisymm (sprob_mono fun X h1 h2 h3 => (this X h1 h2).1 h3)
      (sprob_mono fun X h1 h2 h3 => (this X h1 h2).2 h3)
  rw [e] at key
  refine key.trans ?_
  have hd0 : 0 < (s : ℝ) / l * (1 - s / l) := hμ.trans_le hds
  have h1 : μ * √l ≤ √V * √((s : ℝ) / l * (1 - s / l)) := by
    rw [← Real.sqrt_mul hV0.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hl.le]
    calc μ ^ 2 * l = μ * l * μ := by ring
      _ ≤ _ := mul_le_mul hVge hds hμ.le hV0.le
  have hq := Real.sqrt_pos.2 hl
  calc _ = 10 / (√V * √((s : ℝ) / l * (1 - s / l))) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1

/-- `q = √l` is large enough in terms of `μ`. -/
structure Large (μ q : ℝ) : Prop where
  pos : 0 < q
  l1 : 40 * (4 / μ ^ 2) ≤ q
  l2 : 4 / μ ^ 2 / q ≤ μ ^ 2 / 64 * q / 4
  l5 : 10 * (4 / μ ^ 2 / q) ≤ μ * (μ ^ 2 / 64) * q / 65536
  l3 : 2000 / μ ≤ q
  l4 : 2 * Real.exp (-((μ * (μ ^ 2 / 64) * q) ^ 2 / 16)) ≤ 1 / (μ * q)

lemma exists_large {μ : ℝ} (hμ : 0 < μ) : ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → Large μ q := by
  have h1 : ∀ᶠ q : ℝ in Filter.atTop, 0 < q := Filter.eventually_gt_atTop 0
  have h2 : ∀ᶠ q : ℝ in Filter.atTop, 40 * (4 / μ ^ 2) ≤ q := Filter.eventually_ge_atTop _
  have h3 : ∀ᶠ q : ℝ in Filter.atTop, 4 / μ ^ 2 / (μ ^ 2 / 64 / 4) + 1 ≤ q :=
    Filter.eventually_ge_atTop _
  have h4 : ∀ᶠ q : ℝ in Filter.atTop, 2000 / μ ≤ q := Filter.eventually_ge_atTop _
  set b : ℝ := (μ * (μ ^ 2 / 64)) ^ 2 / 16 with hb
  have hb0 : 0 < b := by positivity
  have h5 : ∀ᶠ q : ℝ in Filter.atTop, 2 * μ / b ≤ q := Filter.eventually_ge_atTop _
  have h9 : ∀ᶠ q : ℝ in Filter.atTop, 10 * (4 / μ ^ 2) / (μ * (μ ^ 2 / 64) / 65536) + 1 ≤ q :=
    Filter.eventually_ge_atTop _
  obtain ⟨q₀, hq⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and (h5.and h9)))))
  refine ⟨q₀, fun q hq' => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hq q hq'
  refine ⟨g1, g2, ?_, ?_, g4, ?_⟩
  · have hc : 0 < μ ^ 2 / 64 / 4 := by positivity
    have : 4 / μ ^ 2 / (μ ^ 2 / 64 / 4) ≤ q * q := by
      have h0 : 0 ≤ 4 / μ ^ 2 / (μ ^ 2 / 64 / 4) := by positivity
      nlinarith
    rw [div_le_iff₀ hc] at this
    rw [div_le_iff₀ g1]; linarith
  · have hc : 0 < μ * (μ ^ 2 / 64) / 65536 := by positivity
    have : 10 * (4 / μ ^ 2) / (μ * (μ ^ 2 / 64) / 65536) ≤ q * q := by
      have h0 : 0 ≤ 10 * (4 / μ ^ 2) / (μ * (μ ^ 2 / 64) / 65536) := by positivity
      nlinarith
    rw [div_le_iff₀ hc] at this
    rw [← mul_div_assoc, div_le_iff₀ g1]; linarith
  · have e : (μ * (μ ^ 2 / 64) * q) ^ 2 / 16 = b * q ^ 2 := by rw [hb]; ring
    rw [e]
    have h6 := Real.add_one_le_exp (b * q ^ 2)
    rw [div_le_iff₀ hb0] at g5
    have h7 : 2 * (μ * q) ≤ Real.exp (b * q ^ 2) := by nlinarith
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have h8 := Real.exp_pos (b * q ^ 2)
    rw [mul_assoc, mul_comm, mul_assoc]
    calc _ = (2 * (μ * q)) / Real.exp (b * q ^ 2) := by field_simp
      _ ≤ 1 := (div_le_one h8).2 h7

end LastTools
