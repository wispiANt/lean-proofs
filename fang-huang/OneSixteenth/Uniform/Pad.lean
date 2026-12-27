module
public import OneSixteenth.SignGeneral
public import OneSixteenth.Sign

@[expose] public section


/-! # The padded sign inequality

`pad_sign`: for a down-closed `F` at density `1/16`, `W₁ + 3τ/16 ≤ 4`. Proof: pad `X = Σ coe F{i} xᵢ` with four auxiliary signs to squared sum 4 and
apply the sign theorem (`sign_general`, Koegler's bound `exc 3 ≤ 1/8`). Padding only raises
`exc 3`, by pairing each auxiliary point with its antipode (`exc_pad`). -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem hinge_pair (u v : ℝ) :
    2 * max (|u| - 3) 0 ≤ max (|u + v| - 3) 0 + max (|u - v| - 3) 0 := by
  have h : 2 * |u| ≤ |u + v| + |u - v| := by
    have := abs_add_le (u + v) (u - v)
    rw [show u + v + (u - v) = 2 * u by ring, abs_mul, abs_two] at this
    linarith
  rcases le_total (|u| - 3) 0 with h1 | h1
  · rw [max_eq_right h1]
    linarith [le_max_right (|u + v| - 3) 0, le_max_right (|u - v| - 3) 0]
  · rw [max_eq_left h1]
    linarith [le_max_left (|u + v| - 3) 0, le_max_left (|u - v| - 3) 0]

theorem lin_append {k : ℕ} (b : Fin n → ℝ) (c : Fin k → ℝ) (x : Vertex n) (z : Vertex k) :
    lin (Fin.append b c) (Fin.append x z) = lin b x + lin c z := by
  unfold lin
  rw [Fin.sum_univ_add]
  simp only [chi_single, Fin.append_left, Fin.append_right]

theorem inner_pad {k : ℕ} (c : Fin k → ℝ) (u : ℝ) :
    (2:ℝ)^k * max (|u| - 3) 0 ≤ ∑ z : Vertex k, max (|u + lin c z| - 3) 0 := by
  have hs : ∑ z : Vertex k, max (|u + lin c z| - 3) 0 = ∑ z : Vertex k, max (|u - lin c z| - 3) 0 := by
    rw [← sum_anti (fun z => max (|u + lin c z| - 3) 0)]
    simp only [lin_anti, ← sub_eq_add_neg]
  have h2 : 2 * ∑ z : Vertex k, max (|u + lin c z| - 3) 0 =
      ∑ z : Vertex k, (max (|u + lin c z| - 3) 0 + max (|u - lin c z| - 3) 0) := by
    rw [sum_add_distrib, ← hs]; ring
  have h3 : ∑ _z : Vertex k, 2 * max (|u| - 3) 0 ≤
      ∑ z : Vertex k, (max (|u + lin c z| - 3) 0 + max (|u - lin c z| - 3) 0) :=
    sum_le_sum fun z _ => hinge_pair u (lin c z)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

theorem exc_pad {k : ℕ} (b : Fin n → ℝ) (c : Fin k → ℝ) : exc 3 b ≤ exc 3 (Fin.append b c) := by
  unfold exc ex
  rw [← (Fin.appendEquiv n k).sum_comp, Fintype.sum_prod_type]
  have hl (x : Vertex n) (z : Vertex k) : lin (Fin.append b c) ((Fin.appendEquiv n k) (x, z)) =
      lin b x + lin c z := lin_append b c x z
  simp only [hl]
  have h : (2:ℝ)^k * ∑ x : Vertex n, max (|lin b x| - 3) 0 ≤
      ∑ x : Vertex n, ∑ z : Vertex k, max (|lin b x + lin c z| - 3) 0 := by
    rw [mul_sum]; exact sum_le_sum fun x _ => inner_pad c (lin b x)
  rw [pow_add, le_div_iff₀ (by positivity)]
  have hn : (0:ℝ) < 2^n := by positivity
  calc (∑ x : Vertex n, max (|lin b x| - 3) 0) / 2^n * (2^n * 2^k)
      = (2:ℝ)^k * ∑ x : Vertex n, max (|lin b x| - 3) 0 := by field_simp
    _ ≤ _ := h

/-- The correlation of `F` with `lin b`, for `2^n = 16|F|`. -/
theorem corr16 (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (b : Fin n → ℝ)
    (hB : exc 3 b ≤ 1/8) : ∑ i, b i * coe F {i} ≤ 4 - 3/16 * tau F := by
  have h0 := card_pos16 F hF
  have h := lin_le_exc F b 3 (by norm_num)
  have hl : ∑ x ∈ F, lin b x = F.card * ∑ i, b i * coe F {i} := by
    unfold lin coe
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]; field_simp
  have ht := tau_eq16 F hF
  rw [hl, hF] at h
  have hD : ((F.filter fun x => anti x ∈ F).card : ℝ) = tau F * F.card / 16 := by
    rw [ht]; field_simp
  rw [hD] at h
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, b i * coe F {i} := ⟨_, rfl⟩
  rw [← hS] at h ⊢
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = F.card := ⟨_, rfl⟩
  rw [← hc] at h h0
  have e1 : c * S / (16 * c) = S / 16 := by field_simp
  have e2 : 3 * (c - tau F * c / 16) / (16 * c) = 3 * (1 - tau F / 16) / 16 := by field_simp
  rw [e1, e2] at h
  linarith

/-- **Padded sign inequality.** -/
theorem pad_sign (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) :
    lev F 1 + 3/16 * tau F ≤ 4 := by
  have ht0 := tau_nonneg16 F hF
  rw [lev_one]
  set W := ∑ i, coe F {i} ^ 2 with hW
  have hc0 (i : Fin n) : 0 ≤ coe F {i} := coe_nonneg F hd i
  have hc1 (i : Fin n) : coe F {i} ≤ 1 := coe_le_one F {i}
  have hW0 : 0 ≤ W := by positivity
  rcases le_or_gt W 4 with h4 | h4
  · -- pad with four coordinates `√((4 - W)/4)`
    set p := Real.sqrt ((4 - W)/4) with hp
    have hp0 : 0 ≤ p := Real.sqrt_nonneg _
    have hp2 : p^2 = (4 - W)/4 := Real.sq_sqrt (by linarith)
    have hp1 : p ≤ 1 := by nlinarith
    let a : Fin (n + 4) → ℝ := Fin.append (fun i => coe F {i}) (fun _ : Fin 4 => p)
    have ha1 : ∀ i, |a i| ≤ 1 := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [a, Fin.append_left]; rw [abs_of_nonneg (hc0 i)]; exact hc1 i
      · simp only [a, Fin.append_right]; rw [abs_of_nonneg hp0]; exact hp1
    have has : ∑ i, a i ^ 2 = 4 := by
      simp only [a, Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← hW, hp2]; push_cast; ring
    have hB := (exc_pad (fun i => coe F {i}) (fun _ : Fin 4 => p)).trans (sign_general a ha1 has)
    have := corr16 F hF (fun i => coe F {i}) hB
    rw [hW]; simp only [sq] at this ⊢; linarith
  · -- `W > 4` is impossible: scale to squared sum 4
    exfalso
    have hs0 : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
    have hs2 : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW0
    have hs4 : 2 < Real.sqrt W := by nlinarith
    set r := 2 / Real.sqrt W with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hs0]; linarith
    let a : Fin n → ℝ := fun i => r * coe F {i}
    have ha1 : ∀ i, |a i| ≤ 1 := by
      intro i; simp only [a]
      rw [abs_of_nonneg (mul_nonneg hr0 (hc0 i))]
      nlinarith [hc0 i, hc1 i]
    have has : ∑ i, a i ^ 2 = 4 := by
      simp only [a, mul_pow, ← mul_sum, ← hW, hr, div_pow, hs2]
      field_simp; norm_num
    have := corr16 F hF a (sign_general a ha1 has)
    have e : ∑ i, a i * coe F {i} = 2 * Real.sqrt W := by
      simp only [a, mul_assoc, ← sq, ← mul_sum, ← hW, hr]
      field_simp
      rw [hs2]
    rw [e] at this
    linarith

end FangHuang
