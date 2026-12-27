module
public import OneSixteenth.SmallGap.Data

@[expose] public section


/-! The rational certificate at target `9.964`, checked by the kernel.
For `w ∈ [i/1000, (i+1)/1000]`, `2500 ≤ i < 4000`, with `m = ⌊10 i / 1369⌋ = ⌊a/(.37)²⌋`, the row
`(i, ℓ·10¹⁰, u·10¹⁰)` gives `ℓ² m ≤ a`, `λ = amp(m) ℓ`, and `u > 0` with
`2p³(8-a)(1 - λ²/(2pc)) ≤ u²`, and the gap `4(λ-u) + A(T-c) - 7 - (1-a/3+15/162)/2 ≥ 0`. -/
namespace FangHuang
namespace SG

def pQ : ℚ := 3/25
def AQ : ℚ := (1 - pQ)^2 - 4/81
def TQ : ℚ := 9964/1000
def SC : ℚ := 10000000000

def lamQ (i l : ℕ) : ℚ := ampL (10*i/1369) * ((l:ℚ)/SC)

def rowOK (r : ℕ × ℕ × ℕ) : Bool :=
  let i := r.1; let l := r.2.1; let u := r.2.2
  let a : ℚ := (i:ℚ)/1000; let c : ℚ := ((i:ℚ)+1)/1000; let m := 10*i/1369
  decide (2500 ≤ i) && decide (i < 4000) && decide (18 ≤ m) && decide (m ≤ 29) &&
  decide (((l:ℚ)/SC)^2 * m ≤ a) && decide (0 < u) &&
  decide (2*pQ^3*(8-a)*(1 - (lamQ i l)^2/(2*pQ*c)) ≤ ((u:ℚ)/SC)^2) &&
  decide (0 ≤ 4*(lamQ i l - (u:ℚ)/SC) + AQ*(TQ-c) - 7 - (1-a/3+15/162)/2)

theorem rows0_ok : rows0.all rowOK = true := by decide +kernel
theorem rows0_idx : rows0.map Prod.fst = List.range' 2500 250 := by decide +kernel
theorem rows1_ok : rows1.all rowOK = true := by decide +kernel
theorem rows1_idx : rows1.map Prod.fst = List.range' 2750 250 := by decide +kernel
theorem rows2_ok : rows2.all rowOK = true := by decide +kernel
theorem rows2_idx : rows2.map Prod.fst = List.range' 3000 250 := by decide +kernel
theorem rows3_ok : rows3.all rowOK = true := by decide +kernel
theorem rows3_idx : rows3.map Prod.fst = List.range' 3250 250 := by decide +kernel
theorem rows4_ok : rows4.all rowOK = true := by decide +kernel
theorem rows4_idx : rows4.map Prod.fst = List.range' 3500 250 := by decide +kernel
theorem rows5_ok : rows5.all rowOK = true := by decide +kernel
theorem rows5_idx : rows5.map Prod.fst = List.range' 3750 250 := by decide +kernel

def allRows : List (ℕ × ℕ × ℕ) := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5

theorem allRows_ok : allRows.all rowOK = true := by
  simp only [allRows, List.all_append, rows0_ok, rows1_ok, rows2_ok, rows3_ok, rows4_ok, rows5_ok,
    Bool.and_self]

/-- Monotonicity of `amp(m)/√m` on `18 ≤ m ≤ 29`, and positivity. -/
def monoOK : Bool :=
  (List.range 12).all fun j => decide (0 < ampL (18+j)) &&
    (List.range 12).all fun k => !decide (j ≤ k) ||
      decide (ampL (18+j)^2 * ((18+k:ℕ):ℚ) ≤ ampL (18+k)^2 * ((18+j:ℕ):ℚ))

theorem mono_ok : monoOK = true := by decide +kernel

theorem exists_row (i : ℕ) (h1 : 2500 ≤ i) (h2 : i < 4000) : ∃ r ∈ allRows, r.1 = i := by
  have key : ∀ k < 6, ∀ L : List (ℕ × ℕ × ℕ), L.map Prod.fst = List.range' (2500 + 250*k) 250 →
      (∀ r ∈ L, r ∈ allRows) → 2500 + 250*k ≤ i → i < 2500 + 250*(k+1) → ∃ r ∈ allRows, r.1 = i := by
    intro k _ L hL hsub hk1 hk2
    have : i ∈ L.map Prod.fst := by rw [hL, List.mem_range']; exact ⟨i - (2500+250*k), by omega, by omega⟩
    obtain ⟨r, hr, e⟩ := List.mem_map.mp this
    exact ⟨r, hsub r hr, e⟩
  rcases (show i < 2750 ∨ (2750 ≤ i ∧ i < 3000) ∨ (3000 ≤ i ∧ i < 3250) ∨ (3250 ≤ i ∧ i < 3500) ∨
      (3500 ≤ i ∧ i < 3750) ∨ 3750 ≤ i by omega) with h | h | h | h | h | h
  · exact key 0 (by norm_num) rows0 rows0_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)
  · exact key 1 (by norm_num) rows1 rows1_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)
  · exact key 2 (by norm_num) rows2 rows2_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)
  · exact key 3 (by norm_num) rows3 rows3_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)
  · exact key 4 (by norm_num) rows4 rows4_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)
  · exact key 5 (by norm_num) rows5 rows5_idx (fun r hr => by simp [allRows, hr]) (by omega) (by omega)

theorem mono_pair (m M : ℕ) (h1 : 18 ≤ m) (h2 : m ≤ M) (h3 : M ≤ 29) :
    0 < ampL m ∧ 0 < ampL M ∧ ampL m ^ 2 * M ≤ ampL M ^ 2 * m := by
  have h := mono_ok
  unfold monoOK at h
  rw [List.all_eq_true] at h
  have hm := h (m - 18) (List.mem_range.mpr (by omega))
  have hM := h (M - 18) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm hM
  have e1 : 18 + (m - 18) = m := by omega
  have e2 : 18 + (M - 18) = M := by omega
  rw [e1] at hm; rw [e2] at hM
  refine ⟨hm.1, hM.1, ?_⟩
  have := hm.2 (M - 18) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  rw [e2] at this
  rcases this with h | h
  · omega
  · exact_mod_cast h

/-- The amplitude of the thinned sum (5): `Σ_{k=1}^m (-1)^(k+1) p^k C(m,k) C(2k-2,k-1) 4^(1-k)`. -/
def ampQ (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 m, (-1)^(k+1) * (3/25)^k * (m.choose k : ℚ) * ((2*k-2).choose (k-1) : ℚ) / 4^(k-1)

def fch (a b : ℕ) : ℕ := a.factorial / (b.factorial * (a - b).factorial)

def ampF (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 m, (-1)^(k+1) * (3/25)^k * (fch m k : ℚ) * (fch (2*k-2) (k-1) : ℚ) / 4^(k-1)

theorem ampQ_eq_ampF (m : ℕ) : ampQ m = ampF m := by
  unfold ampQ ampF fch
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [Nat.choose_eq_factorial_div_factorial hk.2, Nat.choose_eq_factorial_div_factorial (by omega)]

theorem ampF_table : (List.range 12).all (fun j => ampF (18+j) == ampL (18+j)) = true := by
  decide +kernel

theorem ampQ_eq_ampL (m : ℕ) (h1 : 18 ≤ m) (h2 : m ≤ 29) : ampQ m = ampL m := by
  have := List.all_eq_true.mp ampF_table (m - 18) (List.mem_range.mpr (by omega))
  rw [show 18 + (m - 18) = m by omega, beq_iff_eq] at this
  rw [ampQ_eq_ampF, this]

/-- A checked row in real form. -/
theorem rowOK_real (i l u : ℕ) (h : rowOK (i, l, u) = true) :
    2500 ≤ i ∧ i < 4000 ∧ 18 ≤ 10*i/1369 ∧ 10*i/1369 ≤ 29 ∧
    ((l:ℝ)/10000000000)^2 * ((10*i/1369 : ℕ) : ℝ) ≤ (i:ℝ)/1000 ∧ 0 < u ∧
    2 * (3/25:ℝ)^3 * (8 - (i:ℝ)/1000) * (1 - ((ampL (10*i/1369) : ℝ) * ((l:ℝ)/10000000000))^2 /
      (2 * (3/25) * (((i:ℝ)+1)/1000))) ≤ ((u:ℝ)/10000000000)^2 ∧
    0 ≤ 4 * ((ampL (10*i/1369) : ℝ) * ((l:ℝ)/10000000000) - (u:ℝ)/10000000000) +
      ((1 - 3/25)^2 - 4/81) * (9964/1000 - ((i:ℝ)+1)/1000) - 7 - (1 - (i:ℝ)/1000/3 + 15/162)/2 := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).mpr h5; simp only [SC] at this; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).mpr h7; simp only [SC, lamQ, pQ] at this; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).mpr h8; simp only [SC, lamQ, pQ, AQ, TQ] at this; push_cast at this
    exact this

/-- The certificate in real form. `h3` is (3), `h4` is (4) for every admissible pair `λ, u`, and
`hthin` is the thinned-sum bound (5) with the amplitude table. -/
theorem cert_real (w W2 Lr Q : ℝ) (hw0 : 5/2 ≤ w) (hw1 : w ≤ 4)
    (h3 : ((1 - 3/25)^2 - 4/81) * W2 ≤ 7 - 4 * Q + (1 - w/3 + 15/162)/2)
    (h4 : ∀ lam u : ℝ, 0 ≤ lam → lam ≤ Lr → 0 < u →
      2 * (3/25)^3 * (8 - w) * (1 - lam^2 / (2 * (3/25) * w)) ≤ u^2 → lam - u ≤ Q)
    (hthin : Real.sqrt (w / ⌊w / (37/100)^2⌋₊) * (ampQ ⌊w / (37/100)^2⌋₊ : ℝ) ≤ Lr) :
    W2 ≤ 9964/1000 - w := by
  obtain ⟨i, hi⟩ : ∃ i, i = min ⌊1000 * w⌋₊ 3999 := ⟨_, rfl⟩
  have hfl1 : (2500:ℝ) ≤ 1000 * w := by linarith
  have hi1 : 2500 ≤ i := by
    rw [hi]; exact le_min (Nat.le_floor (by exact_mod_cast hfl1)) (by norm_num)
  have hi2 : i < 4000 := by rw [hi]; omega
  have ha : (i:ℝ) / 1000 ≤ w := by
    have : (i:ℝ) ≤ 1000 * w := by
      have : i ≤ ⌊1000 * w⌋₊ := hi ▸ min_le_left _ _
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    linarith
  have hc : w ≤ ((i:ℝ) + 1) / 1000 := by
    rcases le_or_gt ⌊1000 * w⌋₊ 3999 with h | h
    · have e : i = ⌊1000 * w⌋₊ := by rw [hi]; exact min_eq_left h
      have := Nat.lt_floor_add_one (1000 * w)
      rw [← e] at this; linarith
    · have e : i = 3999 := by rw [hi]; exact min_eq_right h.le
      rw [e]; push_cast; linarith
  obtain ⟨⟨i', l, u⟩, hr, hri⟩ := exists_row i hi1 hi2
  dsimp only at hri
  have hok := List.all_eq_true.mp allRows_ok _ hr
  rw [hri] at hok
  clear hr hri i'
  obtain ⟨-, -, hm18, hm29, hl, hu0, hK, hgap⟩ := rowOK_real i l u hok
  clear hok
  generalize hm : 10 * i / 1369 = m at hm18 hm29 hl hK hgap
  have hmw : (m:ℝ) ≤ w / (37/100)^2 := by
    have h1 : m * 1369 ≤ 10 * i := hm ▸ Nat.div_mul_le_self _ _
    have h2 : (m:ℝ) * 1369 ≤ 10 * i := by exact_mod_cast h1
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  generalize hM : ⌊w / (37/100)^2⌋₊ = M at hthin
  have hmM : m ≤ M := hM ▸ Nat.le_floor hmw
  have hM29 : M ≤ 29 := by
    have h30 : w / (37/100)^2 < ((30:ℕ):ℝ) := by
      rw [div_lt_iff₀ (by norm_num)]; push_cast; nlinarith
    have := (Nat.floor_lt (show 0 ≤ w / (37/100)^2 by positivity)).mpr h30
    omega
  obtain ⟨am0, aM0, amono⟩ := mono_pair m M hm18 hmM hM29
  rw [ampQ_eq_ampL M (by omega) hM29] at hthin
  have am0' : (0:ℝ) < ampL m := by exact_mod_cast am0
  have aM0' : (0:ℝ) < ampL M := by exact_mod_cast aM0
  have amono' : (ampL m : ℝ)^2 * M ≤ (ampL M : ℝ)^2 * m := by exact_mod_cast amono
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hU0 : (0:ℝ) < (u:ℝ)/10000000000 := by
    have : (0:ℝ) < u := by exact_mod_cast hu0
    positivity
  generalize (ampL m : ℝ) = am at am0' amono' hK hgap
  generalize (ampL M : ℝ) = aM at aM0' amono' hthin
  generalize (u:ℝ)/10000000000 = U at hU0 hK hgap
  have hℓ0 : (0:ℝ) ≤ (l:ℝ)/10000000000 := by positivity
  generalize (l:ℝ)/10000000000 = ℓ at hℓ0 hl hK hgap
  generalize ((i:ℝ)) = a at ha hc hl hK hgap
  have hlam0 : 0 ≤ am * ℓ := mul_nonneg am0'.le hℓ0
  have hlamL : am * ℓ ≤ Lr := by
    refine le_trans ?_ hthin
    rw [show Real.sqrt (w / M) * aM = Real.sqrt (w / M * aM^2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq aM0'.le]]
    rw [Real.le_sqrt hlam0]
    have s1 : ℓ^2 ≤ w / m := by rw [le_div_iff₀ hm0]; linarith
    have s2 : am^2 / m ≤ aM^2 / M := by rw [div_le_div_iff₀ hm0 hM0]; linarith
    calc (am * ℓ)^2 = am^2 * ℓ^2 := by ring
      _ ≤ am^2 * (w / m) := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = w * (am^2 / m) := by ring
      _ ≤ w * (aM^2 / M) := mul_le_mul_of_nonneg_left s2 (by linarith)
      _ = w / M * aM^2 := by ring
    positivity
  generalize am * ℓ = lam at hlam0 hlamL hK hgap
  have hQ : lam - U ≤ Q := by
    refine h4 lam U hlam0 hlamL hU0 ?_
    have y_le : 1 - lam^2 / (2 * (3/25) * w) ≤ 1 - lam^2 / (2 * (3/25) * ((a+1)/1000)) := by
      have : lam^2 / (2 * (3/25) * ((a+1)/1000)) ≤ lam^2 / (2 * (3/25) * w) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith
    have Kw : 0 < 2 * (3/25:ℝ)^3 * (8 - w) := by nlinarith
    have Kle : 2 * (3/25:ℝ)^3 * (8 - w) ≤ 2 * (3/25:ℝ)^3 * (8 - a/1000) := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left y_le Kw.le
    generalize 1 - lam^2 / (2 * (3/25) * ((a+1)/1000)) = yc at e1 hK
    generalize 1 - lam^2 / (2 * (3/25) * w) = yw at e1
    rcases le_total 0 yc with hy | hy
    · have e2 := mul_le_mul_of_nonneg_right Kle hy
      linarith
    · have e2 := mul_nonpos_of_nonneg_of_nonpos Kw.le hy
      nlinarith
  have hA : (0:ℝ) < (1 - 3/25)^2 - 4/81 := by norm_num
  have : ((1 - 3/25)^2 - 4/81) * W2 ≤ ((1 - 3/25)^2 - 4/81) * (9964/1000 - w) := by
    linarith
  exact le_of_mul_le_mul_left this hA

end SG
end FangHuang
