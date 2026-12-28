module

public import Mathlib.Tactic
public import Joined.LastTools.SlicePair
public import Joined.Window.Statements

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

private theorem exchange_moments {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {b : Fin n → ℝ} (hb : Centered b) {X : Row n} (hX : X ∈ slice n k) :
    let κ := (n : ℝ) / (k * ((n : ℝ) - k))
    expectation (exchanges X) (exchangeDelta b) = -κ * score b X ∧
    expectation (exchanges X) (fun xy => (exchangeDelta b xy)^2) / (2 * κ) =
      (((n : ℝ) - 2 * k) * (∑ i ∈ X, (b i)^2) + k * (∑ i, (b i)^2) +
        2 * (score b X)^2) / (2 * n) := by
  have hcard : X.card = k := (mem_powersetCard.mp hX).2
  have hco : (Xᶜ.card : ℝ) = (n : ℝ) - k := by
    rw [card_compl, Fintype.card_fin, hcard, Nat.cast_sub hkn.le]
  have hsum : ∑ y ∈ Xᶜ, b y = -(∑ y ∈ X, b y) := by
    have h := Finset.sum_add_sum_compl X b
    rw [show ∑ x, b x = 0 from hb] at h
    linarith
  have hsq : ∑ y ∈ Xᶜ, b y ^ 2 = (∑ y, b y ^ 2) - ∑ y ∈ X, b y ^ 2 := by
    have h := Finset.sum_add_sum_compl X (fun y => b y ^ 2)
    linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hnR : (0 : ℝ) < n := by linarith
  dsimp only
  constructor
  · simp only [expectation, exchanges, exchangeDelta, score, card_product,
      Nat.cast_mul, sum_product, sum_sub_distrib, sum_const, nsmul_eq_mul,
      hco, hcard, hsum, ← mul_sum]
    field_simp
    <;> ring
  · have hs : ∀ x y, (b y - b x)^2 = b x ^ 2 - 2 * b x * b y + b y ^ 2 := by
      intros
      ring
    simp only [expectation, exchanges, exchangeDelta, score, card_product,
      Nat.cast_mul, sum_product, hs, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul, ← mul_sum, hsum, hsq, hco, hcard, ← sum_mul]
    field_simp
    <;> ring

private theorem sliceExpectation_eq {n k : ℕ} (f : Row n → ℝ) :
    expectation (slice n k) f = LastTools.smean (Finset.univ : Row n) k f := by
  rw [LastTools.smean_eq]
  simp [expectation, slice, card_powersetCard]

private theorem sliceVariance_score {n k : ℕ} (hk : k ≤ n) {b : Fin n → ℝ}
    (hb : Centered b) :
    sliceVariance k (score b) =
      LastTools.vfac (Finset.univ : Row n) k * (∑ i, b i ^ 2) := by
  have hm := LastTools.smean_linear (M := (Finset.univ : Row n)) (k := k) (by simpa using hk) b
  have hmean : expectation (slice n k) (score b) = 0 := by
    rw [sliceExpectation_eq]
    change LastTools.smean (Finset.univ : Row n) k (fun X => ∑ x ∈ X, b x) = 0
    rw [hm, show ∑ i, b i = 0 from hb, mul_zero]
  unfold sliceVariance
  rw [hmean]
  simp only [sub_zero, sliceExpectation_eq]
  exact LastTools.smean_sq' (by simpa using hk) hb

private theorem exchange_pairing {n k : ℕ} (hk0 : 0 < k) (hk : k < n)
    {b b' : Fin n → ℝ} (hb' : Centered b') (h : ℝ → ℝ) :
    let κ := (n : ℝ) / (k * ((n : ℝ) - k))
    expectation (slice n k) (fun X => score b' X * h (score b X)) =
      expectation (slice n k) (fun X =>
        expectation (exchanges X) (fun xy =>
          exchangeDelta b' xy * (h (score b X + exchangeDelta b xy) -
            h (score b X)))) / (2 * κ) := by
  classical
  let M : Row n := Finset.univ
  let W := LastTools.tripW M k
  have hkM : k < M.card := by simpa [M] using hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  have hnR : (0 : ℝ) < n := by linarith
  let κ := (n : ℝ) / (k * ((n : ℝ) - k))
  have hκ : 0 < κ := div_pos hnR (mul_pos hkR hnk)
  have hbridge (f : Row n → Fin n → Fin n → ℝ) :
      (∑ T ∈ LastTools.trip M k, W * f T.1 T.2.1 T.2.2) =
        expectation (slice n k) (fun X => expectation (exchanges X) (fun xy =>
          f X xy.1 xy.2)) := by
    rw [LastTools.sum_trip (fun X x y => W * f X x y)]
    unfold expectation
    rw [sum_div]
    refine sum_congr rfl fun X hX => ?_
    have hXcard : X.card = k := (mem_powersetCard.mp hX).2
    have hco : (Xᶜ.card : ℝ) = (n : ℝ) - k := by
      rw [card_compl, Fintype.card_fin, hXcard, Nat.cast_sub hk.le]
    have hslice : ((slice n k).card : ℝ) = (n.choose k : ℝ) := by
      simp [slice, card_powersetCard]
    have hcX : M \ X = Xᶜ := by ext x; simp [M]
    rw [hcX]
    simp only [exchanges, sum_product, card_product, Nat.cast_mul,
      hco, hXcard, ← mul_sum, hslice]
    dsimp [W, LastTools.tripW, M]
    simp only [Fintype.card_fin]
    have hchoose : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk.le).ne'
    field_simp [hchoose, hkR.ne', hnk.ne']
    <;> ring
  let A := ∑ T ∈ LastTools.trip M k, W * ((b' T.2.2 - b' T.2.1) * h (score b T.1))
  let B := ∑ T ∈ LastTools.trip M k,
    W * ((b' T.2.2 - b' T.2.1) * h (score b (insert T.2.2 (T.1.erase T.2.1))))
  have hAB : B = -A := by
    have e := LastTools.sum_trip_symm (M := M) (k := k)
      (fun X Y => W * ((score b' Y - score b' X) * h (score b Y)))
    rw [← sum_neg_distrib]
    convert e using 1 <;> apply sum_congr rfl <;> intro T hT
    all_goals
      obtain ⟨_, hx, _, hy⟩ := LastTools.mem_trip.mp hT
      simp only [score, LastTools.sum_exch hx hy]
      ring
  have hA : A = -κ * expectation (slice n k) (fun X => score b' X * h (score b X)) := by
    rw [show A = _ from hbridge (fun X x y => (b' y - b' x) * h (score b X))]
    unfold expectation
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    have he : expectation (exchanges X) (exchangeDelta b') = -κ * score b' X :=
      (exchange_moments hk0 hk hb' hX).1
    rw [← mul_assoc, ← he, expectation, div_mul_eq_mul_div, sum_mul]
    rfl
  have e : expectation (slice n k) (fun X => expectation (exchanges X)
      (fun xy => exchangeDelta b' xy * (h (score b X + exchangeDelta b xy) -
        h (score b X)))) = B - A := by
    rw [← hbridge (fun X x y => exchangeDelta b' (x,y) *
      (h (score b X + exchangeDelta b (x,y)) - h (score b X)))]
    dsimp only [B, A]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨_, hx, _, hy⟩ := LastTools.mem_trip.mp hT
    simp only [score, exchangeDelta, LastTools.sum_exch hx hy]
    rw [show (∑ x ∈ T.1, b x) + (b T.2.2 - b T.2.1) =
      (∑ x ∈ T.1, b x) - (b T.2.1 - b T.2.2) by ring]
    ring
  dsimp only
  rw [e, hAB, hA]
  change _ = _ / (2 * κ)
  apply (eq_div_iff (mul_ne_zero (by norm_num) hκ.ne')).2
  ring


theorem exchange_identity : Stmt_2_11 := by
  intro n k hk0 hkn b b' hb hb'
  dsimp only
  constructor
  · intro X hX
    obtain ⟨hmean, hsq⟩ := exchange_moments hk0 hkn hb hX
    refine ⟨hmean, hsq, ?_⟩
    rw [hsq, sliceVariance_score hkn.le hb]
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
    simp only [LastTools.vfac, card_univ, Fintype.card_fin]
    field_simp [hn.ne', hn1.ne']
    <;> ring
  · exact exchange_pairing hk0 hkn hb'

/-- The shared exchange identities written with elementary sums and
products so their exported numeral proofs agree. -/
def ExchangeStatement : Prop :=
  ∀ n k : ℕ, 0 < k → k < n →
    ∀ b b' : Fin n → ℝ, Centered b → Centered b' →
      let p := (k : ℝ) / n
      let κ := (n : ℝ) / (k * ((n : ℝ) - k))
      let U := score b
      let U' := score b'
      let σsq := sliceVariance k U
      let Δ := exchangeDelta b
      let Δ' := exchangeDelta b'
      (∀ X ∈ slice n k,
        expectation (exchanges X) Δ = -κ * U X ∧
        expectation (exchanges X) (fun xy => Δ xy * Δ xy) / (κ + κ) =
          (((n : ℝ) - ((k : ℝ) + k)) * (∑ i ∈ X, b i * b i) + k * (∑ i, b i * b i) + (U X * U X + U X * U X)) /
          ((n : ℝ) + n) ∧
        expectation (exchanges X) (fun xy => Δ xy * Δ xy) / (κ + κ) =
          σsq + (1 - (p + p)) * ((∑ i ∈ X, b i * b i) - p * (∑ i, b i * b i)) / (1 + 1) +
            (U X * U X - σsq) / n) ∧
      ∀ h : ℝ → ℝ, expectation (slice n k) (fun X => U' X * h (U X)) =
        expectation (slice n k) (fun X =>
          expectation (exchanges X) (fun xy => Δ' xy * (h (U X + Δ xy) - h (U X)))) / (κ + κ)

theorem exchange_identity_comparison : ExchangeStatement := by
  simpa only [ExchangeStatement, Stmt_2_11, pow_two, two_mul, one_add_one_eq_two] using
    exchange_identity

end WindowCompare
