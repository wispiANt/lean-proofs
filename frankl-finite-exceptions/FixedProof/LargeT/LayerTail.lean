module

public import FixedProof.LargeT.Rows

@[expose] public section

open Finset
namespace LargeT
variable {n d m K j h : ℕ} {H R : Finset ℕ} {p : ℕ → ℝ} {q : ℝ}

/-- exponential moment on `H` of a set of fixed size in `H ∪ R` -/
theorem fixed_mgf {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ (H R : Finset ℕ) (p : ℕ → ℝ) (q : ℝ), Disjoint H R →
    (∀ x ∈ H ∪ R, p x = q) → c ≤ q → q ≤ 1 - c → ∀ (k : ℕ) (l : ℝ),
    ∑ A ∈ (H ∪ R).powersetCard k, pw (H ∪ R) p A * Real.exp (l * (A ∩ H).card) ≤
      C / √((R.card : ℝ) + 1) * (1 - q + q * Real.exp l) ^ H.card := by
  obtain ⟨C, hC, hb⟩ := bin_upper hc
  refine ⟨C, hC, fun H R p q hd hp h1 h2 k l => ?_⟩
  have hpH : ∀ x ∈ H, p x = q := fun x hx => hp x (mem_union_left _ hx)
  refine (cond hd (fun x hx => by rw [hpH x hx]; constructor <;> linarith)
    (fun j => by rw [atom_const (q := q) fun x hx => hp x (mem_union_right _ hx)]; exact hb q h1 h2 _ j)
    (by positivity) k (fun J => Real.exp (l * J.card)) fun _ => (Real.exp_pos _).le).trans (le_of_eq ?_)
  congr 1
  have h3 := sum_pw_mul H p (fun _ => Real.exp l)
  rw [prod_congr rfl (g := fun _ => 1 - q + q * Real.exp l) (fun x hx => by rw [hpH x hx]), prod_const] at h3
  rw [← h3]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_const, ← Real.exp_nat_mul, mul_comm l]

theorem sqrt_room {N h : ℕ} (hN : h ≤ N) : 1 / √(((N - h : ℕ) : ℝ) + 1) ≤ √((h:ℝ) + 1) * (1 / √((N:ℝ) + 1)) := by
  have h1 : √((N:ℝ) + 1) ≤ √((h:ℝ) + 1) * √(((N - h : ℕ) : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h2 : (h:ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (0:ℝ) ≤ h := Nat.cast_nonneg _
    rw [Nat.cast_sub hN]; nlinarith
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h1

/-- the common weight of the sets in a layer -/
noncomputable def om (n d m : ℕ) (x y : ℝ) (J : ℕ) : ℝ :=
  (x ^ J * (1 - x) ^ (m - J)) * (y ^ (d - J) * (1 - y) ^ (n - m - (d - J)))

theorem pw_layer (hm : m ≤ n) {x y : ℝ} {J : ℕ} {A : Finset ℕ} (hA : A ∈ layer n d m J) :
    pw (range n) (pv x y m) A = om n d m x y J := by
  obtain ⟨h1, h2⟩ := mem_layer.mp hA
  have h3 := sz_add hm A
  rw [sz_top h1, h2] at h3
  rw [range_split hm, pw_union (range_disj m n),
    pw_const (q := x) (fun i hi => by simp [pv, mem_range.mp hi]) inter_subset_right,
    pw_const (q := y) (fun i hi => by simp [pv, not_lt.mpr (mem_Ico.mp hi).1]) inter_subset_right,
    card_range, Nat.card_Ico]
  unfold om
  rw [show (A ∩ range m).card = J from h2, show (A ∩ Ico m n).card = d - J by omega]

theorem om_shift {x y : ℝ} (h1 : K + j ≤ m) (h2 : K + j ≤ d) (h3 : d - K ≤ n - m) :
    om n d m x y K * (x * (1 - y)) ^ j = om n d m x y (K + j) * (y * (1 - x)) ^ j := by
  unfold om
  rw [show m - K = m - (K + j) + j by omega, show d - K = d - (K + j) + j by omega,
    show n - m - (d - (K + j)) = n - m - (d - (K + j) + j) + j by omega]
  simp only [pow_add, mul_pow]; ring

theorem cancel_om {Q L o o' E X S D Z u v C : ℝ} (ho' : 0 < o') (hE : 0 < E) (hu : 0 < u) (hv : 0 < v)
    (h1 : Q * (o' * E) ≤ S * D * X * C) (h2 : u * v * D ≤ L * o) (hS : 0 ≤ S) (hX : 0 ≤ X) (hC : 0 ≤ C) (h3 : o = o' * Z) :
    Q ≤ C / (u * v) * S * X * E⁻¹ * Z * L := by
  have h4 : D ≤ L * (o' * Z) / (u * v) := by rw [le_div_iff₀ (by positivity), ← h3, mul_comm]; exact h2
  have h5 : Q * (o' * E) ≤ (C / (u * v) * S * X * E⁻¹ * Z * L) * (o' * E) := by
    calc Q * (o' * E) ≤ S * D * X * C := h1
      _ = (S * X * C) * D := by ring
      _ ≤ (S * X * C) * (L * (o' * Z) / (u * v)) := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem layer_tail {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (n m d K : ℕ) (x y : ℝ),
    N₀ ≤ m → m + N₀ ≤ n → K ≤ d → x * m = K → y * (n - m) = d - K → c ≤ x → x ≤ 1 - c → c ≤ y → y ≤ 1 - c →
    (0:ℝ) < (layer n d m K).card ∧
    ∀ (j h : ℕ) (l B : ℝ) (Q : Finset (Finset ℕ)), Q ⊆ layer n d m (K + j) →
    (h ≤ m → (∀ A ∈ Q, B ≤ l * (A ∩ Ico (m - h) m).card) →
      (Q.card : ℝ) ≤ C * √((h:ℝ) + 1) * (1 - x + x * Real.exp l) ^ h * (Real.exp B)⁻¹ *
        (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) ∧
    (m + h ≤ n → (∀ A ∈ Q, B ≤ l * (A ∩ Ico m (m + h)).card) →
      (Q.card : ℝ) ≤ C * √((h:ℝ) + 1) * (1 - y + y * Real.exp l) ^ h * (Real.exp B)⁻¹ *
        (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) := by
  obtain ⟨C, hC, hF⟩ := fixed_mgf hc
  obtain ⟨c₁, h1, N₀, hL⟩ := bin_lower hc one_pos
  refine ⟨C ^ 2 / (c₁ * c₁), by positivity, N₀, fun n m d K x y hm hn hKd hx hy x0 x1 y0 y1 => ?_⟩
  have hmn : m ≤ n := by omega
  have nm : (((n - m : ℕ) : ℕ) : ℝ) = n - m := Nat.cast_sub hmn
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have x1p : 0 < 1 - x := by linarith
  have y1p : 0 < 1 - y := by linarith
  obtain ⟨-, l1⟩ := hL x x0 x1 m K hm (by rw [← hx]; simp [mul_comm])
  obtain ⟨hdn, l2⟩ := hL y y0 y1 (n - m) (d - K) (by omega) (by rw [nm, Nat.cast_sub hKd, ← hy]; simp [mul_comm])
  rw [nm] at l2
  have low : c₁ * c₁ * (1 / √((m:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) ≤ (layer n d m K).card * om n d m x y K := by
    have e1 : ∑ A ∈ layer n d m K, pw (range n) (pv x y m) A = (layer n d m K).card * om n d m x y K := by
      rw [sum_congr rfl fun A hA => pw_layer hmn hA, sum_const, nsmul_eq_mul]
    rw [← e1, layer_weight hmn hKd (x := x) (y := y) (fun i hi => by simp [pv, hi]) fun i hi => by simp [pv, not_lt.mpr hi]]
    calc _ = (c₁ / √((m:ℝ) + 1)) * (c₁ / √((n:ℝ) - m + 1)) := by ring
      _ ≤ _ := mul_le_mul l1 l2 (by positivity) (bin_nonneg xp.le (by linarith) _ _)
  have ompos : ∀ J, 0 < om n d m x y J := fun J => by unfold om; positivity
  have nm0 : (0:ℝ) ≤ n - m := by rw [← nm]; exact Nat.cast_nonneg _
  refine ⟨?_, fun j h l B Q hQ => ?_⟩
  · have : (0:ℝ) < (layer n d m K).card * om n d m x y K := lt_of_lt_of_le (by positivity) low
    exact pos_of_mul_pos_left this (ompos K).le
  rcases Q.eq_empty_or_nonempty with hQ0 | ⟨A₀, hA₀⟩
  · rw [hQ0, card_empty, Nat.cast_zero]
    constructor <;> intro _ _ <;> positivity
  obtain ⟨g1, g2⟩ := mem_layer.mp (hQ hA₀)
  have g3 : K + j ≤ m := by rw [← g2]; exact sz_le m A₀
  have g4 : K + j ≤ d := by rw [← g2]; exact sz_le_card g1
  have hZ : om n d m x y K = om n d m x y (K + j) * (y * (1 - x) / (x * (1 - y))) ^ j := by
    have := om_shift (n := n) (x := x) (y := y) g3 g4 hdn
    rw [div_pow, mul_div_assoc', eq_div_iff (by positivity)]; exact this
  -- the weight of `Q` is at most the exponential moment
  have markov : ∀ (f g : Finset ℕ → ℝ), (∀ A, 0 ≤ f A) → (∀ A, 0 ≤ g A) →
      (∀ A ∈ Q, Real.exp B ≤ f (A ∩ range m) * g (A ∩ Ico m n)) →
      (Q.card : ℝ) * (om n d m x y (K + j) * Real.exp B) ≤
        (∑ J ∈ (range m).powersetCard (K + j), pw (range m) (pv x y m) J * f J) *
          ∑ J ∈ (Ico m n).powersetCard (d - (K + j)), pw (Ico m n) (pv x y m) J * g J := by
    intro f g hf hg hB
    rw [← layer_sum hmn g4 (pv x y m) f g]
    calc (Q.card : ℝ) * (om n d m x y (K + j) * Real.exp B) = ∑ A ∈ Q, om n d m x y (K + j) * Real.exp B := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ Q, pw (range n) (pv x y m) A * (f (A ∩ range m) * g (A ∩ Ico m n)) := by
          refine sum_le_sum fun A hA => ?_
          rw [pw_layer hmn (hQ hA)]
          exact mul_le_mul_of_nonneg_left (hB A hA) (ompos _).le
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg hQ fun A hA _ => ?_
          rw [pw_layer hmn hA]
          exact mul_nonneg (ompos _).le (mul_nonneg (hf _) (hg _))
  have pin : ∀ i ∈ range m, pv x y m i = x := fun i hi => by simp [pv, mem_range.mp hi]
  have pout : ∀ i ∈ Ico m n, pv x y m i = y := fun i hi => by simp [pv, not_lt.mpr (mem_Ico.mp hi).1]
  have whole_in : ∑ J ∈ (range m).powersetCard (K + j), pw (range m) (pv x y m) J * 1 ≤ C * (1 / √((m:ℝ) + 1)) := by
    have h2 := hF ∅ (range m) (pv x y m) x (disjoint_empty_left _) (by rw [empty_union]; exact pin) x0 x1 (K + j) 0
    simpa [div_eq_mul_inv] using h2
  have whole_out : ∑ J ∈ (Ico m n).powersetCard (d - (K + j)), pw (Ico m n) (pv x y m) J * 1 ≤ C * (1 / √((n:ℝ) - m + 1)) := by
    have h2 := hF ∅ (Ico m n) (pv x y m) y (disjoint_empty_left _) (by rw [empty_union]; exact pout) y0 y1 (d - (K + j)) 0
    simpa [div_eq_mul_inv, nm] using h2
  have nn_out : 0 ≤ ∑ J ∈ (Ico m n).powersetCard (d - (K + j)), pw (Ico m n) (pv x y m) J * 1 :=
    sum_nonneg fun J _ => mul_nonneg (pw_nonneg (fun i hi => by rw [pout i hi]; constructor <;> linarith) _) zero_le_one
  constructor
  · intro hh hB
    have hset : range m = Ico (m - h) m ∪ range (m - h) := by ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdis : Disjoint (Ico (m - h) m) (range (m - h)) := (range_disj (m - h) m).symm
    have h2 := hF (Ico (m - h) m) (range (m - h)) (pv x y m) x hdis (by rw [← hset]; exact pin) x0 x1 (K + j) l
    rw [← hset, Nat.card_Ico, card_range, show m - (m - h) = h by omega] at h2
    have h3 := markov (fun J => Real.exp (l * (J ∩ Ico (m - h) m).card)) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
      (fun _ => zero_le_one) fun A hA => by
        rw [mul_one, inter_assoc, inter_eq_right.mpr (fun i hi => mem_range.mpr (mem_Ico.mp hi).2 : Ico (m - h) m ⊆ range m)]
        exact Real.exp_le_exp.mpr (hB A hA)
    have X0 : 0 ≤ 1 - x + x * Real.exp l := by positivity
    refine cancel_om (D := 1 / √((m:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) (ompos _) (Real.exp_pos _) h1 h1 ?_ low
      (Real.sqrt_nonneg _) (pow_nonneg X0 h) (by positivity) hZ
    calc _ ≤ _ := h3
      _ ≤ (C / √(((m - h : ℕ) : ℝ) + 1) * (1 - x + x * Real.exp l) ^ h) * (C * (1 / √((n:ℝ) - m + 1))) :=
          mul_le_mul h2 whole_out nn_out (by positivity)
      _ = (1 / √(((m - h : ℕ) : ℝ) + 1)) * (C ^ 2 * (1 - x + x * Real.exp l) ^ h * (1 / √((n:ℝ) - m + 1))) := by ring
      _ ≤ (√((h:ℝ) + 1) * (1 / √((m:ℝ) + 1))) * (C ^ 2 * (1 - x + x * Real.exp l) ^ h * (1 / √((n:ℝ) - m + 1))) :=
          mul_le_mul_of_nonneg_right (sqrt_room hh) (by positivity)
      _ = _ := by ring
  · intro hh hB
    have hset : Ico m n = Ico m (m + h) ∪ Ico (m + h) n := by ext i; simp only [mem_union, mem_Ico]; omega
    have hdis : Disjoint (Ico m (m + h)) (Ico (m + h) n) := disjoint_left.mpr fun i h1 h2 => by
      have := (mem_Ico.mp h1).2; have := (mem_Ico.mp h2).1; omega
    have h2 := hF (Ico m (m + h)) (Ico (m + h) n) (pv x y m) y hdis (by rw [← hset]; exact pout) y0 y1 (d - (K + j)) l
    rw [← hset, Nat.card_Ico, Nat.card_Ico, show m + h - m = h by omega, show n - (m + h) = n - m - h by omega] at h2
    have h3 := markov (fun _ => 1) (fun J => Real.exp (l * (J ∩ Ico m (m + h)).card)) (fun _ => zero_le_one)
      (fun _ => (Real.exp_pos _).le) fun A hA => by
        rw [one_mul, inter_assoc, inter_eq_right.mpr (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1, by
          have := (mem_Ico.mp hi).2; omega⟩ : Ico m (m + h) ⊆ Ico m n)]
        exact Real.exp_le_exp.mpr (hB A hA)
    have X0 : 0 ≤ 1 - y + y * Real.exp l := by positivity
    refine cancel_om (D := 1 / √((m:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) (ompos _) (Real.exp_pos _) h1 h1 ?_ low
      (Real.sqrt_nonneg _) (pow_nonneg X0 h) (by positivity) hZ
    have hr := sqrt_room (show h ≤ n - m by omega)
    rw [nm] at hr
    have nn2 : 0 ≤ ∑ J ∈ (Ico m n).powersetCard (d - (K + j)), pw (Ico m n) (pv x y m) J * Real.exp (l * (J ∩ Ico m (m + h)).card) :=
      sum_nonneg fun J _ => mul_nonneg (pw_nonneg (fun i hi => by rw [pout i hi]; constructor <;> linarith) _) (Real.exp_pos _).le
    calc _ ≤ _ := h3
      _ ≤ (C * (1 / √((m:ℝ) + 1))) * (C / √(((n - m - h : ℕ) : ℝ) + 1) * (1 - y + y * Real.exp l) ^ h) :=
          mul_le_mul whole_in h2 nn2 (by positivity)
      _ = (1 / √(((n - m - h : ℕ) : ℝ) + 1)) * (C ^ 2 * (1 - y + y * Real.exp l) ^ h * (1 / √((m:ℝ) + 1))) := by ring
      _ ≤ (√((h:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) * (C ^ 2 * (1 - y + y * Real.exp l) ^ h * (1 / √((m:ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring

end LargeT
