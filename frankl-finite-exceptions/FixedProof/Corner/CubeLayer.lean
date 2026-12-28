module

public import FixedProof.LargeT.Member

@[expose] public section

/-! Counting in one layer through an event for the labels of one half of a piece, and tail sums that stay small although
the rate goes to `0`. `layer_ev` generalizes `LargeT.layer_tail` (same proof). -/
open Finset
namespace Corner.Cube
open LargeT

theorem half_room {M R : ℕ} (h : M ≤ 4 * R + 3) : 1 / √((R:ℝ) + 1) ≤ 2 * (1 / √((M:ℝ) + 1)) := by
  have h1 : √((M:ℝ) + 1) ≤ 2 * √((R:ℝ) + 1) := by
    rw [show (2:ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq]; norm_num, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (M:ℝ) ≤ 4 * R + 3 := by exact_mod_cast h
    linarith
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

open Classical in
/-- the weight of an event under independent labels of rate `q` -/
noncomputable def wt (H : Finset ℕ) (q : ℝ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ J ∈ H.powerset, pw H (fun _ => q) J * if E J then 1 else 0

theorem wt_nonneg {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (H : Finset ℕ) (E : Finset ℕ → Prop) : 0 ≤ wt H q E :=
  sum_nonneg fun J _ => mul_nonneg (pw_nonneg (fun _ _ => ⟨q0, q1⟩) J) (by positivity)

open Classical in
theorem layer_ev {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (n m d K : ℕ) (x y : ℝ),
    N₀ ≤ m → m + N₀ ≤ n → K ≤ d → x * m = K → y * (n - m) = d - K → c ≤ x → x ≤ 1 - c → c ≤ y → y ≤ 1 - c →
    ∀ (j : ℕ) (Q : Finset (Finset ℕ)), Q ⊆ layer n d m (K + j) → ∀ (H : Finset ℕ) (E : Finset ℕ → Prop),
    (∀ A ∈ Q, E (A ∩ H)) →
    (H ⊆ range m → m ≤ 4 * (range m \ H).card + 3 →
      (Q.card : ℝ) ≤ C * wt H x E * (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) ∧
    (H ⊆ Ico m n → n - m ≤ 4 * (Ico m n \ H).card + 3 →
      (Q.card : ℝ) ≤ C * wt H y E * (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) := by
  obtain ⟨C, hC, hb⟩ := bin_upper hc
  obtain ⟨c₁, h1, N₀, hL⟩ := bin_lower hc one_pos
  refine ⟨2 * C ^ 2 / (c₁ * c₁), by positivity, N₀, fun n m d K x y hm hn hKd hx hy x0 x1 y0 y1 j Q hQ H E hE => ?_⟩
  have hmn : m ≤ n := by omega
  have nm : (((n - m : ℕ) : ℕ) : ℝ) = n - m := Nat.cast_sub hmn
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have x1p : 0 < 1 - x := by linarith
  have y1p : 0 < 1 - y := by linarith
  have WX := wt_nonneg xp.le (by linarith) H E
  have WY := wt_nonneg yp.le (by linarith) H E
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
  rcases Q.eq_empty_or_nonempty with hQ0 | ⟨A₀, hA₀⟩
  · rw [hQ0, card_empty, Nat.cast_zero]
    constructor <;> intro _ _ <;> positivity
  obtain ⟨g1, g2⟩ := mem_layer.mp (hQ hA₀)
  have g3 : K + j ≤ m := by rw [← g2]; exact sz_le m A₀
  have g4 : K + j ≤ d := by rw [← g2]; exact sz_le_card g1
  have hZ : om n d m x y K = om n d m x y (K + j) * (y * (1 - x) / (x * (1 - y))) ^ j := by
    have := om_shift (n := n) (x := x) (y := y) g3 g4 hdn
    rw [div_pow, mul_div_assoc', eq_div_iff (by positivity)]; exact this
  have count : ∀ (f g : Finset ℕ → ℝ), (∀ A, 0 ≤ f A) → (∀ A, 0 ≤ g A) → (∀ A ∈ Q, 1 ≤ f (A ∩ range m) * g (A ∩ Ico m n)) →
      (Q.card : ℝ) * (om n d m x y (K + j) * 1) ≤
        (∑ J ∈ (range m).powersetCard (K + j), pw (range m) (pv x y m) J * f J) *
          ∑ J ∈ (Ico m n).powersetCard (d - (K + j)), pw (Ico m n) (pv x y m) J * g J := by
    intro f g hf hg hB
    rw [← layer_sum hmn g4 (pv x y m) f g]
    calc (Q.card : ℝ) * (om n d m x y (K + j) * 1) = ∑ A ∈ Q, om n d m x y (K + j) * 1 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ Q, pw (range n) (pv x y m) A * (f (A ∩ range m) * g (A ∩ Ico m n)) := by
          refine sum_le_sum fun A hA => ?_
          rw [pw_layer hmn (hQ hA)]
          exact mul_le_mul_of_nonneg_left (hB A hA) (ompos _).le
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg hQ fun A hA _ => ?_
          rw [pw_layer hmn hA]
          exact mul_nonneg (ompos _).le (mul_nonneg (hf _) (hg _))
  -- one piece `I = H ∪ R` of rate `q`
  have piece : ∀ (I H : Finset ℕ) (q : ℝ), (∀ i ∈ I, pv x y m i = q) → c ≤ q → q ≤ 1 - c → H ⊆ I →
      ∀ (E : Finset ℕ → Prop) (k : ℕ), ∑ J ∈ I.powersetCard k, pw I (pv x y m) J * (if E (J ∩ H) then 1 else 0) ≤
        C / √(((I \ H).card : ℝ) + 1) * wt H q E := by
    intro I H q hI q0 q1 hH E k
    have h2 := cond (H := H) (R := I \ H) (p := pv x y m) disjoint_sdiff
      (fun i hi => by rw [hI i (hH hi)]; constructor <;> linarith) (M := C / √(((I \ H).card : ℝ) + 1))
      (fun j => by rw [atom_const (q := q) fun i hi => hI i (mem_sdiff.mp hi).1]; exact hb q q0 q1 _ j) (by positivity)
      k (fun J => if E J then 1 else 0) (fun J => by positivity)
    rw [union_sdiff_of_subset hH] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun J _ => ?_
    congr 1
    exact prod_congr rfl fun i hi => by rw [hI i (hH hi)]
  have wone : ∀ q : ℝ, wt ∅ q (fun _ => True) = 1 := fun q => by simp [wt, pw]
  have pin : ∀ i ∈ range m, pv x y m i = x := fun i hi => by simp [pv, mem_range.mp hi]
  have pout : ∀ i ∈ Ico m n, pv x y m i = y := fun i hi => by simp [pv, not_lt.mpr (mem_Ico.mp hi).1]
  have nn : ∀ (I : Finset ℕ) (q : ℝ), (∀ i ∈ I, pv x y m i = q) → c ≤ q → q ≤ 1 - c → ∀ (f : Finset ℕ → ℝ), (∀ J, 0 ≤ f J) → ∀ k,
      0 ≤ ∑ J ∈ I.powersetCard k, pw I (pv x y m) J * f J := fun I q hI q0 q1 f hf k =>
    sum_nonneg fun J _ => mul_nonneg (pw_nonneg (fun i hi => by rw [hI i hi]; constructor <;> linarith) _) (hf J)
  constructor
  · intro hH hR
    have h2 := piece (range m) H x pin x0 x1 hH E (K + j)
    have h3 := piece (Ico m n) ∅ y pout y0 y1 (empty_subset _) (fun _ => True) (d - (K + j))
    rw [wone, mul_one, sdiff_empty, Nat.card_Ico, nm] at h3
    simp only [ite_true] at h3
    have h4 := count (fun J => if E (J ∩ H) then 1 else 0) (fun _ => 1) (fun _ => by positivity) (fun _ => zero_le_one)
      fun A hA => by
        rw [inter_assoc, inter_eq_right.mpr hH, ite_eq_left (hE A hA)]; simp
    refine (cancel_om (D := 1 / √((m:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) (C := 2 * C ^ 2) (S := 1) (X := wt H x E) (ompos (K+j)) one_pos h1 h1 ?_ low
      zero_le_one WX (by positivity) hZ).trans (le_of_eq (by ring))
    calc _ ≤ _ := h4
      _ ≤ (C / √(((range m \ H).card : ℝ) + 1) * wt H x E) * (C / √((n:ℝ) - m + 1)) :=
          mul_le_mul h2 h3 (nn _ y pout y0 y1 _ (fun _ => zero_le_one) _) (by positivity)
      _ = (1 / √(((range m \ H).card : ℝ) + 1)) * (C ^ 2 * wt H x E * (1 / √((n:ℝ) - m + 1))) := by ring
      _ ≤ (2 * (1 / √((m:ℝ) + 1))) * (C ^ 2 * wt H x E * (1 / √((n:ℝ) - m + 1))) :=
          mul_le_mul_of_nonneg_right (half_room hR) (by positivity)
      _ = _ := by ring
  · intro hH hR
    have h2 := piece (Ico m n) H y pout y0 y1 hH E (d - (K + j))
    have h3 := piece (range m) ∅ x pin x0 x1 (empty_subset _) (fun _ => True) (K + j)
    rw [wone, mul_one, sdiff_empty, card_range] at h3
    simp only [ite_true] at h3
    have h4 := count (fun _ => 1) (fun J => if E (J ∩ H) then 1 else 0) (fun _ => zero_le_one) (fun _ => by positivity)
      fun A hA => by
        rw [inter_assoc, inter_eq_right.mpr hH, ite_eq_left (hE A hA)]; simp
    have hr := half_room hR
    rw [nm] at hr
    refine (cancel_om (D := 1 / √((m:ℝ) + 1) * (1 / √((n:ℝ) - m + 1))) (C := 2 * C ^ 2) (S := 1) (X := wt H y E) (ompos (K+j)) one_pos h1 h1 ?_ low
      zero_le_one WY (by positivity) hZ).trans (le_of_eq (by ring))
    calc _ ≤ _ := h4
      _ ≤ (C / √((m:ℝ) + 1)) * (C / √(((Ico m n \ H).card : ℝ) + 1) * wt H y E) :=
          mul_le_mul h3 h2 (nn _ y pout y0 y1 _ (fun _ => by positivity) _) (by positivity)
      _ = (1 / √(((Ico m n \ H).card : ℝ) + 1)) * (C ^ 2 * wt H y E * (1 / √((m:ℝ) + 1))) := by ring
      _ ≤ (2 * (1 / √((n:ℝ) - m + 1))) * (C ^ 2 * wt H y E * (1 / √((m:ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring

theorem geom_le {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ) : ∑ v ∈ S, Real.exp (-(κ * v)) ≤ 1 + 1 / κ := by
  have h1 : Real.exp (-κ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h0 := Real.exp_pos (-κ)
  have e : ∀ v : ℕ, Real.exp (-(κ * v)) = Real.exp (-κ) ^ v := fun v => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  refine ((summable_geometric_of_lt_one h0.le h1).sum_le_tsum S fun _ _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one h0.le h1]
  have h2 : Real.exp (-κ) ≤ 1 / (1 + κ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp κ])
  have h3 : κ / (1 + κ) ≤ 1 - Real.exp (-κ) := by
    have : κ / (1 + κ) = 1 - 1 / (1 + κ) := by field_simp; ring
    linarith
  calc _ ≤ (κ / (1 + κ))⁻¹ := inv_anti₀ (by positivity) h3
    _ = _ := by field_simp; ring

/-- tails beyond a fixed share of `m` are small as soon as `m h²` is large compared to `log m` -/
theorem far_sum {κ D : ℝ} (hκ : 0 < κ) (hD : 0 < D) : ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
    A ≤ m * h ^ 2 → A * Real.log m ≤ m * h ^ 2 → ∀ Y : ℕ, m ≤ 9 * Y → ∀ N : ℕ,
    ∑ u ∈ Ioc Y N, D * √((u:ℝ) + 1) * Real.exp (-(κ * h ^ 2 * u)) ≤ 1 / 16 := by
  obtain ⟨G, hG⟩ : ∃ G, G = 16 * (D * (1 + 4 / κ) ^ 2) := ⟨_, rfl⟩
  refine ⟨1 + 54 / κ + G, by rw [hG]; positivity, fun m h h0 h1 a1 a2 Y hY N => ?_⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have k0 : 0 < 54 / κ := by positivity
  have h2 : 0 < h ^ 2 := by positivity
  have h21 : h ^ 2 ≤ 1 := by nlinarith
  have m1 : (1:ℝ) ≤ m * h ^ 2 := by linarith
  have mpos : (0:ℝ) < m := by
    by_contra hcon
    have : (m:ℝ) * h ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) h2.le
    linarith
  have mm : (m:ℝ) * h ^ 2 ≤ m := mul_le_of_le_one_right mpos.le h21
  have lm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  obtain ⟨l, hl⟩ : ∃ l, l = κ * h ^ 2 / 4 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have il : 1 / l ≤ 4 / κ * m := by
    rw [hl, div_le_iff₀ (by positivity)]
    calc (1:ℝ) ≤ m * h ^ 2 := m1
      _ = _ := by field_simp
  have il2 : 1 / l + 1 ≤ (1 + 4 / κ) * m := by linarith
  have hYr : (m:ℝ) ≤ 9 * Y := by exact_mod_cast hY
  have small : Real.exp (-(2 * l * Y)) ≤ ((m:ℝ) ^ 3)⁻¹ := by
    have e1 : 3 * Real.log m ≤ 2 * l * Y := by
      have h3 : 54 / κ * Real.log m ≤ m * h ^ 2 := le_trans (by gcongr; linarith) a2
      rw [div_mul_eq_mul_div, div_le_iff₀ hκ] at h3
      have h4 : (m:ℝ) * h ^ 2 * κ ≤ 9 * Y * h ^ 2 * κ := by gcongr
      rw [hl]; linarith
    calc _ ≤ Real.exp (-(3 * Real.log m)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log mpos]
  calc _ ≤ ∑ u ∈ Ioc Y N, D * (1 / l + 1) * Real.exp (-(2 * l * Y)) * Real.exp (-(l * u)) := by
        refine sum_le_sum fun u hu => ?_
        have h5 : (Y:ℝ) ≤ u := by exact_mod_cast (mem_Ioc.mp hu).1.le
        calc _ ≤ D * ((1 / l + 1) * Real.exp (l * u)) * Real.exp (-(κ * h ^ 2 * u)) := by
              have := sqrt_exp l0 u; gcongr
          _ = D * (1 / l + 1) * Real.exp (l * u + -(κ * h ^ 2 * u)) := by rw [Real.exp_add]; ring
          _ ≤ D * (1 / l + 1) * Real.exp (-(2 * l * Y) + -(l * u)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : κ * h ^ 2 = 4 * l := by rw [hl]; ring
              rw [this]; linarith [mul_le_mul_of_nonneg_left h5 l0.le]
          _ = _ := by rw [Real.exp_add]; ring
    _ ≤ D * (1 / l + 1) * Real.exp (-(2 * l * Y)) * (1 / l + 1) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((geom_le l0 _).trans (le_of_eq (add_comm _ _))) (by positivity)
    _ ≤ D * ((1 + 4 / κ) * m) * ((m:ℝ) ^ 3)⁻¹ * ((1 + 4 / κ) * m) := by gcongr
    _ = G / 16 / m := by rw [hG]; field_simp
    _ ≤ _ := by rw [div_le_iff₀ mpos]; linarith

end Corner.Cube
