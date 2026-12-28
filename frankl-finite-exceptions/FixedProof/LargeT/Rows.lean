module

public import FixedProof.LargeT.Count

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d v j m K : ℕ} {ρ a b w : ℝ} {A : Finset ℕ}

/-- every transversal has a witness `j ≤ m` -/
def Wit (t m : ℕ) (D : Fin r → Finset (Finset ℕ)) : Prop :=
  ∀ A : Fin r → Finset ℕ, (∀ i, A i ∈ D i) → ∃ j ≤ m, ∑ i, sz j (A i) + t ≤ j

/-- `r` families of `d`-subsets of `[n]` whose transversals have witnesses -/
def Rows (n t d : ℕ) (D : Fin r → Finset (Finset ℕ)) : Prop := (∀ i, D i ⊆ Cn n d) ∧ Wit t n D

open Classical in
/-- the largest product `Ω` -/
noncomputable def Om (r n t d : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => (Cn n d).powerset).filter (Rows n t d)).sup fun D => ∏ i, (D i).card

theorem Rows.le {D : Fin r → Finset (Finset ℕ)} (h : Rows n t d D) : ∏ i, (D i).card ≤ Om r n t d := by
  classical
  unfold Om
  exact le_sup (f := fun D : Fin r → Finset (Finset ℕ) => ∏ i, (D i).card)
    (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (h.1 i), h⟩)

theorem Rows.le' {D : Fin r → Finset (Finset ℕ)} (h : Rows n t d D) :
    ∏ i, ((D i).card : ℝ) ≤ Om r n t d := by
  have := h.le; rw [← Nat.cast_prod]; exact_mod_cast this

theorem Om_attained (hr : 1 ≤ r) : ∃ D : Fin r → Finset (Finset ℕ), Rows n t d D ∧ ∏ i, (D i).card = Om r n t d := by
  classical
  obtain ⟨D, hD, h⟩ := exists_mem_eq_sup ((Fintype.piFinset fun _ : Fin r => (Cn n d).powerset).filter (Rows n t d))
    ⟨fun _ => ∅, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => empty_mem_powerset _,
      fun _ => empty_subset _, fun A hA => absurd (hA ⟨0, by omega⟩) (notMem_empty _)⟩⟩
    fun D => ∏ i, (D i).card
  exact ⟨D, (mem_filter.mp hD).2, h.symm⟩

/-- sets with at most `K` labels below `m` -/
def ball (n d m K : ℕ) : Finset (Finset ℕ) := (Cn n d).filter fun A => sz m A ≤ K

/-- sets with exactly `K` labels below `m` -/
def layer (n d m K : ℕ) : Finset (Finset ℕ) := (Cn n d).filter fun A => sz m A = K

theorem mem_ball : A ∈ ball n d m K ↔ A ∈ Cn n d ∧ sz m A ≤ K := mem_filter
theorem mem_layer : A ∈ layer n d m K ↔ A ∈ Cn n d ∧ sz m A = K := mem_filter

theorem layer_sub : layer n d m K ⊆ ball n d m K := fun _ h =>
  mem_ball.mpr ⟨(mem_layer.mp h).1, (mem_layer.mp h).2.le⟩

theorem ball_rows (hm : m ≤ n) {K : Fin r → ℕ} (h : ∑ i, K i + t ≤ m) : Rows n t d fun i => ball n d m (K i) :=
  ⟨fun _ => filter_subset _ _, fun A hA => ⟨m, hm, by
    have : ∑ i, sz m (A i) ≤ ∑ i, K i := sum_le_sum fun i _ => (mem_ball.mp (hA i)).2
    omega⟩⟩

/-- weight of a function on one layer splits into the part below `m` and the part above -/
theorem layer_sum (hm : m ≤ n) (hK : K ≤ d) (p : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    ∑ A ∈ layer n d m K, pw (range n) p A * (f (A ∩ range m) * g (A ∩ Ico m n)) =
      (∑ J ∈ (range m).powersetCard K, pw (range m) p J * f J) *
        ∑ B ∈ (Ico m n).powersetCard (d - K), pw (Ico m n) p B * g B := by
  have h := sum_split (range_disj m n) d
    (fun J B => if J.card = K then (pw (range m) p J * f J) * (pw (Ico m n) p B * g B) else 0)
  rw [← range_split hm] at h
  have e1 : ∑ A ∈ layer n d m K, pw (range n) p A * (f (A ∩ range m) * g (A ∩ Ico m n)) =
      ∑ A ∈ (range n).powersetCard d, if (A ∩ range m).card = K then
        (pw (range m) p (A ∩ range m) * f (A ∩ range m)) * (pw (Ico m n) p (A ∩ Ico m n) * g (A ∩ Ico m n)) else 0 := by
    rw [layer, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    unfold sz
    split
    · rw [range_split hm, pw_union (range_disj m n)]; ring
    · rfl
  rw [e1, h, sum_mul_sum]
  rw [← sum_subset (fun J hJ => mem_powerset.mpr (mem_powersetCard.mp hJ).1 : (range m).powersetCard K ⊆ (range m).powerset)]
  · refine sum_congr rfl fun J hJ => ?_
    have hJ := (mem_powersetCard.mp hJ).2
    simp only [hJ, ite_true]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B; simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact and_congr_right fun _ => by omega
  · intro J hJ hJ2
    have : J.card ≠ K := fun e => hJ2 (mem_powersetCard.mpr ⟨mem_powerset.mp hJ, e⟩)
    simp [this]

theorem layer_weight (hm : m ≤ n) (hK : K ≤ d) {p : ℕ → ℝ} {x y : ℝ} (hx : ∀ i < m, p i = x)
    (hy : ∀ i, m ≤ i → p i = y) :
    ∑ A ∈ layer n d m K, pw (range n) p A = bin m x K * bin (n - m) y (d - K) := by
  have h := layer_sum hm hK p (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have e1 := atom_const (R := range m) (p := p) (q := x) (fun i hi => hx i (mem_range.mp hi)) K
  have e2 := atom_const (R := Ico m n) (p := p) (q := y) (fun i hi => hy i (mem_Ico.mp hi).1) (d - K)
  rw [card_range] at e1; rw [Nat.card_Ico] at e2
  unfold atom at e1 e2
  rw [e1, e2]

theorem Par.layer_card (P : Par r c n t d ρ a b w) (hm : m ≤ n) (hK : K ≤ d) (e : m = t + r * K) :
    ((layer n d m K).card : ℝ) = unit n t d ρ b * √((n:ℝ) + 1) * (bin m a K * bin (n - m) b (d - K)) := by
  have hβ := P.beta_pos
  have hs : (0:ℝ) < √((n:ℝ) + 1) := by positivity
  rw [← layer_weight hm hK (p := pv a b m) (fun i hi => by simp [pv, hi])
    (fun i hi => by simp [pv, not_lt.mpr hi])]
  obtain ⟨β, hβd⟩ : ∃ β, β = b ^ d * (1 - b) ^ (n - d) := ⟨_, rfl⟩
  rw [← hβd] at hβ
  have h1 : ∀ A ∈ layer n d m K, pw (range n) (pv a b m) A = β * Real.exp (Real.log ρ * t) := fun A hA => by
    obtain ⟨h2, h3⟩ := mem_layer.mp hA
    have h4 := P.tilt hm h2
    rw [← hβd, h3] at h4
    have : Real.log ρ * (r * K - m) = -(Real.log ρ * t) := by rw [e]; push_cast; ring
    rw [this, Real.exp_neg] at h4
    have := Real.exp_pos (Real.log ρ * t)
    field_simp at h4; linarith
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, unit, ← hβd, Real.exp_neg]
  have := Real.exp_pos (Real.log ρ * t)
  field_simp

/-- **Lemma 6** -/
theorem lower_bound (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ),
    Par r c n t d ρ a b w → T ≤ t → (κ * unit n t d ρ b / √((t:ℝ) + 1)) ^ r ≤ Om r n t d := by
  obtain ⟨κ₁, hκ, N₀, hL⟩ := bin_lower hc (show (0:ℝ) < r + 2 by positivity)
  refine ⟨κ₁ ^ 2 / √(1 / c + r + 1), by positivity, N₀ + ⌈(r + N₀ + 1) / c⌉₊, fun n t d ρ a b w P ht => ?_⟩
  have hr := P.r3'
  have hr0 : (0:ℝ) < r := by linarith
  have htn := P.tn
  have hT : (r + N₀ + 1) / c ≤ t := by
    have h1 := Nat.le_ceil ((r + N₀ + 1) / c)
    have h2 : (N₀:ℝ) + ⌈(r + N₀ + 1) / c⌉₊ ≤ t := by exact_mod_cast ht
    have : (0:ℝ) ≤ N₀ := by positivity
    linarith
  have hcn : r + N₀ + 1 ≤ c * n := by
    rw [div_le_iff₀ hc] at hT
    have : t * c ≤ n * c := by gcongr
    linarith
  have hwt : 0 ≤ (w - t) / r := div_nonneg (by linarith [P.tw]) hr0.le
  set K := ⌈(w - t) / r⌉₊ with hK
  have k1 : (w - t) / r ≤ K := Nat.le_ceil _
  have k2 : (K:ℝ) < (w - t) / r + 1 := Nat.ceil_lt_add_one hwt
  have k1' : w - t ≤ r * K := by rwa [div_le_iff₀ hr0, mul_comm] at k1
  have k2' : r * K < w - t + r := by
    have : r * (K:ℝ) < r * ((w - t) / r + 1) := mul_lt_mul_of_pos_left k2 hr0
    have e : r * ((w - t) / r + 1) = w - t + r := by field_simp
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = t + r * K := ⟨_, rfl⟩
  have hmr : (m:ℝ) = t + r * K := by rw [hm]; push_cast; ring
  have m1 : w ≤ m := by linarith
  have m2 : (m:ℝ) < w + r := by linarith
  have hnw := P.nw
  have hmn' : (m:ℝ) + N₀ + 1 < n := by linarith
  have hmn : m + N₀ + 1 < n := by exact_mod_cast hmn'
  have a0 := P.a0; have b0 := P.b0; have b1 := P.b1
  have raw := P.raw
  have hra := P.ahi
  have aw : a * w = (w - t) / r := by rw [eq_div_iff hr0.ne']; linarith
  have amw : 0 ≤ a * (m - w) ∧ a * (m - w) ≤ 1 := by
    refine ⟨mul_nonneg a0.le (by linarith), ?_⟩
    calc _ ≤ a * r := by gcongr; linarith
      _ ≤ 1 := by linarith
  have bmw : 0 ≤ b * (m - w) ∧ b * (m - w) ≤ r := by
    refine ⟨mul_nonneg b0.le (by linarith), ?_⟩
    calc _ ≤ 1 * (m - w) := mul_le_mul_of_nonneg_right b1.le (by linarith)
      _ ≤ r := by linarith
  have q1 : |(K:ℝ) - m * a| ≤ r + 2 := by
    rw [abs_le]; constructor <;> linarith
  have hKd : K ≤ d := by
    have h3 : (K:ℝ) < d + 1 := by
      have h4 := P.wd
      have h5 : c * (c * n) ≤ (n - w) * b := by
        rw [mul_comm]; exact mul_le_mul P.nw P.bc hc.le (by linarith [P.wn])
      have : 0 ≤ c * (c * n) := by positivity
      linarith
    have : K < d + 1 := by exact_mod_cast h3
    omega
  have q2 : |((d - K : ℕ):ℝ) - (n - m : ℕ) * b| ≤ r + 2 := by
    rw [Nat.cast_sub hKd, Nat.cast_sub (by omega)]
    have h4 := P.wd
    have : (d:ℝ) - K - (n - m) * b = a * w - K + b * (m - w) := by rw [← h4]; ring
    rw [this, abs_le]; constructor <;> linarith
  have l1 := (hL a P.alo P.a1 m K (by omega) q1).2
  have l2 := (hL b P.bc P.bhi (n - m) (d - K) (by omega) q2).2
  have key : κ₁ ^ 2 / √(1 / c + r + 1) * unit n t d ρ b / √((t:ℝ) + 1) ≤ (ball n d m K).card := by
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card layer_sub))
    rw [P.layer_card (by omega) hKd hm]
    have u0 := P.unit_pos
    have b2 := bin_nonneg a0.le (by linarith [P.a13]) m K
    have s1 : √((m:ℝ) + 1) ≤ √(1 / c + r + 1) * √((t:ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h6 : w ≤ t / c := by rw [le_div_iff₀ hc, mul_comm]; exact P.whi
      have h7 : (t:ℝ) / c = 1 / c * t := by ring
      have : 0 ≤ 1 / c := by positivity
      have : (0:ℝ) ≤ r * t := by positivity
      nlinarith
    have s2 : √(((n - m : ℕ):ℝ) + 1) ≤ √((n:ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have : ((n - m : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      linarith
    calc _ = unit n t d ρ b * √((n:ℝ) + 1) * (κ₁ / (√(1 / c + r + 1) * √((t:ℝ) + 1)) * (κ₁ / √((n:ℝ) + 1))) := by
          field_simp
      _ ≤ unit n t d ρ b * √((n:ℝ) + 1) * (κ₁ / √((m:ℝ) + 1) * (κ₁ / √(((n - m : ℕ):ℝ) + 1))) := by gcongr
      _ ≤ _ := by gcongr
  have hB := (ball_rows (r := r) (n := n) (t := t) (d := d) (m := m) (by omega) (K := fun _ => K)
    (by simp; omega)).le'
  simp only [prod_const, card_univ, Fintype.card_fin] at hB
  refine le_trans (pow_le_pow_left₀ ?_ key r) hB
  have := P.unit_pos
  positivity

theorem Om_pos (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ),
    Par r c n t d ρ a b w → T ≤ t → (0:ℝ) < Om r n t d := by
  obtain ⟨κ, hκ, T, h⟩ := lower_bound r hc
  refine ⟨T, fun n t d ρ a b w P ht => lt_of_lt_of_le ?_ (h n t d ρ a b w P ht)⟩
  have := P.unit_pos
  positivity

end LargeT
