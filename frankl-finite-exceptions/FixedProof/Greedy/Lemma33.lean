module

public import FixedProof.Greedy.TiltD

@[expose] public section

/-! Lemma 33: the mean shift in terms of `φ`, and (10.1). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}

/-- `Σ c_x π_x` on one side -/
theorem shift_side {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (hr : 3 ≤ r) {I : Finset (Fin n)} (h0 : 0 < I.card)
    (hφ : √(normSq φ) ≤ β * √I.card) {D : ℕ} (hD : 1 ≤ D) (hκ : (D : ℝ) ≤ κ * I.card) {c : Fin n → ℝ} (hc : lin c I = 0) :
    |shiftOf I m φ c D - D / I.card * ∑ x ∈ I, c x * (wt m φ x - 1)| ≤ 8 * β * κ * (√(normSq c) * √(normSq φ)) ∧
      |shiftOf I m φ c D| ≤ 2 * κ * (√(normSq c) * √(normSq φ)) := by
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast h0
  have b0 := g.b0
  have k0 := g.k0
  have s0 := Real.sqrt_nonneg (normSq φ)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have b1 : β ≤ 1 / 8 := by have := g.hβ; have := g.e1; nlinarith
  have nI : √(∑ x ∈ I, (wt m φ x - 1) ^ 2) ≤ √(normSq φ) := Real.sqrt_le_sqrt (wt_sum φ I)
  have cI : √(∑ x ∈ I, c x ^ 2) ≤ √(normSq c) := Real.sqrt_le_sqrt (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  have q : (D : ℝ) / I.card ≤ κ := by rwa [div_le_iff₀ M0]
  have mild : Greedy.Mild I (wt m φ) D (1 + √(normSq φ)) β := by
    refine ⟨fun x _ => g.e0.trans_le (wt_pos g x), fun x _ => wt_le m φ x, hD, h0, ?_, ?_, b1⟩
    · have e : ∑ x ∈ I, wt m φ x - I.card = ∑ x ∈ I, 1 * (wt m φ x - 1) := by simp
      rw [e]
      have h1 : |∑ x ∈ I, 1 * (wt m φ x - 1)| ≤ √(∑ x ∈ I, (1 : ℝ) ^ 2) * √(∑ x ∈ I, (wt m φ x - 1) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
      refine h1.trans ?_
      have : ∑ x ∈ I, (1 : ℝ) ^ 2 = I.card := by simp
      rw [this]
      calc _ ≤ √I.card * (β * √I.card) := by gcongr; exact nI.trans hφ
        _ = β * (√I.card * √I.card) := by ring
        _ = _ := by rw [Real.mul_self_sqrt M0.le]
    · calc _ ≤ κ * I.card * (1 + √(normSq φ)) := by gcongr
        _ = κ * (1 + √(normSq φ)) * I.card := by ring
        _ ≤ _ := by have := g.small; gcongr
  have h1 := mild.mean (c := c) hc
  have h2 : 8 * β * (D / I.card) * √(∑ x ∈ I, c x ^ 2) * √(∑ x ∈ I, (wt m φ x - 1) ^ 2) ≤ 8 * β * κ * (√(normSq c) * √(normSq φ)) := by
    rw [mul_assoc (8 * β * _)]; gcongr
  have h3 : |shiftOf I m φ c D - D / I.card * ∑ x ∈ I, c x * (wt m φ x - 1)| ≤ 8 * β * κ * (√(normSq c) * √(normSq φ)) := h1.trans h2
  refine ⟨h3, ?_⟩
  have h4 : |∑ x ∈ I, c x * (wt m φ x - 1)| ≤ √(normSq c) * √(normSq φ) := by
    have h1 : |∑ x ∈ I, c x * (wt m φ x - 1)| ≤ √(∑ x ∈ I, c x ^ 2) * √(∑ x ∈ I, (wt m φ x - 1) ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]; exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
    exact h1.trans (by gcongr)
  have h5 : |D / I.card * ∑ x ∈ I, c x * (wt m φ x - 1)| ≤ κ * (√(normSq c) * √(normSq φ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  have h6 := abs_add_le (shiftOf I m φ c D - D / I.card * ∑ x ∈ I, c x * (wt m φ x - 1)) (D / I.card * ∑ x ∈ I, c x * (wt m φ x - 1))
  rw [sub_add_cancel] at h6
  have p : 0 ≤ κ * (√(normSq c) * √(normSq φ)) := by positivity
  have : 8 * β * κ * (√(normSq c) * √(normSq φ)) ≤ κ * (√(normSq c) * √(normSq φ)) := by
    calc _ = 8 * β * (κ * (√(normSq c) * √(normSq φ))) := by ring
      _ ≤ _ := mul_le_of_le_one_left p (by linarith)
  linarith

/-- **Lemma 33, the mean.** The sum of the row means of a centred linear function moves by `q Σ φ_x c_x`, `q` the common density `rh`. -/
theorem mean_shift (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (h2t : 2 ≤ t)
    {c : Fin n → ℝ} (hc : Centred m c) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) {q δ : ℝ}
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ) (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ) :
    |∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) - q * ∑ x, φ x * c x| ≤
      (16 * β * κ + 4 * κ / m + 4 * κ / (n - m : ℕ) + 2 * δ) * (√(normSq c) * √(normSq φ)) := by
  have hmn := s.mln; have hr := s.hr; have b6 := s.mn; have b5 := s.N3'; have b2 := s.Bd; have b9 := s.hm; have htK := s.htK
  have cI := card_inside hmn
  have cO := card_out hmn
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast (by omega : 0 < n - m)
  have k0 := g.k0
  obtain ⟨a1, a2⟩ := shift_side g hr (I := inside n m) (by omega) (by rw [cI]; exact g.mi) (D := t - 1) (by omega) (by rw [cI]; exact g.hi) hc.1
  obtain ⟨b1, b2'⟩ := shift_side g hr (I := (inside n m)ᶜ) (by omega) (by rw [cO]; exact g.mo) (D := u + t - 1) (by omega) (by rw [cO]; exact g.ho) hc.2
  rw [sum_row_lin s g hc hrep hrep2 (by omega)]
  rw [cI] at a1; rw [cO] at b1
  set X := shiftOf (inside n m) m φ c (t - 1)
  set Y := shiftOf (inside n m)ᶜ m φ c (u + t - 1)
  set Pn := √(normSq c) * √(normSq φ) with hPn
  have Pn0 : 0 ≤ Pn := by positivity
  set A := ∑ x ∈ inside n m, φ x * c x with hA
  set B := ∑ x ∈ (inside n m)ᶜ, φ x * c x with hB
  have eA : ∑ x ∈ inside n m, c x * (wt m φ x - 1) = -A := by
    rw [hA, ← sum_neg_distrib]; exact sum_congr rfl fun x hx => by unfold wt; rw [ite_eq_left (mem_inside.mp hx)]; ring
  have eB : ∑ x ∈ (inside n m)ᶜ, c x * (wt m φ x - 1) = B := by
    rw [hB]; exact sum_congr rfl fun x hx => by unfold wt; rw [ite_eq_right fun h => mem_compl.mp hx (mem_inside.mpr h)]; ring
  rw [eA] at a1; rw [eB] at b1
  have part : ∀ I : Finset (Fin n), |∑ x ∈ I, φ x * c x| ≤ Pn := fun I => by
    have h1 : |∑ x ∈ I, φ x * c x| ≤ √(∑ x ∈ I, φ x ^ 2) * √(∑ x ∈ I, c x ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]; exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
    rw [hPn, mul_comm]
    exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
      (Real.sqrt_le_sqrt (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have pA := part (inside n m)
  have pB := part (inside n m)ᶜ
  rw [← hA] at pA; rw [← hB] at pB
  rw [split_sides (m := m), ← hA, ← hB]
  have f1 : |1 / ((r : ℝ) * K + 1) * X| ≤ 4 * κ / m * Pn := by
    have r1 : (0 : ℝ) < r * K + 1 := by positivity
    have : (m : ℝ) ≤ 2 * (r * K + 1) := by exact_mod_cast (by omega : m ≤ 2 * (r * K + 1))
    have : 1 / ((r : ℝ) * K + 1) ≤ 2 / m := by rw [div_le_div_iff₀ r1 m0]; linarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 / m * (2 * κ * Pn) := by gcongr
      _ = _ := by ring
  have f2 : |1 / (((n - m : ℕ) : ℝ) - (u + t - 1 : ℕ)) * Y| ≤ 4 * κ / (n - m : ℕ) * Pn := by
    have h : ((n - m : ℕ) : ℝ) ≤ 2 * ((n - m : ℕ) - (u + t - 1 : ℕ)) := by
      have : 2 * ((u + t - 1 : ℕ) : ℝ) ≤ (n - m : ℕ) := by exact_mod_cast (by omega : 2 * (u + t - 1) ≤ n - m)
      linarith
    have r1 : (0 : ℝ) < (n - m : ℕ) - (u + t - 1 : ℕ) := by linarith
    have : 1 / (((n - m : ℕ) : ℝ) - (u + t - 1 : ℕ)) ≤ 2 / (n - m : ℕ) := by rw [div_le_div_iff₀ r1 N0]; linarith
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr r1.le)]
    calc _ ≤ 2 / ((n - m : ℕ) : ℝ) * (2 * κ * Pn) := by gcongr
      _ = _ := by ring
  have g1 : |(((t - 1 : ℕ) : ℝ) / m - q) * A| ≤ δ * Pn := by rw [abs_mul]; exact mul_le_mul q1 pA (abs_nonneg _) ((abs_nonneg _).trans q1)
  have g2 : |(((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q) * B| ≤ δ * Pn := by rw [abs_mul]; exact mul_le_mul q2 pB (abs_nonneg _) ((abs_nonneg _).trans q2)
  rw [abs_le] at a1 b1 f1 f2 g1 g2 ⊢
  constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, f1.1, f1.2, f2.1, f2.2, g1.1, g1.2, g2.1, g2.2]

/-- the cutoff as a function of the sets of the row -/
theorem Test.cut_fun (f : Test n m d K ((r - 1) * L) L) : ∃ Tf : (Clip r L → Finset (Fin n)) → ℝ,
    (∀ σ, (f.cut σ : ℝ) = Tf (chainSets n m d K L r σ)) ∧ ∀ D σ, (f.rowCut D σ : ℝ) = Tf (rowSets n m d K L r D σ) := by
  classical
  refine ⟨fun X => -(((r - 1) * L : ℕ) : ℝ) + ((univ : Finset (Clip r L)).filter fun l => f.acc l.1 (X l)).card, fun σ => ?_, fun D σ => ?_⟩
  · unfold cut chainSets; push_cast; congr 2
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext l; simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.subtype_apply]
    exact ⟨fun h => ⟨⟨l, h.1⟩, h.2, rfl⟩, by rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩⟩
  · unfold rowCut rowSets; push_cast; congr 2
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext l; simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.subtype_apply]
    exact ⟨fun h => ⟨⟨l, h.1⟩, h.2, rfl⟩, by rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩⟩

theorem avg_cs (f g : Equiv.Perm (Fin n) → ℝ) : |avg n m fun σ => f σ * g σ| ≤ √(avg n m fun σ => f σ ^ 2) * √(avg n m fun σ => g σ ^ 2) := by
  rw [← Real.sqrt_mul (avg_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (avg_mul_sq_le f g)

/-- **(10.1)** for tests. `q` is the paper's `rh`, `e` the error of the linear prediction, `ε` the mass of the exceptional designations. -/
theorem Test.tilt_le (s : Frame r n t u d m K L) (f : Test n m d K ((r - 1) * L) L) (h2t : 2 ≤ t) {rep : Finset ℕ} (hrep : rep ⊆ range r)
    (hrep2 : rep.card = 2) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) {c : Fin n → ℝ} (hc : Centred m c)
    {S Q E₂ ε q δ : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q) (hmom : avg n m (fun σ => (f.cut σ : ℝ) ^ 8) ≤ Q ^ 2 * S ^ 8)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - avg n m (fun σ => (f.cut σ : ℝ)) - lin c (chain m d σ K)) ^ 2) ≤ E₂)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else tilt n m t u φ H R) (fun _ => 1) ≤ ε)
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ) (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ) :
    q * ∑ x, φ x * c x ≤ -(r * avg n m fun σ => (f.cut σ : ℝ)) + (2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * (3 / 2 * Q))) ^ 2 * S ^ 2 / m + r * L * ε) +
      r * (√(5 * (10 * r * κ / ε₀) ^ 2 * normSq φ) * √E₂) +
      (16 * β * κ + 4 * κ / m + 4 * κ / (n - m : ℕ) + 2 * δ) * (√(normSq c) * √(normSq φ)) := by
  obtain ⟨Tf, T1, T2⟩ := f.cut_fun
  have hmn := s.mln; have hL := s.hL; have hr := s.hr
  have hD : ∀ i, repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := fun i => by rw [repN_cases]; split <;> simp
  choose ρ r0 r1 r2 r3 using fun i => row_ratio s g (hD i)
  set V := 5 * (10 * r * κ / ε₀) ^ 2 * normSq φ with hV
  have V1 : V ≤ 5 / 4 := by
    have hZi := zin_card s
    have := (g.lik hr (.inl rfl) zin_sub hZi.1 hZi.2.1 hZi.2.2.1 (by rw [card_inside hmn]; exact g.hi) hZi.2.2.2).2.2.1
    rw [hV]; linarith
  -- the law
  have g0 : ∀ H R, 0 ≤ tilt n m t u φ H R := fun H R => by
    have w0 : ∀ x, 0 ≤ wt m φ x := fun x => g.e0.le.trans (wt_pos g x)
    refine mul_nonneg ?_ ?_ <;>
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun x _ => w0 x)) (LastTools.es_nonneg (fun x _ => w0 x) _)
  have g1 : dmean n m t u (tilt n m t u φ) (fun _ => 1) ≤ 1 := by
    have := r3 0 fun _ => 1
    rw [this]; simp only [mul_one]; exact (r1 0).le
  have sq2 : ∀ i, avg n m (fun σ => ρ i (chainSets n m d K L r σ) ^ 2) ≤ (3 / 2) ^ 2 := fun i => by
    have e : avg n m (fun σ => ρ i (chainSets n m d K L r σ) ^ 2) = avg n m (fun σ => (ρ i (chainSets n m d K L r σ) - 1) ^ 2) +
        (2 * avg n m (fun σ => ρ i (chainSets n m d K L r σ)) - 1) := by
      have o := avg_const (n := n) (m := m) (1 : ℝ)
      refine Eq.trans ?_ (congrArg (fun z => avg n m (fun σ => (ρ i (chainSets n m d K L r σ) - 1) ^ 2) + (2 * avg n m (fun σ => ρ i (chainSets n m d K L r σ)) - z)) o)
      rw [← avg_mul, ← avg_sub, ← avg_add]; exact avg_congr fun σ _ => by ring
    rw [e, r1]; have := r2 i; linarith
  have mom4 : ∀ i < r, dmean n m t u (tilt n m t u φ) (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 4) ≤ 3 / 2 * Q * S ^ 4 := fun i _ => by
    simp only [T2]
    rw [r3 i fun X => Tf X ^ 4]
    refine (le_abs_self _).trans ((avg_cs _ _).trans ?_)
    have h1 : √(avg n m fun σ => ρ i (chainSets n m d K L r σ) ^ 2) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, sq2 i⟩
    have h2 : √(avg n m fun σ => (Tf (chainSets n m d K L r σ) ^ 4) ^ 2) ≤ Q * S ^ 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      simp only [← T1]
      calc _ = avg n m (fun σ => (f.cut σ : ℝ) ^ 8) := avg_congr fun σ _ => by ring
        _ ≤ Q ^ 2 * S ^ 8 := hmom
        _ = _ := by ring
    calc _ ≤ 3 / 2 * (Q * S ^ 4) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by ring
  have key := f.greedy s hrep hrep2 g0 g1 hS (Q := 3 / 2 * Q) (by positivity) mom4 hε
  -- the row means
  have zero : (0 : ℤ) ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ) := by rw [mem_Ioc]; have := s.LB; omega
  have rk : rank K 0 = K := by unfold rank; simp
  have row : ∀ i, avg n m (fun σ => (f.cut σ : ℝ)) + dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) - √V * √E₂ ≤
      dmean n m t u (tilt n m t u φ) (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) := fun i => by
    simp only [T2]
    rw [r3 i Tf]
    have e1 : dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) =
        avg n m fun σ => ρ i (chainSets n m d K L r σ) * lin c (chain m d σ K) := by
      have := r3 i fun X => lin c (X ⟨0, zero⟩)
      unfold rowSets at this
      unfold chainSets at this ⊢
      simp only [rk] at this
      exact this
    have z : avg n m (fun σ => lin c (chain m d σ K)) = 0 := by
      have a1 := avg_lin (n := n) (m := m) (.inl rfl) (A := start n m d K ∩ inside n m) inter_subset_right (c := c) hc.1
      have a2 := avg_lin (n := n) (m := m) (.inr rfl) (A := start n m d K \ inside n m) (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) (c := c) hc.2
      have : avg n m (fun σ => lin c (chain m d σ K)) = avg n m (fun σ => lin c (σ • (start n m d K ∩ inside n m))) + avg n m fun σ => lin c (σ • (start n m d K \ inside n m)) := by
        rw [← avg_add]; exact avg_congr fun σ _ => by rw [chain_eq]; exact lin_split c σ _
      rw [this, a1, a2, add_zero]
    set μ := avg n m fun σ => (f.cut σ : ℝ) with hμ
    have e2 : avg n m (fun σ => ρ i (chainSets n m d K L r σ) * Tf (chainSets n m d K L r σ)) =
        μ + avg n m (fun σ => ρ i (chainSets n m d K L r σ) * lin c (chain m d σ K)) +
          avg n m fun σ => (ρ i (chainSets n m d K L r σ) - 1) * ((f.cut σ : ℝ) - μ - lin c (chain m d σ K)) := by
      have x1 : avg n m (fun σ => (f.cut σ : ℝ) - μ - lin c (chain m d σ K)) = 0 := by rw [avg_sub, avg_sub, z, avg_const, ← hμ]; ring
      have x2 : avg n m (fun σ => (ρ i (chainSets n m d K L r σ) - 1) * ((f.cut σ : ℝ) - μ - lin c (chain m d σ K))) =
          avg n m (fun σ => ρ i (chainSets n m d K L r σ) * Tf (chainSets n m d K L r σ)) - μ * avg n m (fun σ => ρ i (chainSets n m d K L r σ)) -
            avg n m (fun σ => ρ i (chainSets n m d K L r σ) * lin c (chain m d σ K)) - avg n m (fun σ => (f.cut σ : ℝ) - μ - lin c (chain m d σ K)) := by
        rw [← avg_mul, ← avg_sub, ← avg_sub, ← avg_sub]
        exact avg_congr fun σ _ => by rw [T1]; ring
      rw [x2, x1, r1]; ring
    have e3 := avg_cs (n := n) (m := m) (fun σ => ρ i (chainSets n m d K L r σ) - 1) fun σ => (f.cut σ : ℝ) - μ - lin c (chain m d σ K)
    have e4 : √(avg n m fun σ => (ρ i (chainSets n m d K L r σ) - 1) ^ 2) * √(avg n m fun σ => ((f.cut σ : ℝ) - μ - lin c (chain m d σ K)) ^ 2) ≤ √V * √E₂ :=
      mul_le_mul (Real.sqrt_le_sqrt (r2 i)) (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [e1, e2]
    have := (abs_le.mp (e3.trans e4)).1
    linarith
  have tot := sum_le_sum fun i (_ : i ∈ range r) => row i
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at tot
  have ms := (abs_le.mp (mean_shift s g h2t hc hrep hrep2 q1 q2)).1
  linarith

end Last
