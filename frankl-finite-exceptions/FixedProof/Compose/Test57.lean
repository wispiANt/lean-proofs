module

public import FixedProof.Compose.Move57

@[expose] public section

/-! Theorem 57′ for tests on the `d`-sets of `[n]` and laws of designations. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- the mean of `c` over a set of labels -/
noncomputable def mu {n : ℕ} (c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := (∑ x ∈ X, c x) / X.card

/-- the energy of the free labels, `c / √m` recentred on the free labels of each side; `H` the holes, `R` the repeats -/
noncomputable def freeQ {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (H R : Finset (Fin n)) : ℝ :=
  (∑ x ∈ inside n m \ H, (c x - mu c (inside n m \ H)) ^ 2 + ∑ x ∈ (inside n m)ᶜ \ R, (c x - mu c ((inside n m)ᶜ \ R)) ^ 2) / m

/-- the recentred score of the free labels of a row `X` -/
noncomputable def freeY {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (H R X : Finset (Fin n)) : ℝ :=
  (∑ x ∈ X ∩ inside n m, (c x - mu c (inside n m \ H)) + ∑ x ∈ (X ∩ (inside n m)ᶜ) \ R, (c x - mu c ((inside n m)ᶜ \ R))) / √m

/-- the numbers and the vector `c` for §18: `S` the size of the cutoffs, `h` the shift, `A` a bound for all constants -/
structure Long (r n t u d m K L : ℕ) (c : Fin n → ℝ) (S h A : ℝ) : Prop where
  frame : Frame r n t u d m K L
  A1 : 1 ≤ A
  hS : 1 ≤ S
  hSm : S ^ 2 ≤ m
  hh : 0 ≤ h
  hN : (m : ℝ) ≤ A * (n - m : ℕ)
  ht : (t : ℝ) ≤ A * h * m
  hu : (t : ℝ) + u ≤ A * h * (n - m : ℕ)
  big : 64 * (r : ℝ) ^ 4 ≤ m
  small : 6 * A * (h + 1 / m) ≤ 1 / (16 * r ^ 2)
  cen : Centred m c
  cb : ∀ x, |c x| ≤ A
  cq : normSq c ≤ A * S ^ 2

theorem sq_center {α : Type*} (X : Finset α) (c : α → ℝ) : ∑ x ∈ X, (c x - (∑ y ∈ X, c y) / X.card) = 0 ∧ ∑ x ∈ X, (c x - (∑ y ∈ X, c y) / X.card) ^ 2 ≤ ∑ x ∈ X, c x ^ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | h
  · simp
  have : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr h
  constructor
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp; ring
  · simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    set s := ∑ y ∈ X, c y
    have e : (X.card : ℝ) * (s / X.card) ^ 2 = s ^ 2 / X.card := by field_simp
    have e2 : 2 * s * (s / X.card) = 2 * (s ^ 2 / X.card) := by ring
    have : 0 ≤ s ^ 2 / X.card := by positivity
    rw [e, e2]; linarith

theorem mu_le {n : ℕ} {c : Fin n → ℝ} {A : ℝ} (A0 : 0 ≤ A) (h : ∀ x, |c x| ≤ A) (X : Finset (Fin n)) : |mu c X| ≤ A := by
  unfold mu
  rcases X.eq_empty_or_nonempty with rfl | h'
  · simpa using A0
  have : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr h'
  rw [abs_div, abs_of_pos this, div_le_iff₀ this]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring))

open Last.Comp in
set_option maxHeartbeats 1000000 in
/-- **Theorem 57′** for a test and any law `g` of designations -/
theorem theorem57_aux {n m d K B L r t u : ℕ} {c : Fin n → ℝ} {S h A ε : ℝ} (U : Long r n t u d m K L c S h A) (hB : B = (r - 1) * L) (f : Test n m d K B L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R) (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε)
    {F : Finset (Fin n) → Finset (Fin n) → Fin r → ℝ → (Fin r → ℝ) → ℝ} (hF : ∀ H R i, Smo (F H R i) A)
    (hn : ∀ H R, ∀ x : Fin r → ℝ, ∑ i, x i = 0 → ∀ z : Fin r → ℝ, ∑ i, z i ≤ 0 → ∑ i, F H R i (z i) x ≤ 0) :
    ∑ i : Fin r, dmean n m t u g (fun σ => √m * barP i (freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1)))
        (F (σ • holes n m t) (σ • reps n (u + t - 1)) i (f.rowCut (repN t u rep i) σ / √m))
        (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d (repN t u rep i) K))) ≤
      (r * cst r (6 * A) + r * (6 * A)) * (Rr S h √m + (√m + B) * ε) := by
  have s := U.frame
  classical
  obtain ⟨hr, hm, hu, ht, hL, hK, he, htK⟩ := id s
  rw [← hB] at hK he
  set D := u + t - 1 with hD
  have hmn := s.mn
  have hKd := s.hKd
  rw [← hD] at hmn
  set M := r * K + 1 with hMdef
  set M' := n - m - D with hM'def
  have hM : M ≤ m := by omega
  have hM' : m + M' ≤ n := by omega
  let e : ℕ → ℕ := fun i => d - K - repN t u rep i
  have rN : ∀ i, repN t u rep i = if i ∈ rep then D else 0 := fun i => rfl
  have rN' : ∀ i, repN t u rep i ≤ D := fun i => by rw [rN]; split <;> omega
  have ee : ∀ i, (e i : ℤ) = d - K - repN t u rep i := fun i => by have := rN' i; simp only [e]; omega
  let Rr : ℕ → Finset (Fin n) := fun i => reps n (repN t u rep i)
  have memR : ∀ (D' : ℕ) (x : Fin n), x ∈ reps n D' ↔ n - D' ≤ x.val := fun D' x => by simp [reps]
  have hRr : ∀ i, ∀ x ∈ Rr i, m + M' ≤ x.val := fun i x hx => by have := (memR _ _).mp hx; have := rN' i; omega
  have cR : ∀ i, (Rr i).card = repN t u rep i := fun i => by
    have := rN' i
    have e1 : Rr i = univ.filter fun x : Fin n => n - repN t u rep i ≤ x.val ∧ x.val < n := by
      ext x; rw [memR]; simp
    rw [e1, card_seg' le_rfl]; omega
  -- the designations
  let W : Equiv.Perm (Fin n) → ℝ := fun σ => g (σ • holes n m t) (σ • reps n D)
  have memH : ∀ x : Fin n, x ∈ holes n m t ↔ M ≤ x.val ∧ x.val < m := fun x => by
    simp only [holes, mem_filter, mem_univ, true_and]; omega
  have hW : ∀ σ ∈ sides n m, ∀ π π', W (σ * Greedy.lift hM hM' π π') = W σ := fun σ _ π π' => by
    simp only [W]
    rw [mul_smul, mul_smul, Greedy.lift_smul_fix π π' fun x hx => .inl ((memH x).mp hx),
      Greedy.lift_smul_fix π π' fun x hx => .inr (by have := (memR _ _).mp hx; omega)]
  -- acceptance
  let G : sides n m → Greedy.Acc M M' := fun σ i l X Y => l ≤ -(B : ℤ) ∨
    (l ≤ L ∧ (X.card : ℤ) = K + l ∧ (Y.card : ℤ) = e i - l ∧ f.acc l (σ.1 • Greedy.glue hM hM' (Rr i) X Y))
  let ω : sides n m → ℝ := fun σ => W σ.1 / Fintype.card (sides n m)
  -- the cutoffs
  have cutG : ∀ i, ∀ (σ : sides n m) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')),
      Greedy.Tc K B L e (Greedy.tw (G σ) π π') i 0 0 = f.rowCut (repN t u rep i) (σ.1 * Greedy.lift hM hM' π π') := fun i σ π π' => by
    unfold Greedy.Tc Test.rowCut
    congr 2
    refine congrArg card (filter_congr fun l hl => ?_)
    rw [mem_Ioc] at hl
    have hLB : L ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hBK : B + r ≤ K := by nlinarith
    have hN := s.hN
    have q1 := rN' i
    have q2 := ee i
    have q3 : (B : ℤ) + r ≤ e i := by
      have : B + r ≤ (r + 2) * (B + r) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have q4 : (e i : ℤ) + B ≤ M' := by
      have x1 : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr <;> omega
      have : B + r ≤ (r + 2) * (B + r) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have q5 : (K : ℤ) + L ≤ M := by
      have : 3 * K ≤ r * K := by gcongr
      omega
    unfold Greedy.At Greedy.tw
    simp only [G]
    rw [card_smul', card_smul', Greedy.card_iv le_rfl (by omega) (by omega), Greedy.card_iv le_rfl (by omega) (by omega)]
    rw [← Greedy.lift_glue π π' (hRr i), ← mul_smul]
    have hset : Greedy.glue hM hM' (Rr i) (Greedy.iv M 0 (0 + K + l)) (Greedy.iv M' 0 (0 + e i - l)) = rowPos n m d (repN t u rep i) (rank K l) := by
      have rk : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
      ext x
      rcases Greedy.cases_pos hM hM' x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
      · rw [Greedy.glue_in (hRr i), Greedy.mem_iv]; simp only [rowPos, mem_filter, mem_univ, true_and, Greedy.ein_val]
        have := y.2; omega
      · rw [Greedy.glue_out (hRr i), Greedy.mem_iv]; simp only [rowPos, mem_filter, mem_univ, true_and, Greedy.eout_val]
        have := y.2; omega
      · rw [Greedy.glue_rest h, memR]; simp only [rowPos, mem_filter, mem_univ, true_and]; have := x.2; omega
    rw [hset]
    constructor
    · rintro (h | h)
      · omega
      · exact h.2.2.2
    · exact fun h => .inr ⟨hl.2, by ring, by ring, h⟩
  have mean : ∀ Φ : Equiv.Perm (Fin n) → ℝ, Greedy.Ew M M' ω (fun σ π π' => Φ (σ.1 * Greedy.lift hM hM' π π')) = dmean n m t u g Φ := fun Φ =>
    Greedy.Ew_lift hW Φ
  have Esum : ∀ a : ℕ, a ≤ r → Greedy.E e a = a * ((d : ℤ) - K) - (rep.filter (· < a)).card * D := by
    intro a
    induction a with
    | zero => intro _; simp [Greedy.E_zero]
    | succ a ih =>
      intro ha
      rw [Greedy.E_succ, ih (by omega), ee, rN]
      by_cases h : a ∈ rep
      · have : rep.filter (· < a + 1) = insert a (rep.filter (· < a)) := by
          ext x; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨h1, h2⟩; by_cases h3 : x = a <;> [exact .inl h3; exact .inr ⟨h1, by omega⟩]
          · rintro (rfl | ⟨h1, h2⟩) <;> [exact ⟨h, by omega⟩; exact ⟨h1, by omega⟩]
        rw [this, card_insert_of_notMem (by simp), ite_eq_left h]; push_cast; ring
      · have : rep.filter (· < a + 1) = rep.filter (· < a) := by
          ext x; simp only [mem_filter]
          refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 => by omega⟩
          have : x ≠ a := fun h' => h (h' ▸ h1)
          omega
        rw [this, ite_eq_right h]; push_cast; ring
  -- the numbers
  have hNN := s.hN
  have x1 : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr <;> omega
  have A1 := U.A1; have h0 := U.hh
  have A0 : 0 < A := by linarith
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have hmM : (m : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : m ≤ 2 * M)
  have hN3 : ((n - m : ℕ) : ℝ) ≤ 3 * M' := by
    have : (n - m : ℕ) ≤ 3 * M' := by
      have : B + r ≤ (r + 2) * (B + r) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact_mod_cast this
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast (by omega : 0 < n - m)
  have M0' : (0 : ℝ) < M' := by linarith
  have mM' : (m : ℝ) ≤ 3 * A * M' := by
    refine U.hN.trans ?_
    calc A * ((n - m : ℕ) : ℝ) ≤ A * (3 * M') := by gcongr
      _ = _ := by ring
  have eR : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ 6 * A * (h + 1 / √(m : ℝ) ^ 2) * M' := fun i hi => by
    have q1 : (0 : ℝ) ≤ repN t u rep i := by positivity
    have q2 : (repN t u rep i : ℝ) ≤ D := by exact_mod_cast rN' i
    have q3 : (e i : ℝ) = d - K - repN t u rep i := by exact_mod_cast ee i
    have q4 : (M' : ℝ) = r * (d - K) - (t + u) - D := by
      have : (M' : ℤ) = r * (d - K) - (t + u) - D := by omega
      exact_mod_cast this
    have q5 : (D : ℝ) = u + t - 1 := by
      have : (D : ℤ) = u + t - 1 := by omega
      exact_mod_cast this
    have q6 : (M' : ℝ) / r = d - K - (t + u + D) / r := by rw [q4]; field_simp; ring
    have q7 : ((t : ℝ) + u + D) / r ≤ 2 * (t + u) / 3 := by
      rw [q5, div_le_div_iff₀ (by linarith) (by norm_num)]
      have : (0 : ℝ) ≤ t + u := by positivity
      nlinarith
    have q8 : (0 : ℝ) ≤ (t + u + D) / r := by positivity
    have q9 : |(e i : ℝ) - M' / r| ≤ 2 * (t + u) := by
      have : (0 : ℝ) ≤ t + u := by positivity
      rw [q6, q3, abs_le]; constructor <;> linarith
    have q10 : (t : ℝ) + u ≤ A * h * (3 * M') := U.hu.trans (mul_le_mul_of_nonneg_left hN3 (by positivity))
    have q11 : 1 ≤ 6 * A * (1 / √(m : ℝ) ^ 2) * M' := by
      rw [P2, mul_one_div, div_mul_eq_mul_div, one_le_div m0]; nlinarith [mul_pos A0 M0']
    calc _ ≤ 2 * (A * h * (3 * M')) + 6 * A * (1 / √(m : ℝ) ^ 2) * M' := by linarith
      _ = _ := by ring
  -- the labels
  have insM : ∀ τ ∈ sides n m, ∀ φ : Fin n → ℝ, ∑ y : Fin M, φ (τ (Greedy.ein hM hM' y)) = ∑ x ∈ inside n m \ (τ • holes n m t), φ x := fun τ hτ φ => by
    refine sum_bij (fun y _ => τ (Greedy.ein hM hM' y)) (fun y _ => ?_) (fun y _ y' _ h => (Greedy.ein hM hM').injective (τ.injective h)) (fun x hx => ?_) (fun _ _ => rfl)
    · rw [mem_sdiff, mem_inside, mem_smul', memH, hτ, Greedy.ein_val]; have := y.2; omega
    · obtain ⟨x, rfl⟩ := τ.surjective x
      rw [mem_sdiff, mem_inside, mem_smul', memH, hτ] at hx
      exact ⟨⟨x.val, by omega⟩, mem_univ _, rfl⟩
  have outM : ∀ τ ∈ sides n m, ∀ φ : Fin n → ℝ, ∑ y : Fin M', φ (τ (Greedy.eout hM' y)) = ∑ x ∈ (inside n m)ᶜ \ (τ • reps n D), φ x := fun τ hτ φ => by
    refine sum_bij (fun y _ => τ (Greedy.eout hM' y)) (fun y _ => ?_) (fun y _ y' _ h => (Greedy.eout hM').injective (τ.injective h)) (fun x hx => ?_) (fun _ _ => rfl)
    · rw [mem_sdiff, mem_compl, mem_inside, mem_smul', memR, hτ, Greedy.eout_val]; have := y.2; omega
    · obtain ⟨x, rfl⟩ := τ.surjective x
      rw [mem_sdiff, mem_compl, mem_inside, mem_smul', memR, hτ] at hx
      exact ⟨⟨x.val - m, by omega⟩, mem_univ _, congrArg τ (Fin.ext (by rw [Greedy.eout_val]; dsimp only; omega))⟩
  have rowMi : ∀ i, ∀ τ ∈ sides n m, ∀ φ : Fin n → ℝ, ∑ y ∈ Greedy.iv M 0 K, φ (τ (Greedy.ein hM hM' y)) = ∑ x ∈ (τ • rowPos n m d (repN t u rep i) K) ∩ inside n m, φ x := fun i τ hτ φ => by
    have := rN' i
    refine sum_bij (fun y _ => τ (Greedy.ein hM hM' y)) (fun y hy => ?_) (fun y _ y' _ h => (Greedy.ein hM hM').injective (τ.injective h)) (fun x hx => ?_) (fun _ _ => rfl)
    · rw [Greedy.mem_iv] at hy
      rw [mem_inter, mem_inside, mem_smul', hτ, Greedy.ein_val]; simp only [rowPos, mem_filter, mem_univ, true_and, Greedy.ein_val]; omega
    · obtain ⟨x, rfl⟩ := τ.surjective x
      rw [mem_inter, mem_inside, mem_smul', hτ] at hx; simp only [rowPos, mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x.val, by have : K ≤ r * K := Nat.le_mul_of_pos_left _ (by omega); omega⟩, by rw [Greedy.mem_iv]; dsimp only; omega, rfl⟩
  have rowMo : ∀ i, ∀ τ ∈ sides n m, ∀ φ : Fin n → ℝ, ∑ y ∈ Greedy.iv M' 0 (e i), φ (τ (Greedy.eout hM' y)) =
      ∑ x ∈ ((τ • rowPos n m d (repN t u rep i) K) ∩ (inside n m)ᶜ) \ (τ • reps n D), φ x := fun i τ hτ φ => by
    have := rN' i; have q2 := ee i
    refine sum_bij (fun y _ => τ (Greedy.eout hM' y)) (fun y hy => ?_) (fun y _ y' _ h => (Greedy.eout hM').injective (τ.injective h)) (fun x hx => ?_) (fun _ _ => rfl)
    · rw [Greedy.mem_iv] at hy
      have := y.2
      rw [mem_sdiff, mem_inter, mem_compl, mem_inside, mem_smul', mem_smul', memR, hτ, Greedy.eout_val]; simp only [rowPos, mem_filter, mem_univ, true_and, Greedy.eout_val]; omega
    · obtain ⟨x, rfl⟩ := τ.surjective x
      rw [mem_sdiff, mem_inter, mem_compl, mem_inside, mem_smul', mem_smul', memR, hτ] at hx; simp only [rowPos, mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x.val - m, by omega⟩, by rw [Greedy.mem_iv]; dsimp only; omega, congrArg τ (Fin.ext (by rw [Greedy.eout_val]; dsimp only; omega))⟩
  have cM : ∀ τ ∈ sides n m, (inside n m \ (τ • holes n m t)).card = M := fun τ hτ => by
    have := insM τ hτ fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this; exact_mod_cast this.symm
  have cM' : ∀ τ ∈ sides n m, ((inside n m)ᶜ \ (τ • reps n D)).card = M' := fun τ hτ => by
    have := outM τ hτ fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this; exact_mod_cast this.symm
  let dd : sides n m → Fin M → ℝ := fun σ y => (c (σ.1 (Greedy.ein hM hM' y)) - mu c (inside n m \ (σ.1 • holes n m t))) / √m
  let dd' : sides n m → Fin M' → ℝ := fun σ y => (c (σ.1 (Greedy.eout hM' y)) - mu c ((inside n m)ᶜ \ (σ.1 • reps n D))) / √m
  have hol : ∀ (σ : sides n m) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')), (σ.1 * Greedy.lift hM hM' π π') • holes n m t = σ.1 • holes n m t := fun σ π π' => by
    rw [mul_smul, Greedy.lift_smul_fix π π' fun x hx => .inl ((memH x).mp hx)]
  have rp : ∀ (σ : sides n m) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')), (σ.1 * Greedy.lift hM hM' π π') • reps n D = σ.1 • reps n D := fun σ π π' => by
    rw [mul_smul, Greedy.lift_smul_fix π π' fun x hx => .inr (by have := (memR _ _).mp hx; omega)]
  have eQ : ∀ σ : sides n m, ∑ y, dd σ y ^ 2 + ∑ y, dd' σ y ^ 2 = freeQ m c (σ.1 • holes n m t) (σ.1 • reps n D) := fun σ => by
    unfold freeQ
    simp only [dd, dd', div_pow, P2, ← sum_div]
    rw [insM σ.1 σ.2 fun x => (c x - mu c (inside n m \ (σ.1 • holes n m t))) ^ 2, outM σ.1 σ.2 fun x => (c x - mu c ((inside n m)ᶜ \ (σ.1 • reps n D))) ^ 2, add_div]
  have eY : ∀ i (σ : sides n m) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')), Last.Comp.sc (dd σ) (π • Greedy.iv M 0 K) + Last.Comp.sc (dd' σ) (π' • Greedy.iv M' 0 (e i)) =
      freeY m c (σ.1 • holes n m t) (σ.1 • reps n D) ((σ.1 * Greedy.lift hM hM' π π') • rowPos n m d (repN t u rep i) K) := fun i σ π π' => by
    have hτ : σ.1 * Greedy.lift hM hM' π π' ∈ sides n m := (sides n m).mul_mem σ.2 (Greedy.lift_sides π π')
    have o1 := rowMi i _ hτ fun x => c x - mu c (inside n m \ (σ.1 • holes n m t))
    have o2 := rowMo i _ hτ fun x => c x - mu c ((inside n m)ᶜ \ (σ.1 • reps n D))
    rw [rp] at o2
    unfold freeY
    rw [← o1, ← o2, sc_smul, sc_smul, add_div, sum_div, sum_div]
    simp only [dd, dd', Equiv.Perm.mul_apply, Greedy.lift_in, Greedy.lift_out]
  have z : Greedy.Sizes M M' r K B L e := by
    refine ⟨hr, hL, hB, rfl, ?_, hK, fun i _ => ?_⟩
    · rw [Esum r le_rfl, filter_true_of_mem fun x hx => mem_range.mp (hrep hx), hrep2]
      have := s.hN; push_cast; omega
    · have := rN' i; have := ee i; omega
  have bd : ∀ (σ : sides n m) (x : Fin n) (X : Finset (Fin n)), |(c x - mu c X) / √m| ≤ 6 * A / √m := fun σ x X => by
    rw [abs_div, abs_of_pos P0]
    refine div_le_div_of_nonneg_right ?_ P0.le
    exact (asl (U.cb x) (mu_le A0.le U.cb X)).trans (by linarith)
  have D57 : Data57 M M' r K B L e ω G dd dd' S h √m (6 * A) ε := by
    refine ⟨z, U.hS, Real.le_sqrt_of_sq_le U.hSm, h0, ?_, ?_, ?_, ?_, eR, fun σ => ?_, ?_, fun σ => ⟨fun _ _ _ _ h => .inl h, ?_, ?_⟩, ?_, ?_, fun σ => ?_, fun σ => ?_, fun σ x => bd σ _ _,
      fun σ x => bd σ _ _, fun σ => ?_⟩
    · rw [P2]; nlinarith [mul_nonneg A0.le (show (0 : ℝ) ≤ M by positivity)]
    · rw [P2]; nlinarith [mul_pos A0 M0']
    · have := U.big; linarith
    · rw [P2]; exact U.small
    · exact div_nonneg (g0 _ _) (by positivity)
    · have h1 := mean fun _ => 1
      have h2 : Greedy.Ew M M' ω (fun _ _ _ => 1) = ∑ δ, ω δ := by unfold Greedy.Ew; simp only [avg_const, mul_one]
      rw [← h2, h1]; exact g1
    · rintro i l X Y h (h1 | h1)
      · omega
      · omega
    · rintro i l X Y x y (h | ⟨h1, h2, h3, h4⟩) hx hy
      · exact .inl (by omega)
      by_cases hl : l - 1 ≤ -(B : ℤ)
      · exact .inl hl
      have q1 := rN' i
      have q2 := ee i
      refine .inr ⟨by omega, ?_, ?_, ?_⟩
      · have := card_erase_of_mem hx; have := card_pos.mpr ⟨x, hx⟩; omega
      · rw [card_insert_of_notMem hy]; push_cast; omega
      · have key := f.step l _ (σ.1 (Greedy.ein hM hM' x)) (σ.1 (Greedy.eout hM' y)) (by omega) h1
          (by rw [card_smul', Greedy.glue_card (hRr i), cR]; omega)
          (by rw [smul_inter_inside σ.2, card_smul', Greedy.glue_inside (hRr i)]; exact h2) h4
          (by rw [mem_smul', Greedy.glue_in (hRr i)]; exact hx)
          ((σ.2 _).mpr (by rw [Greedy.ein_val]; have := x.2; omega))
          (by rw [mem_smul', Greedy.glue_out (hRr i)]; exact hy)
          (by have := mt (σ.2 (Greedy.eout hM' y)).mp (by rw [Greedy.eout_val]; omega); omega)
        convert key using 1
        rw [← Greedy.smul_erase', ← Greedy.smul_insert']
        congr 1
        ext z
        rcases Greedy.cases_pos hM hM' z with ⟨z, rfl⟩ | ⟨z, rfl⟩ | h
        · rw [Greedy.glue_in (hRr i), mem_insert, mem_erase, mem_erase, Greedy.glue_in (hRr i), (Greedy.ein hM hM').injective.ne_iff]
          refine ⟨.inr, fun h => h.resolve_left fun h' => Greedy.out_notMem (hM := hM) y ⟨z, h'⟩⟩
        · rw [Greedy.glue_out (hRr i), mem_insert, mem_insert, mem_erase, Greedy.glue_out (hRr i), (Greedy.eout hM').injective.eq_iff]
          refine or_congr_right ⟨fun h => ⟨fun h' => Greedy.out_notMem (hM := hM) z ⟨x, h'.symm⟩, h⟩, fun h => h.2⟩
        · rw [Greedy.glue_rest h, mem_insert, mem_erase, Greedy.glue_rest h]
          have n1 : z ≠ Greedy.eout hM' y := by rintro rfl; rw [Greedy.eout_val] at h; have := y.2; omega
          have n2 : z ≠ Greedy.ein hM hM' x := by rintro rfl; rw [Greedy.ein_val] at h; have := x.2; omega
          simp [n1, n2]
    · intro dec
      refine le_trans ?_ hε
      unfold dmean avg
      rw [sum_div, sum_filter]
      refine sum_le_sum fun σ _ => ?_
      beta_reduce
      split
      · rename_i hF
        have hNP : ¬ f.NoPartition r rep (σ.1 • holes n m t) (σ.1 • reps n D) := by
          intro hNP
          apply hNP
          obtain ⟨X, Y, l, p1, p2, p3, p4⟩ := hF.parts
          have hlL : ∀ i < r, l i ≤ L := fun i hi => by
            rcases (p2 i hi).1 with h | h
            · omega
            · exact h.1
          have hlB : ∀ i < r, -(B : ℤ) < l i := fun i hi => by
            have h1 := sum_erase_add (range r) l (mem_range.mpr hi)
            have h2 : ∑ k ∈ (range r).erase i, l k ≤ ∑ k ∈ (range r).erase i, (L : ℤ) :=
              sum_le_sum fun k hk => hlL k (mem_range.mp (mem_of_mem_erase hk))
            rw [sum_const, card_erase_of_mem (mem_range.mpr hi), card_range, nsmul_eq_mul] at h2
            have : (B : ℤ) = ((r - 1 : ℕ) : ℤ) * L := by rw [hB]; push_cast; ring
            omega
          refine ⟨fun i => σ.1 • Greedy.glue hM hM' (Rr i) (X i) (Y i), l, p1, fun i hi => ?_, fun x hx i _ => ?_, fun x hx i _ => ?_, fun x h1 h2 => ?_⟩
          · obtain ⟨h1, h2, h3, _, _⟩ := p2 i hi
            have q1 := rN' i
            have q2 := ee i
            refine ⟨hlB i hi, hlL i hi, by rw [card_smul', Greedy.glue_card (hRr i), cR]; omega,
              by rw [smul_inter_inside σ.2, card_smul', Greedy.glue_inside (hRr i)]; exact h2, ?_⟩
            rcases h1 with h | h
            · have := hlB i hi; omega
            · exact h.2.2.2
          · obtain ⟨x, rfl⟩ := σ.1.surjective x
            rw [mem_smul'] at hx
            rw [mem_smul', Greedy.glue_rest (.inl ((memH x).mp hx))]
            intro h; have := hRr i x h; have := (memH x).mp hx; omega
          · obtain ⟨x, rfl⟩ := σ.1.surjective x
            rw [mem_smul', memR] at hx
            rw [mem_smul', Greedy.glue_rest (.inr (by omega)), memR, rN]
            have := x.2
            by_cases h : i ∈ rep <;> simp only [h, ite_true, ite_false, iff_true, iff_false] <;> omega
          · obtain ⟨x, rfl⟩ := σ.1.surjective x
            rw [mem_smul'] at h1 h2
            rcases Greedy.cases_pos hM hM' x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
            · simp only [mem_smul', Greedy.glue_in (hRr _)]; exact p3 y (mem_univ _)
            · simp only [mem_smul', Greedy.glue_out (hRr _)]; exact p4 y (mem_univ _)
            · rw [memH] at h1; rw [memR] at h2; omega
        rw [ite_eq_right hNP, mul_one]
      · refine div_nonneg (mul_nonneg ?_ zero_le_one) (by positivity)
        split <;> [exact le_rfl; exact g0 _ _]
    · intro i hi
      simp only [cutG]
      rw [mean fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16]
      refine (hmom i hi).trans ?_
      have : 0 ≤ S ^ 16 := by have := U.hS; positivity
      nlinarith
    · simp only [dd, ← sum_div]
      rw [insM σ.1 σ.2 fun x => c x - mu c (inside n m \ (σ.1 • holes n m t)), show ∑ x ∈ inside n m \ (σ.1 • holes n m t), (c x - mu c (inside n m \ (σ.1 • holes n m t))) = 0 from (sq_center _ c).1, zero_div]
    · simp only [dd', ← sum_div]
      rw [outM σ.1 σ.2 fun x => c x - mu c ((inside n m)ᶜ \ (σ.1 • reps n D)), show ∑ x ∈ (inside n m)ᶜ \ (σ.1 • reps n D), (c x - mu c ((inside n m)ᶜ \ (σ.1 • reps n D))) = 0 from (sq_center _ c).1, zero_div]
    · rw [eQ, div_pow, P2]; unfold freeQ
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ m0.le
      have n1 : ∑ x ∈ inside n m, c x ^ 2 + ∑ x ∈ (inside n m)ᶜ, c x ^ 2 = normSq c := by unfold normSq; exact sum_add_sum_compl _ _
      have n2 : ∑ x ∈ inside n m \ (σ.1 • holes n m t), (c x - mu c (inside n m \ (σ.1 • holes n m t))) ^ 2 ≤ ∑ x ∈ inside n m, c x ^ 2 :=
        (sq_center _ c).2.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
      have n3 : ∑ x ∈ (inside n m)ᶜ \ (σ.1 • reps n D), (c x - mu c ((inside n m)ᶜ \ (σ.1 • reps n D))) ^ 2 ≤ ∑ x ∈ (inside n m)ᶜ, c x ^ 2 :=
        (sq_center _ c).2.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
      have := U.cq
      have : 0 ≤ A * S ^ 2 := by positivity
      linarith
  have key := theorem57 (by linarith) D57 (F := fun σ => F (σ.1 • holes n m t) (σ.1 • reps n D)) (fun σ i => (hF _ _ i).mono (by linarith)) fun σ => hn _ _
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) key
  simp only [eQ]
  rw [row_Ew z G dd dd' fun σ T y => √m * barP i (freeQ m c (σ.1 • holes n m t) (σ.1 • reps n D)) (F (σ.1 • holes n m t) (σ.1 • reps n D) i (T / √m)) y]
  simp only [cutG, eY]
  rw [← mean]
  exact Greedy.Ew_congr fun σ π π' => by rw [hol, rp]

end Last

namespace Last
open Last.Comp in
/-- **Theorem 57′** for a test and any law `g` of designations. `g` has sixteenth moments `A S¹⁶` of the cutoffs of the rows, `ε` is the mass of the
exceptional designations -/
theorem theorem57_test {n m d K L r t u : ℕ} {c : Fin n → ℝ} {S h A ε : ℝ} (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R) (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε)
    {F : Finset (Fin n) → Finset (Fin n) → Fin r → ℝ → (Fin r → ℝ) → ℝ} (hF : ∀ H R i, Smo (F H R i) A)
    (hn : ∀ H R, ∀ x : Fin r → ℝ, ∑ i, x i = 0 → ∀ z : Fin r → ℝ, ∑ i, z i ≤ 0 → ∑ i, F H R i (z i) x ≤ 0) :
    ∑ i : Fin r, dmean n m t u g (fun σ => √m * barP i (freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1)))
        (F (σ • holes n m t) (σ • reps n (u + t - 1)) i (f.rowCut (repN t u rep i) σ / √m))
        (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d (repN t u rep i) K))) ≤
      (r * cst r (6 * A) + r * (6 * A)) * (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε) :=
  theorem57_aux U rfl f hrep hrep2 g0 g1 hmom hε hF hn

end Last
