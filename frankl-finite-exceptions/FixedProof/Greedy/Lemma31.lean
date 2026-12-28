module

public import FixedProof.Greedy.Concrete

@[expose] public section

/-! Lemma 31. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K B L r t u : ℕ}

theorem rowPos_zero (a : ℕ) : rowPos n m d 0 a = start n m d a := by
  ext x; have := x.2; simp only [rowPos, start, mem_filter, mem_univ, true_and]; omega

theorem Test.rowCut_zero (f : Test n m d K B L) : f.rowCut 0 = f.cut := by
  classical
  funext σ; unfold rowCut cut
  congr 2
  exact congrArg card (filter_congr fun l _ => by rw [rowPos_zero, chain_eq])

theorem Test.cut_ofFamily (r m d K L : ℕ) (F : Finset (Finset (Fin n))) (hF : Shifted F) :
    (Test.ofFamily m d K ((r - 1) * L) L F hF).cut = cutoff r m d K L F := by
  classical
  funext σ; unfold Test.cut cutoff Test.ofFamily; push_cast; congr!

theorem Test.rowCut_ge (f : Test n m d K B L) (D : ℕ) (σ : Equiv.Perm (Fin n)) : -(B : ℤ) ≤ f.rowCut D σ := by unfold rowCut; omega
theorem Test.rowCut_le (f : Test n m d K B L) (D : ℕ) (σ : Equiv.Perm (Fin n)) : f.rowCut D σ ≤ L := by
  classical
  unfold rowCut
  have := card_filter_le (Ioc (-(B : ℤ)) L) fun l => f.acc l (σ • rowPos n m d D (rank K l))
  rw [Int.card_Ioc] at this; omega

/-- a shifted feasible family has no partition with offsets of sum one -/
theorem noPartition_ofFamily {F : Finset (Finset (Fin n))} (hs : Shifted F) (hF : Feasible r t F) (ht : 1 ≤ t)
    {rep : Finset ℕ} (hrep : ∃ i < r, i ∈ rep) {H R : Finset (Fin n)} (hH : H.card = t - 1) (_hHR : Disjoint H R) :
    (Test.ofFamily m d K B L F hs).NoPartition r rep H R := by
  rintro ⟨X, l, _, h2, h3, h4, h5⟩
  have key := hF (fun i => X i) fun i => (h2 i i.2).2.2.2.2
  have : Hᶜ ⊆ (univ : Finset (Fin r)).biUnion fun i => X i := fun x hx => by
    rw [mem_compl] at hx
    rw [mem_biUnion]
    by_cases hR : x ∈ R
    · obtain ⟨i, hi, hi'⟩ := hrep; exact ⟨⟨i, hi⟩, mem_univ _, (h4 x hR i hi).mpr hi'⟩
    · obtain ⟨i, ⟨hi, hi'⟩, _⟩ := h5 x hx hR; exact ⟨⟨i, hi⟩, mem_univ _, hi'⟩
  have h6 := card_le_card this
  rw [card_compl, Fintype.card_fin, hH] at h6
  have := card_le_univ H; rw [Fintype.card_fin] at this
  omega

namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem hKd : K ≤ d := by have := s.he; omega
/-- the number of labels outside -/
theorem hN : (n : ℤ) = m + (r * (d - K) - (t + u)) := by
  have h1 := s.hm; have h2 := s.hu; zify at h1 h2; rw [h1]; linarith
theorem mn : m + (u + t - 1) + 1 ≤ n := by
  have h1 := s.hN; have h2 := s.he; have h3 := s.hr; have h4 := s.ht
  zify at h2 h3
  have h5 : ((u + t - 1 : ℕ) : ℤ) = u + t - 1 := by omega
  rw [h5] at h2
  have h6 : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr; have := s.hKd; omega
  have h7 : (0 : ℤ) < (r + 2) * ((r - 1 : ℕ) * L + r) := by have := s.hr; positivity
  omega
end Frame

theorem Test.greedy_aux (s : Frame r n t u d m K L) (hB : B = (r - 1) * L) (f : Test n m d K B L) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R) (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    {S Q ε : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 4) ≤ Q * S ^ 4)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε) :
    ∑ i ∈ range r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) ≤
      2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * Q)) ^ 2 * S ^ 2 / m + r * L * ε := by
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
  let g' : Finset (Fin n) → Finset (Fin n) → ℝ := fun H R => if f.NoPartition r rep H R then g H R else 0
  let W : Equiv.Perm (Fin n) → ℝ := fun σ => g' (σ • holes n m t) (σ • reps n D)
  have g'0 : ∀ H R, 0 ≤ g' H R := fun H R => by simp only [g']; split <;> [exact g0 _ _; exact le_rfl]
  have g'1 : ∀ H R, g' H R ≤ g H R := fun H R => by simp only [g']; split <;> [exact le_rfl; exact g0 _ _]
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
    unfold Greedy.Tc rowCut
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
  have mean : ∀ Φ : Equiv.Perm (Fin n) → ℝ, Greedy.Ew M M' ω (fun σ π π' => Φ (σ.1 * Greedy.lift hM hM' π π')) = dmean n m t u g' Φ := fun Φ =>
    Greedy.Ew_lift hW Φ
  have mono : ∀ Φ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ Φ σ) → dmean n m t u g' Φ ≤ dmean n m t u g Φ := fun Φ h =>
    avg_mono fun σ _ => mul_le_mul_of_nonneg_right (g'1 _ _) (h σ)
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
  have w : Greedy.Law M M' r K B L e ω G S Q := by
    refine ⟨⟨hr, hL, hB, rfl, ?_, hK, fun i _ => ?_⟩, fun σ => ?_, ?_, fun σ => ⟨fun _ _ _ _ h => .inl h, ?_, ?_⟩, ?_, hS, hQ, ?_⟩
    · rw [Esum r le_rfl, filter_true_of_mem fun x hx => mem_range.mp (hrep hx), hrep2]
      have := s.hN; push_cast; omega
    · have := rN' i; have := ee i; omega
    · exact div_nonneg (g'0 _ _) (by positivity)
    · have h1 := mean fun _ => 1
      have h2 : Greedy.Ew M M' ω (fun _ _ _ => 1) = ∑ δ, ω δ := by unfold Greedy.Ew; simp only [avg_const, mul_one]
      rw [← h2, h1]
      exact (mono _ fun _ => zero_le_one).trans g1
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
    · -- a division would give a partition
      intro σ hσ hF
      have hNP : f.NoPartition r rep (σ.1 • holes n m t) (σ.1 • reps n D) := by
        by_contra h
        apply hσ
        simp only [ω, W, g']
        rw [ite_eq_right h, zero_div]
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
    · intro i hi
      simp only [cutG]
      rw [mean fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 4]
      exact (mono _ fun σ => by positivity).trans (hmom i hi)
  have key := w.greedy
  simp only [cutG] at key
  rw [sum_congr rfl fun i _ => mean fun σ => (f.rowCut (repN t u rep i) σ : ℝ)] at key
  -- the exceptional designations are charged once
  have bad : ∀ i, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) ≤
      dmean n m t u g' (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) + L * ε := fun i => by
    have h1 : dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) ≤ dmean n m t u g' (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) +
        L * dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) := by
      unfold dmean
      rw [← avg_mul, ← avg_add]
      refine avg_mono fun σ _ => ?_
      simp only [g']
      have h2 : (f.rowCut (repN t u rep i) σ : ℝ) ≤ L := by exact_mod_cast f.rowCut_le _ σ
      split
      · simp
      · have := mul_le_mul_of_nonneg_left h2 (g0 (σ • holes n m t) (σ • reps n (u + t - 1)))
        linarith
    have : (L : ℝ) * dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ L * ε := by gcongr
    linarith
  have h3 : ∑ i ∈ range r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) ≤
      ∑ i ∈ range r, dmean n m t u g' (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) + r * (L * ε) := by
    refine (sum_le_sum fun i _ => bad i).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hmM : (m : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : m ≤ 2 * M)
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h4 : (r : ℝ) * ((4 * r : ℝ) ^ 4 / M * (2 * Greedy.Law.W r Q S) ^ 2) ≤ 2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * Q)) ^ 2 * S ^ 2 / m := by
    unfold Greedy.Law.W
    rw [show (r : ℝ) * (r : ℝ) ^ 4 * Q = r ^ 5 * Q by ring]
    have : (1 : ℝ) / M ≤ 2 / m := by rw [div_le_div_iff₀ M0 m0]; linarith
    calc _ = 2 ^ 16 * r ^ 5 * (1 + √(r ^ 5 * Q)) ^ 2 * S ^ 2 * (1 / M) := by ring
      _ ≤ 2 ^ 16 * r ^ 5 * (1 + √(r ^ 5 * Q)) ^ 2 * S ^ 2 * (2 / m) := by gcongr
      _ = _ := by ring
  linarith

/-- **Lemma 31** for tests and arbitrary laws of designations. `Q S⁴` bounds the fourth moments of the cutoffs of the two kinds of rows, `ε`
the mass of the exceptional designations. -/
theorem Test.greedy (s : Frame r n t u d m K L) (f : Test n m d K ((r - 1) * L) L) {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R) (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    {S Q ε : ℝ} (hS : 1 ≤ S) (hQ : 0 ≤ Q)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 4) ≤ Q * S ^ 4)
    (hε : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε) :
    ∑ i ∈ range r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ)) ≤
      2 ^ 17 * r ^ 5 * (1 + √(r ^ 5 * Q)) ^ 2 * S ^ 2 / m + r * L * ε :=
  f.greedy_aux s rfl hrep hrep2 g0 g1 hS hQ hmom hε

end Last
