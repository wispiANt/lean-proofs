module

public import FixedProof.Step.Defs

@[expose] public section

/-! §11: (Step) and Lemma 30 give `T = Z_H(X₀) - μ_H + o(S)` in mean square, and the same for the sets of offset `j = O(S)`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m : ℕ}

theorem slab_sq (a b : ℕ) (x : Fin n) : slab m a b x ^ 2 = |slab m a b x| := by unfold slab; split_ifs <;> norm_num

theorem slab_abs_le (a b : ℕ) (x : Fin n) : |slab m a b x| ≤ 1 := by unfold slab; split_ifs <;> norm_num

/-- the number of labels in the inner slab -/
theorem slab_in {a b : ℕ} (hmn : m ≤ n) (ha : a ≤ m) : ∑ x ∈ inside n m, slab m a b x = a := by
  have : ∀ x ∈ inside n m, slab m a b x = if m ≤ x.val + a then 1 else 0 := fun x hx => by
    unfold slab; rw [ite_eq_left (mem_inside.mp hx)]
  rw [sum_congr rfl this, sum_boole]
  have e : (inside n m).filter (fun x => m ≤ x.val + a) = univ.filter fun x : Fin n => m - a ≤ x.val ∧ x.val < m := by
    ext x; simp only [mem_filter, mem_inside, mem_univ, true_and]; omega
  rw [e, card_seg' hmn]; congr 1; omega

/-- the number of labels in the outer slab -/
theorem slab_out {a b : ℕ} (hb : m + b ≤ n) : ∑ x ∈ (inside n m)ᶜ, slab m a b x = -b := by
  have : ∀ x ∈ (inside n m)ᶜ, slab m a b x = -(if x.val < m + b then 1 else 0) := fun x hx => by
    unfold slab; rw [ite_eq_right (fun h => mem_compl.mp hx (mem_inside.mpr h))]; split <;> simp
  rw [sum_congr rfl this, sum_neg_distrib, sum_boole]
  have e : (inside n m)ᶜ.filter (fun x => x.val < m + b) = univ.filter fun x : Fin n => m ≤ x.val ∧ x.val < m + b := by
    ext x; simp only [mem_filter, mem_compl, mem_inside, mem_univ, true_and]; omega
  rw [e, card_seg' hb]; congr 2; omega

theorem slab_abs_in {a b : ℕ} (hmn : m ≤ n) (ha : a ≤ m) : ∑ x ∈ inside n m, |slab m a b x| = a := by
  rw [← slab_in (b := b) hmn ha]
  refine sum_congr rfl fun x hx => ?_
  unfold slab; rw [ite_eq_left (mem_inside.mp hx)]; split <;> simp

theorem slab_abs_out {a b : ℕ} (hb : m + b ≤ n) : ∑ x ∈ (inside n m)ᶜ, |slab m a b x| = b := by
  have h := slab_out (n := n) (m := m) (a := a) hb
  have : ∑ x ∈ (inside n m)ᶜ, |slab m a b x| = -∑ x ∈ (inside n m)ᶜ, slab m a b x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    unfold slab; rw [ite_eq_right (fun h => mem_compl.mp hx (mem_inside.mpr h))]; split <;> simp
  rw [this, h, neg_neg]

theorem slab_normSq {a b : ℕ} (ha : a ≤ m) (hb : m + b ≤ n) : normSq (slab m a b : Fin n → ℝ) = a + b := by
  unfold normSq; simp only [slab_sq]
  rw [split_sides (m := m), slab_abs_in (by omega) ha, slab_abs_out hb]

/-- subtracting the means of the two sides -/
noncomputable def cen (m : ℕ) (g : Fin n → ℝ) (x : Fin n) : ℝ :=
  g x - if x.val < m then (∑ y ∈ inside n m, g y) / m else (∑ y ∈ (inside n m)ᶜ, g y) / (n - m : ℕ)

theorem cen_in (g : Fin n → ℝ) {x : Fin n} (h : x ∈ inside n m) : cen m g x = g x - (∑ y ∈ inside n m, g y) / m := by
  unfold cen; rw [ite_eq_left (mem_inside.mp h)]
theorem cen_out (g : Fin n → ℝ) {x : Fin n} (h : x ∈ (inside n m)ᶜ) : cen m g x = g x - (∑ y ∈ (inside n m)ᶜ, g y) / (n - m : ℕ) := by
  unfold cen; rw [ite_eq_right fun h' => mem_compl.mp h (mem_inside.mpr h')]

theorem cen_centred (hm : 0 < m) (hn : m < n) (g : Fin n → ℝ) : Centred m (cen m g) := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have n0 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - m ≠ 0)
  constructor <;> unfold lin
  · rw [sum_congr rfl fun x hx => cen_in g hx, sum_sub_distrib, sum_const, card_inside hn.le, nsmul_eq_mul, mul_div_cancel₀ _ m0, sub_self]
  · rw [sum_congr rfl fun x hx => cen_out g hx, sum_sub_distrib, sum_const, card_out hn.le, nsmul_eq_mul, mul_div_cancel₀ _ n0, sub_self]

theorem sum_cen_sq {I : Finset (Fin n)} (g : Fin n → ℝ) (M : ℝ) (hM : (I.card : ℝ) = M) :
    ∑ x ∈ I, (g x - (∑ y ∈ I, g y) / M) ^ 2 ≤ ∑ x ∈ I, g x ^ 2 := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  have M0 : 0 < M := by rw [← hM]; exact_mod_cast hI.card_pos
  have : ∑ x ∈ I, (g x - (∑ y ∈ I, g y) / M) ^ 2 = ∑ x ∈ I, g x ^ 2 - (∑ y ∈ I, g y) ^ 2 / M := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hM, ← sum_mul, mul_assoc, ← mul_sum]
    field_simp; ring
  rw [this]; linarith [show 0 ≤ (∑ y ∈ I, g y) ^ 2 / M by positivity]

theorem cen_normSq (hmn : m ≤ n) (g : Fin n → ℝ) : normSq (cen m g) ≤ normSq g := by
  unfold normSq
  rw [split_sides (m := m), split_sides (m := m) fun x => g x ^ 2]
  refine add_le_add ?_ ?_
  · rw [sum_congr rfl fun x hx => by rw [cen_in g hx]]
    exact sum_cen_sq g _ (by rw [card_inside hmn])
  · rw [sum_congr rfl fun x hx => by rw [cen_out g hx]]
    exact sum_cen_sq g _ (by rw [card_out hmn])

/-- the value of `lin (cen g)` -/
theorem lin_cen (g : Fin n → ℝ) (X : Finset (Fin n)) : lin (cen m g) X = lin g X -
    ((X ∩ inside n m).card * ((∑ y ∈ inside n m, g y) / m) + (X \ inside n m).card * ((∑ y ∈ (inside n m)ᶜ, g y) / (n - m : ℕ))) := by
  unfold lin
  rw [← sum_inter_add_sum_sdiff X (inside n m), ← sum_inter_add_sum_sdiff X (inside n m) g,
    sum_congr rfl fun x hx => cen_in g (mem_inter.mp hx).2,
    sum_congr rfl fun x hx => cen_out g (mem_compl.mpr (mem_sdiff.mp hx).2), sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem vfac_le_one {M a : ℕ} (hM : 1 < M) (ha : a ≤ M) : vfac M a ≤ 1 := by
  have M1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (a : ℝ) ≤ M := by exact_mod_cast ha
  unfold vfac
  rw [div_le_one (by nlinarith)]
  nlinarith [sq_nonneg ((a : ℝ) - M / 2), sq_nonneg ((M : ℝ) - 2)]

theorem vfac_nonneg {M a : ℕ} (hM : 1 < M) (ha : a ≤ M) : 0 ≤ vfac M a := by
  have M1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (a : ℝ) ≤ M := by exact_mod_cast ha
  unfold vfac
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) (by linarith))

/-- the second moment of a centred linear function -/
theorem lin_sq_le (hm : 1 < m) (hn : 1 < n - m) (A : Finset (Fin n)) {c : Fin n → ℝ} (hc : Centred m c) :
    avg n m (fun σ => lin c (σ • A) ^ 2) ≤ normSq c := by
  have hmn : m ≤ n := by omega
  have e : avg n m (fun σ => lin c (σ • A) ^ 2) = avg n m fun σ => lin c (σ • A) * lin c (σ • A) := avg_congr fun σ _ => sq _
  rw [e, cov_all hm hn A c hc]
  unfold normSq
  rw [split_sides (m := m)]
  have a1 : (A ∩ inside n m).card ≤ m := by have := card_le_card (inter_subset_right : A ∩ inside n m ⊆ _); rwa [card_inside hmn] at this
  have a2 : (A \ inside n m).card ≤ n - m := by
    have := card_le_card (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2 : A \ inside n m ⊆ (inside n m)ᶜ); rwa [card_out hmn] at this
  simp only [← sq]
  exact add_le_add (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (vfac_le_one hm a1))
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (vfac_le_one hn a2))

theorem avg_add_sq3 (f g : Equiv.Perm (Fin n) → ℝ) (e : ℝ) :
    avg n m (fun σ => (f σ + g σ + e) ^ 2) ≤ 3 * avg n m (fun σ => f σ ^ 2) + 3 * avg n m (fun σ => g σ ^ 2) + 3 * e ^ 2 := by
  rw [← avg_mul, ← avg_mul, ← avg_const (n := n) (m := m) (3 * e ^ 2), ← avg_add, ← avg_add]
  exact avg_mono fun σ _ => by nlinarith [sq_nonneg (f σ - g σ), sq_nonneg (f σ - e), sq_nonneg (g σ - e)]

variable {r t u d K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the shares of a set of rank `K` differ from `1/r` by at most `2 h` -/
theorem Cut.share_h (c : Cut r n t u d m K h η F) :
    |(K : ℝ) / m - 1 / r| ≤ 2 * h ∧ |((d - K : ℕ) : ℝ) / (n - m : ℕ) - 1 / r| ≤ 2 * h := by
  have r3 := c.r3; have m0 := c.m0'; have N0 := c.N0'; have hh := c.hh; have η1 := c.η1; have η0 := c.η0
  have r0 : (0 : ℝ) < r := by linarith
  have t0 : (0 : ℝ) ≤ t := by positivity
  have u0 : (0 : ℝ) ≤ u := by positivity
  rw [Nat.cast_sub c.hKd, c.N_cast]
  have e1 : (K : ℝ) / m - 1 / r = -(t / m / r) := by rw [c.Kr]; field_simp; ring
  have e2 : ((d : ℝ) - K) / (n - m) - 1 / r = (t + u) / (n - m) / r := by rw [c.dKr]; field_simp; ring
  have b1 : (t : ℝ) / m / r ≤ 2 * h := by
    rw [div_le_iff₀ r0]; have := (abs_le.mp c.tm).2
    nlinarith [mul_pos r0 hh]
  have b2 : ((t : ℝ) + u) / (n - m) / r ≤ 2 * h := by
    rw [div_le_iff₀ r0]; have := (abs_le.mp c.tN).2
    nlinarith [mul_pos r0 hh]
  rw [e1, e2, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact ⟨b1, b2⟩

/-- `T = Z_H(X₀) - μ_H + o(S)` -/
theorem Cut.star (c : Cut r n t u d m K h η F) {T : Equiv.Perm (Fin n) → ℝ} {v : Fin n → ℝ} {a b : ℕ} (ha : a ≤ m) (hb : m + b ≤ n)
    (hv : Centred m v) {ε Q : ℝ} (h1 : avg n m (fun σ => (T σ - lin v (chain m d σ K)) ^ 2) ≤ ε * Q)
    (h2 : normSq (fun x => v x - slab m a b x) ≤ ε * Q) :
    avg n m (fun σ => (T σ - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r)) ^ 2) ≤ 6 * ε * Q + 12 * (((a : ℝ) + b) * h) ^ 2 := by
  obtain ⟨hm1, hn1, _⟩ := c.shares (by have := c.η1; linarith)
  have hmn := c.mn
  have hst := start_mem_slice (n := n) (d := d) (a := K) hmn (by have := c.hm; have := c.hr; nlinarith) c.hKd (by have := c.hdm; omega)
  have hh := c.hh
  obtain ⟨s1, s2⟩ := c.share_h
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = fun x => v x - slab m a b x := ⟨_, rfl⟩
  have cw := cen_centred (n := n) (m := m) (by omega) (by omega) w
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ((a : ℝ) - b) / r - (K * (a / m) + (d - K : ℕ) * (-b / (n - m : ℕ))) := ⟨_, rfl⟩
  have key : ∀ σ ∈ sides n m, T σ - (lin (slab m a b) (chain m d σ K) - ((a : ℝ) - b) / r) =
      (T σ - lin v (chain m d σ K)) + lin (cen m w) (σ • start n m d K) + e := fun σ hσ => by
    have hs := smul_slice hσ hst
    rw [chain_eq, lin_cen, (mem_slice.mp hs).2, card_sdiff_inside hs]
    have l1 : lin w (σ • start n m d K) = lin v (σ • start n m d K) - lin (slab m a b) (σ • start n m d K) := by
      rw [hw]; unfold lin; rw [sum_sub_distrib]
    have l2 : ∑ y ∈ inside n m, w y = -a := by
      have h3 : ∑ y ∈ inside n m, v y = 0 := hv.1
      rw [hw, sum_sub_distrib, slab_in hmn ha, h3, zero_sub]
    have l3 : ∑ y ∈ (inside n m)ᶜ, w y = b := by
      have h3 : ∑ y ∈ (inside n m)ᶜ, v y = 0 := hv.2
      rw [hw, sum_sub_distrib, slab_out hb, h3, zero_sub, neg_neg]
    rw [l1, l2, l3, he]; ring
  rw [avg_congr fun σ hσ => by rw [key σ hσ]]
  refine (avg_add_sq3 _ _ e).trans ?_
  have g2 : avg n m (fun σ => lin (cen m w) (σ • start n m d K) ^ 2) ≤ ε * Q :=
    (lin_sq_le hm1 hn1 _ cw).trans ((cen_normSq hmn w).trans (by rw [hw]; exact h2))
  have g3 : |e| ≤ 2 * (((a : ℝ) + b) * h) := by
    have : e = -(a * ((K : ℝ) / m - 1 / r)) + b * (((d - K : ℕ) : ℝ) / (n - m : ℕ) - 1 / r) := by rw [he]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a), abs_of_nonneg (by positivity : (0 : ℝ) ≤ b)]
    have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ b)
    linarith
  have g4 : e ^ 2 ≤ (2 * (((a : ℝ) + b) * h)) ^ 2 := by rw [← sq_abs e]; gcongr
  nlinarith

/-- the count of a slab changes little from offset `0` to offset `j` -/
theorem Cut.slab_shift (c : Cut r n t u d m K h η F) {a b : ℕ} (ha : a ≤ m) (hb : m + b ≤ n) {j : ℤ} {M : ℕ} (hj : |j| ≤ M) (hMK : M ≤ K) (hMd : K + M ≤ d) :
    avg n m (fun σ => (lin (slab m a b) (chain m d σ (rank K j)) - lin (slab m a b) (chain m d σ K)) ^ 2) ≤ 8 * M ^ 2 * (a + b) / m := by
  classical
  obtain ⟨hm1, hn1, _⟩ := c.shares (by have := c.η1; linarith)
  have hmn := c.mn
  have hKm := c.K_le_m
  have hdm := c.hdm
  have m0 := c.m0'
  have hN := c.hN
  have η1 := c.η1
  obtain ⟨p, hp⟩ : ∃ p, p = rank K j := ⟨_, rfl⟩
  have p1 : (p : ℤ) = K + j := by rw [hp]; have := abs_le.mp hj; unfold rank; omega
  have p2 := abs_le.mp hj
  rw [← hp]
  have hKm' : K + M ≤ m := by
    have h1 := c.dKr; have h2 := c.Kr; have h3 := c.r3
    have h4 : (d : ℝ) + m ≤ n := by exact_mod_cast hdm
    have h5 : (K : ℝ) + M ≤ d := by exact_mod_cast hMd
    have h6 := c.hm; have h7 := c.hr
    have h8 : 3 * K ≤ r * K := by gcongr
    omega
  -- the changed positions
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin n), P = symmDiff (start n m d p) (start n m d K) := ⟨_, rfl⟩
  let s : Fin n → ℝ := fun x => |slab m a b x|
  have pw : ∀ σ ∈ sides n m, |lin (slab m a b) (chain m d σ p) - lin (slab m a b) (chain m d σ K)| ≤ lin s (σ • P) := fun σ hσ => by
    rw [chain_eq, chain_eq, lin_smul, lin_smul, lin_smul]
    have e : ∑ x ∈ start n m d p, slab m a b (σ x) - ∑ x ∈ start n m d K, slab m a b (σ x) =
        ∑ x ∈ start n m d p \ start n m d K, slab m a b (σ x) - ∑ x ∈ start n m d K \ start n m d p, slab m a b (σ x) := by
      rw [← sum_inter_add_sum_sdiff (start n m d p) (start n m d K), ← sum_inter_add_sum_sdiff (start n m d K) (start n m d p), inter_comm]; ring
    rw [e, hP, symmDiff_def, show ∀ A B : Finset (Fin n), A ⊔ B = A ∪ B from fun _ _ => rfl, sum_union (disjoint_sdiff_sdiff)]
    exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  have cP : (P.card : ℝ) ≤ 2 * M ∧ ((P ∩ inside n m).card : ℝ) ≤ M ∧ ((P \ inside n m).card : ℝ) ≤ M := by
    have q1 : P ∩ inside n m ⊆ univ.filter fun x : Fin n => min p K ≤ x.val ∧ x.val < max p K := fun x hx => by
      rw [hP, mem_inter, mem_symmDiff, mem_start, mem_start, mem_inside] at hx
      simp only [mem_filter, mem_univ, true_and]; omega
    have q2 : P \ inside n m ⊆ univ.filter fun x : Fin n => m + (d - max p K) ≤ x.val ∧ x.val < m + (d - min p K) := fun x hx => by
      rw [hP, mem_sdiff, mem_symmDiff, mem_start, mem_start, mem_inside] at hx
      simp only [mem_filter, mem_univ, true_and]; omega
    have q3 := card_le_card q1
    have q4 := card_le_card q2
    rw [card_seg' (by omega)] at q3 q4
    have q5 := card_sdiff_add_card_inter P (inside n m)
    refine ⟨?_, ?_, ?_⟩ <;> exact_mod_cast (by omega)
  have sP : ∀ σ : Equiv.Perm (Fin n), 0 ≤ lin s (σ • P) ∧ lin s (σ • P) ≤ 2 * M := fun σ => by
    refine ⟨sum_nonneg fun x _ => abs_nonneg _, le_trans (sum_le_sum fun x _ => slab_abs_le a b x) ?_⟩
    rw [sum_const, nsmul_eq_mul, mul_one, card_smul']; exact cP.1
  have mean : avg n m (fun σ => lin s (σ • P)) ≤ M * (a / m) + M * (b / (n - m : ℕ)) := by
    have one : ∀ {I : Finset (Fin n)}, IsSide n m I → ∀ B ⊆ I, (B.card : ℝ) ≤ M → avg n m (fun σ => lin s (σ • B)) ≤ M * ((∑ y ∈ I, s y) / I.card) := fun {I} hI B hB hc => by
      simp only [lin_smul, avg_sum]
      have s0 : 0 ≤ ∑ y ∈ I, s y := sum_nonneg fun x _ => abs_nonneg _
      calc _ = ∑ x ∈ B, (∑ y ∈ I, s y) / I.card := sum_congr rfl fun x hx => by
            have := avg_point hI (hB hx) s
            have i0 : (I.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x, hB hx⟩).ne'
            field_simp; linarith
        _ = B.card * ((∑ y ∈ I, s y) / I.card) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have i1 := one (.inl rfl) (P ∩ inside n m) inter_subset_right cP.2.1
    have i2 := one (.inr rfl) (P \ inside n m) (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) cP.2.2
    rw [slab_abs_in hmn ha, card_inside hmn] at i1
    rw [slab_abs_out hb, card_out hmn] at i2
    simp only [lin_split (m := m) s _ P]
    rw [avg_add]; exact add_le_add i1 i2
  have Nm : (m : ℝ) / 2 ≤ (n - m : ℕ) := by rw [c.N_cast]; nlinarith
  calc _ ≤ avg n m (fun σ => 2 * M * lin s (σ • P)) := avg_mono fun σ hσ => by
        rw [← sq_abs]; have := pw σ hσ; have := sP σ
        nlinarith [abs_nonneg (lin (slab m a b) (chain m d σ p) - lin (slab m a b) (chain m d σ K))]
    _ = 2 * M * avg n m (fun σ => lin s (σ • P)) := avg_mul _ _
    _ ≤ 2 * M * (M * (a / m) + M * (b / (m / 2))) := by
        gcongr; refine mean.trans ?_; gcongr
    _ ≤ _ := by
        have a0 : (0 : ℝ) ≤ a := by positivity
        have b0 : (0 : ℝ) ≤ b := by positivity
        rw [show 2 * (M : ℝ) * (M * (a / m) + M * (b / (m / 2))) = M ^ 2 * (2 * a + 4 * b) / m by field_simp; ring]
        refine div_le_div_of_nonneg_right ?_ m0.le
        nlinarith [mul_nonneg (sq_nonneg (M : ℝ)) a0, mul_nonneg (sq_nonneg (M : ℝ)) b0]

end Last
