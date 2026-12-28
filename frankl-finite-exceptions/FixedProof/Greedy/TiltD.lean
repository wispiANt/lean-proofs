module

public import FixedProof.Greedy.TiltC

@[expose] public section

/-! Lemma 33: the shift of the row means. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}

/-- positions of a side that a density does not distinguish carry equal shares of a centred sum -/
theorem share {I H P : Finset (Fin n)} (hI : IsSide n m I) (hH : H ⊆ I) (hP : P ⊆ I \ H) {c : Fin n → ℝ} (hc : lin c I = 0)
    {G : Equiv.Perm (Fin n) → ℝ} (hG : ∀ σ, ∀ z ∈ I \ H, ∀ z' ∈ I \ H, G (σ * Equiv.swap z z') = G σ) :
    ((I.card : ℝ) - H.card) * avg n m (fun σ => G σ * lin c (σ • P)) = -(P.card * avg n m fun σ => G σ * lin c (σ • H)) := by
  have e : ∀ A : Finset (Fin n), avg n m (fun σ => G σ * lin c (σ • A)) = ∑ z ∈ A, avg n m fun σ => G σ * c (σ z) := fun A => by
    rw [← avg_sum]; exact avg_congr fun σ _ => by rw [lin_smul, mul_sum]
  have z0 : avg n m (fun σ => G σ * lin c (σ • I)) = 0 := by
    rw [← avg_const (n := n) (m := m) 0]; exact avg_congr fun σ hσ => by rw [smul_side hI hσ, hc, mul_zero]
  have eq : ∀ z ∈ I \ H, ∀ z' ∈ I \ H, avg n m (fun σ => G σ * c (σ z)) = avg n m fun σ => G σ * c (σ z') := fun z hz z' hz' => by
    rw [← avg_mul_right (swap_mem ((side_iff hI (mem_sdiff.mp hz).1).mp (mem_sdiff.mp hz').1)) fun σ => G σ * c (σ z)]
    exact avg_congr fun σ _ => by rw [hG σ z hz z' hz', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rcases P.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [e ∅]; simp
  have hz := hP hz
  rw [e] at z0
  rw [e, e, sum_congr rfl fun z' h' => eq z' (hP h') z hz, sum_const, nsmul_eq_mul]
  rw [← sum_sdiff hH, sum_congr rfl fun z' h' => eq z' h' z hz, sum_const, nsmul_eq_mul, card_sdiff_of_subset hH, Nat.cast_sub (card_le_card hH)] at z0
  linear_combination (P.card : ℝ) * z0

/-- the mean of a linear function of the weighted set -/
theorem dens_lin {I H : Finset (Fin n)} (hI : IsSide n m I) (hH : H ⊆ I) {w : Fin n → ℝ} (c : Fin n → ℝ) :
    avg n m (fun σ => Greedy.dens I w H.card (σ • H) * lin c (σ • H)) = ∑ x ∈ I, c x * LastTools.wincl I w H.card {x} := by
  have c1 : (I.card.choose H.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (card_le_card hH)).ne'
  rw [avg_side hI hH fun X => Greedy.dens I w H.card X * lin c X, expect_eq_sum_div_card, card_powersetCard]
  simp only [LastTools.wincl, ← LastTools.wmean_mul_const]
  rw [← LastTools.wmean_sum]
  unfold LastTools.wmean Greedy.dens
  rw [sum_div, sum_div]
  refine sum_congr rfl fun X hX => ?_
  have : lin c X = ∑ i ∈ I, c i * if {i} ⊆ X then 1 else 0 := by
    simp only [singleton_subset_iff, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, inter_eq_right.mpr (mem_powersetCard.mp hX).1]; rfl
  dsimp only
  rw [← this]; field_simp

/-- the mean number of designated labels weighted by `c`, on one side -/
noncomputable def shiftOf (I : Finset (Fin n)) (m : ℕ) (φ c : Fin n → ℝ) (D : ℕ) : ℝ := ∑ x ∈ I, c x * LastTools.wincl I (wt m φ) D {x}

section rows
variable (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) {c : Fin n → ℝ} (hc : Centred m c)
include s g hc

theorem tilt_lin : dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • holes n m t)) = shiftOf (inside n m) m φ c (t - 1) ∧
    dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • reps n (u + t - 1))) = shiftOf (inside n m)ᶜ m φ c (u + t - 1) := by
  have hmn := s.mln; have b6 := s.mn; have b8 := s.ht; have b9 := s.hm
  have cI := card_inside hmn
  have cO := card_out hmn
  have cH := card_holes (n := n) (m := m) (t := t) (by omega) hmn s.ht
  have cR := card_reps (n := n) (D := u + t - 1) (by omega)
  have sH : holes n m t ⊆ inside n m := fun x hx => by
    have : m < x.val + t ∧ x.val < m := by simpa [holes] using hx
    exact mem_inside.mpr this.2
  have sR : reps n (u + t - 1) ⊆ (inside n m)ᶜ := fun x hx => by
    have : n - (u + t - 1) ≤ x.val := by simpa [reps] using hx
    rw [mem_compl, mem_inside]; omega
  have w0 : ∀ I : Finset (Fin n), ∀ x ∈ I, 0 < wt m φ x := fun _ x _ => g.e0.trans_le (wt_pos g x)
  have one : ∀ {I H : Finset (Fin n)}, IsSide n m I → H ⊆ I → avg n m (fun σ => Greedy.dens I (wt m φ) H.card (σ • H)) = 1 := fun {I H} hI hH => by
    rw [avg_side hI hH, Greedy.lik_eq]
    unfold Greedy.lik
    have h1 := (LastTools.es_pos (w0 I) (card_le_card hH)).ne'
    have h2 : (I.card.choose H.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (card_le_card hH)).ne'
    field_simp
  have o1 := one (.inl rfl) sH
  have o2 := one (.inr rfl) sR
  have l1 := dens_lin (m := m) (.inl rfl) sH (w := wt m φ) c
  have l2 := dens_lin (m := m) (.inr rfl) sR (w := wt m φ) c
  rw [cH] at o1 l1; rw [cR] at o2 l2
  unfold dmean tilt shiftOf
  constructor
  · have i := avg_indep sH sR (fun X => Greedy.dens (inside n m) (wt m φ) (t - 1) X * lin c X) fun X => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) X
    rw [o2, l1, mul_one] at i
    rw [← i]; exact avg_congr fun σ _ => by ring
  · have i := avg_indep sH sR (fun X => Greedy.dens (inside n m) (wt m φ) (t - 1) X) fun X => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) X * lin c X
    rw [o1, l2, one_mul] at i
    rw [← i]; exact avg_congr fun σ _ => by ring

/-- the mean of the linear function over one row at offset zero -/
theorem row_lin {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) :
    dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d D K)) =
      -(K / (r * K + 1) * shiftOf (inside n m) m φ c (t - 1)) +
        ((if D = 0 then 0 else 1) - ((d : ℝ) - K - D) / ((n - m : ℕ) - (u + t - 1 : ℕ))) * shiftOf (inside n m)ᶜ m φ c (u + t - 1) := by
  have hmn := s.mln; have b1 := s.B5; have b2 := s.Bd; have b4 := s.K3; have b5 := s.N3'; have b6 := s.mn; have b8 := s.ht; have b9 := s.hm; have b10 := s.hr
  have r3 : 3 * K ≤ r * K := by gcongr
  have cI := card_inside hmn
  have cO := card_out hmn
  have cH := card_holes (n := n) (m := m) (t := t) (by omega) hmn s.ht
  have cR := card_reps (n := n) (D := u + t - 1) (by omega)
  have mH : ∀ x : Fin n, x ∈ holes n m t ↔ m < x.val + t ∧ x.val < m := fun x => by simp [holes]
  have mR : ∀ (D : ℕ) (x : Fin n), x ∈ reps n D ↔ n - D ≤ x.val := fun D x => by simp [reps]
  let P : Finset (Fin n) := univ.filter fun x => 0 ≤ x.val ∧ x.val < K
  let Q : Finset (Fin n) := univ.filter fun x => m ≤ x.val ∧ x.val < m + (d - K - D)
  have mP : ∀ x : Fin n, x ∈ P ↔ x.val < K := fun x => by simp [P]
  have mQ : ∀ x : Fin n, x ∈ Q ↔ m ≤ x.val ∧ x.val < m + (d - K - D) := fun x => by simp [Q]
  have cP : P.card = K := by rw [card_seg' (by omega)]; omega
  have cQ : Q.card = d - K - D := by rw [card_seg' (by omega)]; omega
  have hsplit : ∀ σ : Equiv.Perm (Fin n), lin c (σ • rowPos n m d D K) = lin c (σ • P) + lin c (σ • Q) + (if D = 0 then 0 else 1) * lin c (σ • reps n (u + t - 1)) := fun σ => by
    have e : rowPos n m d D K = (P ∪ Q) ∪ reps n D := by
      ext x; rw [mem_union, mem_union, mP, mQ, mR]; simp only [rowPos, mem_filter, mem_univ, true_and]; have := x.2; omega
    have d1 : Disjoint P Q := disjoint_left.mpr fun x h1 h2 => by rw [mP] at h1; rw [mQ] at h2; omega
    have d2 : Disjoint (P ∪ Q) (reps n D) := disjoint_left.mpr fun x h1 h2 => by rw [mem_union, mP, mQ] at h1; rw [mR] at h2; have := x.2; omega
    simp only [lin_smul]
    rw [e, sum_union d2, sum_union d1]
    rcases hD with h | h
    · by_cases h0 : D = 0
      · have : reps n D = ∅ := by ext x; rw [mR]; have := x.2; simp; omega
        rw [this, ite_eq_left h0]; simp
      · rw [ite_eq_right h0, one_mul, ← h]
    · have : reps n D = ∅ := by ext x; rw [mR]; have := x.2; simp; omega
      rw [this, ite_eq_left h]; simp
  obtain ⟨t1, t2⟩ := tilt_lin s g hc
  have fix : ∀ (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (z z' : Fin n), z ∉ A → z' ∉ A → (σ * Equiv.swap z z') • A = σ • A := fun A σ z z' h h' => by
    rw [mul_smul, swap_smul_same (iff_of_false h h')]
  let G : Equiv.Perm (Fin n) → ℝ := fun σ => tilt n m t u φ (σ • holes n m t) (σ • reps n (u + t - 1))
  have s1 := share (n := n) (m := m) (I := inside n m) (H := holes n m t) (P := P) (.inl rfl) (fun x hx => mem_inside.mpr ((mH x).mp hx).2)
    (fun x hx => by rw [mP] at hx; rw [mem_sdiff, mem_inside, mH]; omega) hc.1 (G := G) (fun σ z hz z' hz' => by
      rw [mem_sdiff, mem_inside] at hz hz'
      simp only [G]; rw [fix _ _ _ _ hz.2 hz'.2, fix _ _ _ _ (by rw [mR]; omega) (by rw [mR]; omega)])
  have s2 := share (n := n) (m := m) (I := (inside n m)ᶜ) (H := reps n (u + t - 1)) (P := Q) (.inr rfl) (fun x hx => by rw [mR] at hx; rw [mem_compl, mem_inside]; omega)
    (fun x hx => by rw [mQ] at hx; rw [mem_sdiff, mem_compl, mem_inside, mR]; omega) hc.2 (G := G) (fun σ z hz z' hz' => by
      rw [mem_sdiff, mem_compl, mem_inside] at hz hz'
      simp only [G]; rw [fix _ _ _ _ hz.2 hz'.2, fix _ _ _ _ (by rw [mH]; omega) (by rw [mH]; omega)])
  have t1' : avg n m (fun σ => G σ * lin c (σ • holes n m t)) = shiftOf (inside n m) m φ c (t - 1) := t1
  have t2' : avg n m (fun σ => G σ * lin c (σ • reps n (u + t - 1))) = shiftOf (inside n m)ᶜ m φ c (u + t - 1) := t2
  rw [t1', cI, cH, cP] at s1
  rw [t2', cO, cR, cQ] at s2
  have m1 : (m : ℝ) - (t - 1 : ℕ) = r * K + 1 := by
    rw [Nat.cast_sub s.ht, b9]; push_cast; ring
  have n1 : (0 : ℝ) < (n - m : ℕ) - (u + t - 1 : ℕ) := by rw [sub_pos]; exact_mod_cast (by omega : u + t - 1 < n - m)
  have q1 : ((d - K - D : ℕ) : ℝ) = d - K - D := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [m1] at s1; rw [q1] at s2
  have r1 : (0 : ℝ) < r * K + 1 := by positivity
  have f1 : avg n m (fun σ => G σ * lin c (σ • P)) = -(K / (r * K + 1) * shiftOf (inside n m) m φ c (t - 1)) := by field_simp; linarith
  have f2 : avg n m (fun σ => G σ * lin c (σ • Q)) = -((d - K - D) / ((n - m : ℕ) - (u + t - 1 : ℕ)) * shiftOf (inside n m)ᶜ m φ c (u + t - 1)) := by
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff n1.ne']; linarith
  have : dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d D K)) = avg n m (fun σ => G σ * lin c (σ • P)) + avg n m (fun σ => G σ * lin c (σ • Q)) +
      (if D = 0 then 0 else 1) * avg n m (fun σ => G σ * lin c (σ • reps n (u + t - 1))) := by
    unfold dmean
    rw [← avg_mul, ← avg_add, ← avg_add]
    exact avg_congr fun σ _ => by simp only [hsplit, G]; ring
  rw [this, f1, f2, t2']; ring

/-- the sum over the rows -/
theorem sum_row_lin {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) (hut : 0 < u + t - 1) :
    ∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) =
      -((1 - 1 / (r * K + 1)) * shiftOf (inside n m) m φ c (t - 1)) +
        (1 - 1 / ((n - m : ℕ) - (u + t - 1 : ℕ))) * shiftOf (inside n m)ᶜ m φ c (u + t - 1) := by
  have hD : ∀ i, repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := fun i => by rw [repN_cases]; split <;> simp
  have b6 := s.mn; have hN := s.hN; have b8 := s.ht
  have n1 : (0 : ℝ) < (n - m : ℕ) - (u + t - 1 : ℕ) := by rw [sub_pos]; exact_mod_cast (by omega : u + t - 1 < n - m)
  have N : ((n - m : ℕ) : ℝ) = r * (d - K) - (t + u) := by
    have : ((n - m : ℕ) : ℤ) = r * (d - K) - (t + u) := by omega
    exact_mod_cast this
  have N' : ((u + t - 1 : ℕ) : ℝ) = u + t - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e : ∀ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K)) =
      -(K / (r * K + 1) * shiftOf (inside n m) m φ c (t - 1)) - ((d : ℝ) - K) / ((n - m : ℕ) - (u + t - 1 : ℕ)) * shiftOf (inside n m)ᶜ m φ c (u + t - 1) +
      (if i ∈ rep then 1 else 0) * ((1 + (u + t - 1 : ℕ) / ((n - m : ℕ) - (u + t - 1 : ℕ))) * shiftOf (inside n m)ᶜ m φ c (u + t - 1)) := fun i _ => by
    rw [row_lin s g hc (hD i), repN_cases]
    by_cases h : i ∈ rep
    · rw [ite_eq_left h, ite_eq_right hut.ne', ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right h]; push_cast; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, ← sum_mul, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hrep, hrep2, nsmul_eq_mul]
  have r1 : (0 : ℝ) < r * K + 1 := by positivity
  have x1 : (r : ℝ) * (K / (r * K + 1)) = 1 - 1 / (r * K + 1) := by field_simp; ring
  have x2 : -(r * (((d : ℝ) - K) / ((n - m : ℕ) - (u + t - 1 : ℕ)))) + 2 * (1 + (u + t - 1 : ℕ) / ((n - m : ℕ) - (u + t - 1 : ℕ))) = 1 - 1 / ((n - m : ℕ) - (u + t - 1 : ℕ)) := by
    field_simp; rw [N, N']; ring
  push_cast
  rw [N, N'] at x2 ⊢
  linear_combination (-(shiftOf (inside n m) m φ c (t - 1))) * x1 + shiftOf (inside n m)ᶜ m φ c (u + t - 1) * x2

end rows
end Last
