module

public import OddHulls.C.Range

/-! `n = 4`, three leaves on one cell: `Target.contact_types` along the hull walk. The walk enters and leaves each leaf at most
once, so its price is at most six contact lengths plus the gains of a cyclic order of the leaves. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang rad)
open EvenHulls (det dot gapAtom gapCross)
open Check (idx idx_lt idx_cast)

theorem gapCross_closed (z : ℕ → Point) (n : ℕ) : gapCross n (fun g => z (g + 1) - z g) (fun g => z (g + 1) - z g) =
    ∑ g ∈ range n, det (z g) (z (g + 1)) - det (z 0) (z n) := by
  have h : ∀ (n : ℕ) (w : Point), ∑ j ∈ range n, det (z (j + 1) - z j) w = det (z n - z 0) w := fun n w => by
    induction n with
    | zero => simp [det]
    | succ n ih => rw [sum_range_succ, ih]; simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  unfold gapCross
  simp only [h]
  induction n with
  | zero => simp [det, mul_comm]
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- A walk on a centre 0 and the leaves 1, 2, 3 that enters and leaves each leaf at most once. -/
theorem walk_count {M : ℕ} {x : ℕ → Fin 4} {A B : Fin 4 → ℕ}
    (hx : ∀ g < M, ∀ j ≠ 0, (x g ≠ j → x (g + 1) = j → g = A j) ∧ (x g = j → x (g + 1) ≠ j → g = B j)) {K G : Fin 4 → Fin 4 → ℝ} {N V : ℝ}
    (hN : 0 ≤ N) (h0 : ∀ p, K p p ≤ 0) (h1 : ∀ j ≠ 0, K 0 j ≤ N ∧ K j 0 ≤ N) (hG : ∀ i j, 0 ≤ G i j)
    (hK : ∀ i ≠ 0, ∀ j ≠ 0, i ≠ j → K i j ≤ 2 * N + G i j)
    (hV : ∀ i ≠ 0, ∀ j ≠ 0, G i j + G j i ≤ V ∧ ∀ l ≠ 0, G i j + G j l + G l i ≤ V) :
    ∑ g ∈ range M, K (x g) (x (g + 1)) ≤ 6 * N + V := by
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin 4 → ℕ, ∀ p q, ∑ g ∈ range M, (if x g = p ∧ x (g + 1) = q then 1 else 0) = e p q := ⟨_, fun _ _ => rfl⟩
  have total : ∑ g ∈ range M, K (x g) (x (g + 1)) = ∑ p, ∑ q, (e p q : ℝ) * K p q := by
    have : ∀ g, K (x g) (x (g + 1)) = ∑ p, ∑ q, (if x g = p ∧ x (g + 1) = q then (1 : ℝ) else 0) * K p q := fun g => by
      simp [ite_and]
    simp only [this, ← he, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
    rw [sum_comm]; exact sum_congr rfl fun p _ => sum_comm
  have once : ∀ (c : ℕ) (I : Fin 4 → ℕ → ℕ), (∀ g < M, ∑ p, I p g ≤ if g = c then 1 else 0) → ∑ p, ∑ g ∈ range M, I p g ≤ 1 := fun c I h => by
    rw [sum_comm]
    refine (sum_le_sum fun g hg => h g (mem_range.1 hg)).trans ?_
    rw [sum_ite_eq']; split_ifs <;> simp
  have into : ∀ j ≠ 0, ∑ p, ∑ g ∈ range M, (if p ≠ j ∧ x g = p ∧ x (g + 1) = j then 1 else 0) ≤ 1 := fun j hj => once (A j) _ fun g hg => by
    have key : ∀ j y z : Fin 4, (∑ p, if p ≠ j ∧ y = p ∧ z = j then 1 else 0) = if y ≠ j ∧ z = j then 1 else 0 := by decide
    rw [key]; split_ifs with h h' <;> first | exact absurd ((hx g hg j hj).1 h.1 h.2) h' | simp
  have outof : ∀ j ≠ 0, ∑ p, ∑ g ∈ range M, (if p ≠ j ∧ x g = j ∧ x (g + 1) = p then 1 else 0) ≤ 1 := fun j hj => once (B j) _ fun g hg => by
    have key : ∀ j y z : Fin 4, (∑ p, if p ≠ j ∧ y = j ∧ z = p then 1 else 0) = if y = j ∧ z ≠ j then 1 else 0 := by decide
    rw [key]; split_ifs with h h' <;> first | exact absurd ((hx g hg j hj).2 h.1 h.2) h' | simp
  have i1 := into 1 (by decide); have i2 := into 2 (by decide); have i3 := into 3 (by decide)
  have o1 := outof 1 (by decide); have o2 := outof 2 (by decide); have o3 := outof 3 (by decide)
  simp [Fin.sum_univ_four, he, -sum_boole] at i1 i2 i3 o1 o2 o3
  have E : ∀ p q, 0 ≤ (e p q : ℝ) := fun p q => Nat.cast_nonneg _
  have d : ∀ p, (e p p : ℝ) * K p p ≤ 0 := fun p => mul_nonpos_of_nonneg_of_nonpos (E p p) (h0 p)
  have c1 : ∀ j ≠ 0, (e 0 j : ℝ) * K 0 j ≤ e 0 j * N ∧ (e j 0 : ℝ) * K j 0 ≤ e j 0 * N := fun j hj =>
    ⟨mul_le_mul_of_nonneg_left (h1 j hj).1 (E _ _), mul_le_mul_of_nonneg_left (h1 j hj).2 (E _ _)⟩
  have c2 : ∀ i ≠ 0, ∀ j ≠ 0, i ≠ j → (e i j : ℝ) * K i j ≤ 2 * (e i j * N) + e i j * G i j := fun i hi j hj hij => by
    linarith [mul_le_mul_of_nonneg_left (hK i hi j hj hij) (E i j)]
  -- the gains
  have gain : (e 1 2 : ℝ) * G 1 2 + e 1 3 * G 1 3 + e 2 1 * G 2 1 + e 2 3 * G 2 3 + e 3 1 * G 3 1 + e 3 2 * G 3 2 ≤ V := by
    have z : ∀ i j, e i j = 0 → (e i j : ℝ) * G i j = 0 := fun i j h => by rw [h]; simp
    have w : ∀ i j, e i j ≤ 1 → (e i j : ℝ) * G i j ≤ G i j := fun i j h => mul_le_of_le_one_left (hG i j) (by exact_mod_cast h)
    have v := fun (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) => (hV i hi j hj).1
    have cases : (e 1 3 = 0 ∧ e 2 1 = 0 ∧ e 3 2 = 0) ∨ (e 1 2 = 0 ∧ e 2 3 = 0 ∧ e 3 1 = 0) ∨ (e 1 3 = 0 ∧ e 3 1 = 0 ∧ e 2 3 = 0 ∧ e 3 2 = 0) ∨
        (e 1 2 = 0 ∧ e 2 1 = 0 ∧ e 2 3 = 0 ∧ e 3 2 = 0) ∨ (e 1 2 = 0 ∧ e 2 1 = 0 ∧ e 1 3 = 0 ∧ e 3 1 = 0) := by omega
    have w12 := w 1 2 (by omega); have w13 := w 1 3 (by omega); have w21 := w 2 1 (by omega)
    have w23 := w 2 3 (by omega); have w31 := w 3 1 (by omega); have w32 := w 3 2 (by omega)
    rcases cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · linarith [z _ _ a, z _ _ b, z _ _ c, (hV 1 (by decide) 2 (by decide)).2 3 (by decide)]
    · linarith [z _ _ a, z _ _ b, z _ _ c, (hV 1 (by decide) 3 (by decide)).2 2 (by decide)]
    · linarith [z _ _ a, z _ _ b, z _ _ c, z _ _ d, v 1 2 (by decide) (by decide)]
    · linarith [z _ _ a, z _ _ b, z _ _ c, z _ _ d, v 1 3 (by decide) (by decide)]
    · linarith [z _ _ a, z _ _ b, z _ _ c, z _ _ d, v 2 3 (by decide) (by decide)]
  have cap : ∀ n : ℕ, n ≤ 1 → (n : ℝ) * N ≤ N := fun n h => mul_le_of_le_one_left hN (by exact_mod_cast h)
  have q1 := cap _ i1; have q2 := cap _ i2; have q3 := cap _ i3; have q4 := cap _ o1; have q5 := cap _ o2; have q6 := cap _ o3
  push_cast at q1 q2 q3 q4 q5 q6
  rw [total]
  simp only [Fin.sum_univ_four]
  have l1 := c1 1 (by decide); have l2 := c1 2 (by decide); have l3 := c1 3 (by decide)
  have k12 := c2 1 (by decide) 2 (by decide) (by decide); have k13 := c2 1 (by decide) 3 (by decide) (by decide)
  have k21 := c2 2 (by decide) 1 (by decide) (by decide); have k23 := c2 2 (by decide) 3 (by decide) (by decide)
  have k31 := c2 3 (by decide) 1 (by decide) (by decide); have k32 := c2 3 (by decide) 2 (by decide) (by decide)
  linarith [d 0, d 1, d 2, d 3, l1.1, l1.2, l2.1, l2.2, l3.1, l3.2]

theorem abs_cos_odd {k : ℕ} (hk : 5 ≤ k) {n : ℤ} (hn : Odd n) : |cos (n * (ang k / 2))| ≤ co k := by
  have h2 := cos_odd_le hk (y := n + 2 * k) (by obtain ⟨r, hr⟩ := hn; exact ⟨r + k, by omega⟩)
  rw [show ((n + 2 * k : ℤ) : ℝ) * (ang k / 2) = n * (ang k / 2) + k * ang k by push_cast; ring, mul_ang hk, cos_add_pi] at h2
  exact abs_le.2 ⟨by linarith, cos_odd_le hk hn⟩

/-- An odd multiple of `t` has a cosine of at most `cos t`. -/
theorem cos_odd_t {k : ℕ} (hk : 5 ≤ k) {n : ℤ} (hn : Odd n) : cos (n * ang k) ≤ cos (ang k) := by
  rw [show (n : ℝ) * ang k = 2 * (n * (ang k / 2)) by ring, show cos (ang k) = cos (2 * (ang k / 2)) by congr 1; ring, cos_two_mul, cos_two_mul]
  have := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_odd hk hn) 2
  rw [sq_abs] at this; unfold co at this; linarith

theorem det_unit (x y : ℝ) : det (unit x) (unit y) = sin (y - x) := by simp only [det, unit, sin_sub]; ring

/-- Contact length of two leaves `2a` sides apart. -/
def same (k a : ℕ) : ℝ := 4 * rad k * (if a % 2 = 0 then 1 else cos (ang k)) * sin (a * ang k)

theorem same_le {k : ℕ} (hk : 5 ≤ k) {d d' z n : ℤ} {a : ℕ} (hz : (z - d) % 2 = 1) (ha : a < k) (hd : d' - d = 2 * (a + k * n)) :
    contactSame k z (unit (d' * ang k) - unit (d * ang k)) ≤ same k a := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hr : 0 < rad k := by have := Check.cos_ang_pos hk; unfold rad; positivity
  have h0 : 0 ≤ sin (a * ang k) := by
    have h2 : (a : ℝ) ≤ k := by exact_mod_cast ha.le
    refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) (ang_pos hk).le) ?_
    rw [← mul_ang hk]; exact mul_le_mul_of_nonneg_right h2 (ang_pos hk).le
  have e1 : (d' : ℝ) * ang k = (d + 2 * a) * ang k + n * (2 * π) := by
    have : (d' : ℝ) = d + 2 * (a + k * n) := by exact_mod_cast (by linarith : d' = d + 2 * (a + k * n))
    rw [this, ← mul_ang hk]; ring
  have e2 : unit (d' * ang k) = unit ((d + 2 * a) * ang k) := by rw [e1]; simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine ciSup_le fun j => ?_
  rw [e2]
  set i : ℤ := z + 1 + 2 * (j.val : ℤ) with hi
  have e3 : det (unit (i * ang k)) (unit ((d + 2 * a) * ang k) - unit (d * ang k)) = 2 * cos ((d + a - i : ℤ) * ang k) * sin (a * ang k) := by
    have : ∀ x y w : Point, det x (y - w) = det x y - det x w := fun x y w => by simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, det_unit, det_unit, sin_sub_sin]; push_cast
    rw [show ((d + 2 * a : ℝ) * ang k - i * ang k - (d * ang k - i * ang k)) / 2 = a * ang k by ring,
      show ((d + 2 * a : ℝ) * ang k - i * ang k + (d * ang k - i * ang k)) / 2 = (d + a - i) * ang k by ring]; ring
  have e4 : cos ((d + a - i : ℤ) * ang k) ≤ if a % 2 = 0 then 1 else cos (ang k) := by
    split_ifs with h
    · exact cos_le_one _
    · exact cos_odd_t hk (by rw [Int.odd_iff]; omega)
  rw [e3]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 h0) (by positivity : 0 ≤ 4 * rad k)
  unfold same; linarith

/-- A leaf of a tree with four cells and centre `c`: its place, and the two gaps where the walk enters and leaves it. -/
theorem leaf_walk {k : ℕ} (ho : Odd k) {P : Fin (3 + 1) → Point} {σ : Fin (3 + 1) → ℤ} {u v : Fin 3 → Fin (3 + 1)} {h : Fin 3 → ℤ}
    (hk : 5 ≤ k) (hT : Tree u v h k P σ) {M : ℕ} {x : ℕ → Fin (3 + 1)} {p : ℕ → ℤ} {a b : Fin 3 → ℕ} {ε : Fin 3 → ℝ}
    (H : Walk k P σ u v M x p a b ε) {c j : Fin (3 + 1)} (hj : j ≠ c) (hc : ∀ e, u e = c ∨ v e = c)
    (h1 : (univ.filter fun e => u e = j ∨ v e = j).card = 1) :
    ∃ (d : ℤ) (A B : ℕ), (d - σ c) % 2 = 0 ∧ (σ j - σ c) % 2 = 1 ∧ P j = P c + unit (d * ang k) ∧
      ∀ g < M, (x g ≠ j → x (g + 1) = j → g = A) ∧ (x g = j → x (g + 1) ≠ j → g = B) := by
  obtain ⟨e, he⟩ := card_eq_one.1 h1
  have ej : u e = j ∨ v e = j := (mem_filter.1 (he ▸ mem_singleton_self e : e ∈ univ.filter fun e => u e = j ∨ v e = j)).2
  have other : ∀ e' ≠ e, u e' ≠ j ∧ v e' ≠ j := fun e' h' => by
    have : e' ∉ univ.filter fun e => u e = j ∨ v e = j := by rw [he]; simpa using h'
    simpa [not_or] using this
  obtain ⟨s1, s2, s3⟩ := hT.step e
  have hk2 : (k : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.1 ho
  obtain ⟨d, hd, hσ, hP⟩ : ∃ d : ℤ, (d - σ c) % 2 = 0 ∧ (σ j - σ c) % 2 = 1 ∧ P j = P c + unit (d * ang k) := by
    rcases ej with e1 | e1
    · have e2 := (hc e).resolve_left fun h => hj (e1.symm.trans h)
      rw [e1, e2] at s2 s3; rw [e1] at s1
      refine ⟨h e + k, by omega, by omega, ?_⟩
      rw [s3, show ((h e + k : ℤ) : ℝ) * ang k = h e * ang k + k * ang k by push_cast; ring, mul_ang hk]
      ext <;> simp [unit, cos_add_pi, sin_add_pi]
    · have e2 := (hc e).resolve_right fun h => hj (e1.symm.trans h)
      rw [e1, e2] at s2 s3; rw [e2] at s1
      exact ⟨h e, s1, s2, s3⟩
  -- the walk with the node 1 at the leaf and 0 elsewhere
  let y : Fin (3 + 1) → Point := fun q => if q = j then (1, 0) else (0, 0)
  have key : ∀ g < M, (if x (g + 1) = j then (1 : ℝ) else 0) - (if x g = j then 1 else 0) =
      ε e * ((if v e = j then 1 else 0) - if u e = j then 1 else 0) * ((if g = a e then 1 else 0) - if g = b e then 1 else 0) := fun g hg => by
    have h2 := H.sum y g hg
    rw [total, sum_eq_single e (fun e' _ h' => by simp [y, other e' h', gapAtom]) (by simp)] at h2
    have h3 := congrArg Prod.fst h2
    simp only [y, gapAtom, Prod.fst_sub, apply_ite Prod.fst, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h3
    rw [h3]; split_ifs <;> ring
  have uv : u e ≠ v e := fun h => by rw [h] at s2; omega
  have pm : ε e * ((if v e = j then 1 else 0) - if u e = j then 1 else 0) = 1 ∨ ε e * ((if v e = j then (1 : ℝ) else 0) - if u e = j then 1 else 0) = -1 := by
    rcases ej with e1 | e1
    · have : v e ≠ j := fun h => uv (e1.trans h.symm)
      rcases H.signs e with h | h <;> simp [h, e1, this]
    · have : u e ≠ j := fun h => uv (h.trans e1.symm)
      rcases H.signs e with h | h <;> simp [h, e1, this]
  have run : ∀ {A B : ℕ}, (∀ g < M, (if x (g + 1) = j then (1 : ℝ) else 0) - (if x g = j then 1 else 0) =
      (if g = A then 1 else 0) - if g = B then 1 else 0) → ∀ g < M, (x g ≠ j → x (g + 1) = j → g = A) ∧ (x g = j → x (g + 1) ≠ j → g = B) := by
    intro A B hAB g hg
    have h := hAB g hg
    refine ⟨fun h3 h4 => ?_, fun h3 h4 => ?_⟩ <;> by_contra h5 <;> simp only [h3, h4, h5, ite_true, ite_false] at h <;>
      split_ifs at h <;> norm_num at h
  rcases pm with h | h
  · exact ⟨d, a e, b e, hd, hσ, hP, run fun g hg => by rw [key g hg, h, one_mul]⟩
  · exact ⟨d, b e, a e, hd, hσ, hP, run fun g hg => by rw [key g hg, h]; ring⟩

theorem idx_sum {k : ℕ} (hk : 5 ≤ k) {x y z : ℤ} (h : x + y + z = 0) : idx k z = (2 * k - idx k x - idx k y) % k := by
  have h1 := idx_lt hk x; have h2 := idx_lt hk y
  have : ((idx k z : ℕ) : ℤ) = ((2 * k - idx k x - idx k y : ℕ) : ℤ) % k := by
    rw [idx_cast hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), idx_cast hk, idx_cast hk]
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ⟨-2 - x / k - y / k, ?_⟩)
    have a := Int.emod_add_mul_ediv x k; have b := Int.emod_add_mul_ediv y k
    push_cast; linear_combination h + a + b
  exact_mod_cast this

/-- Doubled hull area of three leaves on one cell. `G a` is what the side between leaves `2a` sides apart gains over the way through
the centre. -/
theorem claw (hty : Target.contact_types) (hdeg : Target.degrees) {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) {P : Fin (3 + 1) → Point}
    {σ : Fin (3 + 1) → ℤ} {u v : Fin 3 → Fin (3 + 1)} {h : Fin 3 → ℤ} (hA : Animal k P σ) (hT : Tree u v h k P σ)
    {M : ℕ} {x : ℕ → Fin (3 + 1)} {p : ℕ → ℤ} {a b : Fin 3 → ℕ} {ε : Fin 3 → ℝ} (H : Walk k P σ u v M x p a b ε) {c : Fin (3 + 1)}
    (hc : 3 ≤ (out u v h k c).card) {G : ℕ → ℝ} (G0 : ∀ a, 0 ≤ G a) (hG : ∀ a < k, sin (2 * a * ang k) + same k a ≤ 2 * contactOne k + G a)
    {V : ℝ} (hV : ∀ a < k, ∀ b < k, G a + G b + G ((2 * k - a - b) % k) ≤ V) : hull2 k P σ ≤ cell2 k + (6 * contactOne k + V) := by
  obtain ⟨w1, w2, w3, w4⟩ := Check.contact_weights hk
  -- the degrees
  obtain ⟨-, D1, D2⟩ := hdeg k 3 P σ u v h hk ho hA hT
  rw [← D1] at hc
  simp only [← D1] at D2
  have inc : ∀ e, u e = c ∨ v e = c := fun e => by
    have : (univ.filter fun e => u e = c ∨ v e = c) = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using hc))
    exact (mem_filter.1 (this.symm.subset (mem_univ e))).2
  have cover : ∀ j ≠ c, 1 ≤ (univ.filter fun e => u e = j ∨ v e = j).card := fun j hj => by
    rcases (hT.linked j c).cases_head with h | ⟨i, ⟨e, he⟩, -⟩
    · exact absurd h hj
    · exact card_pos.2 ⟨e, mem_filter.2 ⟨mem_univ e, by tauto⟩⟩
  have deg : ∀ i, (univ.filter fun e => u e = c.succAbove i ∨ v e = c.succAbove i).card = 1 := fun i => by
    have h1 := cover _ (Fin.succAbove_ne c 0); have h2 := cover _ (Fin.succAbove_ne c 1); have h3 := cover _ (Fin.succAbove_ne c 2)
    rw [Fin.sum_univ_succAbove _ c, Fin.sum_univ_three] at D2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  -- centre 0, leaves 1, 2, 3
  let r : Equiv.Perm (Fin (3 + 1)) := Equiv.swap 0 c
  have r0 : r 0 = c := Equiv.swap_apply_left 0 c
  have rj : ∀ j ≠ 0, r j ≠ c := fun j hj h => hj (r.injective (h.trans r0.symm))
  have L : ∀ j : Fin (3 + 1), ∃ (d : ℤ) (A B : ℕ), j ≠ 0 → (d - σ c) % 2 = 0 ∧ (σ (r j) - σ c) % 2 = 1 ∧ P (r j) = P c + unit (d * ang k) ∧
      ∀ g < M, (x g ≠ r j → x (g + 1) = r j → g = A) ∧ (x g = r j → x (g + 1) ≠ r j → g = B) := fun j => by
    by_cases hj : j = 0
    · exact ⟨0, 0, 0, fun h => absurd hj h⟩
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (rj j hj)
      obtain ⟨d, A, B, h⟩ := leaf_walk ho hk hT H (rj j hj) inc (hi ▸ deg i)
      exact ⟨d, A, B, fun _ => h⟩
  choose d A B L using L
  let C : Fin (3 + 1) → Fin (3 + 1) → ℝ := fun q q' => (if (σ q' - σ q) % 2 = 0 then contactSame k (σ q) (P q' - P q) else contactNorm k (P q' - P q)) +
    det (P q - P c) (P q' - P c)
  have area : hull2 k P σ ≤ cell2 k + ∑ g ∈ range M, C (r (r.symm (x g))) (r (r.symm (x (g + 1)))) := by
    have h1 := hty k (3 + 1) P σ M x p hk ho hA H.corners
    have h2 := gapCross_closed (fun g => P (x g) - P c) M
    simp only [sub_sub_sub_cancel_right, H.corners.closed.1, det_self, sub_zero] at h2
    simp only [Equiv.apply_symm_apply, C, sum_add_distrib]
    rw [← h2]; linarith
  refine area.trans (add_le_add le_rfl ?_)
  have ray0 : ∀ d : ℤ, unit (d * ang k) = ray k 0 d := fun d => by simp [ray]
  have one : ∀ d : ℤ, contactNorm k (unit (d * ang k)) = contactOne k := fun d => by
    rw [ray0, contactNorm_eq]; exact wnorm_ray hk w1 w2 w3 d
  have hN := gauge_wnorm (A := 2 * rad k) (B := contactOne k) hk
  have det0 : ∀ v : Point, det 0 v = 0 ∧ det v 0 = 0 := fun v => by simp [det]
  refine walk_count (x := fun g => r.symm (x g)) (A := A) (B := B) (K := fun i j => C (r i) (r j)) (G := fun i j => G (idx k ((d j - d i) / 2)))
    (fun g hg j hj => ?_) w2 (fun q => ?_) (fun j hj => ?_) (fun i j => G0 _) (fun i hi j hj hij => ?_) (fun i hi j hj => ⟨?_, fun l hl => ?_⟩)
  · have := (L j hj).2.2.2 g hg
    simpa only [ne_eq, Equiv.symm_apply_eq] using this
  · haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    simp [C, contactSame, det]; simp [mul_comm]
  · obtain ⟨h1, h2, h3, -⟩ := L j hj
    have e1 : ¬ (σ (r j) - σ c) % 2 = 0 := by omega
    have e2 : ¬ (σ c - σ (r j)) % 2 = 0 := by omega
    simp only [C, r0, h3, add_sub_cancel_left, sub_self, det0, add_zero, ite_eq_right e1, ite_eq_right e2]
    refine ⟨(one _).le, le_of_eq ?_⟩
    rw [show P c - (P c + unit (d j * ang k)) = -unit (d j * ang k) by abel, contactNorm_eq, Gauge.neg hN, ← contactNorm_eq, one]
  · obtain ⟨h1, h2, h3, -⟩ := L i hi; obtain ⟨h1', h2', h3', -⟩ := L j hj
    have e1 : (σ (r j) - σ (r i)) % 2 = 0 := by omega
    have lt := idx_lt hk ((d j - d i) / 2)
    have hd : d j - d i = 2 * ((idx k ((d j - d i) / 2) : ℕ) + k * ((d j - d i) / 2 / k)) := by
      rw [idx_cast hk, Int.emod_add_mul_ediv]; omega
    simp only [C, h3, h3', add_sub_cancel_left, add_sub_add_left_eq_sub, ite_eq_left e1]
    have s1 := same_le hk (z := σ (r i)) (by omega) lt hd
    have s2 : det (unit (d i * ang k)) (unit (d j * ang k)) = sin (2 * (idx k ((d j - d i) / 2) : ℕ) * ang k) := by
      have hdR : (d j : ℝ) - d i = 2 * ((idx k ((d j - d i) / 2) : ℕ) + k * (((d j - d i) / 2 / k : ℤ) : ℝ)) := by exact_mod_cast hd
      rw [det_unit, ← sub_mul, hdR, ← sin_add_int_mul_two_pi (2 * (idx k ((d j - d i) / 2) : ℕ) * ang k) ((d j - d i) / 2 / k), ← mul_ang hk]; congr 1; ring
    rw [s2]; linarith [hG _ lt]
  · obtain ⟨h1, -⟩ := L i hi; obtain ⟨h1', -⟩ := L j hj
    have := hV _ (idx_lt hk ((d j - d i) / 2)) _ (idx_lt hk 0)
    rw [← idx_sum hk (z := (d i - d j) / 2) (by omega)] at this
    linarith [G0 (idx k 0)]
  · obtain ⟨h1, -⟩ := L i hi; obtain ⟨h1', -⟩ := L j hj; obtain ⟨h1'', -⟩ := L l hl
    have := hV _ (idx_lt hk ((d j - d i) / 2)) _ (idx_lt hk ((d l - d j) / 2))
    rwa [← idx_sum hk (z := (d i - d l) / 2) (by omega)] at this

end OddHulls.C
