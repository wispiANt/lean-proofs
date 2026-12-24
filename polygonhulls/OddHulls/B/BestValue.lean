module

public import OddHulls.B.PathValue
public import OddHulls.B.Normals

/-! The doubled area of a best polygon is at most `V(g; a, b)` for a sorted word `g` and a legal base `(a, b)`.
Only this inequality is needed. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (det turn chain area2 ang rad pos Corner Label nth Best Base Edge Hop Shape Levers Crosses J)

variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

theorem int_lt {t : ℝ} (ht : 0 < t) {a b : ℤ} (h : (a : ℝ) * t < b * t) : a < b := by
  exact_mod_cast lt_of_mul_lt_mul_right h ht.le

theorem int_le {t : ℝ} (ht : 0 < t) {a b : ℤ} (h : (a : ℝ) * t ≤ b * t) : a ≤ b := by
  exact_mod_cast le_of_mul_le_mul_right h ht

/-- Indices equal modulo `2k` and near each other are equal. -/
theorem lift_unique (hk : 5 ≤ k) {a b c : ℤ} (h1 : a ≡ c [ZMOD 2 * k]) (h2 : b ≡ c [ZMOD 2 * k]) {x y : ℝ}
    (h3 : |a * ang k - x| ≤ ang k) (h4 : |b * ang k - y| ≤ ang k) (h5 : |x - y| < 2 * π - 2 * ang k) : a = b := by
  have h0 := (Chains.ang_facts hk).1
  have q := h1.trans h2.symm
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4
  have a5 := abs_lt.mp h5
  have hkt := Chains.k_ang hk
  have b1 : a < b + 2 * k := int_lt h0 (by push_cast; nlinarith)
  have b2 : b < a + 2 * k := int_lt h0 (by push_cast; nlinarith)
  obtain ⟨n, hn⟩ := q.symm.dvd
  have : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  rw [this] at hn; omega

theorem pos_congr (hk : 5 ≤ k) (h : ℕ → ℤ) (x : ℕ) {i j : ℤ} (e : i ≡ j [ZMOD 2 * k]) : pos k h (x, i) = pos k h (x, j) := by
  obtain ⟨n, hn⟩ := e.dvd
  have : (j : ℝ) * ang k = i * ang k + n * (2 * π) := by
    have : (j : ℝ) = i + 2 * k * n := by exact_mod_cast (by linarith : j = i + 2 * k * n)
    rw [this, ← Chains.k_ang hk]; ring
  simp only [pos, Chains.unit, this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem area2_sum {α : Type*} (default : α) (p : α → Point) (L : List α) (hL : L ≠ []) : area2 (L.map p) =
    ∑ i ∈ Finset.range (L.length - 1), det (p (L.getD i default)) (p (L.getD (i + 1) default)) +
      det (p (L.getD (L.length - 1) default)) (p (L.getD 0 default)) := by
  obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil hL
  have : ∀ (l : List α) (a c : α), chain ((a :: l).map p ++ [p c]) = ∑ i ∈ Finset.range l.length,
      det (p ((a :: l).getD i default)) (p ((a :: l).getD (i + 1) default)) + det (p ((a :: l).getD l.length default)) (p c) := by
    intro l
    induction l with
    | nil => intro a c; simp [chain]
    | cons b l ih =>
      intro a c
      have := ih b c
      simp only [map_cons, cons_append, chain, length_cons] at this ⊢
      rw [this, Finset.sum_range_succ']
      simp; ring
  simpa [area2] using this l a a

/-- All letters lie below the normal of the base, within a half turn. -/
theorem lever_side (B : Best k m h L) {φ : ℕ → ℝ} (hφ : Levers k m h L φ) {p q : Label} (hb : Base L p q) {ν : ℝ}
    (hν : Chains.Normal (pos k h q) (pos k h p) ν) {i : ℕ} (hi : i < m) : 0 < sin (ν - φ i) := by
  obtain ⟨u, v, hE, hc, _⟩ := (hφ.same i i hi hi).mp rfl
  obtain ⟨ρ, hρ, e⟩ := hφ.direction i hi u v p q hE hc hb
  obtain ⟨σ, hσ, e'⟩ := hν
  obtain ⟨a, ha, rfl, rfl⟩ := Chains.edge_index.mp hE.1
  obtain ⟨rfl, rfl⟩ := B.base_index.mp hb
  have h3 := B.mem.three
  set N := L.length with hN
  set P : ℕ → Point := fun i => pos k h (nth L i) with hP
  have t1 : 0 ≤ turn (P 0) (P a) (P (N - 1)) := B.index_nonneg (Nat.zero_le a) (by omega) (by omega)
  have t2 : 0 ≤ turn (P 0) (P (a + 1)) (P (N - 1)) := B.index_nonneg (Nat.zero_le _) (by omega) (by omega)
  have t3 : 0 < turn (P 0) (P a) (P (N - 1)) + turn (P 0) (P (a + 1)) (P (N - 1)) := by
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · exact add_pos_of_nonneg_of_pos t1 (B.index_pos (by omega) (by omega) (by omega))
    · exact add_pos_of_pos_of_nonneg (B.index_pos hp (by omega) (by omega)) t2
  change Chains.lever (P a) (P (a + 1)) (P 0) (P (N - 1)) = _ at e
  change P 0 - P (N - 1) = _ at e'
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  have e3 := congrArg Prod.fst e'
  have e4 := congrArg Prod.snd e'
  simp only [Chains.lever, J, Chains.unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] at e1 e2 e3 e4
  have : turn (P 0) (P a) (P (N - 1)) + turn (P 0) (P (a + 1)) (P (N - 1)) = 2 * σ * ρ * sin (ν - φ i) := by
    simp only [turn, det, Prod.fst_sub, Prod.snd_sub, sin_sub]
    linear_combination (-2 * ((P 0).2 - (P (N-1)).2)) * e2 + (-2 * ((P 0).1 - (P (N-1)).1)) * e1 - 2 * ρ * cos (φ i) * e3 - 2 * ρ * sin (φ i) * e4
  rw [this] at t3
  exact (mul_pos_iff_of_pos_left (by positivity)).mp t3

/-- Lifted normals and indices of a best polygon with levers. `ψ` in radians, indices in units of `t`. -/
theorem best_lifts (hk : 5 ≤ k) (hm : 1 ≤ m) (B : Best k m h L) {φ : ℕ → ℝ} (hφ : Levers k m h L φ) :
    ∃ (ν : ℝ) (ψ : ℕ → ℝ) (I : ℕ → ℤ), (∀ i < m, ν - π < φ i ∧ φ i < ν) ∧
      (∀ j, j + 1 < L.length → Chains.Normal (pos k h (nth L j)) (pos k h (nth L (j + 1))) (ψ j) ∧ ν - 2 * π < ψ j ∧ ψ j < ν ∧
        |I j * ang k - ψ j| ≤ ang k ∧ |I (j + 1) * ang k - ψ j| ≤ ang k) ∧
      (∀ j < L.length, I j ≡ (nth L j).2 [ZMOD 2 * k]) ∧
      |(I 0 + 2 * k : ℤ) * ang k - ν| ≤ ang k ∧ |I (L.length - 1) * ang k - ν| ≤ ang k := by
  obtain ⟨h0, h5, _⟩ := Chains.ang_facts hk
  have hpi := pi_pos
  have h3 := B.mem.three
  set n := L.length - 1 with hn
  set P : ℕ → Point := fun i => pos k h (nth L i) with hP
  have H : ∀ i j l, i < j → j < l → l ≤ n → 0 < turn (P i) (P j) (P l) := fun i j l a b c =>
    B.index_pos a b (by omega)
  have hb : Base L (nth L 0) (nth L n) := B.base_index.mpr ⟨rfl, rfl⟩
  obtain ⟨ν0, hν0⟩ : ∃ ν0, Chains.Normal (P n) (P 0) ν0 := by
    obtain ⟨ρ, hρ, x, _, _, e⟩ := Chains.polar (F := P 0 - P n) (by
      intro e
      have := H 0 1 n (by omega) (by omega) le_rfl
      rw [sub_eq_zero.mp e] at this; simp at this)
    exact ⟨x - π / 2, ρ, hρ, by rw [e]; simp [J, Chains.unit, cos_sub_pi_div_two, sin_sub_pi_div_two]⟩
  obtain ⟨ν, hν1, hν2⟩ := Chains.lift_angle ν0 (φ 0)
  have hν : Chains.Normal (P n) (P 0) ν := by unfold Chains.Normal at hν0 ⊢; rwa [hν1]
  have hφν : ∀ i < m, ν - π < φ i ∧ φ i < ν := by
    intro i hi
    have a0 := lever_side B hφ hb hν (show 0 < m by omega)
    have ai := lever_side B hφ hb hν hi
    have b := abs_le.mp hν2
    have c0 : 0 < ν - φ 0 := pos_of_sin (by linarith) a0
    have c1 : ν - φ 0 < π := lt_of_le_of_ne b.2 fun e => by rw [e, sin_pi] at a0; exact lt_irrefl _ a0
    have s1 := hφ.span 0 i (by omega) hi
    have s2 := hφ.span i 0 hi (by omega)
    have c2 : 0 < ν - φ i := pos_of_sin (by linarith) ai
    refine ⟨?_, by linarith⟩
    by_contra! hle
    rw [← sin_sub_two_pi] at ai
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)) (not_le.mpr ai)
  obtain ⟨ψ, q1, q2, q3, q4⟩ := convex_normals (by omega) H hν
  have cor : ∀ j ≤ n, (nth L j).1 ≤ m ∧ Corner (nth L j) := fun j hj => by
    rw [Chains.nth_eq (show j < L.length by omega)]; exact B.mem.corner _ (getElem_mem _)
  have edge : ∀ j < n, Edge L (nth L j) (nth L (j + 1)) := fun j hj => Chains.edge_index.mpr ⟨j, by omega, rfl, rfl⟩
  have mono : ∀ j < n, (nth L j).1 ≤ (nth L (j + 1)).1 := fun j hj => B.index_mono (Nat.le_succ j) (by omega)
  have cz : ∀ (z : Label) (j : ℤ), Corner z → (j - z.2) % 2 = 0 → Corner (z.1, j) := fun z j h1 h2 => by
    simp only [Corner] at h1 ⊢; omega
  have start : ∀ j, ∃ g : ℤ, j < n → g ≡ (nth L j).2 [ZMOD 2 * k] ∧ |g * ang k - ψ j| ≤ ang k := by
    intro j
    by_cases hj : j < n
    · obtain ⟨g, hg⟩ := corner_lift hk (q1 j hj).1 (x := (nth L j).1) (i := (nth L j).2) (by simp [hP, det])
        fun i hi => B.edge (edge j hj) (cz _ i (cor j hj.le).2 hi) le_rfl (mono j hj)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hj⟩
  have fin : ∀ j, ∃ g : ℤ, j < n → g ≡ (nth L (j + 1)).2 [ZMOD 2 * k] ∧ |g * ang k - ψ j| ≤ ang k := by
    intro j
    by_cases hj : j < n
    · obtain ⟨g, hg⟩ := corner_lift hk (q1 j hj).1 (x := (nth L (j + 1)).1) (i := (nth L (j + 1)).2)
        (by simp [hP, det]; ring)
        fun i hi => B.edge (edge j hj) (cz _ i (cor (j + 1) hj).2 hi) (mono j hj) le_rfl
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose s hs using start
  choose f hf using fin
  have glue : ∀ j, j + 1 < n → f j = s (j + 1) := fun j hj => by
    have := q2 j hj
    exact lift_unique hk (hf j (by omega)).1 (hs (j + 1) hj).1 (hf j (by omega)).2 (hs (j + 1) hj).2
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨a, ha1, ha2⟩ := corner_lift hk hν (x := (nth L 0).1) (i := (nth L 0).2) (by simp [hP, det]; ring)
    fun i hi => B.base hb ⟨(cor 0 (by omega)).1, cz _ i (cor 0 (by omega)).2 hi⟩ (Or.inl le_rfl)
  obtain ⟨b, hb1, hb2⟩ := corner_lift hk hν (x := (nth L n).1) (i := (nth L n).2) (by simp [hP, det])
    fun i hi => B.base hb ⟨(cor n le_rfl).1, cz _ i (cor n le_rfl).2 hi⟩ (Or.inr le_rfl)
  have ha : a = s 0 + 2 * k := by
    refine lift_unique hk (c := (nth L 0).2) ha1 ?_ ha2 (y := ψ 0 + 2 * π) ?_ ?_
    · have := (hs 0 (by omega)).1
      exact (Int.add_modEq_right).trans this
    · have := (hs 0 (by omega)).2
      rw [← Chains.k_ang hk]; push_cast
      rwa [show ((s 0 : ℝ) + 2 * k) * ang k - (ψ 0 + 2 * (k * ang k)) = s 0 * ang k - ψ 0 by ring]
    · have := (q1 0 (by omega)).2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbf : b = f (n - 1) := by
    have h1 := hf (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have := (q1 (n - 1) (by omega)).2
    exact lift_unique hk hb1 h1.1 hb2 h1.2 (abs_lt.mpr ⟨by linarith, by linarith⟩)
  refine ⟨ν, ψ, fun j => if j = 0 then s 0 else f (j - 1), hφν, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · have hj : j < n := by omega
    refine ⟨(q1 j hj).1, (q1 j hj).2.1, (q1 j hj).2.2, ?_, by simpa using (hf j hj).2⟩
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simpa using (hs 0 hj).2
    · have e := glue (j - 1) (by omega)
      rw [Nat.sub_add_cancel hp] at e
      simp only [show j ≠ 0 by omega, ite_false, e]; exact (hs j hj).2
  · rcases Nat.eq_zero_or_pos j with rfl | hp
    · simpa using (hs 0 (by omega)).1
    · have := (hf (j - 1) (by omega)).1
      rw [Nat.sub_add_cancel hp] at this
      simpa only [show j ≠ 0 by omega, ite_false] using this
  · simpa only [ite_true, ← ha] using ha2
  · simpa only [show n ≠ 0 by omega, ite_false, ← hbf] using hb2

end OddHulls.B
