module

public import OddHulls.B.Arc
public import Chains.Hops
public import Mathlib.Algebra.BigOperators.Intervals

/-! The path polygon and its chain sum. Indices: a cell is left by a letter `h` at `h - A` and
entered at `h - E`, where `A + E = k`, `A` odd, `E` even. A descent `(j+1, j)` leaves and enters at `j - E`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (Point det turn unit chain area2 ang rad centre pos Corner Label)

theorem halves {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) : ∃ A E ε : ℤ, A + E = k ∧ A % 2 = 1 ∧ E % 2 = 0 ∧ 2 ≤ E ∧ 3 ≤ A ∧
    A - E = ε ∧ (ε = 1 ∧ k % 4 = 1 ∨ ε = -1 ∧ k % 4 = 3) := by
  obtain ⟨n, rfl⟩ := ho
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨n + 1, n, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨n, n + 1, -1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Half the index is `π/2` up to `t/2`. -/
theorem half_trig {k : ℕ} (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (h2 : A - E = ε) (h3 : ε = 1 ∨ ε = -1) :
    sin (A * ang k) = cos (ang k / 2) ∧ sin (E * ang k) = cos (ang k / 2) ∧
    cos (A * ang k) = -(ε * sin (ang k / 2)) ∧ cos (E * ang k) = ε * sin (ang k / 2) := by
  have hkt := Chains.k_ang hk
  have r1 : (A : ℝ) + E = k := by exact_mod_cast h1
  have r2 : (A : ℝ) - E = ε := by exact_mod_cast h2
  have eA : (A : ℝ) * ang k = π / 2 + ε * (ang k / 2) := by
    rw [← hkt, ← r1, ← r2]; ring
  have eE : (E : ℝ) * ang k = π / 2 - ε * (ang k / 2) := by
    rw [← hkt, ← r1, ← r2]; ring
  rw [eA, eE, add_comm, sin_add_pi_div_two, cos_add_pi_div_two, sin_pi_div_two_sub, cos_pi_div_two_sub]
  rcases h3 with rfl | rfl <;> simp

theorem det_edge (r x y : ℝ) (P Q : Point) : det (P + r • unit x) (Q + r • unit y) =
    det P Q + r * det Q (unit y) - r * det P (unit x) + r * det (unit x + unit y) (Q - P) + r ^ 2 * sin (y - x) := by
  simp only [det, unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub, sin_sub]
  ring

theorem det_units (x y : ℝ) : det (unit x) (unit y) = sin (y - x) := by
  simp only [det, unit, sin_sub]; ring

/-- An open path from corner `(x, i)` to corner `(m, b)`, first direction `D t`, with chain sum `S` up to boundary terms. -/
def Tail (k m : ℕ) (h : ℕ → ℤ) (b : ℤ) (S : ℝ) (x : ℕ) (i : ℤ) (D : ℝ) : Prop :=
  ∃ l : List Label, Arc (pos k h) ((x, i) :: l) (D * ang k) ((b - 1 + k / 2) * ang k) ∧
    (((x, i) : Label) :: l).getLast? = some (m, b) ∧
    (∀ c ∈ ((x, i) : Label) :: l, x ≤ c.1 ∧ c.1 ≤ m ∧ Corner c) ∧
    (((x, i) : Label) :: l).Pairwise (fun a b => a.1 ≤ b.1) ∧
    chain ((((x, i) : Label) :: l).map (pos k h)) = S + rad k * det (centre k h m) (unit (b * ang k)) -
      rad k * det (centre k h x) (unit (i * ang k)) + rad k ^ 2 * sin (2 * ang k) * ((b - i) / 2)

variable {k m : ℕ} {h : ℕ → ℤ} {b : ℤ}

theorem Tail.cons (hk : 5 ≤ k) {S S' : ℝ} {x y : ℕ} {i i' : ℤ} {D D' ρ : ℝ} (T : Tail k m h b S y i' D') (hxy : x ≤ y)
    (hi : (i - x) % 2 = 1) (hρ : 0 < ρ)
    (e : pos k h (y, i') - pos k h (x, i) = ρ • unit (D * ang k)) (h1 : D ≤ D') (h2 : D' < D + k)
    (hS : S' = S + det (centre k h x) (centre k h y) + rad k * det (unit (i * ang k) + unit (i' * ang k))
      (centre k h y - centre k h x) + rad k ^ 2 * (sin ((i' - i) * ang k) - (i' - i) / 2 * sin (2 * ang k))) :
    Tail k m h b S' x i D := by
  obtain ⟨l, t1, t2, t3, t4, t5⟩ := T
  have h0 := (Chains.ang_facts hk).1
  obtain ⟨l', q1, q2, q3, q4⟩ := t1.step hρ e (by nlinarith) (by rw [← Chains.k_ang hk]; nlinarith)
  have hl' : l' ≠ [] := by
    rintro rfl
    simp [t2] at q2
  have hy := (t3 (y, i') (by simp)).2.1
  refine ⟨l', q3, ?_, ?_, ?_, ?_⟩
  · rw [show ((x, i) : Label) :: l' = [(x, i)] ++ l' from rfl, getLast?_append_of_ne_nil _ hl', q2, t2]
  · intro c hc
    rcases mem_cons.mp hc with rfl | hc
    · exact ⟨le_rfl, hxy.trans hy, hi⟩
    · have := t3 c (q1.subset hc)
      exact ⟨hxy.trans this.1, this.2⟩
  · exact pairwise_cons.mpr ⟨fun c hc => hxy.trans (t3 c (q1.subset hc)).1, t4.sublist q1⟩
  · rw [q4]
    simp only [map_cons, chain] at t5 ⊢
    rw [t5, hS]
    simp only [pos, det_edge]
    rw [show (i' : ℝ) * ang k - i * ang k = (i' - i) * ang k by ring]
    ring

/-- A side of cell `x`. -/
theorem side_edge (hk : 5 ≤ k) (h : ℕ → ℤ) (x : ℕ) (i : ℤ) : pos k h (x, i + 2) - pos k h (x, i) =
    (2 * rad k * sin (ang k)) • unit ((i + 1 + k / 2) * ang k) := by
  have e : ((i : ℝ) + 1 + k / 2) * ang k = (i + 1) * ang k + π / 2 := by rw [← Chains.k_ang hk]; ring
  have e1 : ((i + 2 : ℤ) : ℝ) * ang k = (i + 1) * ang k + ang k := by push_cast; ring
  have e2 : (i : ℝ) * ang k = (i + 1) * ang k - ang k := by ring
  simp only [pos, e, e1]
  conv_lhs => rw [e2]
  ext <;> simp [unit, cos_add, sin_add, cos_sub, sin_sub] <;> ring

theorem Tail.side (hk : 5 ≤ k) {S : ℝ} {x : ℕ} {i : ℤ} {D' : ℝ} (T : Tail k m h b S x (i + 2) D')
    (h1 : (i : ℝ) + 1 + k / 2 ≤ D') (h2 : D' < i + 1 + k / 2 + k) : Tail k m h b S x i (i + 1 + k / 2) := by
  obtain ⟨h0, h5, hs, _, hc, _, e2, hr, _⟩ := Chains.ang_facts hk
  have hi : (i - x) % 2 = 1 := by
    obtain ⟨l, _, _, t3, _⟩ := T
    have := (t3 (x, i + 2) (by simp)).2.2
    simp only [Corner] at this; omega
  have ht : 0 < sin (ang k) := by rw [e2]; positivity
  refine T.cons hk le_rfl hi (by positivity) (side_edge hk h x i) h1 h2 ?_
  push_cast
  rw [show ((i : ℝ) + 2 - i) = 2 by ring]
  simp [det]; ring_nf

theorem Tail.sides (hk : 5 ≤ k) {S : ℝ} {x : ℕ} {L : ℤ} {D' : ℝ} (T : Tail k m h b S x L D')
    (h1 : (L : ℝ) - 1 + k / 2 ≤ D') (h2 : D' < L - 1 + k / 2 + k) (n : ℕ) :
    Tail k m h b S x (L - 2 * (n + 1 : ℕ)) ((L - 2 * (n + 1 : ℕ) : ℤ) + 1 + k / 2) := by
  have h5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  induction n with
  | zero =>
    refine Tail.side hk (D' := D') (by simpa using T) ?_ ?_ <;> push_cast <;> linarith
  | succ n ih =>
    refine Tail.side hk (D' := (L - 2 * (n + 1 : ℕ) : ℤ) + 1 + k / 2) ?_ ?_ ?_
    · rw [show L - 2 * ((n + 1 + 1 : ℕ) : ℤ) + 2 = L - 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]; exact ih
    all_goals push_cast; linarith

theorem Tail.base (hk : 5 ≤ k) (hb : (b - m) % 2 = 1) : Tail k m h b 0 m (b - 2) ((b - 2 : ℤ) + 1 + k / 2) := by
  obtain ⟨h0, h5, hs, _, hc, _, e2, hr, _⟩ := Chains.ang_facts hk
  have ht : 0 < sin (ang k) := by rw [e2]; positivity
  have e := side_edge hk h m (b - 2)
  rw [sub_add_cancel] at e
  refine ⟨[(m, b)], ?_, by simp, ?_, by simp, ?_⟩
  · have := Arc.two (p := pos k h) (a := (m, b - 2)) (b := (m, b)) (by positivity) e
    convert this using 2
    push_cast; ring
  · intro c hc
    simp only [mem_cons, not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [Corner] <;> omega
  · simp only [map_cons, map_nil, chain, pos, det_edge]
    push_cast
    rw [show (b : ℝ) * ang k - (b - 2) * ang k = 2 * ang k by ring]
    simp [det]; ring

/-- Constants of a single letter and of a descent. -/
def one (k : ℕ) (ε : ℤ) : ℝ := 2 * rad k * cos (ang k / 2) + rad k ^ 2 * (sin (ε * ang k) - ε / 2 * sin (2 * ang k))
def extra (k : ℕ) (E ε : ℤ) : ℝ := 2 * rad k * (sin ((E + 1) * ang k) + sin (E * ang k)) + sin (ang k) - 2 * one k ε

def desc (h : ℕ → ℤ) (y : ℕ) : ℝ := if h (y + 1) = h y - 1 then 1 else 0

def rest (k m : ℕ) (h : ℕ → ℤ) (E ε : ℤ) (x : ℕ) : ℝ :=
  ∑ y ∈ Finset.Ico x m, (det (centre k h y) (centre k h (y + 1)) + one k ε) +
    extra k E ε * ∑ y ∈ Finset.Ico x (m - 1), desc h y

theorem Tail.single (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hA : A % 2 = 1) (h2 : A - E = ε) (h3 : ε = 1 ∨ ε = -1)
    {x : ℕ} {S D' : ℝ} (hx : (h x - x) % 2 = 0) (T : Tail k m h b S (x + 1) (h x - E) D') (q1 : (h x : ℝ) ≤ D')
    (q2 : D' < h x + k) :
    Tail k m h b (S + det (centre k h x) (centre k h (x + 1)) + one k ε) x (h x - A) (h x) := by
  obtain ⟨h0, h5, hs, _, hc, _, e2, hr, _⟩ := Chains.ang_facts hk
  have h9 := (Chains.rad_lt hk).2.2.1
  obtain ⟨a1, a2, a3, a4⟩ := half_trig hk h1 h2 h3
  have hd : centre k h (x + 1) - centre k h x = unit (h x * ang k) := by rw [Chains.centre_succ]; abel
  have eE : ((h x - E : ℤ) : ℝ) * ang k = h x * ang k - E * ang k := by push_cast; ring
  have eA : ((h x - A : ℤ) : ℝ) * ang k = h x * ang k - A * ang k := by push_cast; ring
  refine T.cons hk (Nat.le_succ x) (by omega) (ρ := 1 + 2 * rad k * (ε * sin (ang k / 2))) ?_ ?_ q1 q2 ?_
  · have := mul_pos hr hs
    rcases h3 with rfl | rfl <;> push_cast <;> linarith
  · simp only [pos, Chains.centre_succ, eE, eA]
    ext <;> simp [unit, cos_sub, sin_sub, a1, a2, a3, a4] <;> ring
  · rw [hd, one, show (((h x - E : ℤ) : ℝ) - ((h x - A : ℤ) : ℝ)) = ε by rw [← h2]; push_cast; ring]
    have : det (unit (((h x - A : ℤ) : ℝ) * ang k) + unit (((h x - E : ℤ) : ℝ) * ang k)) (unit (h x * ang k)) =
        2 * cos (ang k / 2) := by
      have : ∀ u v w : Point, det (u + v) w = det u w + det v w := fun u v w => by simp [det]; ring
      rw [this, det_units, det_units, eA, eE, sub_sub_cancel, sub_sub_cancel, a1, a2]; ring
    rw [this]; ring

theorem Tail.pair (hk : 5 ≤ k) {E ε : ℤ} (hE : E % 2 = 0) {x : ℕ} {S D' : ℝ} (hx : (h x - x) % 2 = 0)
    (hd : h (x + 1) = h x - 1) (T : Tail k m h b S (x + 2) (h x - 1 - E) D') (q1 : (h x : ℝ) - 1 / 2 ≤ D')
    (q2 : D' < h x - 1 / 2 + k) :
    Tail k m h b (S + det (centre k h x) (centre k h (x + 1)) + det (centre k h (x + 1)) (centre k h (x + 2)) +
      2 * one k ε + extra k E ε) x (h x - 1 - E) (h x - 1 / 2) := by
  obtain ⟨h0, h5, hs, _, hc, _, e2, hr, _⟩ := Chains.ang_facts hk
  have hd1 : centre k h (x + 1) = centre k h x + unit (h x * ang k) := Chains.centre_succ k h x
  have hd2 : centre k h (x + 2) = centre k h x + unit (h x * ang k) + unit (h x * ang k - ang k) := by
    rw [Chains.centre_succ k h (x + 1), hd1, hd]; congr 2; push_cast; ring
  refine T.cons hk (by omega) (by omega) (ρ := 2 * cos (ang k / 2)) (by positivity) ?_ q1 q2 ?_
  · have e : ((h x : ℝ) - 1 / 2) * ang k = h x * ang k - ang k / 2 := by ring
    have e' : (h x : ℝ) * ang k - ang k = (h x * ang k - ang k / 2) - ang k / 2 := by ring
    have e'' : (h x : ℝ) * ang k = (h x * ang k - ang k / 2) + ang k / 2 := by ring
    simp only [pos, hd2, e, e']
    generalize (h x : ℝ) * ang k - ang k / 2 = u at *
    rw [e'']
    ext <;> simp [unit, cos_sub, sin_sub, cos_add, sin_add] <;> ring
  · have eE : ((h x - 1 - E : ℤ) : ℝ) * ang k = h x * ang k - (E + 1) * ang k := by push_cast; ring
    have f1 : det (unit (h x * ang k)) (unit (h x * ang k - ang k)) = -sin (ang k) := by
      rw [det_units, sub_sub_cancel_left, sin_neg]
    have f2 : det (unit (((h x - 1 - E : ℤ) : ℝ) * ang k)) (unit (h x * ang k)) = sin ((E + 1) * ang k) := by
      rw [det_units, eE, sub_sub_cancel]
    have f3 : det (unit (((h x - 1 - E : ℤ) : ℝ) * ang k)) (unit (h x * ang k - ang k)) = sin (E * ang k) := by
      rw [det_units, eE]; congr 1; ring
    rw [extra, ← f2, ← f3, sub_self, hd2, hd1, zero_mul, sin_zero]
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at f1 ⊢
    linear_combination f1

theorem rest_single {E ε : ℤ} {x : ℕ} (hx : x < m) (hd : x + 1 < m → h (x + 1) ≠ h x - 1) :
    rest k m h E ε x = rest k m h E ε (x + 1) + det (centre k h x) (centre k h (x + 1)) + one k ε := by
  rw [rest, rest, Finset.sum_eq_sum_Ico_succ_bot hx]
  rcases Nat.lt_or_ge (x + 1) m with h1 | h1
  · rw [Finset.sum_eq_sum_Ico_succ_bot (show x < m - 1 by omega), desc, ite_eq_right (hd h1)]; ring
  · rw [Finset.Ico_eq_empty (show ¬ x < m - 1 by omega), Finset.Ico_eq_empty (show ¬ x + 1 < m - 1 by omega)]; ring

theorem rest_pair {E ε : ℤ} {x : ℕ} (hx : x + 1 < m) (hd : h (x + 1) = h x - 1)
    (hd' : x + 2 < m → h (x + 2) ≠ h (x + 1) - 1) : rest k m h E ε x = rest k m h E ε (x + 2) +
      det (centre k h x) (centre k h (x + 1)) + det (centre k h (x + 1)) (centre k h (x + 2)) + 2 * one k ε +
      extra k E ε := by
  have h1 := rest_single (k := k) (E := E) (ε := ε) hx hd'
  rw [rest, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (show x < m - 1 by omega), desc,
    ite_eq_left hd]
  rw [rest] at h1
  linear_combination h1

/-- Index at which the path leaves cell `x`, and the direction of the hop there. -/
def leave (m : ℕ) (h : ℕ → ℤ) (b A E : ℤ) (x : ℕ) : ℤ :=
  if x < m then if x + 1 < m ∧ h (x + 1) = h x - 1 then h x - 1 - E else h x - A else b

theorem path_from (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (hA : A % 2 = 1) (hE : E % 2 = 0) (hE2 : 2 ≤ E)
    (h2 : A - E = ε) (h3 : ε = 1 ∨ ε = -1) (hw : ∀ i < m, (h i - i) % 2 = 0) (hs : ∀ i j, i < j → j < m → h i ≤ h j + 1)
    (hb : (b - m) % 2 = 1) (hb' : ∀ i < m, h i - 1 ≤ b) (n : ℕ) : ∀ x, x + n = m → ∀ e : ℤ, (e - x) % 2 = 1 →
      e ≤ leave m h b A E x → (x = m → e < b) → ∃ D', Tail k m h b (rest k m h E ε x) x e D' ∧
        (e < leave m h b A E x ∧ D' = e + 1 + k / 2 ∨ e = leave m h b A E x ∧ x < m ∧ h x - 1 / 2 ≤ D' ∧ D' ≤ h x ∧
          ((x + 1 < m → h (x + 1) ≠ h x - 1) → D' = h x)) := by
  have r1 : (A : ℝ) + E = k := by exact_mod_cast h1
  have r2 : (A : ℝ) - E = ε := by exact_mod_cast h2
  have r5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have r3 : (-1 : ℝ) ≤ ε ∧ (ε : ℝ) ≤ 1 := by rcases h3 with rfl | rfl <;> norm_num
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx e he1 he2 he3
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : x = m := by omega
    have he3 := he3 rfl
    obtain ⟨j, hj⟩ : ∃ j : ℕ, e = b - 2 * (j + 1 : ℕ) := ⟨((b - e) / 2 - 1).toNat, by omega⟩
    have hL : leave x h b A E x = b := by simp [leave]
    refine ⟨_, ?_, Or.inl ⟨by omega, rfl⟩⟩
    have h0 : rest k x h E ε x = 0 := by simp [rest]
    rw [h0, hj]
    cases j with
    | zero => simpa using Tail.base hk hb
    | succ j =>
      have := (Tail.base (h := h) hk hb).sides hk (by push_cast; linarith) (by push_cast; linarith) j
      rw [show b - 2 - 2 * ((j + 1 : ℕ) : ℤ) = b - 2 * ((j + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at this
      exact this
  have hxm : x < m := by omega
  have wx := hw x hxm
  -- it is enough to start where the first hop starts
  suffices H : ∃ D', Tail k m h b (rest k m h E ε x) x (leave m h b A E x) D' ∧ h x - 1 / 2 ≤ D' ∧ D' ≤ h x ∧
      ((x + 1 < m → h (x + 1) ≠ h x - 1) → D' = h x) by
    obtain ⟨D', T, d1, d2, d3⟩ := H
    rcases he2.eq_or_lt with rfl | hlt
    · exact ⟨D', T, Or.inr ⟨rfl, hxm, d1, d2, d3⟩⟩
    · have hp : (leave m h b A E x - x) % 2 = 1 := by simp only [leave, ite_eq_left hxm]; split_ifs <;> omega
      obtain ⟨j, hj⟩ : ∃ j : ℕ, e = leave m h b A E x - 2 * (j + 1 : ℕ) :=
        ⟨((leave m h b A E x - e) / 2 - 1).toNat, by omega⟩
      refine ⟨_, ?_, Or.inl ⟨hlt, rfl⟩⟩
      have hl : (leave m h b A E x : ℝ) - 1 + k / 2 ≤ D' ∧ D' < leave m h b A E x - 1 + k / 2 + k := by
        by_cases hc : x + 1 < m ∧ h (x + 1) = h x - 1
        · simp only [leave, ite_eq_left hxm, ite_eq_left hc]; push_cast; constructor <;> linarith
        · rw [d3 fun h1 h2 => hc ⟨h1, h2⟩]
          simp only [leave, ite_eq_left hxm, ite_eq_right hc]; push_cast; constructor <;> linarith
      rw [hj]
      exact T.sides hk hl.1 hl.2 j
  by_cases hc : x + 1 < m ∧ h (x + 1) = h x - 1
  · have s1 := fun h4 : x + 2 < m => hs x (x + 2) (by omega) h4
    have w1 := fun h4 : x + 2 < m => hw (x + 2) h4
    have s2 := hb' x hxm
    obtain ⟨D', T, hD⟩ := ih (n - 2) (by omega) (x + 2) (by omega) (h x - 1 - E) (by push_cast; omega) (by
      simp only [leave]; push_cast at w1; split_ifs with c1 c2
      · have := s1 c1; have := w1 c1; omega
      · have := s1 c1; have := w1 c1; omega
      · omega) (by omega)
    have hD' : (h x : ℝ) - 1 / 2 ≤ D' ∧ D' < h x - 1 / 2 + k := by
      rcases hD with ⟨_, rfl⟩ | ⟨h4, h5, h6, h7, h8⟩
      · push_cast; constructor <;> linarith
      · have a1 := s1 h5
        have a2 := w1 h5
        push_cast at a2
        have a3 : h x ≤ h (x + 2) ∧ h (x + 2) ≤ h x + 3 := by
          simp only [leave, ite_eq_left h5] at h4
          split_ifs at h4 <;> omega
        have a4 : (h x : ℝ) ≤ h (x + 2) ∧ (h (x + 2) : ℝ) ≤ h x + 3 := by exact_mod_cast a3
        constructor <;> linarith
    refine ⟨_, ?_, le_rfl, by linarith, fun h4 => absurd hc.2 (h4 hc.1)⟩
    rw [rest_pair hc.1 hc.2 (fun h4 h5 => by have := s1 h4; omega)]
    simp only [leave, ite_eq_left hxm, ite_eq_left hc]
    exact Tail.pair hk hE wx hc.2 T hD'.1 hD'.2
  · have nd : x + 1 < m → h x + 1 ≤ h (x + 1) := fun h4 => by
      have := hs x (x + 1) (by omega) h4
      have := hw (x + 1) h4
      have : h (x + 1) ≠ h x - 1 := fun h5 => hc ⟨h4, h5⟩
      push_cast at *; omega
    have s2 := hb' x hxm
    obtain ⟨D', T, hD⟩ := ih (n - 1) (by omega) (x + 1) (by omega) (h x - E) (by push_cast; omega) (by
      simp only [leave]; split_ifs with c1 c2
      · have := nd c1; omega
      · have := nd c1; omega
      · omega) (by omega)
    have hD' : (h x : ℝ) ≤ D' ∧ D' < h x + k := by
      rcases hD with ⟨_, rfl⟩ | ⟨h4, h5, h6, h7, h8⟩
      · push_cast; constructor <;> linarith
      · have a3 : h x + 1 ≤ h (x + 1) ∧ h (x + 1) ≤ h x + 1 := by
          have := nd h5
          simp only [leave, ite_eq_left h5] at h4
          split_ifs at h4 <;> omega
        have a4 : (h x : ℝ) + 1 ≤ h (x + 1) ∧ (h (x + 1) : ℝ) ≤ h x + 1 := by exact_mod_cast a3
        constructor <;> linarith
    refine ⟨_, ?_, by linarith, le_rfl, fun _ => rfl⟩
    rw [rest_single hxm fun h4 h5 => hc ⟨h4, h5⟩]
    simp only [leave, ite_eq_left hxm, ite_eq_right hc]
    exact Tail.single hk h1 hA h2 h3 wx T hD'.1 hD'.2

end OddHulls.B
