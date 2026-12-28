module

public import Joined.LastStretch.Mono

@[expose] public section

open Finset
namespace LastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V W P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l a b : ℕ} {F : Finset ℕ → ℝ} {i : ι}

/-- disjoint blocks `Q i ⊆ V` of size `u`, one from each family -/
def Rainbow (u : ℕ) (I : Finset ι) (V : Finset ℕ) (D : ι → Finset ℕ → Prop) : Prop :=
  ∃ Q : ι → Finset ℕ, (∀ i ∈ I, Q i ⊆ V ∧ (Q i).card = u ∧ D i (Q i)) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)

open Classical in
/-- indicator of "missing" -/
noncomputable def ms (D : ι → Finset ℕ → Prop) (i : ι) (A : Finset ℕ) : ℝ := if D i A then 0 else 1

theorem ms_nonneg (i : ι) (A : Finset ℕ) : 0 ≤ ms D i A := by unfold ms; split_ifs <;> norm_num
theorem ms_le (i : ι) (A : Finset ℕ) : ms D i A ≤ 1 := by unfold ms; split_ifs <;> norm_num
theorem ms_lt {A : Finset ℕ} (h : ms D i A < 1) : D i A := by
  unfold ms at h; by_contra hn; rw [ite_eq_right hn] at h; exact lt_irrefl _ h
theorem ms_of {A : Finset ℕ} (h : D i A) : ms D i A = 0 := by unfold ms; rw [ite_eq_left h]
theorem ms_not {A : Finset ℕ} (h : ¬ D i A) : ms D i A = 1 := by unfold ms; rw [ite_eq_right h]

theorem Rainbow.add (hi : i ∈ I) (hP : P ⊆ V) (hc : P.card = u) (hD : D i P)
    (h : Rainbow u (I.erase i) (V \ P) D) : Rainbow u I V D := by
  obtain ⟨Q, h1, h2⟩ := h
  have hQ : ∀ j ∈ I, j ≠ i → Q j ⊆ V \ P ∧ (Q j).card = u ∧ D j (Q j) :=
    fun j hj hji => h1 j (mem_erase.mpr ⟨hji, hj⟩)
  refine ⟨fun j => if j = i then P else Q j, fun j hj => ?_, fun j hj k hk hjk => ?_⟩
  · by_cases h : j = i
    · subst h; simpa using ⟨hP, hc, hD⟩
    · obtain ⟨a, b, c⟩ := hQ j hj h
      simpa [h] using ⟨a.trans sdiff_subset, b, c⟩
  · by_cases h : j = i <;> by_cases h' : k = i
    · exact absurd (h.trans h'.symm) hjk
    · simp only [h, h', if_true, if_false]
      exact (disjoint_of_subset_left (hQ k hk h').1 sdiff_disjoint).symm
    · simp only [h, h', if_true, if_false]
      exact disjoint_of_subset_left (hQ j hj h).1 sdiff_disjoint
    · simp only [h, h', if_false]
      exact h2 j (mem_erase.mpr ⟨h, hj⟩) k (mem_erase.mpr ⟨h', hk⟩) hjk

/-- fewer than one missing block on average: finished -/
theorem finish : ∀ (n : ℕ) (I : Finset ι) (V : Finset ℕ), I.card = n → n * u ≤ V.card →
    ∑ i ∈ I, avg V u (ms D i) < 1 → Rainbow u I V D := by
  intro n
  induction n with
  | zero =>
    intro I V hI _ _
    rw [card_eq_zero.mp hI]
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ n ih =>
    intro I V hI hV h
    obtain ⟨i, hi⟩ : I.Nonempty := card_pos.mp (by omega)
    rw [Nat.add_mul, one_mul] at hV
    have hIe : (I.erase i).card = n := by rw [card_erase_of_mem hi, hI]; rfl
    have h1 : avg V u (fun P => ms D i P + ∑ j ∈ I.erase i, avg (V \ P) u (ms D j)) =
        ∑ i ∈ I, avg V u (ms D i) := by
      rw [avg_add, avg_sum, ← add_sum_erase _ _ hi]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have : 1 ≤ n := by rw [← hIe]; exact card_pos.mpr ⟨j, hj⟩
      exact avg_disj (by nlinarith) _
    obtain ⟨P, hP, hPc, h2⟩ := exists_le_avg (by omega) h1.le
    have h3 : 0 ≤ ∑ j ∈ I.erase i, avg (V \ P) u (ms D j) :=
      sum_nonneg fun j _ => avg_nonneg fun A _ _ => ms_nonneg j A
    have h4 := ms_nonneg (D := D) i P
    refine Rainbow.add hi hP hPc (ms_lt (by linarith)) (ih _ _ hIe ?_ (by linarith))
    rw [card_sdiff_of_subset hP, hPc]; omega

/-- **(4.1)**: how much a mean moves when a random set is removed -/
theorem dev (hab : a + b ≤ V.card) (haM : a < V.card) {c : ℝ}
    (hcab : c ^ 2 * (a * b) ≤ (V.card - a) * (V.card - b))
    (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) :
    c ^ 2 * avg V b (fun B => (avg (V \ B) a F - avg V a F) ^ 2) ≤ avg V a F := by
  have hm0 : 0 ≤ avg V a F := avg_nonneg fun A _ _ => hF0 A
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp only [avg_zero, sub_self] at *
    rw [avg_congr (g := fun _ => 0) (by intros; ring), avg_const (by omega)]; simpa using hm0
  set m := avg V a F with hm
  have hn : Null1 V a (fun A => F A - m) := null1_of_avg haM.le (by rw [avg_sub, avg_const haM.le, hm, sub_self])
  have h1 := var_disj h0 hab haM _ hn
  have h2 : avg V a (fun A => (F A - m)^2) ≤ m := by
    have : ∀ A ⊆ V, A.card = a → (F A - m)^2 ≤ (1 - 2*m) * F A + m^2 := by
      intro A _ _; nlinarith [hF0 A, hF1 A, mul_nonneg (hF0 A) (sub_nonneg.mpr (hF1 A))]
    refine (avg_mono this).trans ?_
    rw [avg_add, avg_mul_left, avg_const haM.le, ← hm]; nlinarith
  have h3 : avg V b (fun B => avg (V \ B) a (fun A => F A - m) ^ 2) =
      avg V b (fun B => (avg (V \ B) a F - m) ^ 2) := by
    refine avg_congr fun B hB hc => ?_
    rw [avg_sub, avg_const (by rw [card_sdiff_of_subset hB, hc]; omega)]
  rw [h3] at h1
  set X := avg V b (fun B => (avg (V \ B) a F - m) ^ 2)
  have hX : 0 ≤ X := avg_nonneg fun _ _ _ => sq_nonneg _
  have ha' : (0:ℝ) < a := by exact_mod_cast h0
  have hab' : (a:ℝ) + b ≤ V.card := by exact_mod_cast hab
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have : X = 0 := by
      have h4 : (0:ℝ) < V.card - a := by
        have : (a:ℝ) < V.card := by exact_mod_cast haM
        linarith
      have h5 : (0:ℝ) < V.card := by linarith
      simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul] at h1
      have h6 := mul_pos h5 h4
      nlinarith
    rw [this]; simpa using hm0
  · have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hp := mul_pos ha' hb'
    refine le_of_mul_le_mul_left ?_ hp
    calc (a:ℝ) * b * (c^2 * X) = c^2 * (a*b) * X := by ring
      _ ≤ (V.card - a) * (V.card - b) * X := by gcongr
      _ ≤ a * b * avg V a (fun A => (F A - m)^2) := by linarith
      _ ≤ _ := by gcongr

/-- Chebyshev -/
theorem cheb {X : Finset ℕ → ℝ} {m t s : ℝ} (ht : 0 < t) {p : Finset ℕ → Prop} [DecidablePred p]
    (hp : ∀ B ⊆ V, B.card = b → p B → t ≤ |X B - m|)
    (h : avg V b (fun B => (X B - m) ^ 2) ≤ s) : avg V b (fun B => if p B then 1 else 0) ≤ s / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← avg_mul_right]
  refine (avg_mono fun B hB hc => ?_).trans h
  split_ifs with h1
  · rw [one_mul, ← sq_abs (X B - m)]
    exact pow_le_pow_left₀ ht.le (hp B hB hc h1) 2
  · rw [zero_mul]; exact sq_nonneg _

/-! ### the last point -/
def top (V : Finset ℕ) : ℕ := V.sup id

theorem le_top {x : ℕ} (hx : x ∈ V) : x ≤ top V := le_sup (f := id) hx
theorem top_mem (h : V.Nonempty) : top V ∈ V := by
  obtain ⟨x, hx, e⟩ := exists_mem_eq_sup V h id
  unfold top; rw [e]; exact hx
theorem top_eq {v : ℕ} (hv : v ∈ V) (h : ∀ x ∈ V, x ≤ v) : top V = v :=
  le_antisymm (Finset.sup_le h) (le_top hv)
theorem lt_top {x : ℕ} (hx : x ∈ V.erase (top V)) : x < top V :=
  lt_of_le_of_ne (le_top (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- mean missing degree of the last point -/
noncomputable def ld (V : Finset ℕ) (u : ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  avg (V.erase (top V)) (u-1) (fun A => F (insert (top V) A))

theorem ld_nonneg (h : ∀ A, 0 ≤ F A) : 0 ≤ ld V u F := avg_nonneg fun _ _ _ => h _

/-- facts about the two last points -/
structure Two (V : Finset ℕ) (v w : ℕ) : Prop where
  v_mem : v ∈ V
  v_top : top V = v
  w_mem : w ∈ V.erase v
  w_top : top (V.erase v) = w
  wv : w < v

theorem two (h : 2 ≤ V.card) : Two V (top V) (top (V.erase (top V))) := by
  have h1 : V.Nonempty := card_pos.mp (by omega)
  have h2 := top_mem h1
  have h3 : (V.erase (top V)).Nonempty := card_pos.mp (by rw [card_erase_of_mem h2]; omega)
  exact ⟨h2, rfl, top_mem h3, rfl, lt_top (top_mem h3)⟩

theorem top_sdiff1 {v w : ℕ} (h : Two V v w) (hP : v ∉ P) : top (V \ P) = v :=
  top_eq (mem_sdiff.mpr ⟨h.v_mem, hP⟩) fun x hx => h.v_top ▸ le_top (mem_sdiff.mp hx).1

theorem top_sdiff2 {v w : ℕ} (h : Two V v w) (hP : v ∈ P) (hw : w ∉ P) : top (V \ P) = w := by
  refine top_eq (mem_sdiff.mpr ⟨mem_of_mem_erase h.w_mem, hw⟩) fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
  exact h.w_top ▸ le_top (mem_erase.mpr ⟨fun e => h2 (e ▸ hP), h1⟩)

/-- last degree after the removal of a set without `v` -/
theorem ld_sdiff1 {v w : ℕ} (h : Two V v w) (hP : v ∉ P) :
    ld (V \ P) u F = avg ((V.erase v) \ P) (u-1) (fun A => F (insert v A)) := by
  unfold ld; rw [top_sdiff1 h hP, erase_sdiff_comm]

/-- last degree after the removal of a set `insert v P` without `w` -/
theorem ld_sdiff2 {v w : ℕ} (h : Two V v w) (hw : w ∉ P) :
    ld (V \ insert v P) u F = avg (((V.erase v).erase w) \ P) (u-1) (fun A => F (insert w A)) := by
  have hw' : w ∉ insert v P := by rw [mem_insert]; exact fun e => e.elim h.wv.ne hw
  unfold ld
  rw [top_sdiff2 h (mem_insert_self _ _) hw', sdiff_insert, erase_sdiff_comm, erase_sdiff_comm]

end LastStretch
