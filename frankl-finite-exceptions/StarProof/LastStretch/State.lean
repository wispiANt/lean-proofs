module

public import StarProof.LastStretch.Mono

@[expose] public section

open Finset
namespace StarProofLastStretch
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

/-- Common hypotheses for missing shares and their averages. -/
structure UnitBounds (F : Finset ℕ → ℝ) : Prop where
  lo : ∀ A, 0 ≤ F A
  hi : ∀ A, F A ≤ 1

theorem ms_bounds (i : ι) : UnitBounds (ms D i) := ⟨ms_nonneg i, ms_le i⟩

theorem avg_sq_le (bounds : UnitBounds F) : avg V a (fun A => F A ^ 2) ≤ avg V a F :=
  avg_mono fun A _ _ => by nlinarith [bounds.lo A, bounds.hi A]

theorem avg_var (h : a ≤ V.card) {X : Finset ℕ → ℝ} {m : ℝ} (hm : avg V a X = m) :
    avg V a (fun A => (X A - m) ^ 2) = avg V a (fun A => X A ^ 2) - m ^ 2 := by
  rw [avg_congr (g := fun A => X A ^ 2 - 2 * m * X A + m ^ 2) fun _ _ _ => by ring, avg_add, avg_sub,
    avg_mul_left, avg_const h]
  rw [hm]; ring

/-- **(4.1)** How much a mean moves under random removal, keeping the full variance bound. -/
theorem dev (hab : a + b ≤ V.card) (haM : a < V.card) {c : ℝ}
    (hcab : c ^ 2 * (a * b) ≤ (V.card - a) * (V.card - b))
    (bounds : UnitBounds F) :
    c ^ 2 * avg V b (fun B => (avg (V \ B) a F - avg V a F) ^ 2) ≤ avg V a F - avg V a F ^ 2 := by
  have hm0 : 0 ≤ avg V a F := avg_nonneg fun A _ _ => bounds.lo A
  have hm1 : avg V a F ≤ 1 := avg_le haM.le fun A _ _ => bounds.hi A
  have hmm : 0 ≤ avg V a F - avg V a F ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp only [avg_zero, sub_self] at *
    rw [avg_congr (g := fun _ => 0) (by intros; ring), avg_const (by omega)]; simpa using hmm
  set m := avg V a F with hm
  have hn : Null1 V a (fun A => F A - m) := null1_of_avg haM.le (by rw [avg_sub, avg_const haM.le, hm, sub_self])
  have h1 := var_disj h0 hab haM _ hn
  have h2 : avg V a (fun A => (F A - m)^2) ≤ m - m ^ 2 := by
    rw [avg_var haM.le hm.symm]
    linarith [avg_sq_le (V := V) (a := a) bounds]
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
    rw [this]; simpa using hmm
  · have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hp := mul_pos ha' hb'
    refine le_of_mul_le_mul_left ?_ hp
    calc (a:ℝ) * b * (c^2 * X) = c^2 * (a*b) * X := by ring
      _ ≤ (V.card - a) * (V.card - b) * X := by gcongr
      _ ≤ a * b * avg V a (fun A => (F A - m)^2) := by linarith
      _ ≤ _ := by gcongr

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

end StarProofLastStretch
