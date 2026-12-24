module

public import OddHulls.B.Exchange

/-! Words `j, (j+1, j)^q, j+1, (j+2, j+1)^q', …` and their value as a quadratic polynomial in the numbers `q`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real
open Chains (ang rad)

variable {k : ℕ}

def run (j : ℤ) : ℕ → List ℤ
  | 0 => []
  | q + 1 => (j + 1) :: j :: run j q

/-- `q` pairs above each single letter `j`, `j + 1`, …. -/
def stair : List ℕ → ℤ → List ℤ
  | [], _ => []
  | q :: Q, j => j :: (run j q ++ stair Q (j + 1))

def letter (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

/-! ### The formula for lists -/

def lpairs (k : ℕ) : List ℤ → ℝ
  | [] => 0
  | x :: l => (l.map fun y : ℤ => sin ((y - x) * ang k)).sum + lpairs k l

def lfalls : List ℤ → ℕ
  | [] => 0
  | x :: l => (if l.head? = some (x - 1) then 1 else 0) + lfalls l

theorem sum_letter (f : ℤ → ℝ) (l : List ℤ) : ∑ i ∈ Finset.range l.length, f (letter l i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; rfl

theorem pathValue_list (k : ℕ) (l : List ℤ) (a b : ℤ) : pathValue k l.length (letter l) a b =
    cell2 k + l.length * stepC k + lpairs k l + lfalls l * xi k + rad k * ((l.map fun x : ℤ => sin ((a - x) * ang k)).sum +
      (l.map fun x : ℤ => sin ((b - x) * ang k)).sum) + rad k ^ 2 * (sin ((a - b) * ang k) - (a - b) / 2 * sin (2 * ang k)) := by
  have e1 : pairs k l.length (letter l) = lpairs k l := by
    induction l with
    | nil => simp [pairs, lpairs]
    | cons x l ih =>
      rw [lpairs, ← ih, pairs, pairs, List.length_cons, Finset.sum_range_succ', ← sum_letter fun y : ℤ => sin ((y - x) * ang k)]
      simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_add_distrib]
      rw [add_comm]; rfl
  have e2 : descents l.length (letter l) = lfalls l := by
    rw [descents, Finset.card_filter]
    clear e1
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [lfalls, ← ih]
      cases l with
      | nil => rfl
      | cons y l =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        simp [letter]
  rw [pathValue_form, e1, e2, baseSum, baseSum, sum_letter fun x : ℤ => sin ((a - x) * ang k),
    sum_letter fun x : ℤ => sin ((b - x) * ang k)]

/-! ### The formula for stairs -/

def ssum (f : ℤ → ℝ) : List ℕ → ℤ → ℝ
  | [], _ => 0
  | q :: Q, j => f j + q * (f (j + 1) + f j) + ssum f Q (j + 1)

def spairs (k : ℕ) : List ℕ → ℤ → ℝ
  | [], _ => 0
  | q :: Q, j => (1 + q) * ssum (fun y => sin ((y - j) * ang k)) Q (j + 1) +
      q * ssum (fun y => sin ((y - (j + 1)) * ang k)) Q (j + 1) + spairs k Q (j + 1)

theorem sum_run (f : ℤ → ℝ) (j : ℤ) (q : ℕ) : ((run j q).map f).sum = q * (f (j + 1) + f j) := by
  induction q with
  | zero => simp [run]
  | succ q ih => simp only [run, List.map_cons, List.sum_cons, ih]; push_cast; ring

theorem sum_stair (f : ℤ → ℝ) (Q : List ℕ) (j : ℤ) : ((stair Q j).map f).sum = ssum f Q j := by
  induction Q generalizing j with
  | nil => rfl
  | cons q Q ih => simp only [stair, List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_run, ih, ssum]; ring

theorem lpairs_run (j : ℤ) (q : ℕ) (l : List ℤ) : lpairs k (run j q ++ l) = q * ((l.map fun y : ℤ => sin ((y - (j + 1)) * ang k)).sum +
    (l.map fun y : ℤ => sin ((y - j) * ang k)).sum - sin (ang k)) + lpairs k l := by
  induction q with
  | zero => simp [run]
  | succ q ih =>
    simp only [run, List.cons_append, lpairs, ih, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [sum_run fun y : ℤ => sin ((y - ((j + 1 : ℤ) : ℝ)) * ang k), sum_run fun y : ℤ => sin ((y - (j : ℝ)) * ang k)]
    push_cast
    rw [show ((j : ℝ) - (j + 1)) * ang k = -ang k by ring, show ((j : ℝ) + 1 - (j + 1)) * ang k = 0 by ring,
      show ((j : ℝ) + 1 - j) * ang k = ang k by ring, show ((j : ℝ) - j) * ang k = 0 by ring, sin_neg, sin_zero]
    ring

theorem lpairs_stair (Q : List ℕ) (j : ℤ) : lpairs k (stair Q j) = spairs k Q j := by
  induction Q generalizing j with
  | nil => rfl
  | cons q Q ih =>
    simp only [stair, lpairs, lpairs_run, List.map_append, List.sum_append, ih, spairs, sum_run fun y : ℤ => sin ((y - (j : ℝ)) * ang k)]
    rw [sum_stair fun y : ℤ => sin ((y - (j : ℝ)) * ang k), sum_stair fun y : ℤ => sin ((y - ((j : ℝ) + 1)) * ang k)]
    push_cast
    rw [show ((j : ℝ) + 1 - j) * ang k = ang k by ring, show ((j : ℝ) - j) * ang k = 0 by ring, sin_zero]
    ring

theorem stair_head (Q : List ℕ) (j : ℤ) : (stair Q j).head? = some j ∨ (stair Q j).head? = none := by
  cases Q <;> simp [stair]

theorem falls_run (j : ℤ) (q : ℕ) (l : List ℤ) (hl : l.head? ≠ some (j - 1)) :
    lfalls (run j q ++ l) = q + lfalls l ∧ (run j q ++ l).head? ≠ some (j - 1) := by
  induction q with
  | zero => exact ⟨by simp [run], hl⟩
  | succ q ih =>
    constructor
    · rw [run, List.cons_append, List.cons_append, lfalls, lfalls, ite_eq_left (by simp), ite_eq_right ih.2, ih.1]; ring
    · simp [run]; omega

theorem falls_stair (Q : List ℕ) (j : ℤ) : lfalls (stair Q j) = Q.sum := by
  induction Q generalizing j with
  | nil => rfl
  | cons q Q ih =>
    have h := falls_run j q (stair Q (j + 1)) (by rcases stair_head Q (j + 1) with h | h <;> rw [h] <;> simp; omega)
    rw [stair, lfalls, h.1, ite_eq_right h.2, ih, List.sum_cons]; ring

theorem length_run (j : ℤ) (q : ℕ) : (run j q).length = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [run, List.length_cons, ih]; ring

theorem length_stair (Q : List ℕ) (j : ℤ) : (stair Q j).length = 2 * Q.sum + Q.length := by
  induction Q generalizing j with
  | nil => rfl
  | cons q Q ih => simp only [stair, List.length_cons, List.length_append, length_run, ih, List.sum_cons]; ring

theorem inv_cos (hk : 5 ≤ k) : 1 / cos (ang k) = 2 * rad k := by
  have h1 : 2 * rad k * cos (ang k) = 1 := (Chains.ang_facts hk).2.2.2.2.2.2.2.2
  have h0 : cos (ang k) ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  rw [div_eq_iff h0, h1]

theorem tan_ang (hk : 5 ≤ k) : tan (ang k) = 2 * rad k * sin (ang k) := by
  rw [tan_eq_sin_div_cos, div_eq_mul_one_div, inv_cos hk]; ring

/-- Value of a stair with base `(a, b)`. -/
def stairValue (k : ℕ) (Q : List ℕ) (a b : ℤ) : ℝ := cell2 k + (2 * Q.sum + Q.length : ℕ) * stepC k + spairs k Q 0 + Q.sum * xi k +
  rad k * (ssum (fun x => sin ((a - x) * ang k)) Q 0 + ssum (fun x => sin ((b - x) * ang k)) Q 0) +
  rad k ^ 2 * (sin ((a - b) * ang k) - (a - b) / 2 * sin (2 * ang k))

/-! ### Stairs are sorted words -/

def Alt : List ℤ → ℤ → Prop
  | [], _ => True
  | x :: l, z => (x - z) % 2 = 0 ∧ Alt l (z + 1)

theorem Alt.letter {l : List ℤ} {z : ℤ} (h : Alt l z) (i : ℕ) (hi : i < l.length) : (letter l i - (i + z)) % 2 = 0 := by
  induction l generalizing z i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simpa [B.letter] using h.1
    | succ i =>
      have := ih h.2 i (by simpa using hi)
      simp only [B.letter, List.getD_cons_succ] at *
      push_cast; omega

theorem Alt.run {l : List ℤ} (j z : ℤ) (hz : (j - z) % 2 = 1) (q : ℕ) (h : Alt l z) : Alt (run j q ++ l) z := by
  have two : ∀ (l : List ℤ) (z : ℤ), Alt l z → Alt l (z + 1 + 1) := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons x l ih => intro z h; exact ⟨by have := h.1; omega, ih _ h.2⟩
  have two' : ∀ (l : List ℤ) (z : ℤ), Alt l z → Alt l (z - 1 - 1) := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons x l ih => intro z h; exact ⟨by have := h.1; omega, by have := ih _ h.2; rwa [show z + 1 - 1 - 1 = z - 1 - 1 + 1 by ring] at this⟩
  induction q with
  | zero => exact h
  | succ q ih => exact ⟨by omega, by omega, two _ _ ih⟩

theorem alt_stair (Q : List ℕ) (j : ℤ) : Alt (stair Q j) j := by
  induction Q generalizing j with
  | nil => trivial
  | cons q Q ih => exact ⟨by omega, Alt.run j (j + 1) (by omega) q (ih (j + 1))⟩

theorem mem_run {j x : ℤ} {q : ℕ} (h : x ∈ run j q) : x = j ∨ x = j + 1 := by
  induction q with
  | zero => simp [run] at h
  | succ q ih => simp only [run, List.mem_cons] at h; tauto

theorem mem_stair {Q : List ℕ} {j x : ℤ} (h : x ∈ stair Q j) : j ≤ x ∧ x ≤ j + Q.length := by
  induction Q generalizing j with
  | nil => simp [stair] at h
  | cons q Q ih =>
    simp only [stair, List.mem_cons, List.mem_append, List.length_cons] at h ⊢
    rcases h with rfl | h | h
    · push_cast; omega
    · rcases mem_run h with rfl | rfl <;> push_cast <;> omega
    · have := ih h; push_cast; omega

theorem sorted_stair (Q : List ℕ) (j : ℤ) : (stair Q j).Pairwise fun x y => x ≤ y + 1 := by
  induction Q generalizing j with
  | nil => exact .nil
  | cons q Q ih =>
    have hr : (run j q).Pairwise fun x y => x ≤ y + 1 := List.pairwise_of_forall_mem_list fun x hx y hy => by
      have := mem_run hx; have := mem_run hy; omega
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_append.mpr ⟨hr, ih _, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.mp hy with h | h
      · have := mem_run h; omega
      · have := mem_stair h; omega
    · have := mem_run hx; have := mem_stair hy; omega

theorem stair_reaches (hk : 5 ≤ k) (ho : Odd k) (Q : List ℕ) (hQ : Q ≠ []) {a b : ℤ} (ha : a % 2 = 1)
    (hb : (b - (Q.length - 1)) % 2 = 0) (hab : |a - b| ≤ 2) (h1 : a ≤ k + 1) (h2 : Q.length ≤ b + 1) :
    Reaches k (2 * Q.sum + Q.length) (stairValue k Q a b) := by
  have hl := length_stair Q 0
  have h0 := List.length_pos_iff.mpr hQ
  have w := (alt_stair Q 0).letter
  have mem : ∀ i < (stair Q 0).length, 0 ≤ letter (stair Q 0) i ∧ letter (stair Q 0) i ≤ Q.length := fun i hi => by
    have := mem_stair (List.getElem_mem hi); rw [zero_add] at this
    rwa [letter, List.getD_eq_getElem _ _ hi]
  obtain ⟨L, hL, hv⟩ := path_polygon (m := (stair Q 0).length) (h := letter (stair Q 0)) (a := a) (b := b) hk ho (by omega)
    (fun i hi => by have := w i hi; omega)
    (fun i j hij hj => by
      rw [letter, letter, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega : i < (stair Q 0).length)]
      exact List.pairwise_iff_getElem.mp (sorted_stair Q 0) i j _ hj hij)
    (by have := w 0 (by omega); push_cast at this; omega) (by have := w ((stair Q 0).length - 1) (by omega); omega) hab
    (fun i hi => by have := mem i hi; omega)
  rw [hl] at hL
  refine ⟨_, L, hL, le_trans (le_of_eq ?_) hv⟩
  rw [pathValue_list, stairValue, lpairs_stair, falls_stair, hl, sum_stair fun x : ℤ => sin ((a - x) * ang k),
    sum_stair fun x : ℤ => sin ((b - x) * ang k)]

end OddHulls.B
