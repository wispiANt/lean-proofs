module

public import Fusible.Transcript

@[expose] public section

/-! # Counting positions and carries (Lemma 2, carry form)

`cnt w T` counts positions `≤ T`. For `value S = value A + value D`, the carry into
level `T` is `carry S A D T ∈ {0,1}`, and on every block `(T0,T]`

  `#S + 2·carry(T0) ≤ #A + #D + carry(T)` (`block_ineq`).

This one inequality gives Lemma 2(1), the forced-carry Lemma 2(2), and the tight cases. -/

namespace FusibleNumber.Theorem6
open GapA2 EnxLimit Splits RunWords

def cnt : Word → ℕ → ℕ
  | [], _ => 0
  | i :: w, T => (if i ≤ T then 1 else 0) + cnt w T

def num : Word → ℕ → ℕ
  | [], _ => 0
  | i :: w, T => (if i ≤ T then 2 ^ (T - i) else 0) + num w T

def cntIn : Word → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | i :: w, T0, T => (if T0 < i ∧ i ≤ T then 1 else 0) + cntIn w T0 T

def mid : Word → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | i :: w, T0, T => (if T0 < i ∧ i ≤ T then 2 ^ (T - i) else 0) + mid w T0 T

def fine : Word → ℕ → Word
  | [], _ => []
  | i :: w, T => if T < i then i :: fine w T else fine w T

/-! ## Basic counting -/

@[simp] theorem cnt_nil (T : ℕ) : cnt [] T = 0 := rfl

theorem cnt_cons (i : ℕ) (w : Word) (T : ℕ) :
    cnt (i :: w) T = (if i ≤ T then 1 else 0) + cnt w T := rfl

theorem cnt_append (v w : Word) (T : ℕ) : cnt (v ++ w) T = cnt v T + cnt w T := by
  induction v with
  | nil => simp
  | cons i v ih => simp only [List.cons_append, cnt_cons, ih]; omega

theorem cnt_le_length (w : Word) (T : ℕ) : cnt w T ≤ w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [cnt_cons, List.length_cons]; split <;> omega

theorem cnt_mono (w : Word) {T T' : ℕ} (h : T ≤ T') : cnt w T ≤ cnt w T' := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [cnt_cons]; split <;> split <;> omega

theorem cnt_all {w : Word} {T : ℕ} (h : ∀ i ∈ w, i ≤ T) : cnt w T = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [cnt_cons, List.length_cons, if_pos (h i (by simp))]
    rw [ih (fun j hj => h j (by simp [hj]))]; omega

theorem cnt_none {w : Word} {T : ℕ} (h : ∀ i ∈ w, T < i) : cnt w T = 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi := h i (by simp)
    simp only [cnt_cons, if_neg (show ¬ i ≤ T by omega)]
    rw [ih (fun j hj => h j (by simp [hj]))]

theorem cnt_map_succ (w : Word) (T : ℕ) : cnt (w.map (· + 1)) (T + 1) = cnt w T := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, cnt_cons, ih]
    by_cases h : i ≤ T
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

theorem cnt_add_fine (w : Word) (T : ℕ) : cnt w T + (fine w T).length = w.length := by
  induction w with
  | nil => simp [fine]
  | cons i w ih =>
    simp only [cnt_cons, fine, List.length_cons]
    by_cases h : i ≤ T
    · rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg h, if_pos (by omega), List.length_cons]; omega

theorem fine_ordered {w : Word} (hw : Ordered w) (T : ℕ) :
    Ordered (fine w T) ∧ ∀ i ∈ fine w T, T < i ∧ i ∈ w := by
  induction w with
  | nil => simp [fine, Ordered]
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
    obtain ⟨ho, hm⟩ := ih hw'
    unfold fine
    split
    · refine ⟨List.pairwise_cons.mpr ⟨fun j hj => hi j (hm j hj).2, ho⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨by assumption, by simp⟩
      · exact ⟨(hm j hj).1, by simp [(hm j hj).2]⟩
    · exact ⟨ho, fun j hj => ⟨(hm j hj).1, by simp [(hm j hj).2]⟩⟩

theorem cnt_lt_of_fine {w : Word} {T : ℕ} (h : fine w T ≠ []) : cnt w T < w.length := by
  have := cnt_add_fine w T
  have : 0 < (fine w T).length := List.length_pos_iff.mpr h
  omega

theorem cntIn_eq (w : Word) {T0 T : ℕ} (h : T0 ≤ T) : cnt w T = cnt w T0 + cntIn w T0 T := by
  induction w with
  | nil => simp [cntIn]
  | cons i w ih =>
    simp only [cnt_cons, cntIn, ih]
    by_cases h1 : i ≤ T0
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; omega
    · by_cases h2 : i ≤ T
      · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]; omega
      · rw [if_neg h2, if_neg h1, if_neg (by omega)]; omega

/-! ## Indices from counts -/

theorem idx_le_cnt {w : Word} (hw : Ordered w) {i T : ℕ} (hi : i < w.length)
    (h : w[i]?.getD 0 ≤ T) : i + 1 ≤ cnt w T := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    cases i with
    | zero =>
      simp at h
      simp only [cnt_cons, if_pos h]; omega
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' : i < w.length := by omega
      simp only [List.getElem?_cons_succ] at h
      have hlt := ha (w[i]) (List.getElem_mem hi')
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at h
      have := ih hw' (i := i) hi' (by rw [List.getElem?_eq_getElem hi', Option.getD_some]; exact h)
      simp only [cnt_cons, if_pos (show a ≤ T by omega)]; omega

theorem cnt_le_idx {w : Word} (hw : Ordered w) {i T : ℕ} (hi : i < w.length)
    (h : T < w[i]?.getD 0) : cnt w T ≤ i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨ha, hw'⟩ := List.pairwise_cons.mp hw
    cases i with
    | zero =>
      simp at h
      simp only [cnt_cons, if_neg (show ¬ a ≤ T by omega)]
      rw [cnt_none (fun j hj => by have := ha j hj; omega)]
    | succ i =>
      simp only [List.length_cons] at hi
      have hi' : i < w.length := by omega
      simp only [List.getElem?_cons_succ] at h
      have := ih hw' (i := i) hi' h
      simp only [cnt_cons]; split <;> omega

/-- From a count comparison above `T0` to the index comparison of Lemma 2. -/
theorem cnt_to_idx {X Y : Word} (hX : Ordered X) (hY : Ordered Y) {T0 E : ℕ}
    (h : ∀ T, T0 ≤ T → cnt Y T ≤ cnt X T + E) :
    Y.length ≤ X.length + E ∧ ∀ m, m + E < Y.length → m < X.length ∧
      (T0 < X[m]?.getD 0 → X[m]?.getD 0 ≤ Y[m + E]?.getD 0) := by
  have hlen : Y.length ≤ X.length + E := by
    have h1 := h (T0 + Y.sum) (by omega)
    rw [cnt_all (fun i hi => by have := List.le_sum_of_mem hi; omega)] at h1
    have := cnt_le_length X (T0 + Y.sum)
    omega
  refine ⟨hlen, fun m hm => ⟨by omega, fun hT => ?_⟩⟩
  have hmX : m < X.length := by omega
  by_contra! hc
  have h1 := cnt_le_idx hX hmX (T := X[m]?.getD 0 - 1) (by omega)
  have h2 := idx_le_cnt hY hm (T := X[m]?.getD 0 - 1) (by omega)
  have h3 := h (X[m]?.getD 0 - 1) (by omega)
  omega

/-! ## Popcount on blocks -/

theorem pc_two_mul_add (m r : ℕ) (hr : r < 2) : pc (2 * m + r) = pc m + r := by
  rw [pc_rec]
  have h1 : (2 * m + r) / 2 = m := by omega
  have h2 : (2 * m + r) % 2 = r := by omega
  rw [h1, h2]

theorem pc_pow_add (e x : ℕ) (hx : x < 2 ^ e) : pc (2 ^ e + x) = pc x + 1 := by
  induction e generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this; simp [pc_zero, pc_one]
  | succ e ih =>
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    rw [hp] at hx ⊢
    have hx2 : x / 2 < 2 ^ e := by omega
    have e1 : 2 * 2 ^ e + x = 2 * (2 ^ e + x / 2) + x % 2 := by omega
    rw [e1, pc_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)), ih _ hx2]
    have := pc_rec x
    omega

/-- One block of binary addition: a carry out costs two positions. -/
theorem pc_carry_block : ∀ d x y c : ℕ, x < 2 ^ (d + 1) → y < 2 ^ (d + 1) → c ≤ 1 →
    pc ((x + y + c) % 2 ^ (d + 1)) + 2 * ((x + y + c) / 2 ^ (d + 1)) ≤ pc x + pc y + c := by
  intro d
  induction d with
  | zero =>
    intro x y c hx hy hc
    norm_num at hx hy
    interval_cases x <;> interval_cases y <;> interval_cases c <;> norm_num [pc_zero, pc_one]
  | succ d ih =>
    intro x y c hx hy hc
    have hq : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
    rw [hq] at hx hy ⊢
    generalize hQ : 2 ^ (d + 1) = q at hx hy ih ⊢
    have hq0 : 0 < q := by rw [← hQ]; positivity
    have hx' : x / 2 < q := by omega
    have hy' : y / 2 < q := by omega
    have hc' : (x % 2 + y % 2 + c) / 2 ≤ 1 := by omega
    have key := ih (x / 2) (y / 2) ((x % 2 + y % 2 + c) / 2) hx' hy' hc'
    generalize hn : x / 2 + y / 2 + (x % 2 + y % 2 + c) / 2 = n at key
    have hs : x + y + c = 2 * n + (x % 2 + y % 2 + c) % 2 := by omega
    generalize hr : (x % 2 + y % 2 + c) % 2 = r at hs
    have hr2 : r < 2 := by omega
    have hdm : (x + y + c) / (2 * q) = n / q ∧ (x + y + c) % (2 * q) = 2 * (n % q) + r := by
      rw [hs, Nat.div_mod_unique (by positivity)]
      have e1 := Nat.div_add_mod n q
      have e2 := Nat.mod_lt n hq0
      constructor
      · nlinarith
      · omega
    rw [hdm.1, hdm.2, pc_two_mul_add _ _ hr2, pc_rec x, pc_rec y]
    omega

/-! ## Numerators and values -/

theorem num_eq_numerator (w : Word) (T : ℕ) :
    (num w T : ℚ) / 2 ^ T + value (fine w T) = value w := by
  induction w with
  | nil => simp [num, fine]
  | cons i w ih =>
    simp only [num, fine, value_cons]
    by_cases h : i ≤ T
    · rw [if_pos h, if_neg (by omega)]
      have hb : ((2 ^ (T - i) : ℕ) : ℚ) / 2 ^ T = bit i := by
        push_cast
        rw [show (2 : ℚ) ^ T = 2 ^ (T - i) * 2 ^ i by rw [← pow_add]; congr 1; omega]
        unfold bit; field_simp
      push_cast at hb ⊢
      rw [add_div, hb, ← ih]; ring
    · rw [if_neg h, if_pos (by omega), value_cons]
      push_cast
      rw [← ih]; ring

theorem fine_value_lt {w : Word} (hw : Ordered w) (T : ℕ) : value (fine w T) < bit T :=
  value_lt (fine_ordered hw T).1 (fun i hi => ((fine_ordered hw T).2 i hi).1)

theorem num_lt_of_head {i : ℕ} {w : Word} (hw : Ordered (i :: w)) {T : ℕ} (hi : i ≤ T) :
    num w T < 2 ^ (T - i) := by
  have h1 := num_eq_numerator w T
  have h2 := value_lt (List.pairwise_cons.mp hw).2 (List.pairwise_cons.mp hw).1
  have h3 := value_nonneg (fine w T)
  have h4 : (num w T : ℚ) / 2 ^ T < bit i := by linarith
  have h5 : (num w T : ℚ) < 2 ^ (T - i) := by
    have e : (2 : ℚ) ^ T = 2 ^ (T - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    unfold bit at h4
    rw [div_lt_iff₀ (by positivity), e] at h4
    field_simp at h4
    linarith
  exact_mod_cast h5

theorem num_none {w : Word} {T : ℕ} (h : ∀ i ∈ w, T < i) : num w T = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hi := h i (by simp)
    simp only [num, if_neg (show ¬ i ≤ T by omega)]
    rw [ih (fun j hj => h j (by simp [hj]))]

theorem pc_num {w : Word} (hw : Ordered w) (T : ℕ) : pc (num w T) = cnt w T := by
  induction w with
  | nil => simp [num, pc_zero]
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
    by_cases h : i ≤ T
    · simp only [num, cnt_cons, if_pos h]
      rw [pc_pow_add _ _ (num_lt_of_head hw h), ih hw']; omega
    · simp only [num, cnt_cons, if_neg h]
      rw [num_none (fun j hj => by have := hi j hj; omega),
        cnt_none (fun j hj => by have := hi j hj; omega), pc_zero]

theorem num_split (w : Word) {T0 T : ℕ} (h : T0 ≤ T) :
    num w T = num w T0 * 2 ^ (T - T0) + mid w T0 T := by
  induction w with
  | nil => simp [num, mid]
  | cons i w ih =>
    simp only [num, mid, ih]
    by_cases h1 : i ≤ T0
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]
      have : 2 ^ (T - i) = 2 ^ (T0 - i) * 2 ^ (T - T0) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    · by_cases h2 : i ≤ T
      · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]; ring
      · rw [if_neg h2, if_neg h1, if_neg (by omega)]; ring

theorem mid_le_num (w : Word) (T0 T : ℕ) : mid w T0 T ≤ num w T := by
  induction w with
  | nil => simp [num, mid]
  | cons i w ih =>
    simp only [num, mid]
    generalize 2 ^ (T - i) = e
    split <;> split <;> omega

theorem mid_none {w : Word} {T0 T : ℕ} (h : ∀ i ∈ w, T < i) : mid w T0 T = 0 ∧ cntIn w T0 T = 0 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons i w ih =>
    have hi := h i (by simp)
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by simp [hj]))
    simp [mid, cntIn, h1, h2, show ¬ (T0 < i ∧ i ≤ T) by omega]

theorem pc_mid {w : Word} (hw : Ordered w) (T0 T : ℕ) : pc (mid w T0 T) = cntIn w T0 T := by
  induction w with
  | nil => simp [mid, cntIn, pc_zero]
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
    by_cases h : T0 < i ∧ i ≤ T
    · simp only [mid, cntIn, if_pos h]
      have hl : mid w T0 T < 2 ^ (T - i) :=
        (mid_le_num w T0 T).trans_lt (num_lt_of_head hw h.2)
      rw [pc_pow_add _ _ hl, ih hw']; omega
    · simp only [mid, cntIn, if_neg h]
      simpa using ih hw'

theorem mid_shift {w : Word} {i T0 T : ℕ} (hi : ∀ j ∈ w, i < j) (h : T0 ≤ i) :
    mid w T0 T = mid w i T := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    have hj := hi j (by simp)
    simp only [mid]
    rw [ih (fun l hl => hi l (by simp [hl]))]
    by_cases hh : j ≤ T
    · rw [if_pos ⟨by omega, hh⟩, if_pos ⟨by omega, hh⟩]
    · rw [if_neg (by omega), if_neg (by omega)]

theorem mid_lt {w : Word} (hw : Ordered w) {T0 T : ℕ} (h : T0 ≤ T) : mid w T0 T < 2 ^ (T - T0) := by
  induction w generalizing T0 with
  | nil => simp [mid]
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
    by_cases h1 : T0 < i ∧ i ≤ T
    · simp only [mid, if_pos h1]
      have hshift : mid w T0 T = mid w i T := mid_shift hi h1.1.le
      rw [hshift]
      have := ih hw' (T0 := i) h1.2
      have e : 2 ^ (T - T0) = 2 ^ (T - i) * 2 ^ (i - T0) := by rw [← pow_add]; congr 1; omega
      have e2 : 2 ≤ 2 ^ (i - T0) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (i - T0) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e]; nlinarith
    · simp only [mid, if_neg h1]
      by_cases h2 : i ≤ T0
      · simpa using ih hw' h
      · rw [(mid_none (fun j hj => by have := hi j hj; omega)).1]; positivity

/-! ## Carries -/

def carry (S A D : Word) (T : ℕ) : ℕ := num S T - (num A T + num D T)

theorem carry_spec {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (hv : value S = value A + value D) (T : ℕ) :
    num S T = num A T + num D T + carry S A D T ∧ carry S A D T ≤ 1 ∧
      (carry S A D T = 1 → cnt A T < A.length ∧ cnt D T < D.length) := by
  have eS := num_eq_numerator S T
  have eA := num_eq_numerator A T
  have eD := num_eq_numerator D T
  have lS := fine_value_lt hS T
  have lA := fine_value_lt hA T
  have lD := fine_value_lt hD T
  have nS := value_nonneg (fine S T)
  have nA := value_nonneg (fine A T)
  have nD := value_nonneg (fine D T)
  have hp : (0 : ℚ) < 2 ^ T := by positivity
  have hb : (2 : ℚ) ^ T * bit T = 1 := by unfold bit; field_simp
  have key : (num S T : ℚ) = num A T + num D T +
      2 ^ T * (value (fine A T) + value (fine D T) - value (fine S T)) := by
    have e1 : (num S T : ℚ) = 2 ^ T * (value S - value (fine S T)) := by
      field_simp at eS ⊢; linarith
    have e2 : (num A T : ℚ) = 2 ^ T * (value A - value (fine A T)) := by
      field_simp at eA ⊢; linarith
    have e3 : (num D T : ℚ) = 2 ^ T * (value D - value (fine D T)) := by
      field_simp at eD ⊢; linarith
    rw [e1, e2, e3, hv]; ring
  have b1 : (num A T : ℚ) + num D T < num S T + 1 := by
    rw [key]; nlinarith
  have b2 : (num S T : ℚ) < num A T + num D T + 2 := by
    rw [key]; nlinarith
  have c1 : num A T + num D T < num S T + 1 := by exact_mod_cast b1
  have c2 : num S T < num A T + num D T + 2 := by exact_mod_cast b2
  refine ⟨by unfold carry; omega, by unfold carry; omega, fun h1 => ?_⟩
  have hn : num S T = num A T + num D T + 1 := by unfold carry at h1; omega
  have hq : (2 : ℚ) ^ T * (value (fine A T) + value (fine D T) - value (fine S T)) = 1 := by
    have : (num S T : ℚ) = num A T + num D T + 1 := by exact_mod_cast hn
    linarith
  have hA' : 0 < value (fine A T) := by nlinarith
  have hD' : 0 < value (fine D T) := by nlinarith
  refine ⟨cnt_lt_of_fine ?_, cnt_lt_of_fine ?_⟩
  · intro he; rw [he] at hA'; simp at hA'
  · intro he; rw [he] at hD'; simp at hD'

/-- The block inequality: on `(T0,T]` a carry out costs two positions. -/
theorem block_ineq {S A D : Word} (hS : Ordered S) (hA : Ordered A) (hD : Ordered D)
    (hv : value S = value A + value D) {T0 T : ℕ} (hT : T0 < T) :
    cnt S T + 2 * carry S A D T0 + cnt A T0 + cnt D T0 ≤
      cnt A T + cnt D T + carry S A D T + cnt S T0 := by
  obtain ⟨e0, c0, -⟩ := carry_spec hS hA hD hv T0
  obtain ⟨e1, c1, -⟩ := carry_spec hS hA hD hv T
  have sS := num_split S hT.le
  have sA := num_split A hT.le
  have sD := num_split D hT.le
  obtain ⟨d, hd⟩ : ∃ d, T - T0 = d + 1 := ⟨T - T0 - 1, by omega⟩
  rw [hd] at sS sA sD
  have mS := mid_lt hS hT.le
  have mA := mid_lt hA hT.le
  have mD := mid_lt hD hT.le
  rw [hd] at mS mA mD
  have eq : carry S A D T0 * 2 ^ (d + 1) + mid S T0 T =
      mid A T0 T + mid D T0 T + carry S A D T := by
    have h := sS
    rw [e1, sA, sD, e0] at h
    nlinarith
  have hb := pc_carry_block d (mid A T0 T) (mid D T0 T) (carry S A D T) mA mD c1
  rw [← eq] at hb
  have hq : 0 < 2 ^ (d + 1) := by positivity
  have hdiv : (carry S A D T0 * 2 ^ (d + 1) + mid S T0 T) / 2 ^ (d + 1) = carry S A D T0 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt mS, Nat.zero_add]
  have hmod : (carry S A D T0 * 2 ^ (d + 1) + mid S T0 T) % 2 ^ (d + 1) = mid S T0 T := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mS]
  rw [hdiv, hmod, pc_mid hS, pc_mid hA, pc_mid hD] at hb
  rw [cntIn_eq S hT.le, cntIn_eq A hT.le, cntIn_eq D hT.le]
  omega

end FusibleNumber.Theorem6
