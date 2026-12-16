module
public import FK.FiniteCharge
@[expose] public section
namespace FK.Finite
open Finset

def cone (P : ℕ → ℕ) (mask : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 2^32768-1
  | t+1 => cone P mask j t &&& mask t (pref P j t)

def Absent (F : Finset ℕ) (no : ℕ) := ∀ i ∈ F, no.testBit i = false

variable {n k : ℕ} {P : ℕ → ℕ} {x : ℕ} {mask : ℕ → ℕ → ℕ} {F : Finset ℕ}
    {yes no T : ℕ}

theorem above (h : Context n k P x mask F) {j : ℕ} (hj : j < n.choose k) (hfj : j ∉ F) :
    Absent F (cone P mask j n) := by
  intro i hi
  suffices (cone P mask j n).testBit i → False by simpa
  intro a
  apply hfj
  apply h.down i hi j hj
  suffices ∀ m ≤ n, (cone P mask j m).testBit i →
      ∀ t < m, pref P i t ≤ pref P j t from this n le_rfl a
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [cone, Nat.testBit_and, Bool.and_eq_true]
    rintro hm ⟨hc,hb⟩ t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|hlt
    · exact h.masks i (h.valid i hi) _ hm _ (h.small j hj _ hm) hb
    · exact ih (by omega) hc t hlt

theorem absent_or {a b : ℕ} (ha : Absent F a) (hb : Absent F b) :
    Absent F (a ||| b) := by
  intro i hi
  simp [Nat.testBit_or, ha i hi, hb i hi]

def permitted (yes j i : ℕ) := (i == j || (yes &&& bit i != 0))

def remove (n k : ℕ) (P : ℕ → ℕ) (mask : ℕ → ℕ → ℕ) (yes : ℕ) : List ℕ → ℕ
  | [] => 0
  | code :: tail =>
    let i := code % 32768
    let l := code / 32768 % 32768
    let j := code / 1073741824
    let rest := remove n k P mask yes tail
    if j < n.choose k && clash P i l j && permitted yes j i && permitted yes j l then
      cone P mask j n ||| rest
    else rest

theorem removed (h : Context n k P x mask F) (hn : n ≤ 20) (hk : k ≤ 6)
    (hy : Present F yes) (L : List ℕ) : Absent F (remove n k P mask yes L) := by
  induction L with
  | nil => simp [remove, Absent]
  | cons code tail ih =>
    rw [remove]
    split
    · next a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at a
      obtain ⟨⟨⟨hj, hc⟩, hi⟩, hl⟩ := a
      refine absent_or (above h hj ?_) ih
      intro hfj
      have mem (i : ℕ) (ha : permitted yes (code / 1073741824) i) : i ∈ F := by
        simp only [permitted, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ha
        rcases ha with rfl|hbit
        · exact hfj
        · exact hy i (test_bit_of_nonzero hbit)
      exact clash_sound h hn hk hc (mem _ hi) (mem _ hl) hfj
    · exact ih

def Result (n k : ℕ) (P : ℕ → ℕ) (x : ℕ) (mask : ℕ → ℕ → ℕ) (T yes no : ℕ) :=
  ∀ F, Context n k P x mask F → n ≤ 20 → k ≤ 6 → n.choose k ≤ 32768 →
    Present F yes → Absent F no → F.card ≤ T

def finish (P : ℕ → ℕ) (T yes no : ℕ) (c : Charges) :=
  let s := combine (report P yes c) ⟨true, no, pop no 15⟩
  s.good && decide (32768 ≤ s.cost + T)

theorem leaf (c : Charges) (hc : finish P T yes no c) : Result n k P x mask T yes no := by
  intro F h hn hk hm hy ha
  have cert : Certified F 15 ⟨true, no, pop no 15⟩ := by
    intro _
    change pop no 15 ≤ (lost F 15 no).card
    rw [pop_spec]
    apply card_le_card
    intro i hi
    simp [lost] at hi ⊢
    exact ⟨hi.1, hi.2, fun hf => by simp [ha i hf] at hi⟩
  simp only [finish, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hl := combined (report_sound h hn hk hy c) cert hc.1
  have hf (u : ℕ) : F.card + (lost F 15 u).card ≤ 32768 := by
    have dis : Disjoint F (lost F 15 u) := by
      rw [disjoint_left]; simp [lost]; grind
    rw [← card_union_of_disjoint dis]
    apply le_trans (card_le_card (t := range 32768) ?_) (by simp)
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact mem_range.mpr ((h.valid i hi).trans_le hm)
    · exact (mem_filter.mp hi).1
  exact Nat.le_of_add_le_add_right (le_trans (hf _) (le_trans hc.2 (by rw [add_comm]; gcongr)))

theorem cut (i : ℕ) (L : List ℕ) (hi : i < n.choose k)
    (inl : Result n k P x mask T (yes ||| bit i) (no ||| remove n k P mask (yes ||| bit i) L))
    (inr : Result n k P x mask T yes (no ||| cone P mask i n)) :
    Result n k P x mask T yes no := by
  intro F h hn hk hm hy ha
  by_cases hf : i ∈ F
  · have hy' : Present F (yes ||| bit i) := by
      intro j hj
      simp [bit, Nat.testBit_or, Nat.testBit_two_pow] at hj
      rcases hj with b|rfl
      · exact hy _ b
      · exact hf
    exact inl F h hn hk hm hy' (absent_or ha (removed h hn hk hy' L))
  · exact inr F h hn hk hm hy (absent_or ha (above h hi hf))

def padding (N : ℕ) := (2^32768-1) ^^^ (2^N-1)

theorem start (L : List ℕ) (hn : n ≤ 20) (hk : k ≤ 6) (hm : n.choose k ≤ 32768)
    (tree : Result n k P x mask T (bit x)
      (padding (n.choose k) ||| remove n k P mask (bit x) L))
    (h : Context n k P x mask F) : F.card ≤ T := by
  have hy : Present F (bit x) := by
    intro i hi
    simp [bit, Nat.testBit_two_pow] at hi
    exact hi ▸ h.init
  refine tree F h hn hk hm hy (absent_or ?_ (removed h hn hk hy L))
  intro i hi
  have a := h.valid i hi
  simp only [padding, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, a, a.trans_le hm]
  decide

end FK.Finite
