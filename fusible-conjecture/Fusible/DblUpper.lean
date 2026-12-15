module

public import Fusible.Medial

@[expose] public section

/-!
# DoubleUpperRemaining 

Proves the premise `DoubleUpperRemaining` of `conj_below_3_catalog` (Medial.lean).
Rows: `2 < a < 67/32` (base 1, window 0 or 1), `a ≤ b < 3`, `b ≠ 23/8`.

* `b ≤ 11/4`: medial regrouping (`medial_lower`, Medial.lean) at the limit `15/8`.
* `b > 11/4`: a limit split of the successor `u = S P` (both windows):
  `u = (2 - X) ~ (3 - Y)` where the word of `X` is a sublist
  of the word of `(2 - T a)/2` (a level-one limit, Lemma E/H) and the word of `Y` is
  flat-dominated by the word of `3 - b` (repaired Theorem 6 I2(2) at level 2, source `b < P`).
  A fusion with a limit child is not a successor.
-/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

section Words
open FusibleNumber.Theorem6 (Word Valid Digits Ordered Point value Flat bit point_bounds value_pos
  value_cons value_lt value_nonneg head_bounds bit_succ bit_le bit_lt bit_pos flat_value level_one value_shift)

theorem wordList_flat_nil (x : Word) : Flat x [] := ⟨by simp, by simp⟩

theorem wordList_flat_refl (x : Word) : Flat x x := ⟨le_rfl, fun _ _ => le_rfl⟩

theorem wordList_flat_cons {a b : ℕ} {x y : Word} : Flat (a :: x) (b :: y) ↔ a ≤ b ∧ Flat x y := by
  constructor
  · intro h
    refine ⟨by simpa using h.2 0 (by simp), by simpa using h.1, fun i hi => ?_⟩
    simpa using h.2 (i + 1) (by simpa using hi)
  · rintro ⟨hab, hf⟩
    obtain ⟨h1, h2⟩ := hf
    refine ⟨by simpa using h1, fun i hi => ?_⟩
    cases i with
    | zero => simpa using hab
    | succ i => simpa using h2 i (by simpa using hi)

theorem wordList_flat_trans {x y z : Word} (h1 : Flat x y) (h2 : Flat y z) : Flat x z := by
  induction z generalizing x y with
  | nil => exact wordList_flat_nil x
  | cons c z ih =>
    cases y with
    | nil => exact absurd h2.1 (by simp)
    | cons b y =>
      cases x with
      | nil => exact absurd h1.1 (by simp)
      | cons a x =>
        obtain ⟨hab, h1'⟩ := wordList_flat_cons.mp h1
        obtain ⟨hbc, h2'⟩ := wordList_flat_cons.mp h2
        exact wordList_flat_cons.mpr ⟨hab.trans hbc, ih h1' h2'⟩

theorem wordList_flat_cons_left {a : ℕ} {x y : Word} (ho : Ordered (a :: x)) (h : Flat x y) :
    Flat (a :: x) y := by
  induction x generalizing a y with
  | nil =>
    cases y with
    | nil => exact wordList_flat_nil _
    | cons c y => exact absurd h.1 (by simp)
  | cons b x ih =>
    cases y with
    | nil => exact wordList_flat_nil _
    | cons c y =>
      obtain ⟨hbc, h'⟩ := wordList_flat_cons.mp h
      have hab : a < b := (List.pairwise_cons.mp ho).1 b (by simp)
      exact wordList_flat_cons.mpr ⟨by omega, ih (List.pairwise_cons.mp ho).2 h'⟩

theorem wordList_flat_sublist {x y : Word} (hx : Ordered x) (h : y.Sublist x) : Flat x y := by
  revert hx
  induction h with
  | slnil => intro _; exact wordList_flat_nil _
  | cons a h ih =>
    intro hx
    exact wordList_flat_cons_left hx (ih (List.pairwise_cons.mp hx).2)
  | cons_cons a h ih =>
    intro hx
    exact wordList_flat_cons.mpr ⟨le_rfl, ih (List.pairwise_cons.mp hx).2⟩

theorem wordList_flat_ge {k : ℕ} {x y : Word} (h : Flat x y) (hx : ∀ i ∈ x, k ≤ i) : ∀ i ∈ y, k ≤ i := by
  induction y generalizing x with
  | nil => simp
  | cons c y ih =>
    cases x with
    | nil => exact absurd h.1 (by simp)
    | cons a x =>
      obtain ⟨hac, h'⟩ := wordList_flat_cons.mp h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (hx a (by simp)).trans hac
      · exact ih h' (fun j hj => hx j (by simp [hj])) i hi

theorem wordList_value_perm {x y : Word} (h : x.Perm y) : value x = value y := by
  unfold value; exact (h.map _).sum_eq

/-- All positions of an ordered word lie beyond `j` when its value is below `2^-j`. -/
theorem wordList_gt_of_value_lt {w : Word} (hw : Ordered w) {j : ℕ} (h : value w < bit j) :
    ∀ i ∈ w, j < i := by
  cases w with
  | nil => simp
  | cons c r =>
    have hc : j < c := by
      by_contra! hle
      have := (head_bounds hw).1
      linarith [bit_le hle]
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hc
    · exact hc.trans ((List.pairwise_cons.mp hw).1 i hi)

/-- Insert a new bit `l` into an ordered word. -/
theorem wordList_insert_bit (l : ℕ) : ∀ (d : ℕ) (ρ : Word), Ordered ρ → l ∉ ρ → (∀ r ∈ ρ, d < r) →
    d ≤ l → ∃ y : Word, Ordered y ∧ value y = value ρ + bit l ∧ Flat (d :: ρ) y ∧
      ∀ z ∈ y, z = l ∨ z ∈ ρ := by
  intro d ρ
  induction ρ generalizing d with
  | nil =>
    intro _ _ _ hdl
    refine ⟨[l], by simp [Ordered], by simp [value], wordList_flat_cons.mpr ⟨hdl, wordList_flat_nil _⟩, by simp⟩
  | cons r ρ ih =>
    intro ho hl hd hdl
    have hr := List.pairwise_cons.mp ho
    have hne : l ≠ r := fun e => hl (by simp [e])
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨l :: r :: ρ, ?_, by simp only [value_cons]; ring,
        wordList_flat_cons.mpr ⟨hdl, wordList_flat_refl _⟩, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ho⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact h.trans (hr.1 z hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr hz
    · obtain ⟨y, hy, hv, hf, hm⟩ := ih r hr.2 (fun e => hl (by simp [e])) hr.1 h.le
      refine ⟨r :: y, List.pairwise_cons.mpr ⟨fun z hz => ?_, hy⟩, ?_,
        wordList_flat_cons.mpr ⟨(hd r (by simp)).le, hf⟩, ?_⟩
      · rcases hm z hz with rfl | hz
        · exact h
        · exact hr.1 z hz
      · rw [value_cons, value_cons, hv]; ring
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr (by simp)
        · rcases hm z hz with e | e
          · exact Or.inl e
          · exact Or.inr (by simp [e])

/-- Adding one power `2^-l` to an ordered word `ρ` (with carries), all of whose positions lie
beyond `d ≤ l`, gives a word flat-dominated by `d :: ρ`. -/
theorem wordList_add_bit_flat (d : ℕ) : ∀ (l : ℕ) (ρ : Word), Ordered ρ → (∀ r ∈ ρ, d < r) → d ≤ l →
    ∃ y : Word, Ordered y ∧ value y = value ρ + bit l ∧ Flat (d :: ρ) y := by
  intro l
  induction l with
  | zero =>
    intro ρ ho hd hdl
    have hl : 0 ∉ ρ := fun h => by have := hd 0 h; omega
    obtain ⟨y, hy, hv, hf, -⟩ := wordList_insert_bit 0 d ρ ho hl hd hdl
    exact ⟨y, hy, hv, hf⟩
  | succ l ih =>
    intro ρ ho hd hdl
    by_cases hm : l + 1 ∈ ρ
    · have hdl' : d ≤ l := by have := hd _ hm; omega
      have hs : (ρ.erase (l+1)).Sublist ρ := List.erase_sublist
      obtain ⟨y, hy, hv, hf⟩ := ih (ρ.erase (l+1)) (List.Pairwise.sublist hs ho)
        (fun r hr => hd r (hs.subset hr)) hdl'
      refine ⟨y, hy, ?_, wordList_flat_trans (wordList_flat_cons.mpr ⟨le_rfl, wordList_flat_sublist ho hs⟩) hf⟩
      have hp := wordList_value_perm (List.perm_cons_erase hm)
      rw [value_cons] at hp
      have e := bit_succ l
      rw [hv]; linarith
    · obtain ⟨y, hy, hv, hf, -⟩ := wordList_insert_bit (l+1) d ρ ho hm hd hdl
      exact ⟨y, hy, hv, hf⟩

/-- The recursive digit move. Given `B = value β` (positions at least `j-1`) and
`τ = value t` (positions beyond `j`) with `2^-j - τ < B`, split `B - 2^-j + τ = X + Y`
with `X < Y`, the word of `X` a sublist of `t` and the word of `Y` flat-dominated by `β`. -/
theorem wordList_split_rec : ∀ (n j : ℕ) (β t : Word), β.length + t.length ≤ n → Ordered β → Ordered t →
    (∀ i ∈ β, j ≤ i + 1) → (∀ i ∈ t, j < i) → bit j - value t < value β →
    ∃ x y : Word, x.Sublist t ∧ Ordered y ∧ y ≠ [] ∧ Flat β y ∧
      value x + value y = value β - bit j + value t ∧ value x < value y := by
  intro n
  induction n with
  | zero =>
    intro j β t hn _ ht _ htj hv
    have hβ : β = [] := List.length_eq_zero_iff.mp (by omega)
    subst hβ
    have := value_lt ht htj
    rw [show value ([] : Word) = 0 from rfl] at hv
    linarith
  | succ n ih =>
    intro j β t hn hβ ht hβj htj hv
    have hvt := value_lt ht htj
    cases β with
    | nil =>
      exfalso
      rw [show value ([] : Word) = 0 from rfl] at hv
      linarith
    | cons i ρ =>
      have hρ := List.pairwise_cons.mp hβ
      have hij : j ≤ i + 1 := hβj i (by simp)
      have ej := bit_succ j
      rcases (show i + 1 = j ∨ i = j ∨ j < i by omega) with h | h | h
      · obtain ⟨y, hy, hyv, hf⟩ := wordList_add_bit_flat i j ρ hρ.2 hρ.1 (by omega)
        have ei := bit_succ i
        rw [h] at ei
        have hy0 : 0 < value y := by rw [hyv]; linarith [bit_pos j, value_nonneg ρ]
        refine ⟨t, y, List.Sublist.refl t, hy, ?_, hf, ?_, ?_⟩
        · rintro rfl; simp [value] at hy0
        · rw [hyv, value_cons]; linarith
        · rw [hyv]; linarith [value_nonneg ρ]
      · subst h
        cases t with
        | nil =>
          have hρv : 0 < value ρ := by simp [value] at hv ⊢; linarith
          have hρ0 : ρ ≠ [] := by rintro rfl; simp [value] at hρv
          refine ⟨[], ρ, List.Sublist.refl _, hρ.2, hρ0,
            wordList_flat_sublist hβ (List.sublist_cons_self _ _), ?_, ?_⟩
          · simp [value]
          · simpa [value] using hρv
        | cons t1 t' =>
          have htt := List.pairwise_cons.mp ht
          have ht1 : i < t1 := htj t1 (by simp)
          obtain ⟨y, hy, hyv, hf⟩ := wordList_add_bit_flat i t1 ρ hρ.2 hρ.1 ht1.le
          have hlt := value_lt htt.2 htt.1
          have hy0 : 0 < value y := by rw [hyv]; linarith [bit_pos t1, value_nonneg ρ]
          refine ⟨t', y, List.sublist_cons_self _ _, hy, ?_, hf, ?_, ?_⟩
          · rintro rfl; simp [value] at hy0
          · rw [hyv, value_cons, value_cons]; ring
          · rw [hyv]; linarith [value_nonneg ρ]
      · by_cases ht1 : ∃ t', t = (j+1) :: t'
        · obtain ⟨t', rfl⟩ := ht1
          have htt := List.pairwise_cons.mp ht
          rw [value_cons] at hv
          obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := ih (j+1) (i :: ρ) t'
            (by simp at hn ⊢; omega) hβ htt.2
            (fun k hk => by
              rcases List.mem_cons.mp hk with rfl | hk
              · omega
              · have := hρ.1 k hk; omega)
            htt.1 (by linarith)
          refine ⟨x, y, hx.cons _, hy, hy0, hf, ?_, hlt⟩
          rw [he]; simp only [value_cons]; linarith
        · have htj' : ∀ k ∈ t, j + 1 < k := by
            intro k hk
            cases t with
            | nil => simp at hk
            | cons c t' =>
              have hc : j < c := htj c (by simp)
              have hc' : c ≠ j + 1 := fun e => ht1 ⟨t', by rw [e]⟩
              rcases List.mem_cons.mp hk with rfl | hk
              · omega
              · have := (List.pairwise_cons.mp ht).1 k hk; omega
          have hvt' := value_lt ht htj'
          have hi : i = j + 1 := by
            by_contra hne
            have hb := (head_bounds hβ).2
            have h2 : bit i ≤ bit (j+1+1) := bit_le (by omega)
            have e2 := bit_succ (j+1)
            linarith
          subst hi
          rw [value_cons] at hv
          obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := ih (j+1) ρ t (by simp at hn; omega) hρ.2 ht
            (fun k hk => by have := hρ.1 k hk; omega) htj' (by linarith)
          refine ⟨x, y, hx, hy, hy0, wordList_flat_cons_left hβ hf, ?_, hlt⟩
          rw [he]; simp only [value_cons]; linarith

private theorem wordList_word_of {N : ℕ} {b : ℚ} (hb : IsFusible b)
    (lo : (N : ℚ) < b) (hi : b < (N : ℚ)+1) : ∃ w : Word, Valid w ∧ Point N w = b := by
  let k := hmax b
  have g₀ : EnxLimit.Grid ((N : ℚ)+1) k :=
    gAdd ⟨(N : ℤ) * 2^k, by push_cast; field_simp⟩ (gOne k)
  have g := gSub g₀ (Splits.gridF hb (show hmax b ≤ k from le_rfl))
  obtain ⟨w, ho, hv, hw⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 ((N : ℚ)+1-b)
    (by simpa using g) (by linarith) (by norm_num; linarith)
  have hw0 : w ≠ [] := by intro he; subst w; simp [value] at hv; linarith
  exact ⟨w, ⟨⟨ho, fun i hi => (hw i hi).1⟩, hw0⟩, by unfold Point; rw [hv]; ring⟩

private theorem wordList_two_limit : FusibleNumber.Theorem6.Limit 2 := by
  convert FusibleNumber.Theorem6.add_one_limit R2.one_fus using 1; norm_num

/-- The final step: a legal fusion of a level-one limit `2 - X` and a fusible `3 - Y`
equals `(a+b+1)/2`, which therefore is not a successor. -/
private theorem wordList_close {P a b : ℚ} (sn : IsSucc ((a+b+1)/2)) (hP2 : (2:ℚ) < P) (gP : IH P)
    (hb : IsFusible b) (bP : b < P) {β t x y : Word} (hβ : Valid β) (eb : Point 2 β = b)
    (ht : Digits t) (tlen : ∀ c r, t = c :: r → t.length ≤ c + 1)
    (hx : x.Sublist t) (hy : Ordered y) (hy0 : y ≠ []) (hf : Flat β y)
    (heq : value x + value y = (3 - b) - (a - 2)) (hlt : value x < value y) : False := by
  have hlim : FusibleNumber.Theorem6.Limit (Point 1 x) := by
    cases x with
    | nil =>
      rw [show Point 1 [] = (2:ℚ) by norm_num [Point, value]]
      exact wordList_two_limit
    | cons c x' =>
      cases t with
      | nil => exact absurd hx.length_le (by simp)
      | cons a0 t0 =>
        obtain ⟨hac, -⟩ := wordList_flat_cons.mp (wordList_flat_sublist ht.1 hx)
        have hl := tlen a0 t0 rfl
        have hxl := hx.length_le
        have hdx : Digits (c :: x') :=
          ⟨List.Pairwise.sublist hx ht.1, fun i hi => ht.2 i (hx.subset hi)⟩
        exact (level_one hdx).2.mpr (by simp at hl hxl ⊢; omega)
  have hyv : Valid y :=
    ⟨⟨hy, fun i hi => by
      have := wordList_flat_ge (k := 1) hf (fun j hj => by have := hβ.1.2 j hj; omega) i hi
      omega⟩, hy0⟩
  have hP2' : ((2:ℕ):ℚ) < P := by exact_mod_cast hP2
  have dom := (FusibleNumber.Theorem6.repaired_theorem6.2.2 P 2 (by norm_num) hP2' gP).2.2.1
  have hr : IsFusible (Point 2 y) := (dom.1 β y hβ hyv (eb.symm ▸ bP) (eb.symm ▸ hb)).1 hf
  have hbv : value β = 3 - b := by
    rw [← eb]; unfold Point; push_cast; ring
  have hyb := flat_value hf
  have hx0 := value_nonneg x
  have b2 := (point_bounds (N := 2) hβ).1
  rw [eb] at b2
  push_cast at b2
  have legal : |Point 1 x - Point 2 y| < 1 := by
    unfold Point; push_cast; rw [abs_lt]; constructor <;> linarith
  apply R2.limit_fuse_ns hlim.1 hlim.2.1 hlim.2.2 hr legal
  have e : (Point 1 x + Point 2 y + 1)/2 = (a+b+1)/2 := by unfold Point; push_cast; linarith
  rw [e]; exact sn


private theorem wordList_run_end_le {v L : ℚ} (hv : IsFusible v) (hl : Limit L) (h : v < L) : Z v ≤ L := by
  by_contra! hz
  exact FusibleNumber.Theorem6.run_has_no_limit hv hl h hz

private theorem wordList_two_limit' : Limit 2 := by
  convert FusibleNumber.Theorem6.add_one_limit R2.one_fus using 1 <;> norm_num

private theorem wordList_fifteen_eighths_limit : Limit (15/8) := by
  have v : FusibleNumber.Theorem6.Valid [3] := by
    norm_num [FusibleNumber.Theorem6.Valid, FusibleNumber.Theorem6.Digits, FusibleNumber.Theorem6.Ordered]
  have lim := (FusibleNumber.Theorem6.repaired_theorem6.1 _ v).2.mpr (by decide)
  convert lim using 1 <;> norm_num [FusibleNumber.Theorem6.Point, FusibleNumber.Theorem6.value]

/-- Lower bound for the image of any operand in `[2,3)`: `T b ≥ 15/8`
(from the strip of its base, base at least 1 and gap at most 1/8; cf. `frame`, Medial.lean). -/
private theorem wordList_image_ge {a : ℚ} (a2 : 2 ≤ a) (a3 : a < 3) : 15/8 ≤ T a := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have b1 : 1 ≤ base a := bs.2.2 1 R2.one_fus (by linarith)
  have b2 : base a < 2 := by linarith [bs.2.1]
  have iv := strip_spec a1
  let v := base a
  let n := idx a
  let H := gapOf v / (2 : ℚ)^n
  have hHm : H ≤ gapOf v := by
    have h := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simpa [H] using h
  have lo : edge v (S v) n ≤ a := iv.2.2.2.2.1
  rw [edges] at lo
  change S v+1-H ≤ a at lo
  have gc : gapOf v ≤ 1/8 := by
    have h3 : 2 ≤ hmax v := by
      by_contra! h
      have vf : IsFusible v := bs.1
      have hh := FusibleNumber.low_height (fusH_hmax vf) (by omega)
      linarith
    calc
      gapOf v ≤ FusibleNumber.Theorem6.bit 3 := FusibleNumber.Theorem6.bit_le (by omega)
      _ = 1/8 := by norm_num
  have tr : T a = 2*a-1-(Z v - H) := by
    rw [T_eq iv, FusibleNumber.Theorem6.partner_eq]
    change 2*a-1-(Z v-1/2^(hmax v+1+n)) = _
    rw [Splits.pw_add]
    rfl
  rw [tr]
  dsimp only [S, Z] at lo ⊢
  linarith [gapOf_pos v]

/-- `a` in `(2, 67/32)` has base 1, window 0 or 1, with the explicit image. -/
private theorem wordList_low_window {a : ℚ} (a2 : 2 < a) (hi : a < 67/32) :
    (T a = 2*a - 17/8 ∧ a < 33/16) ∨ (T a = 2*a - 35/16 ∧ 33/16 ≤ a) := by
  have a1 : 1 ≤ a := by linarith
  have bs := base_spec a1
  have b1 : 1 ≤ base a := bs.2.2 1 R2.one_fus (by linarith)
  have b_eq : base a = 1 := by
    rcases b1.lt_or_eq with h | h
    · exfalso
      apply (succ_eq R2.one_fus).2 _ bs.1
      refine ⟨h, ?_⟩
      change base a < 1+gapOf 1
      rw [R2.gapOf_one]
      linarith [bs.2.1]
    · exact h.symm
  have iv := strip_spec a1
  rw [b_eq, R2.gapOf_one] at iv
  obtain ⟨lo, up⟩ := iv.2.2.2.2
  have hT : T a = partner (base a) (base a + gapOf (base a)) a (idx a) := rfl
  rw [b_eq, R2.gapOf_one] at hT
  have hn : idx a = 0 ∨ idx a = 1 := by
    by_contra! h
    have h2 : 2 ≤ idx a := by omega
    have hp : (4:ℚ) ≤ 2^(idx a) := by
      calc (4:ℚ) = 2^2 := by norm_num
        _ ≤ 2^(idx a) := pow_le_pow_right₀ (by norm_num) h2
    have : (1 + 1/8 - 1 : ℚ) / 2^(idx a) ≤ 1/32 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hn with h | h
  · left
    rw [h] at lo up hT
    norm_num at lo up
    refine ⟨?_, by linarith⟩
    rw [hT]; unfold partner; norm_num; ring
  · right
    rw [h] at lo up hT
    norm_num at lo up
    refine ⟨?_, by linarith⟩
    rw [hT]; unfold partner; norm_num; ring

/-- The remaining double-upper rows: `2 < a < 67/32`, `b ≠ 23/8`. -/
theorem DoubleUpperRemaining_proved : DoubleUpperRemaining := by
  intro P v a b n row vl v2 a2 ha b3 be bP ih
  have s := row.split
  have sv : (a+b+1)/2 = S P := s.value
  have sn : IsSucc ((a+b+1)/2) := sv ▸ (show IsSucc (S P) from ⟨P, row.pred.1, rfl⟩)
  have u3 : S P < 3 := by
    have s2 : S v ≤ 2 := by
      by_contra! h
      exact (succ_eq row.window.1).2 2 wordList_two_limit'.1 ⟨v2, h⟩
    have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
    rw [edges] at hi
    linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have ab5 : a + b < 5 := by linarith
  have aP : a < P := row.ordered.trans_lt bP
  have b2 : 2 < b := a2.trans_le row.ordered
  have hP2 : (2:ℚ) < P := b2.trans bP
  have gP : IH P := fun t ht lt => (ih t ht lt).1
  have af := (ih a s.left aP).1 _ _ _ (strip_spec (by linarith : 1 ≤ a))
  change IsFusible (T a) ∧ hmax a = hmax (T a)+1 at af
  have win := wordList_low_window a2 ha
  have la : 15/8 ≤ T a ∧ T a < 2 := by
    rcases win with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> constructor <;> linarith
  by_cases hb : b ≤ 11/4
  · -- medial regrouping at the limit 15/8
    have tb := T_lt (show 1 ≤ b by linarith)
    have lb := wordList_image_ge b2.le b3
    have h := medial_lower row ih a2 b3 bP (by rw [abs_lt]; constructor <;> linarith)
      wordList_fifteen_eighths_limit (by norm_num) la.1 lb
    linarith
  -- digit split for b > 11/4
  push_neg at hb
  obtain ⟨w, hw, ew⟩ := wordList_word_of (N := 1) af.1 (by norm_num; linarith) (by norm_num; linarith [la.2])
  obtain ⟨β, hβ, eb⟩ := wordList_word_of (N := 2) s.right (by norm_num; linarith) (by norm_num; linarith)
  have hbv : value β = 3 - b := by rw [← eb]; unfold Point; push_cast; ring
  have hwv : value w = 2 - T a := by rw [← ew]; unfold Point; push_cast; ring
  obtain ⟨c, r, rfl⟩ : ∃ c r, w = c :: r := by
    cases w with
    | nil => exact (hw.2 rfl).elim
    | cons c r => exact ⟨c, r, rfl⟩
  have hlen : (c :: r).length ≤ c + 2 := (level_one hw.1).1.mp (ew ▸ af.1)
  -- the shifted word t' of (2 - T a)/2
  let t : Word := (c :: r).map (·+1)
  have htd : Digits t := by
    refine ⟨List.pairwise_map.mpr (hw.1.1.imp (fun h => Nat.succ_lt_succ h)), ?_⟩
    intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega
  have htv : value t = value (c :: r) / 2 := by
    have hv := value_shift (s := 1) (w := t) (by
      intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega)
    have he : t.map (· - 1) = c :: r := by
      simp only [t, List.map_map]
      conv_rhs => rw [← List.map_id (c :: r)]
      congr 1
    rw [he, pow_one] at hv
    linarith
  have tlen : ∀ c' r', t = c' :: r' → t.length ≤ c' + 1 := by
    intro c' r' e
    simp only [t, List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    simp only [t, List.length_map]
    omega
  have hβ3 : ∀ i ∈ β, 2 < i :=
    wordList_gt_of_value_lt hβ.1.1 (by rw [hbv]; norm_num [bit]; linarith)
  rcases win with ⟨e, aw⟩ | ⟨e, aw⟩
  · -- window 0: B - A = B - 2^-4 + τ
    have htj : ∀ i ∈ t, 4 < i :=
      wordList_gt_of_value_lt htd.1 (by rw [htv, hwv, e]; norm_num [bit]; linarith)
    obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := wordList_split_rec _ 4 β t le_rfl hβ.1.1 htd.1
      (fun i hi => by have := hβ3 i hi; omega) htj
      (by rw [htv, hwv, e, hbv]; norm_num [bit]; linarith)
    exact wordList_close sn hP2 gP s.right bP hβ eb htd tlen hx hy hy0 hf
      (by rw [he, htv, hwv, e, hbv]; norm_num [bit]; ring) hlt
  · -- window 1: B - A = B - 2^-4 - 2^-5 + τ
    have htv' : value t = 67/32 - a := by rw [htv, hwv, e]; ring
    have hc5 : 5 ≤ c + 1 := by
      by_contra! h
      have h1 := (head_bounds (show Ordered ((c+1) :: r.map (·+1)) from htd.1)).1
      have h2 : bit 5 < bit (c+1) := bit_lt (by omega)
      have b5 : bit 5 = 1/32 := by norm_num [bit]
      change bit (c+1) ≤ value t at h1
      rw [htv'] at h1
      rw [b5] at h2
      linarith
    rcases hc5.lt_or_eq with hc6 | hc5
    · -- all positions of t beyond 5
      have htj : ∀ i ∈ t, 5 < i := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · beta_reduce; omega
        · have := (List.pairwise_cons.mp htd.1).1 i hi; beta_reduce at this; omega
      have hτ := value_lt htd.1 htj
      obtain ⟨i, ρ, rfl⟩ : ∃ i ρ, β = i :: ρ := by
        cases β with
        | nil => exact (hβ.2 rfl).elim
        | cons i ρ => exact ⟨i, ρ, rfl⟩
      have hρ := List.pairwise_cons.mp hβ.1.1
      have hbρ : bit i + value ρ = 3 - b := by rw [← value_cons]; exact hbv
      have hi3 : 2 < i := hβ3 i (by simp)
      rcases (show i = 3 ∨ i = 4 ∨ 5 ≤ i by omega) with hi | hi | hi
      · subst hi
        obtain ⟨y, hy, hyv, hf⟩ := wordList_add_bit_flat 3 5 ρ hρ.2 hρ.1 (by norm_num)
        have hy0' : 0 < value y := by rw [hyv]; linarith [bit_pos 5, value_nonneg ρ]
        have hy0 : y ≠ [] := by
          rintro rfl; simp [value] at hy0'
        exact wordList_close sn hP2 gP s.right bP hβ eb htd tlen (List.Sublist.refl t) hy hy0 hf
          (by rw [hyv, htv']; norm_num [bit] at hbρ ⊢; linarith)
          (by rw [hyv]; linarith [value_nonneg ρ])
      · subst hi
        obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := wordList_split_rec _ 5 ρ t le_rfl hρ.2 htd.1
          (fun k hk => by have := hρ.1 k hk; omega) htj
          (by rw [htv']; norm_num [bit] at hbρ ⊢; linarith)
        exact wordList_close sn hP2 gP s.right bP hβ eb htd tlen hx hy hy0
          (wordList_flat_cons_left hβ.1.1 hf)
          (by rw [he, htv']; norm_num [bit] at hbρ ⊢; linarith) hlt
      · exfalso
        have h1 := (head_bounds hβ.1.1).2
        have h2 : bit i ≤ bit 5 := bit_le hi
        have b5 : bit 5 = 1/32 := by norm_num [bit]
        rw [b5] at h2
        linarith
    · -- t = [5]: a = 33/16 and B - A = B - 2^-4
      have hr0 : r.map (·+1) = [] := by
        by_contra hne
        have hp := value_pos hne
        have : value t = bit (c+1) + value (r.map (·+1)) := value_cons _ _
        rw [htv', ← hc5] at this
        norm_num [bit] at this
        linarith
      have a33 : a = 33/16 := by
        have : value t = bit (c+1) := by
          change value ((c+1) :: r.map (·+1)) = _
          rw [hr0]; simp [value]
        rw [htv', ← hc5] at this
        norm_num [bit] at this
        linarith
      obtain ⟨x, y, hx, hy, hy0, hf, he, hlt⟩ := wordList_split_rec _ 4 β [] le_rfl hβ.1.1 List.Pairwise.nil
        (fun i hi => by have := hβ3 i hi; omega) (by simp)
        (by rw [hbv]; norm_num [bit, value]; linarith)
      exact wordList_close sn hP2 gP s.right bP hβ eb htd tlen (hx.trans (List.nil_sublist _)) hy hy0 hf
        (by rw [he, hbv, a33]; norm_num [bit, value]) hlt

#print axioms DoubleUpperRemaining_proved

/-- The catalog statement with this premise discharged; the other two premises remain. -/
theorem conj_below_3_catalog_two (star : StrictStarLowRows) (mixed : MixedDigitsRows)
    {x y q : ℚ} {n : ℕ} (hx : IsFusible x) (hy : IsFusible y) (xy : x < y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (hq : IsFusible q) (hlt : q < 3)
    (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q - 1 - x - (2 - 1/2^n)*(y-x)) :=
  conj_below_3_catalog star mixed DoubleUpperRemaining_proved hx hy xy gap hq hlt iv

#print axioms conj_below_3_catalog_two
end Words
end
end FusibleNumber.TheoremC.HeightBridge
