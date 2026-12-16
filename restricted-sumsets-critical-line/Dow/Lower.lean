module

public import Dow.Basic

@[expose] public section

/-! The ternary construction of Duan–Ouyang–Wang with arbitrary degree.
We keep the site p - r q, so the argument does not need primality. -/

open Finset

namespace Dow.Ternary

/-- First nonzero ternary digit in the bottom k places, and the weight of that place. -/
def digit : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x => if x % 3 = 0 then
      ((digit k (x / 3)).1, 3 * (digit k (x / 3)).2)
    else (x % 3, 1)

def marks : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => insert 1 ((marks k).image (3 * ·))

theorem digit_mul (k j : ℕ) : digit k (3^k * j) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    simp [digit, ih]

theorem card_marks (k : ℕ) : #(marks k) = k+1 := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    have hx : 1 ∉ (marks k).image (3 * ·) := by
      simp only [mem_image]
      rintro ⟨i, _, hi⟩
      omega
    rw [marks, card_insert_of_notMem hx, card_image_of_injective, ih]
    intro a b e
    change 3*a = 3*b at e
    omega

theorem marks_lt {k c : ℕ} (hc : c ∈ marks k) : c < 3^k := by
  induction k generalizing c with
  | zero => simp [marks] at hc; simp [hc]
  | succ k ih =>
    rw [pow_succ']
    rw [marks, mem_insert, mem_image] at hc
    rcases hc with rfl | ⟨i, hi, rfl⟩
    · have : 0 < 3^k := by positivity
      omega
    · exact Nat.mul_lt_mul_of_pos_left (ih hi) (by decide)

/-- The same mark is forced from either endpoint of an edge. -/
theorem forced {k c x y j : ℕ} (hc : c ∈ marks k)
    (hx : (digit k x).1 ≠ 2) (hy : (digit k y).1 ≠ 1)
    (e : y = x + c + 3^k * j) :
    (digit k x).2 = c ∧ (digit k y).2 = c := by
  induction k generalizing c x y with
  | zero => simp [marks] at hc; simp [digit, hc]
  | succ k ih =>
    rw [pow_succ', mul_assoc] at e
    simp only [digit] at hx hy ⊢
    rw [marks, mem_insert, mem_image] at hc
    rcases hc with rfl | ⟨i, hi, rfl⟩
    · have h : x % 3 ≠ 0 := by
        intro h
        have hy' : y % 3 = 1 := by omega
        simp [hy'] at hy
      simp [h] at hx
      have h' : y % 3 ≠ 0 := by omega
      simp [h,h']
    · by_cases h : x % 3 = 0
      · have h' : y % 3 = 0 := by omega
        rw [ite_eq_left h] at hx ⊢
        rw [ite_eq_left h'] at hy ⊢
        obtain ⟨u,v⟩ := ih (x := x/3) (y := y/3) hi hx hy (by omega)
        simp [u,v]
      · have h' : y % 3 ≠ 0 := by omega
        simp [h] at hx
        simp [h'] at hy
        omega

variable {p k r : ℕ} [NeZero p]

def left (p k r : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun a => a.val + 3^k*r ≤ p ∧ (digit k a.val).1 ≠ 2

def right (p k : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun b => (digit k b.val).1 ≠ 1

def labels (p k r : ℕ) : Finset (ZMod p) :=
  (marks k ×ˢ range r).image fun t => ↑(t.1 + 3^k*t.2 : ℕ)

lemma bound {c j : ℕ} (hc : c ∈ marks k) (hj : j < r) : c + 3^k*j < 3^k*r := by
  have hm := Nat.mul_le_mul_left (3^k) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at hm
  have := marks_lt hc
  omega

omit [NeZero p] in
theorem card_labels (h : 3^k*r ≤ p) : #(labels p k r) = r*(k+1) := by
  unfold labels
  rw [card_image_of_injOn, card_product, card_range, card_marks, Nat.mul_comm]
  rintro ⟨c,j⟩ hc ⟨d,l⟩ hd he
  simp only [mem_coe, mem_product, mem_range] at hc hd
  have he' := congrArg ZMod.val he
  change (↑(c + 3^k*j) : ZMod p).val = (↑(d + 3^k*l) : ZMod p).val at he'
  rw [ZMod.val_natCast_of_lt ((bound hc.1 hc.2).trans_le h),
      ZMod.val_natCast_of_lt ((bound hd.1 hd.2).trans_le h)] at he'
  have hj : j = l := by
    rcases lt_trichotomy j l with hj | hj | hj
    · have := bound hc.1 hj
      omega
    · exact hj
    · have := bound hd.1 hj
      omega
  subst l
  have : c = d := by omega
  simp [this]

theorem edge {a b i : ZMod p} (ha : a ∈ left p k r) (hb : b ∈ right p k)
    (hi : i ∈ labels p k r) (e : a + i = b) :
    ∃ j ∈ range r, ∃ c : ℕ, i = ↑(c + 3^k*j) ∧
    (digit k a.val).2 = c ∧ (digit k b.val).2 = c := by
  simp only [left, right, mem_filter, mem_univ, true_and] at ha hb
  obtain ⟨⟨c,j⟩, ht, he⟩ := mem_image.mp hi
  simp only [mem_product] at ht
  change (↑(c + 3^k*j) : ZMod p) = i at he
  refine ⟨j, ht.2, c, he.symm, forced (j := j) ht.1 ha.2 hb ?_⟩
  have hlt := bound ht.1 (mem_range.mp ht.2)
  have hsmall : a.val + c + 3^k*j < p := by omega
  have ee : (↑(a.val + c + 3^k*j) : ZMod p) = b := by
    rw [add_assoc, Nat.cast_add, ZMod.natCast_zmod_val, he, e]
  exact (congrArg ZMod.val ee).symm.trans (ZMod.val_natCast_of_lt hsmall)

theorem degrees : Degree (right p k) (left p k r) (labels p k r) r := by
  constructor
  · intro b hb
    have hm : ((range r).image fun j => (↑((digit k b.val).2 + 3^k*j) : ZMod p)).card ≤ r :=
      card_image_le.trans (card_range r).le
    apply le_trans _ hm
    apply card_le_card
    intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨j,hj,c,e,_,h⟩ := edge ha hb hi (sub_add_cancel _ _)
    exact mem_image.mpr ⟨j, hj, by rw [h,e]⟩
  · intro a ha
    have hm : ((range r).image fun j => (↑((digit k a.val).2 + 3^k*j) : ZMod p)).card ≤ r :=
      card_image_le.trans (card_range r).le
    apply le_trans _ hm
    apply card_le_card
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    obtain ⟨j,hj,c,e,h,_⟩ := edge ha hb hi rfl
    exact mem_image.mpr ⟨j, hj, by rw [h,e]⟩

theorem mass (hr : 0 < r) (h : r * 9^k ≤ p) :
    p < #(right p k) + #(left p k r) := by
  have hh : 3^k * (3^k*r) ≤ p := by
    rw [← mul_assoc, ← mul_pow, mul_comm]
    exact h
  have hpos : 0 < 3^k*r := by positivity
  let S := (univ : Finset (ZMod p)).filter fun a => (digit k a.val).1 ≠ 2
  have hu : right p k ∪ S = univ := by
    ext a
    simp only [right, S, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hi : 3^k*r ≤ #(right p k ∩ S) := by
    rw [← card_range (3^k*r)]
    have sm : ∀ j ∈ range (3^k*r), 3^k*j < p :=
      fun _ hj => (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by positivity)).trans_le hh
    apply card_le_card_of_injOn (fun j => (↑(3^k*j : ℕ) : ZMod p))
    · intro j hj
      simp only [mem_coe, mem_inter, right, S, mem_filter, mem_univ, true_and,
        ZMod.val_natCast_of_lt (sm j hj), digit_mul]
      decide
    · intro i hi j hj e
      have he := congrArg ZMod.val e
      dsimp at he
      rw [ZMod.val_natCast_of_lt (sm i hi), ZMod.val_natCast_of_lt (sm j hj)] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hrem : #(S \ left p k r) ≤ 3^k*r-1 := by
    rw [← card_range (3^k*r-1)]
    apply card_le_card_of_injOn (fun a => p-1-a.val)
    · intro a ha
      simp only [mem_coe, mem_sdiff, left, S, mem_filter, mem_univ, true_and] at ha
      rw [mem_coe, mem_range]
      dsimp
      have := a.val_lt
      omega
    · intro a _ b _ e
      have := a.val_lt
      have := b.val_lt
      apply ZMod.val_injective p
      dsimp at e
      omega
  have hs : left p k r ⊆ S := fun _ ha => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp ha).2.2⟩
  rw [card_sdiff_of_subset hs] at hrem
  have ht := card_union_add_card_inter (right p k) S
  rw [hu, card_univ, ZMod.card] at ht
  omega

theorem strict (hr : 0 < r) (h : r * 9^k ≤ p) :
    ∃ X Y D : Finset (ZMod p), p < #X + #Y ∧ Degree X Y D r ∧ #D = r*(k+1) := by
  refine ⟨right p k, left p k r, labels p k r, mass hr h, degrees, card_labels ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by decide : 3 ≤ 9) k)).trans h

theorem shrink {n : ℕ} (hr : 0 < r) (h : r * 9^k ≤ p) (hn : 2 ≤ n) (hnp : n ≤ p) :
    ∃ X Y D : Finset (ZMod p), X.Nonempty ∧ Y.Nonempty ∧ #X + #Y = n ∧
      Degree X Y D r ∧ #D = r*(k+1) := by
  obtain ⟨X,Y,D,hm,hd,hc⟩ := strict hr h
  have hx : #X ≤ p := by simpa [ZMod.card] using card_le_univ X
  have hy : #Y ≤ p := by simpa [ZMod.card] using card_le_univ Y
  let a := min #X (n-1)
  have ha : a ≤ #X := min_le_left _ _
  have hb : n-a ≤ #Y := by unfold a; omega
  obtain ⟨A,hA,eA⟩ := exists_subset_card_eq ha
  obtain ⟨B,hB,eB⟩ := exists_subset_card_eq hb
  unfold a at *
  refine ⟨A,B,D, card_pos.mp (by omega), card_pos.mp (by omega), by omega, ?_, hc⟩
  constructor
  · intro x h
    exact (card_le_card (monotone_filter_right _ (fun _ _ h => hB h))).trans (hd.row x (hA h))
  · intro y h
    exact (card_le_card (monotone_filter_right _ (fun _ _ h => hA h))).trans (hd.col y (hB h))


omit [NeZero p] in
lemma levels (hr : 0 < r) (hrp : r ≤ p) :
    r * 9^(Nat.log 9 (p / r)) ≤ p ∧
    p < 9^(Nat.log 9 (p/r)+1) * r := by
  have hpr : 0 < p/r := Nat.div_pos hrp hr
  rw [mul_comm r, ← Nat.le_div_iff_mul_le hr, ← Nat.div_lt_iff_lt_mul hr]
  exact ⟨Nat.pow_log_le_self 9 hpr.ne', Nat.lt_pow_succ_log_self (by decide) _⟩

omit [NeZero p] in
lemma log_counts (hr : 0 < r) (hrp : r ≤ p) :
    let d := r * (Nat.log 9 (p/r) + 1)
    (r : ℝ) / Real.log 9 * Real.log (p / (r : ℝ)) < d ∧
    (r : ℝ) / Real.log 18 * Real.log (2 * p / (r : ℝ)) < d := by
  let l := Nat.log 9 (p/r)+1
  have hh : p < 9^l * r := (levels hr hrp).2
  have h₂ : 2 * p < 18^l * r := by
    have h2 : 2 ≤ 2^l := Nat.le_self_pow (by unfold l; omega) _
    calc
      _ < 2 * (9^l * r) := Nat.mul_lt_mul_of_pos_left hh (by decide)
      _ ≤ 2^l * (9^l * r) := Nat.mul_le_mul_right _ h2
      _ = _ := by rw [← mul_assoc, ← mul_pow]; rfl
  have hl (x b : ℝ) (hx : 0 < x) (hb : 1 < b) (he : x < b^l * r) :
      (r : ℝ) / Real.log b * Real.log (x / r) < ↑(r*l) := by
    have hr' : (0:ℝ) < r := by positivity
    have := Real.log_lt_log (div_pos hx hr') ((div_lt_iff₀ hr').mpr he)
    rw [Real.log_pow] at this
    rw [Nat.cast_mul, div_mul_eq_mul_div, div_lt_iff₀ (Real.log_pos hb), mul_assoc]
    exact mul_lt_mul_of_pos_left this hr'
  have hp := hr.trans_le hrp
  exact ⟨hl p 9 (by positivity) (by norm_num) (by exact_mod_cast hh),
    hl (2*p) 18 (by positivity) (by norm_num) (by exact_mod_cast h₂)⟩


/-- Uniformly in all gaps up to c log p, after paying the gap and one missing site. -/
theorem small_gap (hr : 0 < r) {c : ℝ} (hc : c < r / Real.log 9) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [NeZero p], ∀ h : ℕ, h + 2 ≤ p → (h : ℝ) ≤ c * Real.log p →
    ∃ X Y D : Finset (ZMod p), X.Nonempty ∧ Y.Nonempty ∧ #X + #Y = p - h ∧
      Degree X Y D r ∧ ((r / Real.log 9 - c) / 2) * Real.log p ≤ (D.card : ℝ) - h - 1 := by
  let a : ℝ := r / Real.log 9
  have ht : 0 < (a - c)/2 := half_pos (sub_pos.mpr hc)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((a * Real.log r + 1) / ((a-c)/2)))
  refine ⟨max r N, ?_⟩
  intro p hp _ h hh hlog
  obtain ⟨hrp,hNp⟩ := max_le_iff.mp hp
  have hp' := hr.trans_le hrp
  have hbig := hN.trans_le (Nat.cast_le.mpr hNp)
  rw [← Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < p), div_lt_iff₀ ht] at hbig
  obtain ⟨X,Y,D,hX,hY,hs,hd,hD⟩ := shrink hr (levels hr hrp).1
    (n := p-h) (by omega) (by omega)
  refine ⟨X,Y,D,hX,hY,hs,hd,?_⟩
  rw [hD]
  have hlow := (log_counts hr hrp).1
  rw [Real.log_div (by positivity) (by positivity)] at hlow
  unfold a at hbig
  linarith only [hbig,hlow,hlog]

end Dow.Ternary
