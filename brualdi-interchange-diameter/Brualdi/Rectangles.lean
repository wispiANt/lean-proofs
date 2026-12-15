module

public import Mathlib

@[expose] public section

/-! A signed form of the Brualdi–Shen conjecture.
In signed coordinates a cycle has coefficient +1 at its positive cells
and -1 at its negative cells. The target vector is the sign matrix. -/

open Finset
namespace BipartiteFeedback

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def signCell (i : R) (x : C) : R → C → ℤ :=
  fun j y => if i = j ∧ x = y then 1 else 0

def signRect (i j : R) (x y : C) : R → C → ℤ :=
  (signCell i x - signCell i y) - (signCell j x - signCell j y)

/-- Only alternating rectangles, written with the positive corner first. -/
def alternatingRects (A : R → C → ℤ) : Set (R → C → ℤ) :=
  {B | ∃ i j x y, A i x = 1 ∧ A i y = -1 ∧ A j x = -1 ∧ A j y = 1 ∧
    B = signRect i j x y}

private lemma opposite {T : Type} (s : Finset T) (f : T → ℤ)
    (hz : ∑ x ∈ s, f x = 0) {i : T} (hi : i ∈ s) (hp : 0 < f i) :
    ∃ j ∈ s, f j < 0 := by
  by_contra! h
  have := Finset.sum_pos' h ⟨i, hi, hp⟩
  omega

omit [Fintype C] in
private lemma signPairs {G : Type} [AddCommGroup G] (K : AddSubmonoid G)
    (f : C → ℤ) (g : C → G) (s : Finset C)
    (sg : ∀ x ∈ s, f x = 1 ∨ f x = -1)
    (hz : ∑ x ∈ s, f x = 0)
    (hp : ∀ x ∈ s, ∀ y ∈ s, f x = 1 → f y = -1 → g x + g y ∈ K) :
    ∑ x ∈ s, g x ∈ K := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    obtain ⟨x, hx, hpx⟩ : ∃ x ∈ s, f x = 1 := by
      rcases sg i hi with h | h
      · exact ⟨i, hi, h⟩
      obtain ⟨x, hx, hn⟩ := opposite s (fun z => -f z) (by simp [hz]) hi (by simp [h])
      exact ⟨x, hx, (sg x hx).resolve_right (by omega)⟩
    obtain ⟨y, hy, hny⟩ := opposite s f hz hx (by omega)
    have hmy := (sg y hy).resolve_left (by omega)
    have hne : y ≠ x := by intro h; subst y; omega
    have hy' := Finset.mem_erase.mpr ⟨hne, hy⟩
    have sub : (s.erase x).erase y ⊆ s :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have rest := ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset y _)
      (Finset.erase_ssubset hx)) (fun z hz' => sg z (sub hz')) (by
        rw [Finset.sum_erase_eq_sub hy', Finset.sum_erase_eq_sub hx]; omega)
      (fun a ha b hb => hp a (sub ha) b (sub hb))
    have h := K.add_mem rest (hp x hx y hy hpx hmy)
    rw [Finset.sum_erase_eq_sub hy', Finset.sum_erase_eq_sub hx] at h
    convert h using 1
    abel

/-- Negative terms may be used only at the prescribed row o. -/
def rootedRects (A : R → C → ℤ) (o : R) : Set (R → C → ℤ) :=
  alternatingRects A ∪ {B | -B ∈ alternatingRects A ∧ ∃ x, B o x ≠ 0}

omit [Fintype C] in
private lemma rootTransfer (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (col : ∀ x, ∑ i, A i x = 0)
    (o i : R) (x y : C) (hx : A i x = 1) (hy : A i y = -1)
    (h : A o x = - A o y) :
    signRect i o x y ∈ AddSubmonoid.closure (rootedRects A o) := by
  rcases sign o x with hox | hox
  · obtain ⟨j, _, hj⟩ := opposite univ (fun j => A j x - A j y)
      (by rw [sum_sub_distrib, col, col, sub_zero]) (mem_univ o) (by omega)
    have hjx : A j x = -1 := by have := sign j x; have := sign j y; omega
    have hjy : A j y = 1 := by have := sign j y; omega
    have h₁ : signRect i j x y ∈ rootedRects A o :=
      Or.inl ⟨i, j, x, y, hx, hy, hjx, hjy, rfl⟩
    have h₂ : -signRect o j x y ∈ rootedRects A o := by
      have hne : x ≠ y := by intro he; subst y; omega
      have hno : j ≠ o := by intro he; subst j; omega
      exact Or.inr ⟨⟨o, j, x, y, hox, by omega, hjx, hjy, neg_neg _⟩,
        x, by simp [signRect, signCell, hno, hne.symm]⟩
    rw [show signRect i o x y = signRect i j x y + -signRect o j x y by unfold signRect; abel]
    exact add_mem (AddSubmonoid.subset_closure h₁) (AddSubmonoid.subset_closure h₂)
  · exact AddSubmonoid.subset_closure (Or.inl ⟨i, o, x, y, hx, hy, hox, by omega, rfl⟩)

/-- Signed Brualdi–Shen with every negative summand through any chosen row.
The additive submonoid closure consists of finite sums of the given generators. -/
theorem signed_decomposition (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (o : R) : A ∈ AddSubmonoid.closure (rootedRects A o) := by
  let g := fun (i : R) (x : C) => A i x • (signCell i x - signCell o x)
  have total : ∑ i, ∑ x, g i x = A := by
    funext j y
    simp [g, zsmul_eq_mul, signCell, mul_sub,
      sum_sub_distrib, ite_and, col]
  conv => rhs; rw [← total]
  apply AddSubmonoid.sum_mem
  intro i _
  let p := fun x => A i x = A o x
  have s₁ : ∑ x ∈ univ.filter p, A i x = 0 := by
    have h : 2 * ∑ x ∈ univ.filter p, A i x = ∑ x, (A i x + A o x) := by
      rw [sum_filter, Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      have := sign i x
      have := sign o x
      split <;> omega
    rw [sum_add_distrib, row, row] at h
    omega
  have s₂ : ∑ x ∈ univ.filter (fun x => ¬ p x), A i x = 0 := by
    have h := sum_filter_add_sum_filter_not univ p (A i)
    rw [s₁, row] at h
    omega
  rw [← sum_filter_add_sum_filter_not univ p (g i)]
  apply add_mem
  · apply signPairs _ (A i) _ _ (fun x _ => sign i x) s₁
    intro x hx y hy hix hiy
    have ho : A o x = - A o y := by
      rw [← show A i x = A o x from (mem_filter.mp hx).2,
        ← show A i y = A o y from (mem_filter.mp hy).2, hix, hiy, neg_neg]
    convert rootTransfer A sign col o i x y hix hiy ho using 1
    simp [g, hix, hiy, signRect]
    abel
  · apply signPairs _ (A i) _ _ (fun x _ => sign i x) s₂
    intro x hx y hy hix hiy
    have hx' : A i x ≠ A o x := (mem_filter.mp hx).2
    have hy' : A i y ≠ A o y := (mem_filter.mp hy).2
    have ho : A o x = - A o y := by
      have := sign o x
      have := sign o y
      omega
    convert rootTransfer A sign col o i x y hix hiy ho using 1
    simp [g, hix, hiy, signRect]
    abel

/-! Integral covers. A strip records passages through columns between two
specified rows. Pairing opposite passages yields actual alternating rectangles. -/

private def strip (i j : R) (b : C → ℤ) : R → C → ℤ :=
  fun u x => (if u = i then b x else 0) - (if u = j then b x else 0)

omit [Fintype R] in
private lemma strip_mem (A : R → C → ℤ) (i j : R) (b : C → ℤ)
    (sign : ∀ x, A i x = 1 ∨ A i x = -1)
    (ok : ∀ x, b x ≠ 0 → b x = A i x ∧ A j x = -A i x)
    (hz : ∑ x, b x = 0) :
    strip i j b ∈ AddSubmonoid.closure (alternatingRects A) := by
  let s := univ.filter fun x => b x ≠ 0
  let g := fun x => b x • (signCell i x - signCell j x)
  have total : ∑ x ∈ s, g x = strip i j b := by
    rw [show ∑ x ∈ s, g x = ∑ x, g x from sum_subset (filter_subset _ _) (by
      intro x _ hx
      simp [s] at hx
      simp [g, hx])]
    funext u x
    simp [g, signCell, strip, zsmul_eq_mul, mul_sub, sum_sub_distrib, ite_and, eq_comm]
  rw [← total]
  have nz : ∀ x ∈ s, b x ≠ 0 := fun _ hx => (mem_filter.mp hx).2
  apply signPairs _ b _ _ (fun x hx => by rw [(ok x (nz x hx)).1]; exact sign x)
  · rw [← hz]; apply sum_subset (filter_subset _ _); intro x _ hx; simpa [s] using hx
  intro x hx y hy hpx hmy
  obtain ⟨bi, bj⟩ := ok x (nz x hx)
  obtain ⟨ci, cj⟩ := ok y (nz y hy)
  apply AddSubmonoid.subset_closure
  refine ⟨i, j, x, y, by omega, by omega, by omega, by omega, ?_⟩
  simp [g, hpx, hmy, signRect]
  abel

private def flow (s : Finset R) (w : R → R → C → ℤ) : R → C → ℤ :=
  fun i x => if i ∈ s then ∑ j ∈ s, w i j x else 0

omit [Fintype R] [Fintype C] [DecidableEq C] in
private lemma flow_mem (K : AddSubmonoid (R → C → ℤ)) (w : R → R → C → ℤ)
    (anti : ∀ i j x, w i j x = -w j i x) (s : Finset R)
    (good : ∀ i ∈ s, ∀ j ∈ s, strip i j (w i j) ∈ K) : flow s w ∈ K := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show flow ∅ w = 0 by ext; simp [flow]]
    exact K.zero_mem
  | @insert i s hi ih =>
    have h : flow (insert i s) w = flow s w + ∑ j ∈ s, strip i j (w i j) := by
      funext u x
      by_cases hui : u = i
      · subst u
        have h0 : w i i x = 0 := by have := anti i i x; omega
        simp [flow, strip, hi, h0, sum_insert, sum_sub_distrib]
      by_cases hu : u ∈ s
      · simp [flow, strip, hui, hu, hi, sum_insert]
        have := anti u i x
        omega
      · simp [flow, strip, hui, hu]
    rw [h]
    exact K.add_mem (ih (fun a ha b hb => good a (mem_insert_of_mem ha) b
      (mem_insert_of_mem hb))) (K.sum_mem fun j hj =>
        good i (mem_insert_self ..) j (mem_insert_of_mem hj))

/- Assign one opposite row to each passage removed from row i.
At a fixed opposite row the removed signs still sum to zero. -/
omit [Fintype C] in
private lemma assignOpposite (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (col : ∀ x, ∑ i, A i x = 0)
    (i : R) (s : Finset C) (hz : ∑ x ∈ s, A i x = 0) :
    ∃ p : C → R, (∀ x ∈ s, A (p x) x = - A i x) ∧
      ∀ j, ∑ x ∈ s, (if p x = j then A i x else 0) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨z, hz'⟩
    · exact ⟨fun _ => i, by simp [h]⟩
    obtain ⟨x, hx, hp⟩ : ∃ x ∈ s, A i x = 1 := by
      rcases sign i z with h | h
      · exact ⟨z, hz', h⟩
      obtain ⟨x, hx, hn⟩ := opposite s (fun z => -A i z) (by simp [hz]) hz' (by simp [h])
      exact ⟨x, hx, (sign i x).resolve_right (by omega)⟩
    obtain ⟨y, hy, hn⟩ := opposite s (A i) hz hx (by omega)
    have hm := (sign i y).resolve_left (by omega)
    have hne : y ≠ x := by intro h; subst y; omega
    have hy' := mem_erase.mpr ⟨hne, hy⟩
    obtain ⟨j, _, hj⟩ := opposite univ (fun j => A j x - A j y)
      (by rw [sum_sub_distrib, col, col, sub_zero]) (mem_univ i) (by omega)
    have hjx := sign j x
    have hjy := sign j y
    obtain ⟨p, h₁, h₂⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset y _)
      (erase_ssubset hx)) (by rw [sum_erase_eq_sub hy', sum_erase_eq_sub hx]; omega)
    let f := fun a => if a = x ∨ a = y then j else p a
    refine ⟨f, ?_, ?_⟩
    · intro a ha
      by_cases h : a = x
      · subst a; simp [f]; omega
      by_cases h' : a = y
      · subst a; simp [f]; omega
      simpa [f, h, h'] using h₁ a (by simp [h, h', ha])
    · intro k
      rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy']
      have rest : ∑ a ∈ (s.erase x).erase y, (if f a = k then A i a else 0) = 0 := by
        apply Eq.trans _ (h₂ k)
        apply sum_congr rfl
        intro a ha
        simp only [mem_erase] at ha
        simp [f, ha.1, ha.2.1]
      rw [rest]
      by_cases h : j = k <;> simp [f, hp, hm, h]

omit [DecidableEq C] [DecidableEq R] in
private lemma row_splits (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (k : ℕ) (hc : Fintype.card R = 2 * (k+1)) :
    let b := fun i j x => if A i x = A j x then (0 : ℤ) else A i x
    (∀ i j, ∑ x, b i j x = 0) ∧ (∀ i x, ∑ j, b i j x = (↑k + 1 : ℤ) * A i x) := by
  intro b
  have hb (i j x) : 2 * b i j x = A i x - A j x := by
    have := sign i x
    have := sign j x
    simp only [b]
    split <;> omega
  constructor
  · intro i j
    have h : 2 * ∑ x, b i j x = 0 := by
      simp only [mul_sum, hb, sum_sub_distrib, row, sub_zero]
    omega
  · intro i x
    have h : 2 * ∑ j, b i j x = 2 * ((↑k + 1 : ℤ) * A i x) := by
      simp only [mul_sum, hb, sum_sub_distrib, col, sum_const, card_univ, hc, nsmul_eq_mul]
      push_cast
      ring
    omega

private lemma select_paths (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (o : R) :
    ∃ d : R → R → C → ℤ, (∀ i j, ∑ x, d i j x = 0) ∧
      (∀ i j x, d i j x ≠ 0 →
        d i j x = A i x ∧ A i x = A o x ∧ A j x = -A i x) ∧
      ∀ i x, ∑ j ∈ univ.erase o, d i j x = if A i x = A o x then A i x else 0 := by
  let s := fun i => univ.filter (fun x => A i x = A o x)
  have hz (i : R) : ∑ x ∈ s i, A i x = 0 := by
    have h : 2 * ∑ x ∈ s i, A i x = ∑ x, (A i x + A o x) := by
      unfold s
      rw [sum_filter, Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      have := sign i x
      have := sign o x
      split <;> omega
    rw [sum_add_distrib, row, row] at h
    omega
  choose p hp hsum using fun i => assignOpposite A sign col i (s i) (hz i)
  refine ⟨fun i j x => if x ∈ s i then if p i x = j then A i x else 0 else 0, ?_, ?_, ?_⟩
  · intro i j
    rw [← sum_filter]
    simpa using hsum i j
  · intro i j x h
    by_cases h₁ : x ∈ s i
    · by_cases h₂ : p i x = j
      · subst j
        exact ⟨by simp [h₁], (mem_filter.mp h₁).2, hp i x h₁⟩
      simp [h₂] at h
    simp [h₁] at h
  · intro i x
    by_cases h : x ∈ s i
    · have he : A i x = A o x := (mem_filter.mp h).2
      have hne : p i x ≠ o := by
        have hh := hp i x h
        have := sign i x
        intro hf
        rw [hf] at hh
        omega
      simp [h, he, hne]
    · have he : A i x ≠ A o x := by simpa [s] using h
      simp [h, he]

/-- A balanced orientation with 2(k+1) rows has nonnegative integral
alternating-rectangle covers at multiplicities k and k+1. -/
theorem consecutive_covers (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (k : ℕ) (hc : Fintype.card R = 2 * (k+1)) :
    k • A ∈ AddSubmonoid.closure (alternatingRects A) ∧
    (k+1) • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  let K := AddSubmonoid.closure (alternatingRects A)
  let b := fun i j x => if A i x = A j x then (0 : ℤ) else A i x
  have anti (i j x) : b i j x = -b j i x := by
    have := sign i x
    have := sign j x
    unfold b
    split_ifs <;> omega
  obtain ⟨hb, htot⟩ := row_splits A sign row col k hc
  change ∀ i j, ∑ x, b i j x = 0 at hb
  change ∀ i x, ∑ j, b i j x = (↑k + 1 : ℤ) * A i x at htot
  constructor
  case right =>
    have e : (k+1) • A = flow univ b := by
      funext i x
      simp [flow, htot]
    rw [e]
    apply flow_mem K b anti
    intro i _ j _
    apply strip_mem A i j (b i j) (sign i) _ (hb i j)
    intro x hx
    have := sign i x
    have := sign j x
    unfold b at hx ⊢
    split_ifs at hx ⊢ <;> omega
  have hn : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨o⟩ := hn
  let s := univ.erase o
  obtain ⟨d, dz, ds, dt⟩ := select_paths A sign row col o
  let w := fun i j x => b i j x - d i j x + d j i x
  have ha (i j x) : w i j x = -w j i x := by
    unfold w
    rw [anti i j x]
    ring
  have residual : flow s w ∈ K := by
    apply flow_mem K w ha
    intro i _ j _
    apply strip_mem A i j (w i j) (sign i)
    · intro x hx
      have := sign i x
      have := sign j x
      have := ds i j x
      have := ds j i x
      simp only [w, b] at hx ⊢
      split_ifs at hx ⊢ <;> omega
    · simp [w, sum_add_distrib, sum_sub_distrib, dz, hb]
  have moved : ∑ i ∈ s, ∑ j ∈ s, strip o j (d i j) ∈ K := by
    apply K.sum_mem
    intro i _
    apply K.sum_mem
    intro j _
    apply strip_mem A o j (d i j) (sign o) _ (dz i j)
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := ds i j x hx
    exact ⟨h₁.trans h₂, by rw [h₃,h₂]⟩
  have e : k • A = flow s w + ∑ i ∈ s, ∑ j ∈ s, strip o j (d i j) := by
    funext u x
    by_cases h : u = o
    · subst u
      have ho : o ∉ s := by simp [s]
      have eq : ∑ i ∈ s, ∑ j ∈ s, d i j x = (k : ℤ) * A o x := by
        have hsame (i : R) : ∑ j ∈ s, d i j x = A o x + b i o x := by
          rw [dt]
          have := sign i x
          have := sign o x
          unfold b
          split <;> omega
        have ht : ∑ i ∈ s, b o i x = (↑k + 1 : ℤ) * A o x := by
          rw [show s = univ.erase o from rfl, sum_erase_eq_sub (mem_univ o), htot]
          simp [b]
        simp_rw [hsame]
        rw [sum_add_distrib, sum_const]
        have hsum : ∑ i ∈ s, b i o x = -∑ i ∈ s, b o i x := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl (fun i _ => anti i o x)
        rw [hsum, ht]
        have hs : s.card = 2*k+1 := by simp [s, card_erase_of_mem, hc]; omega
        rw [hs, nsmul_eq_mul]
        push_cast
        ring
      simp [flow, strip, ho, sum_sub_distrib, eq]
    · have hu : u ∈ s := by simp [s, h]
      have ht : ∑ j ∈ s, b u j x = (↑k + 1 : ℤ) * A u x - b u o x := by
        rw [show s = univ.erase o from rfl, sum_erase_eq_sub (mem_univ o), htot]
      have hh : ∑ j ∈ s, d u j x = A u x - b u o x := by
        rw [dt]
        unfold b
        split <;> omega
      simp [flow, strip, hu, h, w, sum_sub_distrib, sum_add_distrib, ht, hh]
      ring
  rw [e]
  exact K.add_mem residual moved


/-- All sufficiently large integral multiplicities work, with no divisibility
condition. In particular, k = 0 or 1 admits multiplicity one. -/
theorem eventual_covers (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (k : ℕ) (hc : Fintype.card R = 2 * (k+1)) :
    ∀ t : ℕ, k * (k-1) ≤ t → t • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  intro t ht
  obtain ⟨hk, hs⟩ := consecutive_covers A sign row col k hc
  let K := AddSubmonoid.closure (alternatingRects A)
  by_cases h : k = 0
  · subst k
    simp only [zero_add, one_smul] at hs
    exact K.nsmul_mem hs t
  have hp : 0 < k := by omega
  have hr : t % k ≤ t / k := by
    have h₁ := Nat.mod_lt t hp
    have h₂ : k-1 ≤ t / k := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
    omega
  have hrep : (t/k - t%k) * k + t%k * (k+1) = t := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one,
      ← add_assoc, Nat.sub_add_cancel (Nat.mul_le_mul_right k hr)]
    rw [mul_comm, add_comm, Nat.mod_add_div]
  have ha := K.add_mem (K.nsmul_mem hk (t/k - t%k)) (K.nsmul_mem hs (t%k))
  rwa [← mul_smul, ← mul_smul, ← add_smul, hrep] at ha

/-- If every normalized row profile is balanced at the distinguished column,
pair opposite rows in each profile and then pair opposite entries in each row. -/
theorem profile_partition (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (a : C)
    (bal : ∀ p : C → ℤ, ∑ i ∈ univ.filter (fun i => (fun x => A i a * A i x) = p),
      A i a = 0) :
    A ∈ AddSubmonoid.closure (alternatingRects A) := by
  let f := fun (i : R) (x : C) => A i a * A i x
  let g := fun (i u : R) (x : C) => if u = i then A i x else 0
  have total : ∑ p ∈ univ.image f, ∑ i ∈ univ.filter (fun i => f i = p), g i = A := by
    rw [sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem f)]
    funext u x
    simp [g]
  conv => rhs; rw [← total]
  apply AddSubmonoid.sum_mem
  intro p _
  apply signPairs _ (fun i => A i a) g _ (fun i _ => sign i a) (bal p)
  intro i hi j hj hi' hj'
  have eq : f i = f j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have neg (x : C) : A j x = -A i x := by
    have h := congrFun eq x
    simp [f, hi', hj'] at h
    omega
  have hstrip : g i + g j = strip i j (A i) := by
    funext u x
    by_cases h : u = j <;> simp [g, strip, neg, sub_eq_add_neg, h]
  rw [hstrip]
  exact strip_mem A i j (A i) (sign i) (fun x _ => ⟨rfl, neg x⟩) (row i)

end BipartiteFeedback
