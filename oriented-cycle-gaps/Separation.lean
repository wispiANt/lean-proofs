module

public import Cut
public import Transfer

@[expose] public section

/-! Deterministic simultaneous separation of parallel and opposite arcs.
Use the evaluation table of all words of length n over a finite alphabet.
Different columns have independent entries under uniform row sampling. -/
namespace YK3.Separation
open Finset Transfer
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
variable {δ : ℝ}

private lemma independent (i j : I) (hij : i ≠ j) (a b : A → ℝ) :
    avg (fun s : I → A => a (s i) * b (s j)) = avg a * avg b := by
  rw [pair i j hij (fun z : A × A => a z.1 * b z.2)]
  unfold avg
  rw [← univ_product_univ, sum_product, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  simp only [← mul_sum, ← sum_mul]

/-- Diagonal terms cost at most one each, and every off-diagonal
correlation is at most δ² by independence. -/
private lemma variance (d : I → A → ℝ) (hd : ∀ i a, |d i a| ≤ 1)
    (hm : ∀ i, |avg (d i)| ≤ δ) (hn : 1 ≤ Fintype.card I * δ^2) :
    avg (fun s : I → A => (∑ i, d i (s i))^2) ≤ 2 * (Fintype.card I * δ)^2 := by
  have corr (i j : I) :
      avg (fun s : I → A => d i (s i) * d j (s j)) ≤
      (if i = j then 1 else 0) + δ^2 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply avg_le
      intro s
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hd i _)).trans
          ((hd i _).trans (le_add_of_nonneg_right (sq_nonneg _))))
    rw [ite_eq_right h, zero_add, independent i j h, pow_two]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (hm i) (hm j) (abs_nonneg _) ((abs_nonneg _).trans (hm i))
  simp only [pow_two, sum_mul, mul_sum, avg_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => corr j i) ?_
  simp [sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

private lemma table [Nonempty I] (d : A → ℝ) (hd : ∀ a, |d a| ≤ 1)
    (hm : |avg d| ≤ δ) (hδ : 0 < δ) (hn : 1 ≤ Fintype.card I * δ^2) :
    Cut.Bound (fun z : (I → A) × I => d (z.1 z.2)) (2*δ) := by
  intro P Q
  let g (i : I) (a : A) := if Q i then d a else 0
  have hg (i a) : |g i a| ≤ 1 := by
    by_cases h : Q i <;> simp [g, h, hd]
  have hav (i) : |avg (g i)| ≤ δ := by
    by_cases h : Q i <;> simp [g, h, hm, avg_const, hδ.le]
  let X (s : I → A) := ∑ i, g i (s i)
  let r := Fintype.card I * δ
  have hr : 0 < r := by unfold r; positivity
  have var : (∑ s, X s ^ 2) ≤ 2*r^2*Fintype.card (I → A) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (I → A))).mp (variance g hg hav hn)
  have eq : Cut.rect (fun z : (I → A) × I => d (z.1 z.2)) P Q =
      ∑ s, if P s then X s else 0 := by
    rw [Cut.rect, ← univ_product_univ, sum_product]
    apply sum_congr rfl
    intro s _
    by_cases h : P s <;> simp [h,X,g]
  rw [eq, Fintype.card_prod, Nat.cast_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  have H (s : I → A) : 2*r*|if P s then X s else 0| ≤ X s^2 + r^2 := by
    by_cases h : P s
    · rw [ite_eq_left h]
      have aux := sq_nonneg (|X s| - r)
      rw [sub_sq, sq_abs] at aux
      linarith
    rw [ite_eq_right h, abs_zero, mul_zero]
    positivity
  rw [mul_sum]
  refine (sum_le_sum fun s _ => H s).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold r at *
  linarith only [var, mul_nonneg (sq_nonneg ((Fintype.card I : ℝ) * δ))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (I → A)))]

section Matrices
variable {X Y : Type} [Fintype X] [Fintype Y] {d : X × Y → ℝ}

/-- Repeat the rows and columns to obtain a square matrix. Fixing the
two extra indices gives a rectangle of the original matrix. -/
private lemma square (h : Cut.Bound d δ) :
    Cut.Bound (fun z : (X × Y) × (X × Y) => d (z.1.1, z.2.2)) δ := by
  intro P Q
  let e : ((Y × X) × (X × Y)) ≃ ((X × Y) × (X × Y)) :=
    ⟨fun z => ((z.2.1, z.1.1), (z.1.2, z.2.2)),
     fun z => ((z.1.2, z.2.1), (z.1.1, z.2.2)), fun _ => rfl, fun _ => rfl⟩
  let f (z : (X × Y) × (X × Y)) :=
    if P z.1 ∧ Q z.2 then d (z.1.1, z.2.2) else 0
  change |∑ z, f z| ≤ _
  rw [← Equiv.sum_comp e f, ← univ_product_univ, sum_product]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have H (z : Y × X) : |∑ p, f (e (z,p))| ≤ δ * Fintype.card (X × Y) :=
    h (fun x => P (x,z.1)) (fun y => Q (z.2,y))
  refine (sum_le_sum fun z _ => H z).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  linarith

private lemma normalize (c : X × Y → Prop) [DecidablePred c] {q ρ : ℝ} (hq : 0 < q)
    (h : Cut.Bound (fun z => (if c z then 1 else 0) - q) δ)
    (hδ : δ ≤ ρ * q) :
    Cut.Bound (fun z => (if c z then 1 / q else 0) - 1) ρ := by
  intro P Q
  apply le_of_mul_le_mul_right _ hq
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
  have eq : Cut.rect (fun z => (if c z then 1 / q else 0) - 1) P Q * q =
      Cut.rect (fun z => (if c z then 1 else 0) - q) P Q := by
    rw [Cut.rect, sum_mul, Cut.rect]
    apply sum_congr rfl
    intro z _
    split
    · split <;> simp [sub_mul, inv_mul_cancel₀ hq.ne']
    simp
  rw [eq]
  refine (h P Q).trans ?_
  rw [mul_right_comm ρ]
  exact mul_le_mul_of_nonneg_right hδ (by positivity)

end Matrices

variable {E : Type} [Fintype E] [DecidableEq E]

private lemma integer_part (u : ℝ) (hu : 0 ≤ u) :
    ∃ r : ℕ, r ≤ u ∧ u < r + (1:ℝ) := by
  have h := Cut.largeNat u
  let n := Nat.find h
  have h0 : u < (n:ℝ) := Nat.find_spec h
  have hn : 0 < n := by exact_mod_cast hu.trans_lt h0
  refine ⟨n - 1, le_of_not_gt (Nat.find_min h (show n-1 < n by omega)), ?_⟩
  rwa [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

private lemma slots (r : E → ℕ) {m : ℕ} (hr : ∑ e, r e ≤ m) :
    ∃ c : Fin m → Option E, ∀ e : E,
      (∑ a, if c a = some e then (1:ℝ) else 0) = r e := by
  let S := univ.sigma (fun e => (univ : Finset (Fin (r e))))
  let : Fintype (Σ e, Fin (r e)) := ⟨S,fun p => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩⟩
  have hc : Fintype.card (Σ e, Fin (r e)) = ∑ e, r e := by
    change S.card = _
    simp [S,card_sigma]
  obtain ⟨f⟩ : Nonempty ((Σ e, Fin (r e)) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [hc, Fintype.card_fin] using hr)
  let c (a : Fin m) : Option E :=
    if h : ∃ p, f p = a then some h.choose.1 else none
  have he (p) : c (f p) = some p.1 := by
    have h : ∃ i, f i = f p := ⟨p, rfl⟩
    simp only [c, dite_eq_left h, f.injective h.choose_spec]
  refine ⟨c, fun e => ?_⟩
  let g (i : Fin (r e)) := f ⟨e,i⟩
  have same : univ.filter (fun a => c a = some e) = univ.image g := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro ha
      by_cases h : ∃ p, f p = a
      · obtain ⟨⟨d,i⟩, rfl⟩ := h
        rw [he] at ha
        cases Option.some.inj ha
        exact ⟨i,rfl⟩
      simp only [c, dite_eq_right h] at ha
      contradiction
    · rintro ⟨i,rfl⟩
      exact he ⟨e,i⟩
  have inj : Function.Injective g := by
    intro i j hij
    exact eq_of_heq (Sigma.mk.inj (f.injective hij)).2
  rw [← sum_filter,same,sum_image inj.injOn]
  simp

/-- Assign exactly ⌊m q(e)⌋ alphabet letters to color e. -/
private lemma round (q : E → ℝ) (hq : ∀ e, 0 < q e) (hs : ∑ e, q e ≤ 1)
    (hδ : 0 < δ) :
    ∃ (m : ℕ) (_ : Nonempty (Fin m)) (c : Fin m → Option E), ∀ e,
      |avg (fun a => (if c a = some e then 1 else 0) - q e)| ≤ δ := by
  obtain ⟨m, hm⟩ := Cut.largeNat (1/δ)
  have hpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hδ] at hm
  choose r hr hr' using fun e => integer_part (m*q e) (mul_pos hpos (hq e)).le
  have hsum : (∑ e, (r e : ℝ)) ≤ m := by
    refine (sum_le_sum fun e _ => hr e).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right hpos.le hs
  obtain ⟨c, hc⟩ := slots r (m := m) (by exact_mod_cast hsum)
  refine ⟨m, ⟨⟨0,by exact_mod_cast hpos⟩⟩, c, fun e => ?_⟩
  rw [avg, sum_sub_distrib, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  apply abs_le.mpr
  constructor <;> linarith only [hr e, hr' e, hm]

omit [DecidableEq E] in
private lemma tolerance (q : E → ℝ) (hq : ∀ e, 0 < q e) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, 2*δ ≤ ρ*q e := by
  let M := 1 + ∑ e, 1/q e
  have hm : 0 < M := by
    have h0 : 0 ≤ ∑ e, 1/q e := sum_nonneg fun e _ => (div_pos one_pos (hq e)).le
    unfold M
    positivity
  refine ⟨ρ/(2*M), by positivity, fun e => ?_⟩
  have h : 1/q e ≤ M := by
    unfold M
    refine (single_le_sum (f := fun i => 1/q i) (fun i _ => (div_pos one_pos (hq i)).le)
      (mem_univ e)).trans ?_
    linarith
  rw [div_le_iff₀ (hq e)] at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hρ.le]

/-- Every color has the requested normalized cut accuracy. At most one color
is present on each ordered pair. Unallocated letters have color none. -/
theorem exists_coloring (q : E → ℝ) (hq : ∀ e, 0 < q e) (hs : ∑ e, q e ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (c : T × T → Option E),
      ∀ e, Cut.Bound (fun z => (if c z = some e then 1 / q e else 0) - 1) ρ := by
  obtain ⟨δ, hδ, ht⟩ := tolerance q hq hρ
  obtain ⟨m, hm, c, hc⟩ := round q hq hs hδ
  obtain ⟨n, hn⟩ := Cut.largeNat (1/δ^2)
  have hpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hN : 1 ≤ Fintype.card (Fin n) * δ^2 := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  let : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast hpos⟩⟩
  let T := (Fin n → Fin m) × Fin n
  let col (z : T × T) := c (z.1.1 z.2.2)
  refine ⟨T, inferInstance, inferInstance, col, fun e => ?_⟩
  have h1 : q e ≤ 1 :=
    (single_le_sum (f := q) (fun i _ => (hq i).le) (mem_univ e)).trans hs
  let d (a : Fin m) := (if c a = some e then 1 else 0) - q e
  have hd (a : Fin m) : |d a| ≤ 1 := by
    unfold d
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [hq e, h1]
  have H := square (table d hd (hc e) hδ hN)
  exact normalize (fun z => col z = some e) (hq e) H (ht e)

end
end YK3.Separation

namespace YK3.Cut
open Finset
open scoped Classical

theorem Bound.transpose {X Y : Type} [Fintype X] [Fintype Y] {d : X × Y → ℝ}
    {δ : ℝ} (h : Bound d δ) : Bound (fun z : Y × X => d (z.2,z.1)) δ := by
  intro P Q
  have he : rect (fun z : Y × X => d (z.2,z.1)) P Q = rect d Q P := by
    unfold rect
    rw [← Equiv.sum_comp (Equiv.prodComm X Y)]
    apply sum_congr rfl
    intro z _
    simp [and_comm]
  rw [he, Fintype.card_congr (Equiv.prodComm Y X)]
  exact h Q P
end YK3.Cut
