module

public import Mathlib

public section

/-!
# Fractional triangle decompositions of tournaments: proof development

The dual bound (`dual_bound`): if real weights `Y` on pairs give every transitive triple sum
at least `lam ≥ 0` and every triple sum at least `0`, then the pairs inside any `k`-set with
`k ≥ 3` carry total at least `lam * k(k-3)/6`. The proof removes a lightest triple and
inducts on `k`, with bases `k = 3, 4, 5`. LP duality for the equality-constrained primal is
proved by Hahn-Banach separation (`frac_decomposition`).
-/

namespace FracDec

open Finset

variable {n : ℕ}

/-- The vertex set `s` spans a transitive triple: `s = {a, b, c}` with `a → b`, `b → c`,
`a → c`. -/
@[expose] def IsTT (adj : Fin n → Fin n → Prop) (s : Finset (Fin n)) : Prop :=
  ∃ a b c, s = {a, b, c} ∧ adj a b ∧ adj b c ∧ adj a c

/-- The triangle on `u v z` is cyclic. -/
def cyc (adj : Fin n → Fin n → Prop) (u v z : Fin n) : Prop :=
  (adj u v ∧ adj v z ∧ adj z u) ∨ (adj v u ∧ adj z v ∧ adj u z)

/-- Twice the weight of the pairs inside `s` (ordered off-diagonal sum). -/
def Q (x : Fin n → Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ u ∈ s, ∑ v ∈ s, if u = v then 0 else x u v

/-- The standing hypotheses of the dual bound: a tournament and symmetric pair weights `Y`
with every transitive triple sum at least `lam ≥ 0` and every triple sum at least `0`. -/
structure Dual (adj : Fin n → Fin n → Prop) (Y : Fin n → Fin n → ℝ) (lam : ℝ) : Prop where
  asymm : ∀ u v, adj u v → ¬ adj v u
  total : ∀ u v, u ≠ v → adj u v ∨ adj v u
  symm : ∀ u v, Y u v = Y v u
  lam_nn : 0 ≤ lam
  tt : ∀ a b c, adj a b → adj b c → adj a c → lam ≤ Y a b + Y b c + Y a c
  nn : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 0 ≤ Y a b + Y b c + Y a c

lemma tri_ge {adj : Fin n → Fin n → Prop} {Y : Fin n → Fin n → ℝ} {lam : ℝ}
    (G : Dual adj Y lam) {u v z : Fin n} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (h : ¬ cyc adj u v z) : lam ≤ Y u v + Y v z + Y u z := by
  have s1 := G.symm u v
  have s2 := G.symm v z
  have s3 := G.symm u z
  unfold cyc at h
  rcases G.total u v huv with h1 | h1 <;> rcases G.total v z hvz with h2 | h2 <;>
    rcases G.total u z huz with h3 | h3
  · exact G.tt u v z h1 h2 h3
  · exact absurd (Or.inl ⟨h1, h2, h3⟩) h
  · have := G.tt u z v h3 h2 h1; linarith
  · have := G.tt z u v h3 h1 h2; linarith
  · have := G.tt v u z h1 h3 h2; linarith
  · have := G.tt v z u h2 h3 h1; linarith
  · exact absurd (Or.inr ⟨h1, h2, h3⟩) h
  · have := G.tt z v u h2 h1 h3; linarith

/-- In a 4-vertex tournament containing the cyclic triangle `a b c`, no two of the other
three triangles are cyclic. -/
lemma four {adj : Fin n → Fin n → Prop} (asymm : ∀ u v, adj u v → ¬ adj v u)
    (w a b c : Fin n) (h : cyc adj a b c) :
    (cyc adj w a b → cyc adj w b c → False) ∧ (cyc adj w a b → cyc adj w a c → False) ∧
      (cyc adj w b c → cyc adj w a c → False) := by
  unfold cyc at *
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    rintro (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) (⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩) <;>
    solve_by_elim [asymm]

/-- If `v w a` and `v w b` are both cyclic, then `a` and `b` lie on the same side of `v`. -/
lemma five {adj : Fin n → Fin n → Prop} (asymm : ∀ u v, adj u v → ¬ adj v u)
    (v w a b : Fin n) : cyc adj v w a → cyc adj v w b → ¬ cyc adj v a b := by
  unfold cyc
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩)
    (⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩) <;> solve_by_elim [asymm]

/-- If `v w a` and `v w b` are both cyclic, then `a` and `b` lie on the same side of `w`. -/
lemma five' {adj : Fin n → Fin n → Prop} (asymm : ∀ u v, adj u v → ¬ adj v u)
    (v w a b : Fin n) : cyc adj v w a → cyc adj v w b → ¬ cyc adj w a b := by
  unfold cyc
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩)
    (⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩) <;> solve_by_elim [asymm]

lemma Q_union {x : Fin n → Fin n → ℝ} (hs : ∀ u v, x u v = x v u) {A B : Finset (Fin n)}
    (h : Disjoint A B) :
    Q x (A ∪ B) = Q x A + Q x B + 2 * ∑ a ∈ A, ∑ b ∈ B, (if a = b then 0 else x a b) := by
  unfold Q
  simp only [sum_union h, sum_add_distrib]
  have : ∑ u ∈ B, ∑ v ∈ A, (if u = v then 0 else x u v) =
      ∑ a ∈ A, ∑ b ∈ B, (if a = b then 0 else x a b) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg (Ne.symm hab), if_neg hab, hs]
  linarith

lemma Q3 {x : Fin n → Fin n → ℝ} (hs : ∀ u v, x u v = x v u) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Q x {a, b, c} = 2 * (x a b + x b c + x a c) := by
  have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  simp only [Q, sum_insert h1, sum_insert h2, sum_singleton, if_neg hab, if_neg hac,
    if_neg hbc, if_neg (Ne.symm hab), if_neg (Ne.symm hac), if_neg (Ne.symm hbc),
    if_true]
  rw [hs b a, hs c a, hs c b]
  ring

lemma sum3 {x : Fin n → Fin n → ℝ} {w a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    ∑ v ∈ ({a, b, c} : Finset (Fin n)), (if w = v then 0 else x w v) =
      x w a + x w b + x w c := by
  have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
  simp only [sum_insert h1, sum_insert h2, sum_singleton, if_neg hwa, if_neg hwb, if_neg hwc]
  ring

/-- **Dual bound.** Under `Dual adj Y lam`, the pairs inside any set `s` of `k ≥ 3` vertices
carry total at least `lam * k(k-3)/6` (stated for `Q = 2 * total`). -/
theorem dual_bound {adj : Fin n → Fin n → Prop} {Y : Fin n → Fin n → ℝ} {lam : ℝ}
    (G : Dual adj Y lam) (s : Finset (Fin n)) (hs : 3 ≤ s.card) :
    lam * ((s.card : ℝ) * ((s.card : ℝ) - 3) / 3) ≤ Q Y s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨S, hSmem, hSmin⟩ :=
    exists_min_image (s.powersetCard 3) (Q Y) (powersetCard_nonempty.mpr hs)
  rw [mem_powersetCard] at hSmem
  obtain ⟨hSs, hS3⟩ := hSmem
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS3
  have ha : a ∈ s := hSs (by simp)
  have hb : b ∈ s := hSs (by simp)
  have hc : c ∈ s := hSs (by simp)
  have hQS : Q Y {a, b, c} = 2 * (Y a b + Y b c + Y a c) := Q3 G.symm hab hac hbc
  have hm0 : 0 ≤ Y a b + Y b c + Y a c := G.nn a b c hab hac hbc
  have hlam := G.lam_nn
  -- the removed triple is a lightest triple of `s`
  have hmin : ∀ x y z, x ∈ s → y ∈ s → z ∈ s → x ≠ y → x ≠ z → y ≠ z →
      Y a b + Y b c + Y a c ≤ Y x y + Y y z + Y x z := by
    intro x y z hx hy hz hxy hxz hyz
    have h := hSmin {x, y, z} (mem_powersetCard.mpr
      ⟨by simp [insert_subset_iff, hx, hy, hz], card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩)
    rw [Q3 G.symm hxy hxz hyz, hQS] at h
    linarith
  have hout : ∀ w ∈ s \ {a, b, c}, w ∈ s ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    intro w hw
    rw [mem_sdiff] at hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  -- every other vertex sends total at least `lam` to the removed triple
  have hkey : ∀ w ∈ s \ {a, b, c}, lam ≤ Y w a + Y w b + Y w c := by
    intro w hw
    obtain ⟨hws, hwa, hwb, hwc⟩ := hout w hw
    have m1 := hmin w a b hws ha hb hwa hwb hab
    have m2 := hmin w b c hws hb hc hwb hwc hbc
    have m3 := hmin w a c hws ha hc hwa hwc hac
    rcases le_or_gt lam (Y a b + Y b c + Y a c) with hml | hml
    · linarith
    · have c0 : cyc adj a b c := by
        by_contra h
        have := tri_ge G hab hac hbc h
        linarith
      have F := four G.asymm w a b c c0
      have t1 := tri_ge G hwa hwb hab
      have t2 := tri_ge G hwb hwc hbc
      have t3 := tri_ge G hwa hwc hac
      by_cases c1 : cyc adj w a b <;> by_cases c2 : cyc adj w b c <;>
        by_cases c3 : cyc adj w a c
      all_goals first
        | exact (F.1 c1 c2).elim
        | exact (F.2.1 c1 c3).elim
        | exact (F.2.2 c2 c3).elim
        | (have := t1 c1; have := t2 c2; linarith)
        | (have := t1 c1; have := t3 c3; linarith)
        | (have := t2 c2; have := t3 c3; linarith)
  have hRs : s \ {a, b, c} ⊂ s := sdiff_ssubset hSs (by simp)
  have hk : s.card = (s \ {a, b, c}).card + 3 := by
    have := card_sdiff_add_card_eq_card hSs
    rw [hS3] at this
    omega
  have hQ := Q_union G.symm (sdiff_disjoint : Disjoint (s \ {a, b, c}) {a, b, c})
  rw [sdiff_union_of_subset hSs] at hQ
  have hcross : ∑ x ∈ s \ {a, b, c}, ∑ y ∈ ({a, b, c} : Finset (Fin n)),
      (if x = y then 0 else Y x y) = ∑ x ∈ s \ {a, b, c}, (Y x a + Y x b + Y x c) := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨-, hxa, hxb, hxc⟩ := hout x hx
    exact sum3 hab hac hbc hxa hxb hxc
  rw [hcross, hQS] at hQ
  have hcr : ((s \ {a, b, c}).card : ℝ) * lam ≤ ∑ x ∈ s \ {a, b, c}, (Y x a + Y x b + Y x c) := by
    have := card_nsmul_le_sum (s \ {a, b, c}) _ lam hkey
    rwa [nsmul_eq_mul] at this
  rw [hQ, hk]
  push_cast
  rcases (show (s \ {a, b, c}).card = 0 ∨ (s \ {a, b, c}).card = 1 ∨
      (s \ {a, b, c}).card = 2 ∨ 3 ≤ (s \ {a, b, c}).card by omega) with h0 | h1 | h2 | h3
  · have hQR : Q Y (s \ {a, b, c}) = 0 := by rw [card_eq_zero.mp h0]; simp [Q]
    rw [h0] at hcr ⊢
    rw [hQR]
    push_cast at hcr ⊢
    nlinarith
  · obtain ⟨v, hv⟩ := card_eq_one.mp h1
    have hQR : Q Y (s \ {a, b, c}) = 0 := by rw [hv]; simp [Q]
    rw [h1] at hcr ⊢
    rw [hQR]
    push_cast at hcr ⊢
    nlinarith
  · obtain ⟨v, w, hvw, hRe⟩ := card_eq_two.mp h2
    have hv : v ∈ s \ {a, b, c} := by rw [hRe]; simp
    have hw : w ∈ s \ {a, b, c} := by rw [hRe]; simp
    obtain ⟨hvs, hva, hvb, hvc⟩ := hout v hv
    obtain ⟨hws, hwa, hwb, hwc⟩ := hout w hw
    have hQR : Q Y (s \ {a, b, c}) = 2 * Y v w := by
      rw [hRe]
      simp [Q, sum_pair hvw, hvw, Ne.symm hvw]
      linarith [G.symm w v]
    have hX : ∑ x ∈ s \ {a, b, c}, (Y x a + Y x b + Y x c) =
        (Y v a + Y v b + Y v c) + (Y w a + Y w b + Y w c) := by
      rw [hRe, sum_pair hvw]
    have dv := hkey v hv
    have dw := hkey w hw
    have n1 := hmin v w a hvs hws ha hvw hva hwa
    have n2 := hmin v w b hvs hws hb hvw hvb hwb
    have n3 := hmin v w c hvs hws hc hvw hvc hwc
    rw [hQR, hX, h2]
    push_cast
    rcases le_or_gt lam (Y a b + Y b c + Y a c) with hml | hml
    · linarith
    · by_cases e1 : cyc adj v w a
      · by_cases e2 : cyc adj v w b
        · by_cases e3 : cyc adj v w c
          · have p1 := tri_ge G hva hvb hab (five G.asymm v w a b e1 e2)
            have p2 := tri_ge G hvb hvc hbc (five G.asymm v w b c e2 e3)
            have p3 := tri_ge G hva hvc hac (five G.asymm v w a c e1 e3)
            have q1 := tri_ge G hwa hwb hab (five' G.asymm v w a b e1 e2)
            have q2 := tri_ge G hwb hwc hbc (five' G.asymm v w b c e2 e3)
            have q3 := tri_ge G hwa hwc hac (five' G.asymm v w a c e1 e3)
            linarith
          · have := tri_ge G hvw hvc hwc e3
            linarith
        · have := tri_ge G hvw hvb hwb e2
          linarith
      · have := tri_ge G hvw hva hwa e1
        linarith
  · have IH := ih _ hRs h3
    nlinarith

/-! ## LP duality -/

/-- Indicator that `p = (u, v)` has `u < v` with both ends in `s`. -/
def inc (s : Finset (Fin n)) (p : Fin n × Fin n) : ℝ :=
  if p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s then 1 else 0

/-- The symmetric pair weight read from `y` on pairs `(u, v)` with `u < v`. -/
def sy (y : Fin n × Fin n → ℝ) (u v : Fin n) : ℝ := if u < v then y (u, v) else y (v, u)

lemma sy_symm (y : Fin n × Fin n → ℝ) (u v : Fin n) : sy y u v = sy y v u := by
  unfold sy
  rcases lt_trichotomy u v with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; rfl
  · simp [h, not_lt.mpr h.le]

lemma Q_sy (y : Fin n × Fin n → ℝ) (s : Finset (Fin n)) :
    Q (sy y) s = 2 * ∑ p, inc s p * y p := by
  have h1 : ∀ u v : Fin n, (if u = v then 0 else sy y u v) =
      (if u < v then y (u, v) else 0) + (if v < u then y (v, u) else 0) := by
    intro u v
    unfold sy
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have h2 : ∑ u ∈ s, ∑ v ∈ s, (if v < u then y (v, u) else 0) =
      ∑ u ∈ s, ∑ v ∈ s, (if u < v then y (u, v) else 0) := Finset.sum_comm
  have h3 : ∑ p, inc s p * y p = ∑ u ∈ s, ∑ v ∈ s, (if u < v then y (u, v) else 0) := by
    rw [Fintype.sum_prod_type, ← sum_subset (subset_univ s)]
    · refine sum_congr rfl fun u hu => ?_
      rw [← sum_subset (subset_univ s)]
      · refine sum_congr rfl fun v hv => ?_
        by_cases h : u < v <;> simp [inc, hu, hv, h]
      · intro v _ hv
        simp [inc, hv]
    · intro u _ hu
      refine sum_eq_zero fun v _ => ?_
      simp [inc, hu]
  simp only [Q, h1, sum_add_distrib, h2, h3]
  ring

lemma dual_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ ((ι → ℝ) × ℝ)) (z : ι → ℝ) (c : ℝ) :
    f (z, c) = ∑ p, z p * f (Pi.single p 1, 0) + c * f (0, 1) := by
  have e : ((z, c) : (ι → ℝ) × ℝ) =
      ∑ p, z p • ((Pi.single p 1 : ι → ℝ), (0 : ℝ)) + c • ((0 : ι → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext q
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [e, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Primal variables: weights on vertex sets, objective slack. -/
abbrev WSp (n : ℕ) := (Finset (Fin n) → ℝ) × ℝ

/-- Image space: pair loads and objective value. -/
abbrev VSp (n : ℕ) := (Fin n × Fin n → ℝ) × ℝ

open Classical in
/-- **Fractional decomposition bound.** Every tournament on `n ≥ 3` vertices has a fractional
triangle decomposition whose transitive 3-sets carry total weight at least `n(n-3)/6`. -/
theorem frac_decomposition (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧ (∀ s, s.card ≠ 3 → w s = 0) ∧
      (∀ u v, u ≠ v → ∑ s ∈ Finset.univ.filter (fun s => u ∈ s ∧ v ∈ s), w s = 1) ∧
      (n : ℝ) * (n - 3) / 6 ≤ ∑ s ∈ Finset.univ.filter (fun s => IsTT adj s), w s := by
  set f0 : ℝ := (n : ℝ) * (n - 3) / 6 with hf0
  have asymm : ∀ u v, adj u v → ¬ adj v u := by
    intro u v h h'
    by_cases e : u = v
    · subst e; exact hirr _ h
    · exact (htour u v e).mp h h'
  have total : ∀ u v, u ≠ v → adj u v ∨ adj v u := by
    intro u v e
    by_cases h : adj v u
    · exact Or.inr h
    · exact Or.inl ((htour u v e).mpr h)
  set R : ℝ := (n : ℝ) ^ 2 + 1 with hR
  have hRpos : 0 < R := by positivity
  let c3 : Finset (Fin n) → ℝ := fun s => if s.card = 3 then 1 else 0
  let tt : Finset (Fin n) → ℝ := fun s => if IsTT adj s then 1 else 0
  let g : WSp n → VSp n := fun w =>
    (fun p => ∑ s, w.1 s * (c3 s * inc s p), ∑ s, w.1 s * (c3 s * tt s) - w.2)
  have glin : IsLinearMap ℝ g := by
    constructor
    · intro a b
      refine Prod.ext ?_ ?_
      · funext p
        simp [g, add_mul, sum_add_distrib]
      · simp [g, add_mul, sum_add_distrib]
        ring
    · intro r a
      refine Prod.ext ?_ ?_
      · funext p
        simp only [g, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
      · simp only [g, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
          mul_sub, mul_sum]
  let gL : WSp n →ₗ[ℝ] VSp n := IsLinearMap.mk' g glin
  have gcont : Continuous g := gL.continuous_of_finiteDimensional
  let top : WSp n := (fun _ => R, R)
  let D : Set (WSp n) := Set.Icc 0 top
  let K : Set (VSp n) := g '' D
  have Kconv : Convex ℝ K := (convex_Icc (0 : WSp n) top).is_linear_image glin
  have Kcpt : IsCompact K := (isCompact_Icc (a := (0 : WSp n)) (b := top)).image gcont
  let target : VSp n := (fun p => if p.1 < p.2 then 1 else 0, f0)
  by_cases hmem : target ∈ K
  · obtain ⟨w, ⟨hw0, -⟩, hgw⟩ := hmem
    have hphi : ∀ s, 0 ≤ w.1 s := fun s => hw0.1 s
    have hr : 0 ≤ w.2 := hw0.2
    have e1 : ∀ p, ∑ s, w.1 s * (c3 s * inc s p) = if p.1 < p.2 then 1 else 0 :=
      fun p => congrFun (congrArg Prod.fst hgw) p
    have e2 : ∑ s, w.1 s * (c3 s * tt s) - w.2 = f0 := congrArg Prod.snd hgw
    refine ⟨fun s => w.1 s * c3 s, fun s => mul_nonneg (hphi s) (by
      simp only [c3]; split_ifs <;> norm_num), fun s hs => by simp [c3, hs],
      fun u v huv => ?_, ?_⟩
    · rw [sum_filter]
      have load : ∀ a b : Fin n, a < b → ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
          ∑ s, (if u ∈ s ∧ v ∈ s then w.1 s * c3 s else 0) = 1 := by
        intro a b hab hor
        have h := e1 (a, b)
        dsimp only at h
        rw [if_pos hab] at h
        rw [← h]
        refine sum_congr rfl fun s _ => ?_
        have hiff : (u ∈ s ∧ v ∈ s) ↔ (a < b ∧ a ∈ s ∧ b ∈ s) := by
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
          · exact ⟨fun h => ⟨hab, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
        by_cases hs : u ∈ s ∧ v ∈ s
        · rw [if_pos hs]
          have : inc s (a, b) = 1 := if_pos (hiff.mp hs)
          rw [this, mul_one]
        · rw [if_neg hs]
          have : inc s (a, b) = 0 := if_neg (fun h' => hs (hiff.mpr h'))
          rw [this, mul_zero, mul_zero]
      rcases lt_or_gt_of_ne huv with h | h
      · exact load u v h (Or.inl ⟨rfl, rfl⟩)
      · exact load v u h (Or.inr ⟨rfl, rfl⟩)
    · rw [sum_filter]
      have : ∑ s, (if IsTT adj s then w.1 s * c3 s else 0) = ∑ s, w.1 s * (c3 s * tt s) := by
        refine sum_congr rfl fun s _ => ?_
        by_cases h : IsTT adj s <;> simp [tt, h]
      rw [this]
      linarith
  · exfalso
    obtain ⟨f, κ, hft, hK⟩ := geometric_hahn_banach_point_closed Kconv Kcpt.isClosed hmem
    let y : Fin n × Fin n → ℝ := fun p => f (Pi.single p 1, 0)
    let μ : ℝ := f (0, 1)
    have hev : ∀ z c', f (z, c') = ∑ p, z p * y p + c' * μ := fun z c' => dual_eval f z c'
    have inK : ∀ w ∈ D, κ < f (g w) := fun w hw => hK _ ⟨w, hw, rfl⟩
    have topnn : (0 : WSp n) ≤ top := ⟨fun _ => hRpos.le, hRpos.le⟩
    have hκ : κ < 0 := by
      have h := inK 0 ⟨le_rfl, topnn⟩
      have h0 : g 0 = 0 := gL.map_zero
      rwa [h0, map_zero] at h
    set ε : ℝ := -κ / R with hε
    have hεpos : 0 < ε := div_pos (by linarith) hRpos
    have hκε : κ = -(R * ε) := by rw [hε]; field_simp
    -- generator: one 3-set
    have hd : ∀ s : Finset (Fin n), s.card = 3 → -ε < ∑ p, inc s p * y p + tt s * μ := by
      intro s hs3
      have hw : ((fun s' => if s' = s then R else 0, 0) : WSp n) ∈ D := by
        refine ⟨⟨fun s' => ?_, le_rfl⟩, ⟨fun s' => ?_, hRpos.le⟩⟩
        · show (0 : ℝ) ≤ if s' = s then R else 0
          split_ifs <;> linarith
        · show (if s' = s then R else 0) ≤ R
          split_ifs <;> linarith
      have h := inK _ hw
      have hg : g (fun s' => if s' = s then R else 0, 0) = (fun p => R * inc s p, R * tt s) := by
        refine Prod.ext ?_ ?_
        · funext p
          simp only [g]
          rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
          simp [c3, hs3]
        · simp only [g, sub_zero]
          rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
          simp [c3, hs3]
      rw [hg, hev] at h
      have hs : ∑ p, R * inc s p * y p = R * ∑ p, inc s p * y p := by
        rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
      rw [hs, hκε] at h
      nlinarith
    -- generator: the objective slack
    have hμ : μ < ε := by
      have hw : ((0, R) : WSp n) ∈ D := ⟨⟨le_rfl, hRpos.le⟩, ⟨fun _ => hRpos.le, le_rfl⟩⟩
      have h := inK _ hw
      have hg : g (0, R) = (0, -R) := by
        refine Prod.ext ?_ ?_
        · funext p; simp [g]
        · simp [g]
      rw [hg, hev, hκε] at h
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
      nlinarith
    -- the target
    have ha : ∑ p, inc univ p * y p + f0 * μ < -(R * ε) := by
      have h : f ((fun p => if p.1 < p.2 then (1 : ℝ) else 0), f0) < κ := hft
      rw [hev, hκε] at h
      have e : ∑ p : Fin n × Fin n, (if p.1 < p.2 then (1 : ℝ) else 0) * y p =
          ∑ p, inc univ p * y p := sum_congr rfl fun p _ => by simp [inc]
      linarith
    -- the dual weights
    set mp : ℝ := max μ 0 with hmp
    have hmpμ : μ ≤ mp := le_max_left _ _
    have hmp0 : 0 ≤ mp := le_max_right _ _
    set δ : ℝ := (ε + mp) / 3 with hδ
    let Z : Fin n → Fin n → ℝ := fun u v => sy y u v + δ
    have htri : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        ∑ p, inc {a, b, c} p * y p = sy y a b + sy y b c + sy y a c := by
      intro a b c hab hac hbc
      have h1 := Q_sy y {a, b, c}
      rw [Q3 (sy_symm y) hab hac hbc] at h1
      linarith
    have httv : ∀ s, 0 ≤ tt s ∧ tt s ≤ 1 := fun s => by
      simp only [tt]; split_ifs <;> norm_num
    have G : Dual adj Z (mp - μ) := by
      refine ⟨asymm, total, fun u v => by simp only [Z, sy_symm y u v], by linarith, ?_, ?_⟩
      · intro a b c hab hbc hac
        have nab : a ≠ b := by rintro rfl; exact hirr _ hab
        have nbc : b ≠ c := by rintro rfl; exact hirr _ hbc
        have nac : a ≠ c := by rintro rfl; exact hirr _ hac
        have h := hd {a, b, c} (card_eq_three.mpr ⟨a, b, c, nab, nac, nbc, rfl⟩)
        have htt1 : tt {a, b, c} = 1 := by
          simp only [tt]; rw [if_pos ⟨a, b, c, rfl, hab, hbc, hac⟩]
        rw [htri a b c nab nac nbc, htt1] at h
        simp only [Z]
        linarith
      · intro a b c hab hac hbc
        have h := hd {a, b, c} (card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
        rw [htri a b c hab hac hbc] at h
        obtain ⟨h0, h1⟩ := httv {a, b, c}
        have : tt {a, b, c} * μ ≤ mp := by nlinarith
        simp only [Z]
        linarith
    have hmain := dual_bound G univ (by simpa using hn)
    rw [card_univ, Fintype.card_fin] at hmain
    have hQZ : Q Z univ = Q (sy y) univ + δ * ((n : ℝ) * n - n) := by
      have h : ∀ u v : Fin n, (if u = v then 0 else Z u v) =
          (if u = v then 0 else sy y u v) + (δ - if u = v then δ else 0) := by
        intro u v; by_cases h : u = v <;> simp [Z, h]
      simp only [Q, h, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hQZ, Q_sy] at hmain
    have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) ≤ n := by linarith
    rw [hf0, hR] at ha
    rw [hδ] at hmain
    have k1 := mul_nonneg hεpos.le hN0
    have k2 := mul_nonneg (mul_nonneg hεpos.le hN0) (by linarith : (0 : ℝ) ≤ n - 1)
    rcases le_total μ 0 with hμ0 | hμ0
    · have e : mp = 0 := max_eq_right hμ0
      rw [e] at hmain
      nlinarith
    · have e : mp = μ := max_eq_left hμ0
      rw [e] at hmain
      have k3 := mul_nonneg (sub_nonneg.mpr hμ.le) hN0
      nlinarith

end FracDec
