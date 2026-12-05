module

public import Mathlib

public section

/-!
# Fractional TT3 packings: proof development

The weighted triangle-removal proof of the fractional Turan bound for transitive triples
(`frac_turan`), LP duality via Hahn-Banach (`frac_packing`), and the rounding to the exact
ceiling (`frac_packing_ceil`).
-/

namespace FracTT3

open Finset

variable {n : ℕ}

/-- The standing hypotheses: a tournament and a fractional weighting obeying the
transitive-triple constraint. -/
structure Good (adj : Fin n → Fin n → Prop) (x : Fin n → Fin n → ℝ) : Prop where
  asymm : ∀ u v, adj u v → ¬ adj v u
  total : ∀ u v, u ≠ v → adj u v ∨ adj v u
  symm : ∀ u v, x u v = x v u
  nonneg : ∀ u v, u ≠ v → 0 ≤ x u v
  le_one : ∀ u v, u ≠ v → x u v ≤ 1
  trans : ∀ a b c, adj a b → adj b c → adj a c → x a b + x b c + x a c ≤ 2

/-- The triangle on `u v z` is cyclic. -/
def cyc (adj : Fin n → Fin n → Prop) (u v z : Fin n) : Prop :=
  (adj u v ∧ adj v z ∧ adj z u) ∨ (adj v u ∧ adj z v ∧ adj u z)

/-- Twice the weight of the pairs inside `s` (ordered off-diagonal sum). -/
def Q (x : Fin n → Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ u ∈ s, ∑ v ∈ s, if u = v then 0 else x u v

lemma tri_le {adj : Fin n → Fin n → Prop} {x : Fin n → Fin n → ℝ} (G : Good adj x)
    {u v z : Fin n} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (h : ¬ cyc adj u v z) :
    x u v + x v z + x u z ≤ 2 := by
  have s1 := G.symm u v
  have s2 := G.symm v z
  have s3 := G.symm u z
  unfold cyc at h
  rcases G.total u v huv with h1 | h1 <;> rcases G.total v z hvz with h2 | h2 <;>
    rcases G.total u z huz with h3 | h3
  · exact G.trans u v z h1 h2 h3
  · exact absurd (Or.inl ⟨h1, h2, h3⟩) h
  · have := G.trans u z v h3 h2 h1; linarith
  · have := G.trans z u v h3 h1 h2; linarith
  · have := G.trans v u z h1 h3 h2; linarith
  · have := G.trans v z u h2 h3 h1; linarith
  · exact absurd (Or.inr ⟨h1, h2, h3⟩) h
  · have := G.trans z v u h2 h1 h3; linarith

/-- In a 4-vertex tournament at most two triangles are cyclic. -/
lemma four {adj : Fin n → Fin n → Prop} (asymm : ∀ u v, adj u v → ¬ adj v u)
    (w a b c : Fin n) (h : cyc adj a b c) :
    (cyc adj w a b → cyc adj w b c → False) ∧ (cyc adj w a b → cyc adj w a c → False) ∧
      (cyc adj w b c → cyc adj w a c → False) := by
  unfold cyc at *
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    rintro (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) (⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩) <;>
    solve_by_elim [asymm]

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

theorem main {adj : Fin n → Fin n → Prop} {x : Fin n → Fin n → ℝ} (G : Good adj x)
    (s : Finset (Fin n)) : Q x s ≤ 2 * ((s.card ^ 2 / 3 : ℕ) : ℝ) := by
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hs : s.card ≤ 2
  · have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hc with hc | hc | hc
    · rw [card_eq_zero] at hc
      subst hc
      simp [Q]
    · rw [hc]
      obtain ⟨a, rfl⟩ := card_eq_one.mp hc
      simp [Q]
    · rw [hc]
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
      have := G.le_one a b hab
      have := G.symm a b
      simp [Q, sum_pair hab, hab, Ne.symm hab]
      linarith
  · push Not at hs
    obtain ⟨S, hSmem, hSmax⟩ :=
      exists_max_image (s.powersetCard 3) (Q x) (powersetCard_nonempty.mpr (by omega))
    rw [mem_powersetCard] at hSmem
    obtain ⟨hSs, hS3⟩ := hSmem
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS3
    have ha : a ∈ s := hSs (by simp)
    have hb : b ∈ s := hSs (by simp)
    have hc : c ∈ s := hSs (by simp)
    have hts : s \ {a, b, c} ⊂ s := sdiff_ssubset hSs (by simp)
    have hcard : ((s \ {a, b, c}).card : ℝ) + 3 = s.card := by
      have := card_sdiff_add_card_eq_card hSs
      rw [hS3] at this
      exact_mod_cast this
    have hunion : s \ {a, b, c} ∪ {a, b, c} = s := sdiff_union_of_subset hSs
    have hdisj : Disjoint (s \ {a, b, c}) {a, b, c} := sdiff_disjoint
    have IH := ih _ hts
    have hQS : Q x {a, b, c} = 2 * (x a b + x b c + x a c) := Q3 G.symm hab hac hbc
    have hT3 : x a b + x b c + x a c ≤ 3 := by
      linarith [G.le_one a b hab, G.le_one b c hbc, G.le_one a c hac]
    have hkey : ∀ w ∈ s \ {a, b, c},
        ∑ v ∈ ({a, b, c} : Finset (Fin n)), (if w = v then 0 else x w v) ≤ 2 := by
      intro w hw
      rw [mem_sdiff] at hw
      obtain ⟨hws, hwS⟩ := hw
      simp only [mem_insert, mem_singleton, not_or] at hwS
      obtain ⟨hwa, hwb, hwc⟩ := hwS
      rw [sum3 hab hac hbc hwa hwb hwc]
      have m1 := hSmax {w, a, b} (mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff, hws, ha, hb], card_eq_three.mpr ⟨w, a, b, hwa, hwb, hab, rfl⟩⟩)
      have m2 := hSmax {w, b, c} (mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff, hws, hb, hc], card_eq_three.mpr ⟨w, b, c, hwb, hwc, hbc, rfl⟩⟩)
      have m3 := hSmax {w, a, c} (mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff, hws, ha, hc], card_eq_three.mpr ⟨w, a, c, hwa, hwc, hac, rfl⟩⟩)
      rw [Q3 G.symm hwa hwb hab, hQS] at m1
      rw [Q3 G.symm hwb hwc hbc, hQS] at m2
      rw [Q3 G.symm hwa hwc hac, hQS] at m3
      have t1 := tri_le G hwa hwb hab
      have t2 := tri_le G hwb hwc hbc
      have t3 := tri_le G hwa hwc hac
      by_cases c0 : cyc adj a b c
      · have F := four G.asymm w a b c c0
        by_cases c1 : cyc adj w a b <;> by_cases c2 : cyc adj w b c <;>
          by_cases c3 : cyc adj w a c
        all_goals first
          | exact (F.1 c1 c2).elim
          | exact (F.2.1 c1 c3).elim
          | exact (F.2.2 c2 c3).elim
          | (have := t1 c1; have := t2 c2; linarith)
          | (have := t1 c1; have := t3 c3; linarith)
          | (have := t2 c2; have := t3 c3; linarith)
      · have := tri_le G hab hac hbc c0
        linarith
    have hcross := sum_le_card_nsmul _ _ _ hkey
    rw [nsmul_eq_mul] at hcross
    have hQ := Q_union G.symm hdisj
    rw [hunion] at hQ
    have hk : s.card = (s \ {a, b, c}).card + 3 := by
      have := card_sdiff_add_card_eq_card hSs
      rw [hS3] at this
      omega
    have hfl : s.card ^ 2 / 3 = (s \ {a, b, c}).card ^ 2 / 3 + (2 * (s \ {a, b, c}).card + 3) := by
      rw [hk, show ((s \ {a, b, c}).card + 3) ^ 2 =
        (s \ {a, b, c}).card ^ 2 + 3 * (2 * (s \ {a, b, c}).card + 3) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    rw [hQ, hfl]
    push_cast
    nlinarith

/-- Fractional Turan bound for transitive triples: if every transitive triple carries
total weight at most 2, the total weight over pairs is at most `⌊n ^ 2 / 3⌋`. -/
theorem frac_turan (adj : Fin n → Fin n → Prop) (x : Fin n → Fin n → ℝ)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u))
    (hsym : ∀ u v, x u v = x v u)
    (hnn : ∀ u v, u ≠ v → 0 ≤ x u v)
    (hle : ∀ u v, u ≠ v → x u v ≤ 1)
    (htr : ∀ a b c, adj a b → adj b c → adj a c → x a b + x b c + x a c ≤ 2) :
    ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), x u v ≤ ((n ^ 2 / 3 : ℕ) : ℝ) := by
  have G : Good adj x := by
    refine ⟨?_, ?_, hsym, hnn, hle, htr⟩
    · intro u v h h'
      by_cases e : u = v
      · subst e; exact hirr _ h
      · exact (htour u v e).mp h h'
    · intro u v e
      by_cases h : adj v u
      · exact Or.inr h
      · exact Or.inl ((htour u v e).mpr h)
  have e1 : Q x univ = 2 * ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), x u v := by
    have h1 : ∀ u v : Fin n, (if u = v then 0 else x u v) =
        (if u < v then x u v else 0) + (if v < u then x u v else 0) := by
      intro u v
      rcases lt_trichotomy u v with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.mpr h.le]
    have h2 : ∑ u : Fin n, ∑ v : Fin n, (if v < u then x u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if u < v then x u v else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hsym]
    simp only [Q, h1, sum_add_distrib, h2, sum_filter]
    ring
  have := main G univ
  rw [card_univ, Fintype.card_fin, e1] at this
  linarith


/-! ## Fractional packings of transitive triples

Encoding.  A triple `t = (a, b, c) : Fin n × Fin n × Fin n` is transitive (`TT adj t`)
when `a → b`, `b → c` and `a → c`.  Its three arcs are the ordered pairs `(a, b)`,
`(b, c)` and `(a, c)`; `arcInd t p` counts how often the ordered pair `p` is one of them.
In a tournament every unordered pair `{u, v}` carries exactly one arc, namely the ordered
pair `(u, v)` with `adj u v`, so a load bound for every arc is a load bound for every
unordered pair.  A fractional packing is a weight `phi ≥ 0` that vanishes off transitive
triples and puts total weight at most `1` on the triples through each arc. -/

/-- The triple `(a, b, c)` is transitive: `a → b`, `b → c`, `a → c`. -/
@[expose] def TT (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2

/-- Number of times the ordered pair `p` is one of the arcs `(a,b)`, `(b,c)`, `(a,c)`. -/
@[expose] def arcInd (t : Fin n × Fin n × Fin n) (p : Fin n × Fin n) : ℝ :=
  (if p = (t.1, t.2.1) then 1 else 0) + (if p = (t.2.1, t.2.2) then 1 else 0) +
    (if p = (t.1, t.2.2) then 1 else 0)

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

/-- Splitting a sum over ordered pairs into pairs `u < v` and the diagonal. -/
lemma sum_pairs (y : Fin n × Fin n → ℝ) :
    ∑ p, y p = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), (y (u, v) + y (v, u)) +
      ∑ u, y (u, u) := by
  have h1 : ∀ u v : Fin n, y (u, v) =
      (if u < v then y (u, v) else 0) + (if v < u then y (u, v) else 0) +
        (if u = v then y (u, v) else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have h2 : ∑ u : Fin n, ∑ v : Fin n, (if v < u then y (u, v) else 0) =
      ∑ u : Fin n, ∑ v : Fin n, (if u < v then y (v, u) else 0) := by
    rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib, sum_filter]
  rw [show ∑ u : Fin n, ∑ v : Fin n, y (u, v) = ∑ u : Fin n, ∑ v : Fin n,
      ((if u < v then y (u, v) else 0) + (if v < u then y (u, v) else 0) +
        (if u = v then y (u, v) else 0)) from
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => h1 u v]
  simp only [sum_add_distrib, h2]
  have h3 : ∀ u : Fin n, ∑ v : Fin n, (if u = v then y (u, v) else 0) = y (u, u) := by
    intro u; simp
  simp only [h3]

/-- Primal variables: triple weights, arc slacks, objective slack. -/
abbrev WSp (n : ℕ) := (Fin n × Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) × ℝ

/-- Image space: arc loads and objective value. -/
abbrev VSp (n : ℕ) := (Fin n × Fin n → ℝ) × ℝ

lemma max3 {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : 1 ≤ p + q + r) :
    max 0 (1 - p) + max 0 (1 - q) + max 0 (1 - r) ≤ 2 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Fractional packing of transitive triples: some weight on transitive triples has load at
most `1` on every arc and total at least `n(n-1)/2 - ⌊n^2/3⌋`. -/
theorem frac_packing (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ phi : Fin n × Fin n × Fin n → ℝ,
      (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj t → phi t = 0) ∧
      (∀ u v, adj u v → ∑ t, phi t * arcInd t (u, v) ≤ 1) ∧
      (n : ℝ) * (n - 1) / 2 - ((n ^ 2 / 3 : ℕ) : ℝ) ≤ ∑ t, phi t := by
  classical
  set v0 : ℝ := (n : ℝ) * (n - 1) / 2 - ((n ^ 2 / 3 : ℕ) : ℝ) with hv0
  by_cases hv : v0 ≤ 0
  · exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => by simp, by simpa using hv⟩
  rw [not_le] at hv
  set R : ℝ := (n : ℝ) ^ 2 + 1 with hR
  have hRpos : 0 < R := by positivity
  let ttI : Fin n × Fin n × Fin n → ℝ := fun t => if TT adj t then 1 else 0
  let g : WSp n → VSp n := fun w =>
    (fun p => ∑ t, w.1 t * (ttI t * arcInd t p) + w.2.1 p, ∑ t, w.1 t * ttI t - w.2.2)
  have glin : IsLinearMap ℝ g := by
    constructor
    · intro a b
      refine Prod.ext ?_ ?_
      · funext p
        simp [g, add_mul, sum_add_distrib]
        ring
      · simp [g, add_mul, sum_add_distrib]
        ring
    · intro c a
      refine Prod.ext ?_ ?_
      · funext p
        simp only [g, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
          mul_add, mul_sum]
      · simp only [g, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
          mul_sub, mul_sum]
  let gL : WSp n →ₗ[ℝ] VSp n := IsLinearMap.mk' g glin
  have gcont : Continuous g := gL.continuous_of_finiteDimensional
  let top : WSp n := (fun _ => R, fun _ => R, R)
  let D : Set (WSp n) := Set.Icc 0 top
  let K : Set (VSp n) := g '' D
  have Kconv : Convex ℝ K := (convex_Icc (0 : WSp n) top).is_linear_image glin
  have Kcpt : IsCompact K := (isCompact_Icc (a := (0 : WSp n)) (b := top)).image gcont
  let target : VSp n := (fun _ => 1, v0)
  by_cases hmem : target ∈ K
  · obtain ⟨w, ⟨hw0, hw1⟩, hgw⟩ := hmem
    have hphi : ∀ t, 0 ≤ w.1 t := fun t => hw0.1 t
    have hs : ∀ p, 0 ≤ w.2.1 p := fun p => hw0.2.1 p
    have hr : 0 ≤ w.2.2 := hw0.2.2
    have e1 : ∀ p, ∑ t, w.1 t * (ttI t * arcInd t p) + w.2.1 p = 1 := fun p =>
      congrFun (congrArg Prod.fst hgw) p
    have e2 : ∑ t, w.1 t * ttI t - w.2.2 = v0 := congrArg Prod.snd hgw
    refine ⟨fun t => w.1 t * ttI t, fun t => ?_, fun t ht => ?_, fun u v _ => ?_, ?_⟩
    · exact mul_nonneg (hphi t) (by simp only [ttI]; split_ifs <;> norm_num)
    · simp [ttI, ht]
    · have := e1 (u, v); have := hs (u, v)
      simp only [mul_assoc]; linarith
    · linarith
  · exfalso
    obtain ⟨f, c, hft, hK⟩ := geometric_hahn_banach_point_closed Kconv Kcpt.isClosed hmem
    let y : Fin n × Fin n → ℝ := fun p => f (Pi.single p 1, 0)
    let μ : ℝ := f (0, 1)
    have hev : ∀ z c', f (z, c') = ∑ p, z p * y p + c' * μ := fun z c' => dual_eval f z c'
    have inK : ∀ w ∈ D, c < f (g w) := fun w hw => hK _ ⟨w, hw, rfl⟩
    have topnn : (0 : WSp n) ≤ top := ⟨fun _ => hRpos.le, fun _ => hRpos.le, hRpos.le⟩
    -- the origin
    have hc : c < 0 := by
      have h := inK 0 ⟨le_rfl, topnn⟩
      have h0 : g 0 = 0 := gL.map_zero
      rwa [h0, map_zero] at h
    set ε : ℝ := -c / R with hε
    have hεpos : 0 < ε := div_pos (by linarith) hRpos
    have hcε : c = -(R * ε) := by rw [hε]; field_simp
    -- generator: one triple
    have hd : ∀ t, TT adj t →
        -ε < y (t.1, t.2.1) + y (t.2.1, t.2.2) + y (t.1, t.2.2) + μ := by
      intro t ht
      have hw : ((fun t' => if t' = t then R else 0, 0, 0) : WSp n) ∈ D := by
        refine ⟨⟨fun t' => ?_, fun _ => le_rfl, le_rfl⟩, ⟨fun t' => ?_, fun _ => hRpos.le,
          hRpos.le⟩⟩
        · show (0 : ℝ) ≤ if t' = t then R else 0
          split_ifs <;> linarith
        · show (if t' = t then R else 0) ≤ R
          split_ifs <;> linarith
      have h := inK _ hw
      have hg : g (fun t' => if t' = t then R else 0, 0, 0) =
          (fun p => R * arcInd t p, R) := by
        refine Prod.ext ?_ ?_
        · funext p
          simp only [g, ttI, ite_mul, zero_mul, Prod.snd_zero, Pi.zero_apply, add_zero]
          rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
          simp [ht]
        · simp only [g, ttI, ite_mul, zero_mul, Prod.snd_zero, sub_zero]
          rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
          simp [ht]
      rw [hg, hev] at h
      have hs : ∑ p, R * arcInd t p * y p =
          R * (y (t.1, t.2.1) + y (t.2.1, t.2.2) + y (t.1, t.2.2)) := by
        simp [arcInd, mul_add, add_mul, sum_add_distrib, ite_mul]
      rw [hs, hcε] at h
      nlinarith
    -- generator: one slack coordinate
    have hb : ∀ p, -ε < y p := by
      intro p
      have hw : ((0, Pi.single p R, 0) : WSp n) ∈ D := by
        refine ⟨⟨fun _ => le_rfl, fun q => ?_, le_rfl⟩, ⟨fun _ => hRpos.le, fun q => ?_,
          hRpos.le⟩⟩
        · show (0 : ℝ) ≤ (Pi.single p R : Fin n × Fin n → ℝ) q
          by_cases e : q = p
          · subst e; simp [hRpos.le]
          · simp [e]
        · show (Pi.single p R : Fin n × Fin n → ℝ) q ≤ R
          by_cases e : q = p
          · subst e; simp
          · simp [e, hRpos.le]
      have h := inK _ hw
      have hg : g (0, Pi.single p R, 0) = (Pi.single p R, 0) := by
        refine Prod.ext ?_ ?_
        · funext q; simp [g]
        · simp [g]
      rw [hg, hev] at h
      have hs : ∑ q, (Pi.single p R : Fin n × Fin n → ℝ) q * y q = R * y p := by
        simp [Pi.single_apply, ite_mul]
      rw [hs, hcε] at h
      nlinarith
    -- the target
    have ha : ∑ p, y p + v0 * μ < -(R * ε) := by
      have h := hft
      rw [hev] at h
      simpa [hcε] using h
    -- card of ordered pairs and of pairs u < v
    set Np : ℝ := ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), (1 : ℝ) with hNp
    have hNp2 : 2 * Np + n = (n : ℝ) ^ 2 := by
      have h := sum_pairs (n := n) (fun _ => (1 : ℝ))
      have h2 : ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), ((1 : ℝ) + 1) = 2 * Np := by
        rw [hNp, mul_sum]; refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun v _ => ?_; ring
      beta_reduce at h
      rw [h2] at h
      simp at h
      nlinarith
    have hsumy : -((n : ℝ) ^ 2 * ε) ≤ ∑ p, y p := by
      have h : ∑ _p : Fin n × Fin n, (-ε) ≤ ∑ p, y p := sum_le_sum fun p _ => (hb p).le
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h
      push_cast at h
      nlinarith
    rcases le_or_gt 0 μ with hμ | hμ
    · nlinarith
    set lam : ℝ := -μ with hlam
    have hlpos : 0 < lam := by linarith
    set d : ℝ := lam + 2 * ε with hd'
    have hdpos : 0 < d := by linarith
    let Y : Fin n → Fin n → ℝ := fun u v => if adj u v then y (u, v) else y (v, u)
    let x : Fin n → Fin n → ℝ := fun u v => max 0 (1 - (Y u v + ε) / d)
    have hY : ∀ u v, -ε < Y u v := by
      intro u v; simp only [Y]; split_ifs <;> exact hb _
    have hYs : ∀ u v, Y u v = Y v u := by
      intro u v
      by_cases e : u = v
      · subst e; rfl
      · simp only [Y]
        by_cases h : adj u v
        · have h' : ¬ adj v u := (htour u v e).mp h
          simp [h, h']
        · have h' : adj v u := by
            by_contra h''; exact h ((htour u v e).mpr h'')
          simp [h, h']
    have hq : ∀ u v, 0 ≤ (Y u v + ε) / d := fun u v => div_nonneg (by linarith [hY u v])
      hdpos.le
    have hft' := frac_turan adj x hirr htour
      (fun u v => by simp only [x, hYs u v])
      (fun u v _ => le_max_left _ _)
      (fun u v _ => max_le zero_le_one (by linarith [hq u v]))
      (by
        intro a b c' hab hbc hac
        have h := hd (a, b, c') ⟨hab, hbc, hac⟩
        simp only at h
        have e1 : Y a b = y (a, b) := by simp [Y, hab]
        have e2 : Y b c' = y (b, c') := by simp [Y, hbc]
        have e3 : Y a c' = y (a, c') := by simp [Y, hac]
        have hsum : 1 ≤ (Y a b + ε) / d + (Y b c' + ε) / d + (Y a c' + ε) / d := by
          rw [← add_div, ← add_div, le_div_iff₀ hdpos]
          rw [e1, e2, e3]; linarith
        exact max3 (hq a b) (hq b c') (hq a c') hsum)
    have hpt : ∀ u v, d * 1 - d * x u v - 2 * ε * 1 ≤ y (u, v) + y (v, u) := by
      intro u v
      have h1 : 1 - (Y u v + ε) / d ≤ x u v := le_max_right _ _
      have h2 : d * ((Y u v + ε) / d) = Y u v + ε := mul_div_cancel₀ _ hdpos.ne'
      have h3 : d * (1 - x u v) ≤ Y u v + ε := by
        calc d * (1 - x u v) ≤ d * ((Y u v + ε) / d) :=
              mul_le_mul_of_nonneg_left (by linarith) hdpos.le
          _ = Y u v + ε := h2
      have h4 : Y u v - ε ≤ y (u, v) + y (v, u) := by
        simp only [Y]; split_ifs
        · linarith [hb (v, u)]
        · linarith [hb (u, v)]
      nlinarith
    have hS : d * Np - d * (∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), x u v) -
        2 * ε * Np ≤ ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), (y (u, v) + y (v, u)) := by
      have h := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) =>
        sum_le_sum fun v (_ : v ∈ univ.filter (fun v => u < v)) => hpt u v
      simp only [sum_sub_distrib, ← mul_sum] at h
      rw [hNp]; exact h
    have hdiag : -((n : ℝ) * ε) ≤ ∑ u : Fin n, y (u, u) := by
      have h : ∑ _u : Fin n, (-ε) ≤ ∑ u : Fin n, y (u, u) := sum_le_sum fun u _ => (hb _).le
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    have hsp := sum_pairs y
    have hv0' : v0 = Np - ((n ^ 2 / 3 : ℕ) : ℝ) := by rw [hv0]; linarith
    have hdx : d * (∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), x u v) ≤
        d * ((n ^ 2 / 3 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hft' hdpos.le
    have : d * v0 = lam * v0 + 2 * ε * v0 := by rw [hd']; ring
    have : 0 ≤ ε * v0 := mul_nonneg hεpos.le hv.le
    have : v0 * μ = -(lam * v0) := by rw [hlam]; ring
    nlinarith

/-- The fractional TT3 theorem with the exact ceiling: every tournament on `n` vertices has a
fractional packing of transitive triples of total weight at least `⌈n(n-3)/6⌉`. -/
theorem frac_packing_ceil (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ phi : Fin n × Fin n × Fin n → ℝ,
      (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj t → phi t = 0) ∧
      (∀ u v, adj u v → ∑ t, phi t * arcInd t (u, v) ≤ 1) ∧
      ((⌈(n : ℝ) * (n - 3) / 6⌉ : ℤ) : ℝ) ≤ ∑ t, phi t := by
  obtain ⟨phi, h1, h2, h3, h4⟩ := frac_packing adj hirr htour
  refine ⟨phi, h1, h2, h3, le_trans ?_ h4⟩
  have hev : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Nat.cast_mul, Nat.cast_sub h]; norm_num
  have hfl : ((n ^ 2 / 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := n ^ 2) (n := 3)
    simpa using this
  set K : ℤ := ((n * (n - 1) / 2 : ℕ) : ℤ) - ((n ^ 2 / 3 : ℕ) : ℤ) with hK
  have hKr : (K : ℝ) = (n : ℝ) * (n - 1) / 2 - ((n ^ 2 / 3 : ℕ) : ℝ) := by
    rw [hK, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hev]
  have hc : ⌈(n : ℝ) * (n - 3) / 6⌉ ≤ K := Int.ceil_le.mpr (by rw [hKr]; nlinarith)
  calc ((⌈(n : ℝ) * (n - 3) / 6⌉ : ℤ) : ℝ) ≤ (K : ℝ) := Int.cast_le.mpr hc
    _ = _ := hKr

end FracTT3
