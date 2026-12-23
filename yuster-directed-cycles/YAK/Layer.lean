module

public import YAK.Host
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Charging in one layer

`E` is a set of `M` and `H` arcs of the host. Up to `(K + 4d/5 + 4εd)|X|` its size is at most the
number of pairs joined by a path with three arcs in `E`, or by a path with two arcs in `E` one of
which is in `H`. The bucket argument generalizes the modules `YC4.Charging` and `YC4.Layer` of the
`k = 4` development. Multiplicities are bounded by `pairs` and `triples`, so no distinctness of
parameters is needed. -/

namespace YusterAllK

open Finset
open scoped Classical

namespace Host

variable {R : ℕ} {ε : ℝ} {H : Host R ε}

/-- Pairs joined by a path with three arcs in `E`. -/
noncomputable def ends3 (H : Host R ε) (E : Finset (H.X × H.X)) : Finset (H.X × H.X) :=
  univ.filter fun p => ∃ a b, (p.1, a) ∈ E ∧ (a, b) ∈ E ∧ (b, p.2) ∈ E

/-- Pairs joined by a path with two arcs in `E`, one of them in `H`. -/
noncomputable def ends2 (H : Host R ε) (E : Finset (H.X × H.X)) : Finset (H.X × H.X) :=
  univ.filter fun p => ∃ a, (p.1, a) ∈ E ∧ (a, p.2) ∈ E ∧ (a - p.1 ∈ H.Gen 1 ∨ p.2 - a ∈ H.Gen 1)

/-- Arcs of `E` into `x`. -/
noncomputable def ins (H : Host R ε) (E : Finset (H.X × H.X)) (x : H.X) : Finset (H.X × H.X) :=
  E.filter fun e => e.2 = x

/-- Arcs of `E` out of `x`. -/
noncomputable def outs (H : Host R ε) (E : Finset (H.X × H.X)) (x : H.X) : Finset (H.X × H.X) :=
  E.filter fun e => e.1 = x

variable {E : Finset (H.X × H.X)} (hE : ∀ e ∈ E, H.Step (e.2 - e.1))
include hE

/-- Arcs with many arcs before and after them. -/
lemma middle_le : #(E.filter fun e => H.K ≤ #(H.ins E e.1) ∧ H.K ≤ #(H.outs E e.2)) ≤
    #(H.ends3 E) := by
  set C := E.filter fun e => H.K ≤ #(H.ins E e.1) ∧ H.K ≤ #(H.outs E e.2) with hC
  let T := C.sigma fun e => H.ins E e.1 ×ˢ H.outs E e.2
  have h1 : #C * H.K ^ 2 ≤ #T := by
    rw [card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun e he => ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul (mem_filter.1 he).2.1 (mem_filter.1 he).2.2
  have hT : ∀ z ∈ T, z.1 ∈ E ∧ z.2.1 ∈ E ∧ z.2.2 ∈ E ∧ z.2.1.2 = z.1.1 ∧ z.2.2.1 = z.1.2 := by
    intro z hz
    obtain ⟨a, b⟩ := mem_sigma.1 hz
    obtain ⟨b, c⟩ := mem_product.1 b
    exact ⟨(mem_filter.1 a).1, (mem_filter.1 b).1, (mem_filter.1 c).1, (mem_filter.1 b).2,
      (mem_filter.1 c).2⟩
  have h2 : #T ≤ H.K ^ 2 * #(H.ends3 E) := by
    refine card_le_mul_card_image_of_maps_to (f := fun z => (z.2.1.1, z.2.2.2)) ?_ _ ?_
    · intro z hz
      obtain ⟨a, b, c, d, e⟩ := hT z hz
      refine mem_filter.2 ⟨mem_univ _, z.1.1, z.1.2, ?_, a, ?_⟩
      · rw [← d]; exact b
      · rw [← e]; exact c
    · intro p _
      let f : (_ : H.X × H.X) × ((H.X × H.X) × (H.X × H.X)) → H.X × H.X × H.X :=
        fun z => (z.2.1.2 - z.2.1.1, z.1.2 - z.1.1, z.2.2.2 - z.2.2.1)
      have hinj : Set.InjOn f (T.filter fun z => (z.2.1.1, z.2.2.2) = p) := by
        rintro z hz z' hz' h
        obtain ⟨hz, h0⟩ := mem_filter.1 hz
        obtain ⟨hz', h0'⟩ := mem_filter.1 hz'
        obtain ⟨-, -, -, d, e⟩ := hT z hz
        obtain ⟨-, -, -, d', e'⟩ := hT z' hz'
        obtain ⟨⟨a, b⟩, ⟨a0, a1⟩, ⟨b0, b1⟩⟩ := z
        obtain ⟨⟨a', b'⟩, ⟨a0', a1'⟩, ⟨b0', b1'⟩⟩ := z'
        simp only [f, Prod.mk.injEq] at h h0 h0' d e d' e'
        obtain ⟨q1, q2, q3⟩ := h
        rw [← h0'] at h0
        obtain ⟨r1, r2⟩ := Prod.mk.inj h0
        subst d e d' e' r1 r2
        obtain rfl := sub_left_injective q1
        obtain rfl := sub_left_injective q2
        rfl
      rw [← card_image_of_injOn hinj]
      refine H.triples (p.2 - p.1) _ fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨hz, h0⟩ := mem_filter.1 hz
      obtain ⟨a, b, c, d, e⟩ := hT z hz
      refine ⟨hE _ b, hE _ a, hE _ c, ?_⟩
      simp only [f, ← h0, d, e]
      abel
  have h3 : 0 < H.K ^ 2 := pow_pos H.K_pos 2
  exact Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact h1.trans h2) h3

/-- `H` arcs with many arcs before them or after them. -/
lemma side_le : #(E.filter fun e => e.2 - e.1 ∈ H.Gen 1 ∧
    (H.K ≤ #(H.ins E e.1) ∨ H.K ≤ #(H.outs E e.2))) ≤ #(H.ends2 E) := by
  set A := E.filter fun e => e.2 - e.1 ∈ H.Gen 1 ∧ H.K ≤ #(H.ins E e.1) with hA
  set B := E.filter fun e => e.2 - e.1 ∈ H.Gen 1 ∧ H.K ≤ #(H.outs E e.2) with hB
  have hsub : E.filter (fun e => e.2 - e.1 ∈ H.Gen 1 ∧
      (H.K ≤ #(H.ins E e.1) ∨ H.K ≤ #(H.outs E e.2))) ⊆ A ∪ B := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    rcases h3 with h3 | h3
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, h3⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, h3⟩)
  -- pairs of arcs that follow each other
  have key : ∀ T : Finset ((H.X × H.X) × (H.X × H.X)), (∀ z ∈ T, z.1 ∈ E ∧ z.2 ∈ E ∧
      z.1.2 = z.2.1 ∧ (z.1.2 - z.1.1 ∈ H.Gen 1 ∨ z.2.2 - z.2.1 ∈ H.Gen 1)) →
      2 * #T ≤ H.K * #(H.ends2 E) := by
    intro T hT
    have h1 : #T ≤ (H.K / 2) * #(H.ends2 E) := by
      refine card_le_mul_card_image_of_maps_to (f := fun z => (z.1.1, z.2.2)) ?_ _ ?_
      · intro z hz
        obtain ⟨a, b, c, d⟩ := hT z hz
        refine mem_filter.2 ⟨mem_univ _, z.1.2, a, ?_, ?_⟩
        · rw [c]; exact b
        · rcases d with d | d
          · exact Or.inl d
          · right; rw [c]; exact d
      · intro p _
        let f : (H.X × H.X) × (H.X × H.X) → H.X × H.X := fun z => (z.1.2 - z.1.1, z.2.2 - z.2.1)
        have hinj : Set.InjOn f (T.filter fun z => (z.1.1, z.2.2) = p) := by
          rintro z hz z' hz' h
          obtain ⟨hz, h0⟩ := mem_filter.1 hz
          obtain ⟨hz', h0'⟩ := mem_filter.1 hz'
          obtain ⟨-, -, d, -⟩ := hT z hz
          obtain ⟨-, -, d', -⟩ := hT z' hz'
          obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := z
          obtain ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩⟩ := z'
          simp only [f, Prod.mk.injEq] at h h0 h0' d d'
          obtain ⟨q1, q2⟩ := h
          rw [← h0'] at h0
          obtain ⟨r1, r2⟩ := Prod.mk.inj h0
          subst d d' r1 r2
          obtain rfl := sub_left_injective q1
          rfl
        rw [← card_image_of_injOn hinj, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
        refine H.pairs (p.2 - p.1) _ fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        obtain ⟨hz, h0⟩ := mem_filter.1 hz
        obtain ⟨a, b, c, d⟩ := hT z hz
        refine ⟨hE _ a, hE _ b, ?_⟩
        simp only [f, ← h0, c]
        abel
    calc 2 * #T ≤ 2 * ((H.K / 2) * #(H.ends2 E)) := Nat.mul_le_mul_left _ h1
      _ = (2 * (H.K / 2)) * #(H.ends2 E) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have hA2 : 2 * (#A * H.K) ≤ H.K * #(H.ends2 E) := by
    let T := A.sigma fun e => H.ins E e.1
    have h1 : #A * H.K ≤ #T := by
      rw [card_sigma, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun e he => (mem_filter.1 he).2.2
    have hinj : Function.Injective fun z : (_ : H.X × H.X) × (H.X × H.X) => (z.2, z.1) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    have h2 := key (T.image fun z => (z.2, z.1)) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨a, b⟩ := mem_sigma.1 hz
      exact ⟨(mem_filter.1 b).1, (mem_filter.1 a).1, (mem_filter.1 b).2,
        Or.inr (mem_filter.1 a).2.1⟩)
    rw [card_image_of_injective _ hinj] at h2
    omega
  have hB2 : 2 * (#B * H.K) ≤ H.K * #(H.ends2 E) := by
    let T := B.sigma fun e => H.outs E e.2
    have h1 : #B * H.K ≤ #T := by
      rw [card_sigma, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun e he => (mem_filter.1 he).2.2
    have hinj : Function.Injective fun z : (_ : H.X × H.X) × (H.X × H.X) => (z.1, z.2) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    have h2 := key (T.image fun z => (z.1, z.2)) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨a, b⟩ := mem_sigma.1 hz
      exact ⟨(mem_filter.1 a).1, (mem_filter.1 b).1, (mem_filter.1 b).2.symm,
        Or.inl (mem_filter.1 a).2.1⟩)
    rw [card_image_of_injective _ hinj] at h2
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine le_of_mul_le_mul_left (a := H.K) ?_ H.K_pos
  nlinarith

omit hE in
/-- Few arcs enter `P` if every vertex of `P` has small indegree. -/
lemma low_in (P : Finset H.X) (hP : ∀ x ∈ P, #(H.ins E x) ≤ H.K) :
    #(E.filter fun e => e.2 ∈ P) ≤ #P * H.K := by
  have : E.filter (fun e => e.2 ∈ P) ⊆ P.biUnion (H.ins E) := fun e he =>
    mem_biUnion.2 ⟨e.2, (mem_filter.1 he).2, mem_filter.2 ⟨(mem_filter.1 he).1, rfl⟩⟩
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ hP)

omit hE in
lemma low_out (P : Finset H.X) (hP : ∀ x ∈ P, #(H.outs E x) ≤ H.K) :
    #(E.filter fun e => e.1 ∈ P) ≤ #P * H.K := by
  have : E.filter (fun e => e.1 ∈ P) ⊆ P.biUnion (H.outs E) := fun e he =>
    mem_biUnion.2 ⟨e.1, (mem_filter.1 he).2, mem_filter.2 ⟨(mem_filter.1 he).1, rfl⟩⟩
  exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ hP)

omit hE in
/-- Mixing for arcs in `E`. -/
lemma cut_le (t : Fin 2) (P Q : Finset H.X) :
    (#(E.filter fun e => e.2 - e.1 ∈ H.Gen t ∧ e.1 ∈ P ∧ e.2 ∈ Q) : ℝ) ≤
      #(H.Gen t) * #P * #Q / Fintype.card H.X + ε * Fintype.card H.X * H.d := by
  refine le_trans ?_ (H.mixing t P Q)
  norm_cast
  refine card_le_card_of_injOn (fun e => (e.1, e.2 - e.1)) (fun e he => ?_) ?_
  · obtain ⟨_, h1, h2, h3⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_product.2 ⟨h2, h1⟩, by simpa using h3⟩
  · intro e _ e' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact Prod.ext h1 (sub_left_injective h2)

/-- The bound for one layer. -/
theorem layer_bound : (#E : ℝ) ≤ #(H.ends2 E) + #(H.ends3 E) +
    Fintype.card H.X * (H.K + 4 / 5 * H.d + 4 * ε * H.d) := by
  let P0 : Finset H.X := univ.filter fun x => #(H.ins E x) < H.K
  let P1 : Finset H.X := univ.filter fun x => H.K ≤ #(H.ins E x) ∧ H.K ≤ #(H.outs E x)
  let P2 : Finset H.X := univ.filter fun x => H.K ≤ #(H.ins E x) ∧ #(H.outs E x) < H.K
  have m0 : ∀ x, x ∈ P0 ↔ #(H.ins E x) < H.K := fun x => by simp [P0]
  have m1 : ∀ x, x ∈ P1 ↔ H.K ≤ #(H.ins E x) ∧ H.K ≤ #(H.outs E x) := fun x => by simp [P1]
  have m2 : ∀ x, x ∈ P2 ↔ H.K ≤ #(H.ins E x) ∧ #(H.outs E x) < H.K := fun x => by simp [P2]
  have hsum : #P0 + #P1 + #P2 ≤ Fintype.card H.X := by
    have d1 : Disjoint P0 P1 := disjoint_left.2 fun x h h' => by
      rw [m0] at h; rw [m1] at h'; omega
    have d2 : Disjoint (P0 ∪ P1) P2 := disjoint_left.2 fun x h h' => by
      rw [m2] at h'
      rcases mem_union.1 h with h | h
      · rw [m0] at h; omega
      · rw [m1] at h; omega
    rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
    exact card_le_univ _
  let C := E.filter fun e => H.K ≤ #(H.ins E e.1) ∧ H.K ≤ #(H.outs E e.2)
  let S := E.filter fun e => e.2 - e.1 ∈ H.Gen 1 ∧
    (H.K ≤ #(H.ins E e.1) ∨ H.K ≤ #(H.outs E e.2))
  let I := E.filter fun e => e.2 ∈ P0
  let O := E.filter fun e => e.1 ∈ P2
  let F := fun (t : Fin 2) (P Q : Finset H.X) =>
    E.filter fun e => e.2 - e.1 ∈ H.Gen t ∧ e.1 ∈ P ∧ e.2 ∈ Q
  have hcov : E ⊆ C ∪ S ∪ I ∪ O ∪ F 0 P0 P1 ∪ F 0 P1 P2 ∪ F 0 P0 P2 ∪ F 1 P0 P2 := by
    intro e he
    have ht : e.2 - e.1 ∈ H.Gen 0 ∨ e.2 - e.1 ∈ H.Gen 1 := by
      obtain ⟨t, ht⟩ := hE e he
      fin_cases t
      exacts [Or.inl ht, Or.inr ht]
    simp only [mem_union, C, S, I, O, F, mem_filter, he, true_and, m0, m1, m2]
    rcases lt_or_ge #(H.ins E e.1) H.K with a | a <;>
      rcases lt_or_ge #(H.outs E e.1) H.K with b | b <;>
      rcases lt_or_ge #(H.ins E e.2) H.K with c | c <;>
      rcases lt_or_ge #(H.outs E e.2) H.K with d | d <;>
      rcases ht with ht | ht <;>
      simp [a, b, c, d, ht, not_le.2, not_lt.2]
  have hcard : #E ≤ #C + #S + #I + #O + #(F 0 P0 P1) + #(F 0 P1 P2) + #(F 0 P0 P2) +
      #(F 1 P0 P2) := by
    refine (card_le_card hcov).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hC : #C ≤ #(H.ends3 E) := middle_le hE
  have hS : #S ≤ #(H.ends2 E) := side_le hE
  have hI : #I ≤ #P0 * H.K := low_in P0 fun x hx => ((m0 x).1 hx).le
  have hO : #O ≤ #P2 * H.K := low_out P2 fun x hx => ((m2 x).1 hx).2.le
  have hIO : #I + #O ≤ Fintype.card H.X * H.K := by
    calc #I + #O ≤ (#P0 + #P2) * H.K := by rw [add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have f1 := cut_le (E := E) 0 P0 P1
  have f2 := cut_le (E := E) 0 P1 P2
  have f3 := cut_le (E := E) 0 P0 P2
  have f4 := cut_le (E := E) 1 P0 P2
  have g0 : (#(H.Gen 0) : ℝ) = 2 * H.d := by rw [H.card_gen]; simp
  have g1 : (#(H.Gen 1) : ℝ) = H.d := by rw [H.card_gen]; simp
  rw [g0] at f1 f2 f3
  rw [g1] at f4
  have hn : (0 : ℝ) < Fintype.card H.X := by exact_mod_cast Fintype.card_pos
  have c1 : (#E : ℝ) ≤ #C + #S + #I + #O + #(F 0 P0 P1) + #(F 0 P1 P2) + #(F 0 P0 P2) +
      #(F 1 P0 P2) := by exact_mod_cast hcard
  have c2 : (#C : ℝ) ≤ #(H.ends3 E) := by exact_mod_cast hC
  have c3 : (#S : ℝ) ≤ #(H.ends2 E) := by exact_mod_cast hS
  have c4 : (#I : ℝ) + #O ≤ Fintype.card H.X * H.K := by exact_mod_cast hIO
  have c5 : (#P0 : ℝ) + #P1 + #P2 ≤ Fintype.card H.X := by exact_mod_cast hsum
  generalize (Fintype.card H.X : ℝ) = n at *
  have x0 : (0 : ℝ) ≤ #P0 := by positivity
  have y0 : (0 : ℝ) ≤ #P1 := by positivity
  have z0 : (0 : ℝ) ≤ #P2 := by positivity
  generalize (#P0 : ℝ) = x at *
  generalize (#P1 : ℝ) = y at *
  generalize (#P2 : ℝ) = z at *
  have quad : 2 * (x * y + y * z + x * z) + x * z ≤ 4 / 5 * n ^ 2 := by
    have h1 : 2 * (x * y + y * z + x * z) + x * z ≤ 4 / 5 * (x + y + z) ^ 2 := by
      nlinarith [sq_nonneg (x - z), sq_nonneg (5 * (x + z) - 4 * (x + y + z))]
    have h2 : (x + y + z) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) c5 2
    linarith
  have hd : (0 : ℝ) ≤ H.d := by positivity
  have fsum : 2 * (H.d : ℝ) * x * y / n + 2 * H.d * y * z / n + 2 * H.d * x * z / n +
      H.d * x * z / n ≤ n * (4 / 5 * H.d) := by
    have e : 2 * (H.d : ℝ) * x * y / n + 2 * H.d * y * z / n + 2 * H.d * x * z / n +
        H.d * x * z / n = H.d * (2 * (x * y + y * z + x * z) + x * z) / n := by ring
    rw [e, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left quad hd]
  have : n * (H.K + 4 / 5 * H.d + 4 * ε * H.d) =
      n * H.K + n * (4 / 5 * H.d) + 4 * (ε * n * H.d) := by ring
  rw [this]
  linarith

end Host

end YusterAllK
