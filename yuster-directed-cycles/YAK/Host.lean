module

public import YAK.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The host, the digraph and the weight of closed walks

The host is a finite abelian group `X` with two sets of generators, `M` (index 0) and `H` (index 1).
The digraph lives on `X × Fin s`. Its arcs are

* `L`: all arcs inside a cluster `{x} × Fin s`,
* `M`, `H`: steps by a generator inside a layer `X × {j}`,
* closing arcs `(x', j') → (x, j)` for all `j, j'` whenever `x' - x` is a sum of three generators, or
  of two generators at least one of which is in `H`.

With weights 3, 4, 5, 0 every closed `k`-walk has weight at least `3k`. -/

namespace YusterAllK

open Finset
open scoped Classical

/-- A quasi-random Cayley digraph with two types of generators. -/
structure Host (R : ℕ) (ε : ℝ) where
  /-- vertices -/
  X : Type
  [grp : AddCommGroup X]
  [fin : Fintype X]
  /-- generators of each type -/
  Gen : Fin 2 → Finset X
  /-- degree scale -/
  d : ℕ
  /-- threshold for small degrees -/
  K : ℕ
  K_pos : 0 < K
  K_le : (K : ℝ) ≤ ε * d
  card_gen : ∀ t, #(Gen t) = (2 - t.val) * d
  /-- short relations between generators use every type equally often on both sides -/
  balanced : ∀ L L' : Multiset (Fin 2 × X), (∀ z ∈ L, z.2 ∈ Gen z.1) → (∀ z ∈ L', z.2 ∈ Gen z.1) →
    Multiset.card L + Multiset.card L' ≤ R →
    (L.map Prod.snd).sum = (L'.map Prod.snd).sum → L.map Prod.fst = L'.map Prod.fst
  mixing : ∀ t (P Q : Finset X), (#((P ×ˢ Gen t).filter fun z => z.1 + z.2 ∈ Q) : ℝ) ≤
    #(Gen t) * #P * #Q / Fintype.card X + ε * Fintype.card X * d
  /-- few pairs of generators have the same sum -/
  pairs : ∀ (x : X) (T : Finset (X × X)),
    (∀ z ∈ T, (∃ t, z.1 ∈ Gen t) ∧ (∃ t, z.2 ∈ Gen t) ∧ z.1 + z.2 = x) → 2 * #T ≤ K
  /-- few triples of generators have the same sum -/
  triples : ∀ (x : X) (T : Finset (X × X × X)),
    (∀ z ∈ T, (∃ t, z.1 ∈ Gen t) ∧ (∃ t, z.2.1 ∈ Gen t) ∧ (∃ t, z.2.2 ∈ Gen t) ∧
      z.1 + z.2.1 + z.2.2 = x) → #T ≤ K ^ 2

attribute [instance] Host.grp Host.fin

namespace Host

variable {R : ℕ} {ε : ℝ} (H : Host R ε)

/-- `g` is a generator. -/
def Step (g : H.X) : Prop := ∃ t, g ∈ H.Gen t

/-- `g` is a sum of two generators, one of them in `H`. -/
def Sum2 (g : H.X) : Prop := ∃ a b, H.Step a ∧ H.Step b ∧ (a ∈ H.Gen 1 ∨ b ∈ H.Gen 1) ∧ g = a + b

/-- `g` is a sum of three generators. -/
def Sum3 (g : H.X) : Prop := ∃ a b c, H.Step a ∧ H.Step b ∧ H.Step c ∧ g = a + b + c

/-- The digraph. -/
def digraph (s : ℕ) : Digraph (H.X × Fin s) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ H.Step (v.1 - u.1)) ∨
    H.Sum2 (u.1 - v.1) ∨ H.Sum3 (u.1 - v.1)

variable {H}

/-- Lists of generators with equal sums have equal lengths. -/
lemma length_eq {l l' : List H.X} (h : ∀ g ∈ l, H.Step g) (h' : ∀ g ∈ l', H.Step g)
    (hR : l.length + l'.length ≤ R) (hs : l.sum = l'.sum) : l.length = l'.length := by
  have key : ∀ l : List H.X, (∀ g ∈ l, H.Step g) → ∃ L : Multiset (Fin 2 × H.X),
      (∀ z ∈ L, z.2 ∈ H.Gen z.1) ∧ L.map Prod.snd = l := by
    intro l h
    choose! f hf using h
    refine ⟨(l : Multiset H.X).map fun g => (f g, g), ?_, ?_⟩
    · intro z hz
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hz
      exact hf g hg
    · rw [Multiset.map_map]; simp
  obtain ⟨L, h1, h2⟩ := key l h
  obtain ⟨L', h1', h2'⟩ := key l' h'
  have c : Multiset.card L = l.length := by
    have := congrArg Multiset.card h2; simpa using this
  have c' : Multiset.card L' = l'.length := by
    have := congrArg Multiset.card h2'; simpa using this
  have := congrArg Multiset.card (H.balanced L L' h1 h1' (by rw [c, c']; exact hR)
    (by rw [h2, h2', Multiset.sum_coe, Multiset.sum_coe, hs]))
  rwa [Multiset.card_map, Multiset.card_map, c, c'] at this

section
variable (hR : 6 ≤ R)
include hR

lemma step_ne {a : H.X} (ha : H.Step a) : a ≠ 0 := by
  intro h
  have := length_eq (H := H) (l := [a]) (l' := []) (by simpa using ha) (by simp)
    (by simp; omega) (by simpa using h)
  simp at this

lemma step2_ne {a b : H.X} (ha : H.Step a) (hb : H.Step b) : a + b ≠ 0 := by
  intro h
  have := length_eq (H := H) (l := [a, b]) (l' := []) (by simp [ha, hb]) (by simp)
    (by simp; omega) (by simpa using h)
  simp at this

lemma step3_ne {a b c : H.X} (ha : H.Step a) (hb : H.Step b) (hc : H.Step c) :
    a + b + c ≠ 0 := by
  intro h
  have := length_eq (H := H) (l := [a, b, c]) (l' := []) (by simp [ha, hb, hc]) (by simp)
    (by simp; omega) (by simpa [add_assoc] using h)
  simp at this

lemma sum2_ne {a : H.X} (ha : H.Sum2 a) : a ≠ 0 := by
  obtain ⟨b, c, hb, hc, -, rfl⟩ := ha
  exact step2_ne hR hb hc

lemma sum3_ne {a : H.X} (ha : H.Sum3 a) : a ≠ 0 := by
  obtain ⟨b, c, d, hb, hc, hd, rfl⟩ := ha
  exact step3_ne hR hb hc hd

lemma step_sum2 {a : H.X} (ha : H.Step a) : ¬ H.Sum2 (-a) := by
  rintro ⟨b, c, hb, hc, -, h⟩
  exact step3_ne hR ha hb hc (by rw [add_assoc, ← h, add_neg_cancel])

lemma step_sum3 {a : H.X} (ha : H.Step a) : ¬ H.Sum3 (-a) := by
  rintro ⟨b, c, d, hb, hc, hd, h⟩
  have := length_eq (H := H) (l := [a, b, c, d]) (l' := []) (by simp [ha, hb, hc, hd]) (by simp)
    (by simp; omega) (by
      have : a + (b + c + d) = 0 := by rw [← h, add_neg_cancel]
      simpa [add_assoc] using this)
  simp at this

lemma sum2_sum3 {a : H.X} (ha : H.Sum2 a) : ¬ H.Sum3 a := by
  rintro ⟨b, c, d, hb, hc, hd, h⟩
  obtain ⟨e, f, he, hf, -, rfl⟩ := ha
  have := length_eq (H := H) (l := [e, f]) (l' := [b, c, d]) (by simp [he, hf])
    (by simp [hb, hc, hd]) (by simp; omega) (by simpa [add_assoc] using h)
  simp at this

/-- The digraph has no loops. -/
lemma loopless {s : ℕ} (v : H.X × Fin s) : ¬ (H.digraph s).Adj v v := by
  rintro (h | h | h | h)
  · exact h.2 rfl
  · exact step_ne hR h.2 (sub_self _)
  · exact sum2_ne hR h (sub_self _)
  · exact sum3_ne hR h (sub_self _)

end

/-! ## Weights -/

/-- For `R ≥ 6` the weights are 3 inside a cluster, 4 and 5 on forward steps of types `M` and `H` respectively, and 0 elsewhere, including on closing arcs. -/
noncomputable def wt (H : Host R ε) {s : ℕ} (e : (H.X × Fin s) × (H.X × Fin s)) : ℕ :=
  (if e.1.1 = e.2.1 ∧ e.1.2 ≠ e.2.2 then 3 else 0) +
    ∑ t : Fin 2, if e.1.2 = e.2.2 ∧ e.2.1 - e.1.1 ∈ H.Gen t then 4 + t.val else 0

/-- Total score of a multiset of typed generators: 1 for `M` and 2 for `H`. -/
def score (H : Host R ε) (L : Multiset (Fin 2 × H.X)) : ℕ :=
  ((L.map Prod.fst).map fun t => t.val + 1).sum

/-- Every closed `k`-walk has weight at least `3k`. -/
theorem walk_weight {k s : ℕ} (hR : 3 * k ≤ R) (x : Fin k → H.X × Fin s)
    (hx : ∀ i, (H.digraph s).Adj (x i) (x (finRotate k i))) :
    3 * k ≤ ∑ i, H.wt (x i, x (finRotate k i)) := by
  have hstep : ∀ i, ∃ L N : Multiset (Fin 2 × H.X),
      (∀ z ∈ L, z.2 ∈ H.Gen z.1) ∧ (∀ z ∈ N, z.2 ∈ H.Gen z.1) ∧
      Multiset.card L + Multiset.card N ≤ 3 ∧
      (L.map Prod.snd).sum - (N.map Prod.snd).sum = (x (finRotate k i)).1 - (x i).1 ∧
      3 + score H L ≤ H.wt (x i, x (finRotate k i)) + score H N := by
    intro i
    have h0 := hx i
    generalize x (finRotate k i) = v at h0
    generalize x i = u at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, t, h2⟩ | ⟨a, b, ⟨ta, ha⟩, ⟨tb, hb⟩, h, e⟩ |
      ⟨a, b, c, ⟨ta, ha⟩, ⟨tb, hb⟩, ⟨tc, hc⟩, e⟩
    · exact ⟨0, 0, by simp, by simp, by simp, by simp [h1], by simp [wt, score, h1, h2]⟩
    · refine ⟨{(t, v.1 - u.1)}, 0, by simpa using h2, by simp, by simp, by simp, ?_⟩
      have : 4 + t.val ≤ ∑ t : Fin 2, if v.1 - u.1 ∈ H.Gen t then 4 + t.val else 0 := by
        simpa only [h2, ite_true] using single_le_sum
          (f := fun t : Fin 2 => if v.1 - u.1 ∈ H.Gen t then 4 + t.val else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ t)
      simp only [score, wt, h1, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero,
        Multiset.sum_zero, true_and]
      omega
    · obtain ⟨ta, tb, ha, hb, ht⟩ : ∃ ta tb : Fin 2, a ∈ H.Gen ta ∧ b ∈ H.Gen tb ∧
          1 ≤ ta.val + tb.val := by
        rcases h with h | h
        · exact ⟨1, tb, h, hb, by simp⟩
        · exact ⟨ta, 1, ha, h, by simp⟩
      refine ⟨0, {(ta, a), (tb, b)}, by simp, by simp [ha, hb], by simp, ?_, ?_⟩
      · rw [← neg_sub u.1 v.1, e]; simp
      · simp only [score, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero]
        omega
    · refine ⟨0, {(ta, a), (tb, b), (tc, c)}, by simp, by simp [ha, hb, hc], by simp, ?_, ?_⟩
      · rw [← neg_sub u.1 v.1, e]; simp [add_assoc]
      · simp only [score, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero]
        omega
  choose L N h1 h2 h3 h4 h5 using hstep
  have hsnd : ((∑ i, L i).map Prod.snd).sum = ((∑ i, N i).map Prod.snd).sum := by
    have h8 : ∑ i, (((L i).map Prod.snd).sum - ((N i).map Prod.snd).sum) = 0 := by
      rw [sum_congr rfl fun i _ => h4 i, sum_sub_distrib,
        Equiv.sum_comp (finRotate k) fun i => (x i).1, sub_self]
    rw [sum_sub_distrib, sub_eq_zero] at h8
    have h9 : ∀ M : Fin k → Multiset (Fin 2 × H.X),
        ((∑ i, M i).map Prod.snd).sum = ∑ i, ((M i).map Prod.snd).sum := fun M =>
      map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Prod.snd)) M univ
    rw [h9, h9, h8]
  have hbal := H.balanced (∑ i, L i) (∑ i, N i)
    (fun z hz => by
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.1 hz
      exact h1 i z hi)
    (fun z hz => by
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.1 hz
      exact h2 i z hi)
    (by
      rw [Multiset.card_sum, Multiset.card_sum, ← sum_add_distrib]
      refine (sum_le_sum fun i _ => h3 i).trans ?_
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega) hsnd
  have h9 : ∀ M : Fin k → Multiset (Fin 2 × H.X), score H (∑ i, M i) = ∑ i, score H (M i) :=
    fun M => map_sum (Multiset.sumAddMonoidHom.comp ((Multiset.mapAddMonoidHom _).comp
      (Multiset.mapAddMonoidHom Prod.fst))) M univ
  have h10 : ∑ i, score H (L i) = ∑ i, score H (N i) := by
    rw [← h9, ← h9, score, score, hbal]
  have h11 := sum_le_sum fun i (_ : i ∈ univ) => h5 i
  rw [sum_add_distrib, sum_add_distrib, h10, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h11
  omega

/-- The total weight. -/
lemma sum_wt (s : ℕ) : ∑ e : (H.X × Fin s) × (H.X × Fin s), H.wt e =
    Fintype.card H.X * s * (3 * (s - 1) + 13 * H.d) := by
  have h1 : ∀ a : H.X × Fin s, ∑ b : H.X × Fin s, H.wt (a, b) = 3 * (s - 1) + 13 * H.d := by
    rintro ⟨x, j⟩
    simp only [wt, sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type, sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [true_and]
      rw [← sum_filter, sum_const, smul_eq_mul, filter_ne, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, mul_comm]
    · rw [sum_comm, Fin.sum_univ_two]
      have h2 : ∀ t : Fin 2, (∑ b : H.X × Fin s, if j = b.2 ∧ b.1 - x ∈ H.Gen t then 4 + t.val
          else 0) = (2 - t.val) * H.d * (4 + t.val) := by
        intro t
        rw [Fintype.sum_prod_type, sum_comm,
          sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
        simp only [true_and]
        refine ((Equiv.subRight x).sum_comp fun g => if g ∈ H.Gen t then 4 + t.val else 0).trans ?_
        rw [← sum_filter, sum_const, smul_eq_mul, ← H.card_gen]
        congr 2
        ext g; simp
      rw [h2, h2]
      simp only [Fin.val_zero, Fin.val_one]
      ring
  rw [Fintype.sum_prod_type, sum_congr rfl fun a _ => h1 a, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

end Host

end YusterAllK
