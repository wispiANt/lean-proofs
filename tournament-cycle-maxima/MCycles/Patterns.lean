module

public import MCycles.LemmaG
public import Mathlib.Data.Setoid.Basic

@[expose] public section

/-!
# Closed sequences sorted by their coincidences

A sequence `x : Fin m → V` has the pattern `Setoid.ker x`. The indicator of injectivity is
`1 - N + gs`, where `N` counts coincident pairs of indices and `gs` vanishes for patterns with
at most one coincidence.
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

set_option linter.unusedSectionVars false

/-- The weight of a closed sequence. -/
noncomputable def wk {V : Type*} (A : Matrix V V ℝ) {k : ℕ} (x : Fin (k + 1) → V) : ℝ :=
  ∏ i, (1 + A (x i) (x (i + 1)))

instance (α : Type*) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun s : Setoid α => (s.r : α → α → Prop)) fun s t h => by
    ext a b; exact iff_of_eq (congrFun (congrFun h a) b)
noncomputable instance (α : Type*) [Finite α] : Fintype (Setoid α) := Fintype.ofFinite _
noncomputable instance {α : Type*} [Finite α] (s : Setoid α) : Fintype (Quotient s) :=
  Fintype.ofFinite _

variable {m : ℕ}

/-- Coincident pairs of indices. -/
noncomputable def cp (s : Setoid (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ s.r p.1 p.2

noncomputable def gs (s : Setoid (Fin m)) : ℝ :=
  (if s = ⊥ then 1 else 0) - 1 + (cp s).card

theorem gs_zero (s : Setoid (Fin m)) (h : m ≤ Fintype.card (Quotient s) + 1) : gs s = 0 := by
  by_cases e : s = ⊥
  · subst e
    have : cp (⊥ : Setoid (Fin m)) = ∅ := by
      rw [cp, filter_eq_empty_iff]
      rintro ⟨a, b⟩ - ⟨h1, h2⟩
      have : a = b := h2
      exact absurd this h1.ne
    simp [gs, this]
  · have : ∃ a b, a ≠ b ∧ s.r a b := by
      by_contra hc
      push Not at hc
      apply e
      ext a b
      constructor
      · intro g; by_contra ne; exact hc a b ne g
      · intro g; have g : a = b := g; rw [g]
    obtain ⟨a, b, ab, sab⟩ := this
    let f : {l : Fin m // l ≠ b} → Quotient s := fun l => Quotient.mk s l
    have fs : Function.Surjective f := by
      intro q
      obtain ⟨l, rfl⟩ := Quotient.exists_rep q
      by_cases lb : l = b
      · subst lb; exact ⟨⟨a, ab⟩, Quotient.sound sab⟩
      · exact ⟨⟨l, lb⟩, rfl⟩
    have cd : Fintype.card {l : Fin m // l ≠ b} = m - 1 := by simp
    have c1 := Fintype.card_le_of_surjective f fs
    have mpos : 0 < m := b.pos
    have fi : Function.Injective f :=
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨fs, by omega⟩).1
    have uniq : ∀ i, i ≠ b → s.r i b → i = a := by
      intro i ib h1
      have : f ⟨i, ib⟩ = f ⟨a, ab⟩ := Quotient.sound (s.trans h1 (s.symm sab))
      exact congrArg Subtype.val (fi this)
    have : cp s = {(min a b, max a b)} := by
      ext ⟨i, j⟩
      simp only [cp, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases ib : i = b
        · have ja := uniq j (fun e => h1.ne (ib.trans e.symm)) (ib ▸ s.symm h2)
          subst ib ja
          exact ⟨(min_eq_right h1.le).symm, (max_eq_left h1.le).symm⟩
        · by_cases jb : j = b
          · have ia := uniq i ib (jb ▸ h2)
            subst jb ia
            exact ⟨(min_eq_left h1.le).symm, (max_eq_right h1.le).symm⟩
          · have : f ⟨i, ib⟩ = f ⟨j, jb⟩ := Quotient.sound h2
            exact absurd (congrArg Subtype.val (fi this)) h1.ne
      · rintro ⟨rfl, rfl⟩
        refine ⟨min_lt_max.mpr ab, ?_⟩
        rcases le_total a b with g | g
        · rw [min_eq_left g, max_eq_right g]; exact sab
        · rw [min_eq_right g, max_eq_left g]; exact s.symm sab
    simp [gs, e, this]

/-- Sequences with a given pattern are the injective functions on the quotient. -/
theorem sum_pattern {V : Type*} [Fintype V] [DecidableEq V] (s : Setoid (Fin m))
    (f : (Fin m → V) → ℝ) :
    ∑ x : Fin m → V, (if Setoid.ker x = s then f x else 0) =
      iS univ (fun y : Quotient s → V => f (y ∘ Quotient.mk s)) := by
  rw [iS, ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun y _ => y ∘ Quotient.mk s) (fun y hy => ?_) (fun y _ z _ e => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    ext a b
    have hy' : Function.Injective y := by
      have := hy.2; rwa [coe_univ, Set.injOn_univ] at this
    constructor
    · intro h; exact Quotient.exact (hy' h)
    · intro h; exact congrArg y (Quotient.sound h)
  · funext q
    obtain ⟨l, rfl⟩ := Quotient.exists_rep q
    exact congrFun e l
  · rw [mem_filter] at hx
    obtain ⟨-, hx⟩ := hx
    have rel : ∀ a b, s.r a b ↔ x a = x b := by intro a b; rw [← hx]; rfl
    refine ⟨Quotient.lift x fun a b h => (rel a b).mp h, ?_, ?_⟩
    · rw [mem_filter, coe_univ, Set.injOn_univ]
      refine ⟨mem_univ _, ?_⟩
      intro p q
      refine Quotient.inductionOn₂ p q fun a b h => Quotient.sound ((rel a b).mpr h)
    · funext i; rfl

theorem ker_bot {V : Type*} (x : Fin m → V) : Setoid.ker x = ⊥ ↔ Function.Injective x := by
  constructor
  · intro h a b e
    have : (Setoid.ker x).r a b := e
    rw [h] at this; exact this
  · intro h; ext a b
    exact ⟨fun e => h e, fun e => congrArg x e⟩

/-- A product of signs along edges of a graph. -/
theorem prod_edges {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type*} (T : Finset κ) (f g : κ → ι)
    (hfg : ∀ i ∈ T, f i ≠ g i) : ∃ ε H, Sg ε ∧ Ori univ H ∧
      (∀ v, dg H v ≤ (T.filter fun i => f i = v).card + (T.filter fun i => g i = v).card) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (y : ι → V), IsSgn A →
        Set.InjOn y (univ : Finset ι) → ∏ i ∈ T, A (y (f i)) (y (g i)) = ε * aH H A y := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, ∅, Or.inl rfl, fun p hp => by simp at hp, fun v => by simp [dg, nb], ?_⟩
    intro V _ _ A y _ _; simp [aH]
  | insert a T ha ih =>
    obtain ⟨ε, H, e, o, d, q⟩ := ih fun i hi => hfg i (mem_insert_of_mem hi)
    obtain ⟨ε', H', e', o', d', q'⟩ := push o (mem_univ (f a)) (mem_univ (g a))
      (hfg a (mem_insert_self _ _))
    refine ⟨ε * ε', H', e.mul e', o', fun v => ?_, fun V _ _ A y hA inj => ?_⟩
    · have h1 := d v
      have h2 := d' v
      rw [filter_insert, filter_insert]
      have n1 : a ∉ T.filter fun i => f i = v := fun h => ha (mem_filter.mp h).1
      have n2 : a ∉ T.filter fun i => g i = v := fun h => ha (mem_filter.mp h).1
      by_cases c1 : f a = v <;> by_cases c2 : g a = v
      · exact absurd (c1.trans c2.symm) (hfg a (mem_insert_self _ _))
      all_goals
        simp only [c1, c2, eq_comm (a := v), true_or, or_true, or_self, ite_true, ite_false,
          card_insert_of_notMem n1, card_insert_of_notMem n2] at h2 ⊢
        omega
    · rw [prod_insert ha, q V A y hA inj, mul_left_comm, q' V A y hA inj]; ring

/-- The sum over the sequences with a pattern of loss at least two. -/
theorem pattern_good {k : ℕ} (s : Setoid (Fin (k + 1)))
    (hs : Fintype.card (Quotient s) + 2 ≤ k + 1) :
    Good (k + 1) (fun n A => iS univ (fun y : Quotient s → Fin n => wk A (y ∘ Quotient.mk s))) := by
  set c := Fintype.card (Quotient s) with hc
  let f : Fin (k + 1) → Quotient s := Quotient.mk s
  let g : Fin (k + 1) → Quotient s := fun i => Quotient.mk s (i + 1)
  have key : ∀ T ∈ (univ : Finset (Fin (k + 1))).powerset, Good (k + 1)
      (fun n A => iS univ (fun y : Quotient s → Fin n => ∏ i ∈ T, A (y (f i)) (y (g i)))) := by
    intro T _
    by_cases hT : ∃ i ∈ T, f i = g i
    · obtain ⟨i, hi, e⟩ := hT
      refine Good.zero.congr fun n A _ hA => ?_
      have : ∀ y : Quotient s → Fin n, ∏ i ∈ T, A (y (f i)) (y (g i)) = 0 := fun y =>
        prod_eq_zero hi (by rw [e, hA.diag])
      simp [this, iS]
    · push Not at hT
      obtain ⟨ε, H, e, o, d, q⟩ := prod_edges T f g hT
      have fib : ∑ v, (univ.filter fun i => f i = v).card = k + 1 := by
        rw [← card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (k + 1)))) (t := univ)
          (fun _ _ => mem_univ _)]
        simp
      have pos : ∀ v, 1 ≤ (univ.filter fun i => f i = v).card := by
        intro v
        obtain ⟨i, hi⟩ := Quotient.exists_rep v
        exact card_pos.mpr ⟨i, by simp [f, hi]⟩
      have dle : ∀ v, dg H v ≤ 2 * (univ.filter fun i => f i = v).card := by
        intro v
        refine (d v).trans ?_
        have a : (T.filter fun i => f i = v).card ≤ (univ.filter fun i => f i = v).card :=
          card_le_card (filter_subset_filter _ (subset_univ _))
        have b : (T.filter fun i => g i = v).card ≤ (univ.filter fun i => f i = v).card := by
          refine card_le_card_of_injOn (fun i => i + 1) (fun i hi => ?_) fun i _ j _ h => ?_
          · have := (mem_filter.mp hi).2
            simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and]; exact this
          · exact add_right_cancel h
        omega
      have L : Lf univ (dg H) ≤ k + 1 - c := by
        have a : Lf univ (dg H) + c ≤ k + 1 := by
          have e1 : c = ∑ _v : Quotient s, 1 := by simp [hc]
          have e2 : ∑ v, ((dg H v - 1) / 2 + 1) ≤ ∑ v, (univ.filter fun i => f i = v).card := by
            refine sum_le_sum fun v _ => ?_
            have := dle v; have := pos v; omega
          rw [sum_add_distrib, ← e1, fib] at e2
          exact e2
        omega
      have G := TS_good univ (k + 1 - c) H (by omega) o L
      rw [show Fintype.card (Quotient s) + (k + 1 - c) = k + 1 by omega] at G
      refine (G.smul ε).congr fun n A _ hA => ?_
      rw [TS, ← iS_mul]
      exact iS_congr fun y inj => (q _ A y hA inj).symm
  refine (Good.sum _ _ key).congr fun n A _ _ => ?_
  rw [← iS_sum]
  refine iS_congr fun y _ => ?_
  rw [← prod_one_add]; rfl

/-- The total contribution of the patterns of loss at least two. -/
noncomputable def GG (k : ℕ) : Fn := fun n A =>
  ∑ s ∈ univ.filter (fun s : Setoid (Fin (k + 1)) => Fintype.card (Quotient s) + 2 ≤ k + 1),
    gs s * iS univ (fun y : Quotient s → Fin n => wk A (y ∘ Quotient.mk s))

theorem GG_good (k : ℕ) : Good (k + 1) (GG k) :=
  Good.sum _ _ fun s hs => (pattern_good s (mem_filter.mp hs).2).smul (gs s)

/-- The number of coincident pairs of a sequence. -/
noncomputable def cn {V : Type*} (x : Fin m → V) : ℝ :=
  ∑ p : Fin m × Fin m, if p.1 < p.2 ∧ x p.1 = x p.2 then 1 else 0

theorem inj_split (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ x : Fin (k + 1) → Fin n, (if Function.Injective x then wk A x else 0) =
      ∑ x : Fin (k + 1) → Fin n, wk A x - ∑ x : Fin (k + 1) → Fin n, cn x * wk A x + GG k n A := by
  have e : GG k n A = ∑ x : Fin (k + 1) → Fin n, gs (Setoid.ker x) * wk A x := by
    have a : ∀ x : Fin (k + 1) → Fin n, gs (Setoid.ker x) * wk A x =
        ∑ s : Setoid (Fin (k + 1)), if Setoid.ker x = s then gs s * wk A x else 0 := by
      intro x; rw [sum_ite_eq]; simp
    simp only [a]
    rw [sum_comm, GG, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_pattern s (fun x => gs s * wk A x), iS_mul]
    split_ifs with h
    · rfl
    · rw [gs_zero s (by omega), zero_mul]
  rw [e, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have c : cn x = (cp (Setoid.ker x)).card := by
    rw [cn, cp, card_filter]; push_cast
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2 ∧ x p.1 = x p.2
    · rw [ite_eq_left h]; exact (ite_eq_left h).symm
    · rw [ite_eq_right h]; exact (ite_eq_right h).symm
  rw [gs, ker_bot, c]
  split_ifs <;> ring

end SavchenkoEight
