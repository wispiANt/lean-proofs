module

public import YS.Pattern
public import YS.Duality
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # The host and the digraph

The host is a finite abelian group with `n + 1` sets of generators. A closing arc `u → v` is added
whenever a path `v → ⋯ → u` of `m` generators spells a closed word. -/

namespace YusterSharp

open Finset
open scoped Classical

/-- A quasi-random Cayley digraph with `n + 1` types of generators. -/
structure Host {n : ℕ} (m : ℕ) (w : Fin (n + 1) → ℕ) (ε : ℝ) where
  /-- vertices -/
  X : Type
  [grp : AddCommGroup X]
  [fin : Fintype X]
  /-- generators of each type -/
  Gen : Fin (n + 1) → Finset X
  /-- degree scale -/
  d : ℕ
  d_pos : 0 < d
  card_gen : ∀ t, #(Gen t) = w t * d
  /-- short relations between generators use every type equally often on both sides -/
  balanced : ∀ L L' : Multiset (Fin (n + 1) × X), (∀ z ∈ L, z.2 ∈ Gen z.1) → (∀ z ∈ L', z.2 ∈ Gen z.1) →
    Multiset.card L + Multiset.card L' ≤ (m + 1) * m →
    (L.map Prod.snd).sum = (L'.map Prod.snd).sum → L.map Prod.fst = L'.map Prod.fst
  mixing : ∀ t (P Q : Finset X), (#((P ×ˢ Gen t).filter fun z => z.1 + z.2 ∈ Q) : ℝ) ≤
    w t * d * #P * #Q / Fintype.card X + ε * Fintype.card X * d
  /-- few paths of `m` generators have the same ends -/
  mult : ∀ (x : X) (T : Finset (List X)),
    (∀ l ∈ T, l.length = m ∧ (∀ g ∈ l, ∃ t, g ∈ Gen t) ∧ l.sum = x) → (#T : ℝ) ≤ ε * d ^ (m - 1)

attribute [instance] Host.grp Host.fin

namespace Host

variable {n m K : ℕ} {w : Fin (n + 1) → ℕ} {ε : ℝ} (H : Host m w ε)

/-- `l` is a list of generators that spells `u`. -/
def Spells (u : List (Fin (n + 1))) (l : List H.X) : Prop := List.Forall₂ (fun t g => g ∈ H.Gen t) u l

/-- The digraph: arcs of the host and closing arcs. -/
def digraph (K : ℕ) : Digraph H.X where
  Adj a b := (∃ t, b - a ∈ H.Gen t) ∨ ∃ u l, Closed m K u ∧ H.Spells u l ∧ a = b + l.sum

variable {H}

lemma Spells.zip {u : List (Fin (n + 1))} {l : List H.X} (h : H.Spells u l) :
    ∃ L : Multiset (Fin (n + 1) × H.X), (∀ z ∈ L, z.2 ∈ H.Gen z.1) ∧ Multiset.card L = l.length ∧
      L.map Prod.fst = u ∧ L.map Prod.snd = l := by
  induction h with
  | nil => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | @cons t g u l h _ ih =>
    obtain ⟨L, h1, h2, h3, h4⟩ := ih
    refine ⟨(t, g) ::ₘ L, ?_, by simp [h2], by simp [h3], by simp [h4]⟩
    intro z hz
    rcases Multiset.mem_cons.1 hz with rfl | hz
    exacts [h, h1 z hz]

/-- A short nonempty list of generators has nonzero sum. -/
lemma sum_ne_zero {l : List H.X} (hl : ∀ g ∈ l, ∃ t, g ∈ H.Gen t) (h0 : l ≠ [])
    (hle : l.length ≤ (m + 1) * m) : l.sum ≠ 0 := by
  intro hs
  have hsp : ∃ u, H.Spells u l := by
    clear h0 hle hs
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons g l ih =>
      obtain ⟨u, hu⟩ := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
      obtain ⟨t, ht⟩ := hl g List.mem_cons_self
      exact ⟨t :: u, .cons ht hu⟩
  obtain ⟨u, hu⟩ := hsp
  obtain ⟨L, h1, h2, h3, h4⟩ := hu.zip
  have := H.balanced L 0 h1 (by simp) (by simpa [h2] using hle) (by simp [h4, hs])
  have h5 := congrArg Multiset.card this
  simp only [Multiset.card_map, h2, Multiset.map_zero, Multiset.card_zero] at h5
  exact h0 (List.length_eq_zero_iff.1 h5)

lemma gen_disjoint (hm : 1 ≤ m) {t t' : Fin (n + 1)} {g : H.X} (h : g ∈ H.Gen t) (h' : g ∈ H.Gen t') :
    t = t' := by
  have := H.balanced {(t, g)} {(t', g)} (by simpa using h) (by simpa using h')
    (by simp only [Multiset.card_singleton]; nlinarith) (by simp)
  simpa using this

lemma Spells.mem {u : List (Fin (n + 1))} {l : List H.X} (h : H.Spells u l) :
    ∀ g ∈ l, ∃ t, g ∈ H.Gen t := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    exacts [⟨_, h⟩, ih g hg]

/-- A closing arc is not opposite to an arc of the host. -/
lemma host_ne_sum (hm : 2 ≤ m) {t : Fin (n + 1)} {g : H.X} (hg : g ∈ H.Gen t) {u : List (Fin (n + 1))}
    {l : List H.X} (hu : Closed m K u) (hl : H.Spells u l) : g ≠ l.sum := by
  intro h
  obtain ⟨L, h1, h2, h3, h4⟩ := hl.zip
  have hlen : l.length = m := hl.length_eq ▸ hu.1
  have := H.balanced {(t, g)} L (by simpa using hg) h1
    (by rw [h2, hlen, Multiset.card_singleton]; nlinarith) (by simp [h4, h])
  have h5 := congrArg Multiset.card this
  rw [Multiset.card_map, Multiset.card_map, h2, hlen, Multiset.card_singleton] at h5
  omega

/-- The digraph has no 2-cycles. -/
lemma asymm (hm : 2 ≤ m) {a b : H.X} (h : (H.digraph K).Adj a b) : ¬ (H.digraph K).Adj b a := by
  intro h'
  rcases h with ⟨t, h⟩ | ⟨u, l, hu, hl, h⟩ <;> rcases h' with ⟨t', h'⟩ | ⟨u', l', hu', hl', h'⟩
  · refine sum_ne_zero (H := H) (l := [b - a, a - b]) (fun g hg => ?_) (by simp)
      (by simp only [List.length_cons, List.length_nil]; nlinarith) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    exacts [⟨t, h⟩, ⟨t', h'⟩]
  · exact host_ne_sum hm h hu' hl' (by rw [h']; abel)
  · exact host_ne_sum hm h' hu hl (by rw [h]; abel)
  · have h1 : l.length = m := hl.length_eq ▸ hu.1
    have h2 : l'.length = m := hl'.length_eq ▸ hu'.1
    refine sum_ne_zero (H := H) (l := l ++ l') (fun g hg => ?_) ?_ ?_ ?_
    · rcases List.mem_append.1 hg with hg | hg
      exacts [hl.mem g hg, hl'.mem g hg]
    · intro h3
      have := congrArg List.length h3
      rw [List.length_append, List.length_nil] at this
      omega
    · rw [List.length_append, h1, h2]; nlinarith
    · rw [List.sum_append, eq_sub_of_add_eq' h.symm, eq_sub_of_add_eq' h'.symm]; abel

/-! ## The fractional cover -/

/-- `x 0 → x 1 → ⋯ → x (k - 1) → x 0` is a directed `k`-cycle of a digraph. -/
def _root_.YusterSharp.VCycle {V : Type*} (D : Digraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  Function.Injective x ∧ ∀ i, D.Adj (x i) (x (finRotate k i))

/-- `U` meets every directed `k`-cycle of a digraph. -/
def _root_.YusterSharp.VCover {V : Type*} (k : ℕ) (D : Digraph V) (U : Finset (V × V)) : Prop :=
  ∀ x : Fin k → V, VCycle D x → ∃ i, (x i, x (finRotate k i)) ∈ U

/-- Weight of an ordered pair of vertices. -/
noncomputable def arcWt (H : Host m w ε) (e : H.X × H.X) : ℕ :=
  ∑ t, if e.2 - e.1 ∈ H.Gen t then t.val else 0

/-- Every directed `(m + 1)`-cycle has weight at least `K`. -/
lemma cycle_weight (hm : 1 ≤ m) (x : Fin (m + 1) → H.X) (hx : VCycle (H.digraph K) x) :
    K ≤ ∑ i, H.arcWt (x i, x (finRotate (m + 1) i)) := by
  have hstep : ∀ i, ∃ (L N : Multiset (Fin (n + 1) × H.X)) (b : ℕ),
      (∀ z ∈ L, z.2 ∈ H.Gen z.1) ∧ (∀ z ∈ N, z.2 ∈ H.Gen z.1) ∧
      Multiset.card L + b = 1 ∧ Multiset.card N = m * b ∧
      (L.map Prod.snd).sum - (N.map Prod.snd).sum = x (finRotate (m + 1) i) - x i ∧
      ((L.map Prod.fst).map Fin.val).sum ≤ H.arcWt (x i, x (finRotate (m + 1) i)) ∧
      K * b ≤ ((N.map Prod.fst).map Fin.val).sum := by
    intro i
    rcases hx.2 i with ⟨t, h⟩ | ⟨u, l, hu, hl, h⟩
    · refine ⟨{(t, x (finRotate (m + 1) i) - x i)}, 0, 0, by simpa using h, by simp, by simp,
        by simp, by simp, ?_, by simp⟩
      simp only [Multiset.map_singleton, Multiset.sum_singleton, arcWt]
      have := single_le_sum (f := fun t => if x (finRotate (m + 1) i) - x i ∈ H.Gen t then t.val
        else 0) (fun _ _ => Nat.zero_le _) (mem_univ t)
      simpa only [h, ite_true] using this
    · obtain ⟨N, h1, h2, h3, h4⟩ := hl.zip
      refine ⟨0, N, 1, by simp, h1, by simp, ?_, ?_, by simp, ?_⟩
      · rw [h2, ← hl.length_eq, hu.1, mul_one]
      · rw [h4, h]; simp
      · rw [h3, Multiset.map_coe, Multiset.sum_coe]
        rw [mul_one]
        exact hu.2
  choose L N b h1 h2 h3 h4 h5 h6 h7 using hstep
  have hcard : ∑ i, Multiset.card (L i) + ∑ i, b i = m + 1 := by
    rw [← sum_add_distrib, sum_congr rfl fun i _ => h3 i]; simp
  have hcN : ∑ i, Multiset.card (N i) = m * ∑ i, b i := by
    rw [sum_congr rfl fun i _ => h4 i, mul_sum]
  have hsnd : ((∑ i, L i).map Prod.snd).sum = ((∑ i, N i).map Prod.snd).sum := by
    have h8 : ∑ i, (((L i).map Prod.snd).sum - ((N i).map Prod.snd).sum) = 0 := by
      rw [sum_congr rfl fun i _ => h5 i, sum_sub_distrib, Equiv.sum_comp (finRotate (m + 1)) x,
        sub_self]
    rw [sum_sub_distrib, sub_eq_zero] at h8
    have h9 : ∀ M : Fin (m + 1) → Multiset (Fin (n + 1) × H.X),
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
      rw [Multiset.card_sum, Multiset.card_sum, hcN]
      have h8 := Nat.le_mul_of_pos_left (∑ i, Multiset.card (L i)) hm
      have h9 : m * (∑ i, Multiset.card (L i) + ∑ i, b i) = m * (m + 1) := by rw [hcard]
      nlinarith) hsnd
  have hc := congrArg Multiset.card hbal
  rw [Multiset.card_map, Multiset.card_map, Multiset.card_sum, Multiset.card_sum, hcN] at hc
  have hb : 1 ≤ ∑ i, b i := by
    by_contra h
    have : ∑ i, b i = 0 := by omega
    rw [this] at hc hcard
    omega
  have hw := congrArg (fun M => (Multiset.map Fin.val M).sum) hbal
  have h9 : ∀ M : Fin (m + 1) → Multiset (Fin (n + 1) × H.X),
      (((∑ i, M i).map Prod.fst).map Fin.val).sum = ∑ i, (((M i).map Prod.fst).map Fin.val).sum :=
    fun M => map_sum (Multiset.sumAddMonoidHom.comp ((Multiset.mapAddMonoidHom Fin.val).comp
      (Multiset.mapAddMonoidHom Prod.fst))) M univ
  simp only [h9] at hw
  calc K ≤ K * ∑ i, b i := Nat.le_mul_of_pos_right _ hb
    _ = ∑ i, K * b i := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun i _ => h7 i
    _ = _ := hw.symm
    _ ≤ _ := sum_le_sum fun i _ => h6 i

lemma sum_arcWt : ∑ e, H.arcWt e = Fintype.card H.X * H.d * ∑ t, w t * t.val := by
  have h1 : ∀ (t : Fin (n + 1)) (a : H.X), (∑ b : H.X, if b - a ∈ H.Gen t then t.val else 0) =
      w t * H.d * t.val := by
    intro t a
    refine ((Equiv.subRight a).sum_comp fun g => if g ∈ H.Gen t then t.val else 0).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, ← H.card_gen]
    congr 2
    ext g; simp
  simp only [arcWt]
  rw [Fintype.sum_prod_type]
  simp only
  rw [sum_congr rfl fun a _ => sum_comm, sum_congr rfl fun a _ => sum_congr rfl fun t _ => h1 t a,
    sum_const, card_univ, smul_eq_mul, mul_sum, mul_sum]
  exact sum_congr rfl fun t _ => by ring

end Host

end YusterSharp
