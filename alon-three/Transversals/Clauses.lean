module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

@[expose] public section

-- Frequencies
section
/-
"Linear transversals via nested blocks", Sections 1 and 6.
A stand-alone finite calculation for assigning short clauses to physical blocks.
The type I indexes occurrences, so equal clauses need not be merged. Zero
masses are allowed but never assigned. All estimates hold simultaneously
for every set of false occurrences, hence for every possible table.

Section 1 uses distribute and install. Section 6 uses encode_iff for honest
tables, and false_clause, draw_law and sample to derive sample_circuit.
All gates in one sampled circuit use one private wiring and read the actual
shared input bits. Different tapes may have different numbers of gates.

Only Mathlib is imported. The graph operation, field test, circuit size and
asymptotic choice of parameters are separate from these finite statements.
-/

open Finset
open scoped Classical
namespace ShortClauses.Frequencies

variable {I D : Type} [Fintype I] [Fintype D]

/-- The positive part of the finite distribution. -/
noncomputable def support (μ : I → ℝ) : Finset I := univ.filter (fun i => 0 < μ i)

/-- Place one supported occurrence on each physical block in D, first filling
the floor quotas and then any leftover blocks. For every set of total mass at
least ω the number assigned is strictly greater than ω times half the volume. -/
theorem distribute [DecidableEq I] (μ : I → ℝ) (mass : ∑ i, μ i = 1) (pos : ∀ i, 0 ≤ μ i)
    (ω : ℝ) (room : ((support μ).card : ℝ) < ω * Fintype.card D / 2) :
    ∃ assign : D → I, (∀ d, 0 < μ (assign d)) ∧
      (∀ i, ⌊(Fintype.card D : ℝ) * μ i⌋₊ ≤ (univ.filter (fun d => assign d = i)).card) ∧
      ∀ s : Finset I, ω ≤ ∑ i ∈ s, μ i →
        ω * Fintype.card D / 2 < ((univ.filter (fun d => assign d ∈ s)).card : ℝ) := by
  let r := (Fintype.card D : ℝ)
  let n (i : I) := ⌊r * μ i⌋₊
  have rpos : 0 ≤ r := Nat.cast_nonneg _
  have fit : Fintype.card (Σ i, Fin (n i)) ≤ Fintype.card D := by
    have rb : (∑ i, (n i : ℝ)) ≤ r := by
      calc
        _ ≤ ∑ i, r * μ i := sum_le_sum fun i _ => Nat.floor_le (mul_nonneg rpos (pos i))
        _ = r := by rw [← mul_sum, mass, mul_one]
    simp only [Fintype.card_sigma, Fintype.card_fin]
    unfold r at rb
    exact_mod_cast rb
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < μ i := by
    by_contra! h
    exact not_le.mpr zero_lt_one (mass ▸ sum_nonpos (s := univ) (fun i _ => h i))
  let fallback := fun _ : D => i₀
  let a := Function.extend f Sigma.fst fallback
  have supported (d : D) : 0 < μ (a d) := by
    by_cases h : ∃ x, f x = d
    · obtain ⟨⟨i,l⟩,rfl⟩ := h
      rw [show a (f ⟨i,l⟩) = i from f.injective.extend_apply Sigma.fst fallback ⟨i,l⟩]
      apply lt_of_le_of_ne (pos i)
      intro hz
      have hl := l.isLt
      simp [n, ← hz] at hl
    · simpa [a, Function.extend, h, fallback] using hi₀
  have quota (i : I) : n i ≤ (univ.filter (fun d => a d = i)).card := by
    let g : Fin (n i) → D := fun l => f ⟨i,l⟩
    have inj : Function.Injective g := fun _ _ h => eq_of_heq (Sigma.mk.inj (f.injective h)).2
    have inc : univ.image g ⊆ univ.filter (fun d => a d = i) := by
      intro d hd
      obtain ⟨l,_,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _, f.injective.extend_apply Sigma.fst fallback ⟨i,l⟩⟩
    simpa [card_image_of_injective _ inj] using card_le_card inc
  refine ⟨a, supported, quota, ?_⟩
  intro s hs
  let t := s ∩ support μ
  have ht : (∑ i ∈ t, μ i) = ∑ i ∈ s, μ i := by
    apply sum_subset inter_subset_left
    intro i hi h
    exact le_antisymm (le_of_not_gt fun hpos =>
      h (mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩)) (pos i)
  have size : (t.card : ℝ) < ω * r / 2 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card inter_subset_right)) room
  have estimate : r * (∑ i ∈ t, μ i) ≤
      ((univ.filter (fun d => a d ∈ s)).card : ℝ) + t.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ t, (((univ.filter (fun d => a d = i)).card : ℝ) + 1) := by
        apply sum_le_sum
        intro i _
        exact (Nat.lt_floor_add_one (r * μ i)).le.trans
          (add_le_add_left (Nat.cast_le.mpr (quota i)) 1)
      _ = ((univ.filter (fun d => a d ∈ t)).card : ℝ) + t.card := by
        rw [sum_add_distrib, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ _ := by
        apply add_le_add_left
        apply Nat.cast_le.mpr
        apply card_le_card
        intro d hd
        exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hd).2).1⟩
  rw [ht] at estimate
  change ω * r / 2 < _
  linarith [mul_le_mul_of_nonneg_left hs rpos]

/-- A literal requests a specified Boolean value at its address. -/
abbrev Clause (B : Type) := Fin 3 → B × Bool

def Holds {B : Type} (m : B → Bool) (q : Clause B) : Prop :=
  ∃ j, m (q j).1 = (q j).2

/-- Assign clauses to every sender c before any Boolean table m is read.
The integer bound and the bad sets have the shapes needed by Rules.room and
Rules.Prices.frequency in ClauseCover. Here 1/Q is a lower bound for the gap.
The predicate active can incorporate any fixed decoding and fallback. -/
theorem install {C B : Type} (μ : C → I → ℝ) (q : C → I → Clause B)
    (mass : ∀ c, ∑ i, μ c i = 1) (pos : ∀ c i, 0 ≤ μ c i)
    (active : (B → Bool) → C → Prop)
    (Q : ℕ) (qp : 0 < Q)
    (room : ∀ c, 2 * Q * (support (μ c)).card < Fintype.card D)
    (reject : ∀ m c, active m c →
      1 / (Q : ℝ) ≤ ∑ i ∈ univ.filter (fun i => ¬Holds m (q c i)), μ c i) :
    ∃ (placed : C → D → Clause B) (faults : ℕ),
      Fintype.card D < 2 * Q * faults ∧
      (∀ m c, (∀ i, 0 < μ c i → Holds m (q c i)) → ∀ d, Holds m (placed c d)) ∧
      ∀ m c, active m c →
        ∃ bad : Finset D, faults ≤ bad.card ∧ ∀ d ∈ bad, ¬Holds m (placed c d) := by
  have pq : (0 : ℝ) < Q := by exact_mod_cast qp
  have scale (k : ℕ) : 1 / (Q : ℝ) * Fintype.card D / 2 < (k : ℝ) ↔
      Fintype.card D < 2 * Q * k := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ pq]
    rw [show (k : ℝ) * 2 * Q = 2 * Q * k by ring]
    norm_cast
  have enough (c : C) : ((support (μ c)).card : ℝ) < 1 / (Q : ℝ) * Fintype.card D / 2 := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      lt_div_iff₀ pq]
    rw [show ((support (μ c)).card : ℝ) * 2 * Q = 2 * Q * (support (μ c)).card by ring]
    exact_mod_cast room c
  choose a ha using fun c => distribute (μ c) (mass c) (pos c) _ (enough c)
  let faults := Fintype.card D / (2 * Q) + 1
  have two : 0 < 2 * Q := Nat.mul_pos (by decide) qp
  refine ⟨fun c d => q c (a c d), faults, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm (2 * Q)]
    exact (Nat.div_lt_iff_lt_mul two).mp (Nat.lt_succ_self _)
  · intro m c ok d
    exact ok _ ((ha c).1 d)
  · intro m c act
    let s := univ.filter (fun i => ¬Holds m (q c i))
    have low := (scale _).mp ((ha c).2.2 s (reject m c act))
    refine ⟨univ.filter (fun d => a c d ∈ s), ?_, ?_⟩
    · rw [Nat.mul_comm (2 * Q)] at low
      exact (Nat.div_lt_iff_lt_mul two).mpr low
    · exact fun _ hd => (mem_filter.mp (mem_filter.mp hd).2).2

/-- A deterministic two-input gate with all wires addressed in the same table.
An ignored input can implement a unary or constant operation. -/
structure Gate (B : Type) where
  x : B
  y : B
  out : B
  op : Bool → Bool → Bool

/-- Four clauses per gate, indexed by the two input values, and one unit
clause (repeated three times) for the required output. -/
def encode {B G : Type} (gs : G → Gate B) (out : B) : Option (G × Bool × Bool) → Clause B
  | none => fun _ => (out, true)
  | some (g, a, b) => fun j =>
    if j = 0 then ((gs g).x, !a)
    else if j = 1 then ((gs g).y, !b)
    else ((gs g).out, (gs g).op a b)

/-- A wire labelling satisfies all the clauses exactly when it certifies an
accepting computation. In particular any incorrectly labelled gate forces a
false clause, even if some input addresses coincide. -/
theorem encode_iff {B G : Type} (gs : G → Gate B) (out : B) (m : B → Bool) :
    (∀ j, Holds m (encode gs out j)) ↔
      m out = true ∧ ∀ g, m (gs g).out = (gs g).op (m (gs g).x) (m (gs g).y) := by
  constructor
  · intro h
    refine ⟨by simpa [Holds, encode] using h none, ?_⟩
    intro g
    obtain ⟨j,hj⟩ := h (some (g, m (gs g).x, m (gs g).y))
    fin_cases j <;> simp [encode] at hj
    exact hj
  · rintro ⟨z,correct⟩ (_ | ⟨g,a,b⟩)
    · exact ⟨0,z⟩
    have flip {u v : Bool} (h : u ≠ v) : u = !v := by
      cases u <;> cases v <;> simp_all
    by_cases hx : m (gs g).x = a
    · by_cases hy : m (gs g).y = b
      · exact ⟨2, by simpa [encode,hx,hy] using correct g⟩
      · exact ⟨1, by simpa [encode] using flip hy⟩
    · exact ⟨0, by simpa [encode] using flip hx⟩

/-- If the joint computation on the actual inputs outputs false, every proposed
internal wire labelling falsifies at least one local clause. The order of wires
is any topological numbering. Here v gives the actual computation, while m is
the proposed table and must agree with v only on the input wires. -/
theorem false_clause {B G : Type} (gs : G → Gate B) (out : B) (rank : B → ℕ)
    (earlier : ∀ g, rank (gs g).x < rank (gs g).out ∧ rank (gs g).y < rank (gs g).out)
    (m v : B → Bool) (inputs : ∀ b, (∀ g, (gs g).out ≠ b) → m b = v b)
    (actual : ∀ g, v (gs g).out = (gs g).op (v (gs g).x) (v (gs g).y))
    (reject : v out = false) :
    ∃ j, ¬Holds m (encode gs out j) := by
  by_contra! sat
  obtain ⟨yes,correct⟩ := (encode_iff gs out m).mp sat
  have agree (b : B) : m b = v b := by
    induction b using (measure rank).wf.induction with
    | h b ih =>
      by_cases source : ∀ g, (gs g).out ≠ b
      · exact inputs b source
      push Not at source
      obtain ⟨g, rfl⟩ := source
      rw [correct g, actual g, ih _ (earlier g).1, ih _ (earlier g).2]
  rw [agree out, reject] at yes
  contradiction

section Sampling
variable {R : Type} [Fintype R] {J : R → Type}
  [∀ t, Fintype (J t)] [∀ t, Nonempty (J t)]

/-- A random tape t is followed by a uniform choice among its own clauses J t.
The different tapes may have different numbers of clauses. -/
noncomputable def draw (p : R → ℝ) (x : Σ t, J t) : ℝ :=
  p x.1 / Fintype.card (J x.1)

theorem draw_law (p : R → ℝ) (mass : ∑ t, p t = 1) (pos : ∀ t, 0 ≤ p t) :
    (∑ x : Σ t, J t, draw p x) = 1 ∧ ∀ x : Σ t, J t, 0 ≤ draw p x := by
  constructor
  · rw [Fintype.sum_sigma, ← mass]
    apply sum_congr rfl
    intro t _
    have ht : (Fintype.card (J t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (∑ _ : J t, p t / (Fintype.card (J t) : ℝ)) = p t
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ ht]
  · exact fun x => div_nonneg (pos x.1) (Nat.cast_nonneg _)

/-- If every rejecting tape forces at least one local failure, sampling one
clause retains at least the rejection mass divided by the maximum list length. -/
theorem sample (p : R → ℝ) (pos : ∀ t, 0 ≤ p t)
    (L : ℕ) (size : ∀ t, Fintype.card (J t) ≤ L)
    (reject : R → Prop) (bad : ∀ t, J t → Prop) [∀ t, DecidablePred (bad t)]
    (witness : ∀ t, reject t → ∃ j, bad t j) :
    (∑ t ∈ univ.filter reject, p t) / (L : ℝ) ≤
      ∑ x ∈ univ.filter (fun x : Σ t, J t => bad x.1 x.2), draw p x := by
  rw [div_eq_mul_inv, sum_mul, sum_filter, sum_filter, Fintype.sum_sigma]
  apply sum_le_sum
  intro t _
  have ok (j : J t) : 0 ≤ if bad t j then draw (J := J) p ⟨t,j⟩ else 0 := by
    split
    · exact div_nonneg (pos t) (Nat.cast_nonneg _)
    · exact le_rfl
  by_cases h : reject t
  · rw [ite_eq_left h, ← div_eq_mul_inv]
    obtain ⟨j,hj⟩ := witness t h
    have low := single_le_sum (fun k _ => ok k) (mem_univ j)
    rw [ite_eq_left hj] at low
    have ht : (0 : ℝ) < Fintype.card (J t) := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_div_of_nonneg_left (pos t) ht (Nat.cast_le.mpr (size t))).trans low
  · rw [ite_eq_right h]
    exact sum_nonneg (fun j _ => ok j)
end Sampling

/-- Each tape checks a joint test using at most L binary gates. The actual
computation v agrees with the proposed table m on the input bits. For any
rejection event the false-clause mass is at least its mass divided by 4L+1. -/
theorem sample_circuit {R B : Type} [Fintype R] {G : R → Type} [∀ t, Fintype (G t)]
    (p : R → ℝ) (pos : ∀ t, 0 ≤ p t) (L : ℕ) (size : ∀ t, Fintype.card (G t) ≤ L)
    (gs : ∀ t, G t → Gate B) (out : R → B) (rank : R → B → ℕ)
    (earlier : ∀ t g, rank t (gs t g).x < rank t (gs t g).out ∧
        rank t (gs t g).y < rank t (gs t g).out)
    (m : B → Bool) (v : R → B → Bool)
    (inputs : ∀ t b, (∀ g, (gs t g).out ≠ b) → m b = v t b)
    (actual : ∀ t g, v t (gs t g).out = (gs t g).op (v t (gs t g).x) (v t (gs t g).y))
    (reject : R → Prop) (failed : ∀ t, reject t → v t (out t) = false) :
    (∑ t ∈ univ.filter reject, p t) / ((4 * L + 1 : ℕ) : ℝ) ≤
      ∑ x ∈ univ.filter (fun x : Σ t, Option (G t × Bool × Bool) =>
        ¬Holds m (encode (gs x.1) (out x.1) x.2)), draw p x := by
  let J := fun t => Option (G t × Bool × Bool)
  have bound (t : R) : Fintype.card (J t) ≤ 4 * L + 1 := by
    simp only [J, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
    have := size t
    omega
  exact sample (J := J) p pos _ bound reject
    (fun t j => ¬Holds m (encode (gs t) (out t) j))
    (fun t h => false_clause _ _ _ (earlier t) m _ (inputs t) (actual t) (failed t h))

end ShortClauses.Frequencies
end

-- ProximityCode
section
/-
A short systematic binary code for the common record.
All counts are finite sums of natural numbers. The score for a pair of
words is two to the number of agreeing parity checks. Averaging this score
over all matrices and all distinct pairs avoids a probabilistic tail lemma.
-/

open Finset
namespace MaximumTransversals.Proximity

abbrev Word (l : ℕ) := Fin l → Bool
abbrev Rows (l : ℕ) := Fin (100*l)
abbrev Checks (l : ℕ) := Rows l → Word l
abbrev Positions (l : ℕ) := Fin l ⊕ Rows l

variable {l : ℕ}

def hits (r x : Word l) (i : Fin l) : ℕ := if r i && x i then 1 else 0

def parity (r x : Word l) : Bool := decide ((∑ i, hits r x i) % 2 = 1)

/-- The input bits, followed by 100 parity checks per input bit. -/
def encode (M : Checks l) (x : Word l) : Positions l → Bool :=
  Sum.elim x (fun j => parity (M j) x)

theorem code_length (l : ℕ) : Fintype.card (Positions l) = 101*l := by
  simp only [Positions, Rows, Fintype.card_sum, Fintype.card_fin]
  omega

def Separated (M : Checks l) : Prop :=
  ∀ x y, x ≠ y → Fintype.card (Positions l) ≤ 10 * hammingDist (encode M x) (encode M y)

def toggle (j : Fin l) (r : Word l) : Word l :=
  fun i => if i = j then !(r i) else r i

private theorem toggle_twice (j : Fin l) : Function.Involutive (toggle j) := by
  intro r
  funext i
  by_cases h : i = j <;> simp [toggle, h]

private theorem toggle_parity (j : Fin l) (r x : Word l) :
    parity (toggle j r) x = if x j then !(parity r x) else parity r x := by
  have rest : (∑ i ∈ univ.erase j, hits (toggle j r) x i) =
      ∑ i ∈ univ.erase j, hits r x i := by
    refine sum_congr rfl ?_
    intro i hi
    simp [hits, toggle, (mem_erase.mp hi).1]
  unfold parity
  rw [← sum_erase_add _ (hits (toggle j r) x) (mem_univ j),
      ← sum_erase_add _ (hits r x) (mem_univ j), rest]
  cases hx : x j <;> cases hr : r j <;>
    simp [hits, toggle, hx, hr] <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

def weight (x y r : Word l) : ℕ :=
  if parity r x = parity r y then 2 else 1

private theorem weight_sum {x y : Word l} (h : x ≠ y) :
    2 * (∑ r, weight x y r) = 3 * Fintype.card (Word l) := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h'
    exact h (funext h')
  let e := Equiv.ofBijective (toggle j) (toggle_twice j).bijective
  have pair (r : Word l) : weight x y r + weight x y (e r) = 3 := by
    change weight x y r + weight x y (toggle j r) = 3
    unfold weight
    rw [toggle_parity, toggle_parity]
    cases hx : x j <;> cases hy : y j <;> simp [hx,hy] at hj
    all_goals cases parity r x <;> cases parity r y <;> decide
  calc
    _ = (∑ r, weight x y r) + (∑ r, weight x y (e r)) := by
      rw [e.sum_comp, two_mul]
    _ = ∑ _r : Word l, 3 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun r _ => pair r
    _ = _ := by simp [Nat.mul_comm]

def score (M : Checks l) (x y : Word l) : ℕ :=
  ∏ j, weight x y (M j)

private theorem score_sum {x y : Word l} (h : x ≠ y) :
    2^(100*l) * (∑ M : Checks l, score M x y) =
    3^(100*l) * Fintype.card (Checks l) := by
  have expand := Fintype.prod_sum (κ := fun _ : Rows l => Word l)
    (fun _ : Rows l => weight x y)
  simp only [prod_const, card_univ, Rows, Fintype.card_fin] at expand
  unfold score
  rw [← expand, ← Nat.mul_pow, weight_sum h, Nat.mul_pow]
  simp only [Checks, Rows, Fintype.card_fun, Fintype.card_fin]

private theorem extract {M : Checks l} {x y : Word l} (h : score M x y < 2^(85*l)) :
    Fintype.card (Positions l) ≤ 10 * hammingDist (encode M x) (encode M y) := by
  let agree (j : Rows l) := parity (M j) x = parity (M j) y
  have heq : score M x y = 2^(univ.filter agree).card := by
    rw [← prod_const, prod_filter]
    rfl
  have N : (univ.filter agree).card < 85*l := by
    rw [heq] at h
    exact lt_of_not_ge fun bad => h.not_ge (Nat.pow_le_pow_right (by decide) bad)
  have size : (univ.filter agree).card + (univ.filter (fun i => ¬agree i)).card = 100*l := by
    rw [card_filter_add_card_filter_not, card_univ]
    exact Fintype.card_fin _
  have sub : (univ.filter (fun i => ¬agree i)).card ≤
      hammingDist (encode M x) (encode M y) := by
    apply card_le_card_of_injOn (Sum.inr : Rows l → Positions l)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · exact Sum.inr_injective.injOn
  rw [code_length]
  omega

private theorem budget (hl : 0 < l) :
    2^l * 2^l * 3^(100*l) < (2:ℕ)^(100*l) * 2^(85*l) := by
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow,
      ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) hl.ne'

/-- The concrete code used by the verifier exists at every positive length. -/
theorem exists_code (hl : 0 < l) : ∃ M : Checks l, Separated M := by
  let pairs := univ.filter (fun p : Word l × Word l => p.1 ≠ p.2)
  have count : pairs.card ≤ 2^l * 2^l := by
    simpa only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using pairs.card_le_univ
  let total (M : Checks l) := ∑ p ∈ pairs, score M p.1 p.2
  have bound : 2^(100*l) * (∑ M, total M) <
      2^(100*l) * ∑ _M : Checks l, 2^(85*l) := by
    calc
      _ = ∑ p ∈ pairs, 2^(100*l) * ∑ M : Checks l, score M p.1 p.2 := by
        unfold total
        rw [sum_comm, mul_sum]
      _ = ∑ _p ∈ pairs, 3^(100*l) * Fintype.card (Checks l) := by
        refine sum_congr rfl ?_
        intro p hp
        have diff : p.1 ≠ p.2 := (mem_filter.mp hp).2
        exact score_sum (x := p.1) (y := p.2) diff
      _ = pairs.card * 3^(100*l) * Fintype.card (Checks l) := by
        rw [sum_const, smul_eq_mul, Nat.mul_assoc]
      _ < (2^(100*l) * 2^(85*l)) * Fintype.card (Checks l) := by
        exact Nat.mul_lt_mul_of_pos_right
          ((Nat.mul_le_mul_right _ count).trans_lt (budget hl)) Fintype.card_pos
      _ = _ := by
        rw [sum_const, smul_eq_mul, card_univ]
        ring
  obtain ⟨M,_,hM⟩ := exists_lt_of_sum_lt (Nat.lt_of_mul_lt_mul_left bound)
  refine ⟨M,?_⟩
  intro x y hxy
  have hp : (x,y) ∈ pairs := mem_filter.mpr ⟨mem_univ _,hxy⟩
  apply extract
  exact lt_of_le_of_lt (single_le_sum (a := (x,y)) (s := pairs)
    (f := fun p : Word l × Word l => score M p.1 p.2)
    (fun _ _ => Nat.zero_le _) hp) hM

end MaximumTransversals.Proximity
end

-- ProximityCircuit
section
/-
A finite fan-in-two circuit model. The share constructor permits fan-out
by computing a bit once and feeding it to an additional input. A cost is
an upper bound on the number of input occurrences, constants and gates
in the resulting circuit. The bounds below are independent of any PCPP.
-/

open Finset
namespace MaximumTransversals.Proximity

inductive Circuit : (A : Type) → ((A → Bool) → Bool) → ℕ → Prop where
  | input {A} (i : A) : Circuit A (fun x => x i) 1
  | const {A} (b : Bool) : Circuit A (fun _ => b) 1
  | gate {A f g m n} (op : Bool → Bool → Bool) (left : Circuit A f m)
      (right : Circuit A g n) : Circuit A (fun x => op (f x) (g x)) (m+n+1)
  | rename {A B f n} (e : A → B) (h : Circuit A f n) :
      Circuit B (fun x => f (fun a => x (e a))) n
  | share {A f g m n} (aux : Circuit A f m) (body : Circuit (Option A) g n) :
      Circuit A (fun x => g (fun i => Option.elim i (f x) x)) (m+n)
  | weaken {A f m n} (h : Circuit A f m) (bound : m ≤ n) : Circuit A f n

variable {l : ℕ}

private theorem parity_on (r : Word l) (J : Finset (Fin l)) :
    Circuit (Fin l) (fun x => decide ((∑ i ∈ J, hits r x i) % 2 = 1)) (2*J.card+1) := by
  induction J using Finset.induction_on with
  | empty => simpa using (Circuit.const (A := Fin l) false)
  | @insert i J hi ih =>
    have bit : Circuit (Fin l) (fun x => r i && x i) 1 := by
      cases h : r i
      · simpa using (Circuit.const (A := Fin l) false)
      · simpa using (Circuit.input i)
    have step := Circuit.gate Bool.xor bit ih
    rw [card_insert_of_notMem hi, show 2*(J.card+1)+1 = 1+(2*J.card+1)+1 by omega]
    convert step using 1
    funext x
    rw [sum_insert hi]
    unfold hits
    cases (r i && x i) <;> simp
    rw [Bool.eq_iff_iff]
    simp
    omega

theorem parity_circuit (r : Word l) :
    Circuit (Fin l) (parity r) (2*l+1) := by
  unfold parity
  simpa only [card_univ, Fintype.card_fin] using parity_on r univ

/-- The systematic input part of a proposed encoding. -/
def initial (u : Positions l → Bool) (i : Fin l) := u (Sum.inl i)

def matchesRows (M : Checks l) (J : Finset (Rows l)) (u : Positions l → Bool) : Bool :=
  decide (∀ j ∈ J, parity (M j) (initial u) = u (Sum.inr j))

theorem check_circuit (M : Checks l) (J : Finset (Rows l)) :
    Circuit (Positions l) (matchesRows M J) (J.card*(2*l+4)+1) := by
  induction J using Finset.induction_on with
  | empty =>
    unfold matchesRows
    simpa using (Circuit.const (A := Positions l) true)
  | @insert j J hj ih =>
    have test := Circuit.gate (fun b c => decide (b = c))
      (Circuit.rename (Sum.inl : Fin l → Positions l) (parity_circuit (M j)))
      (Circuit.input (Sum.inr j))
    have step := Circuit.gate Bool.and test ih
    rw [card_insert_of_notMem hj, Nat.add_mul, one_mul]
    convert step using 1
    · funext u
      simp [matchesRows]
      rfl
    · omega

/-- Accept exactly the encodings of words passing the specified predicate. -/
def encodedTest (M : Checks l) (p : Word l → Bool) (u : Positions l → Bool) : Bool :=
  matchesRows M univ u && p (initial u)

theorem encoded_iff (M : Checks l) (p : Word l → Bool) (u : Positions l → Bool) :
    encodedTest M p u = true ↔ ∃ x, encode M x = u ∧ p x = true := by
  constructor
  · intro h
    obtain ⟨checks, ok⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨initial u, ?_, ok⟩
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (of_decide_eq_true checks) j (mem_univ j)
  · rintro ⟨x,rfl,hx⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (fun _ _ => rfl), hx⟩

/-- Including the encoded input length and a single output, the cost is
at most 705 S² if the word and predicate each fit in S. -/
theorem encoded_circuit {S : ℕ} (M : Checks l) (p : Word l → Bool)
    (hp : Circuit (Fin l) p S) (hl : 1 ≤ l) (hs : l ≤ S) :
    ∃ n, Circuit (Positions l) (encodedTest M p) n ∧
      n + Fintype.card (Positions l) + 1 ≤ 705*S^2 := by
  have step := Circuit.gate Bool.and (check_circuit M univ)
    (Circuit.rename (Sum.inl : Fin l → Positions l) hp)
  refine ⟨_,step,?_⟩
  rw [card_univ, code_length]
  simp only [Rows, Fintype.card_fin]
  nlinarith [Nat.mul_self_le_mul_self hs]

end MaximumTransversals.Proximity
end

-- TestInterface
section
/-
The interface between Boolean circuits and the common three-literal
clause table. The acceptance predicates are allowed to over-reject on
the fallback record used when the supplied word does not encode a record.
-/

open Finset
open scoped Classical
namespace ShortClauses
open Frequencies MaximumTransversals.Proximity

/-- Predicates admitting simultaneous honest words and a single common
decoding, at most S input bits and S circuit size per sender. -/
def Testable (C R : Type) (active : R → C → Prop) (S : ℕ) : Prop :=
  ∃ l : ℕ, 1 ≤ l ∧ l ≤ S ∧ ∃ pred : C → Word l → Bool,
    (∀ c, Circuit (Fin l) (pred c) S) ∧
    (∀ w : R, ∃ x, ∀ c, ¬active w c → pred c x = true) ∧
    (∀ x, ∃ w : R, ∀ c, active w c → pred c x ≠ true)

/-- The data needed for the graph operation. Every assignment to the
entire table determines a single record, independent of the sender.
The bound on the number of occurrences also bounds each support. -/
structure Check (C R : Type) (active : R → C → Prop) (Q limit : ℕ) where
  B : Type
  I : Type
  [fiB : Fintype B]
  [fiI : Fintype I]
  bits : Fintype.card B ≤ limit
  count : Fintype.card I ≤ limit
  record : (B → Bool) → R
  μ : C → I → ℝ
  q : C → I → Clause B
  mass : ∀ c, ∑ i, μ c i = 1
  pos : ∀ c i, 0 ≤ μ c i
  honest : ∀ w, ∃ m : B → Bool, ∀ c, ¬active w c → ∀ i, 0 < μ c i → Holds m (q c i)
  reject : ∀ m c, active (record m) c →
    1 / (Q : ℝ) ≤ ∑ i ∈ univ.filter (fun i => ¬Holds m (q c i)), μ c i

end ShortClauses
end

-- TestRecord
section
/-
Finite record format for both directions of the block construction.
A row chooses one job. All indices and relations are fixed before
reading the word, including the groups and the row of each sender.
-/

open Finset
namespace ShortClauses

/-- S schedules, C units, H rows, J parts to cover and U available jobs. -/
structure RecordData (S C H J U : Type) where
  group : Finset C
  high : ℕ
  low : ℕ
  ownRow : C → Option H
  ok : H → U → Prop
  touches : H → U → J → Prop
  owner : S → C → J → Prop
  on : H → U → Prop

variable {S C H J U : Type} [DecidableEq C]

/-- Every valid schedule, quota and cover choice may be used. -/
structure Record (P : RecordData S C H J U) where
  schedule : S
  kept : Finset C
  job : H → U
  upper : (P.group ∩ kept).card = P.high
  lower : (kept \ P.group).card = P.low
  valid : ∀ h, P.ok h (job h)
  cover : ∀ j, (∃ c ∈ kept, P.owner schedule c j) ∨ ∃ h, P.touches h (job h) j
  intact : ∀ h, P.on h (job h) → ∀ c, P.ownRow c = some h → c ∈ kept

/-- All senders in an activated row report the same status. -/
def Record.active {P : RecordData S C H J U} (w : Record P) (c : C) : Prop :=
  ∃ h, P.ownRow c = some h ∧ P.on h (w.job h)

end ShortClauses
end
