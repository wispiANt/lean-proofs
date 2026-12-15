module

public import Mathlib

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- P x and N x list the in-neighbors and out-neighbors of column x. -/
def Arc (P N : Fin c → Finset (Fin r)) :
    (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Prop
  | .inl i, .inr x => i ∈ P x
  | .inr x, .inl i => i ∈ N x
  | _, _ => False

noncomputable def rowCount (P : Fin c → Finset (Fin r)) (i : Fin r) : ℝ :=
  ((Finset.univ.filter (fun x => i ∈ P x)).card : ℝ)

noncomputable def imbalance (P N : Fin c → Finset (Fin r)) : ℝ :=
  ((∑ i, |rowCount P i - rowCount N i|) +
    ∑ x, |((P x).card : ℝ) - ((N x).card : ℝ)|) / 2

noncomputable def totalLength (P N : Fin c → Finset (Fin r))
    (L : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ) : ℝ :=
  ∑ x, ((∑ i ∈ P x, L (.inl i) (.inr x)) +
        (∑ i ∈ N x, L (.inr x) (.inl i)))

/-- A lower bound for fractional feedback arc sets, allowing imbalance.
The cycle constraint includes directed cycles of length two. -/
theorem fractional_feedback_bound (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (L : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hL : ∀ u v, Arc P N u v → 0 ≤ L u v)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) →
      1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1))) :
    (∑ x, (((P x).card : ℝ) ^ 2 + ((N x).card : ℝ) ^ 2)) ≤
      2 * (r : ℝ) * (totalLength P N L + imbalance P N) := by
  sorry

/-- In a balanced bipartite digraph with no directed cycle shorter than g,
the product of g and the arc count is at most four times the part-size product.
The bound is attained on uniform blow-ups of directed even cycles. -/
theorem directed_girth_bound (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) → g ≤ n) :
    g * (∑ x, ((P x).card + (N x).card)) ≤ 4 * r * c := by
  sorry

theorem four_or_six_cycle (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (hdis : ∀ x, Disjoint (P x) (N x))
    (hdense : r * c < 2 * ∑ x, ((P x).card + (N x).card)) :
    ∃ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      (n = 4 ∨ n = 6) ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
      (∀ t < n, Arc P N (v t) (v (t + 1))) := by
  sorry

theorem girth_sharp (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ∃ P N : Fin (k * b) → Finset (Fin (k * a)),
      (∀ i, rowCount P i = rowCount N i) ∧ (∀ x, (P x).card = (N x).card) ∧
      (2 ≤ k → ∀ x, Disjoint (P x) (N x)) ∧
      (∀ (n : ℕ) (v : ℕ → (Fin (k * a) ⊕ Fin (k * b))),
        2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
        (∀ t < n, Arc P N (v t) (v (t + 1))) → 2 * k ≤ n) ∧
      0 < (∑ x, ((P x).card + (N x).card)) ∧
      2 * k * (∑ x, ((P x).card + (N x).card)) = 4 * (k * a) * (k * b) := by
  sorry

abbrev Board (r c : ℕ) := Fin r → Fin c → Bool

def flipCells (A : Board r c) (S : Finset (Fin r × Fin c)) : Board r c :=
  fun i x => if (i, x) ∈ S then !(A i x) else A i x

def rectCells (i j : Fin r) (x y : Fin c) : Finset (Fin r × Fin c) :=
  {(i, x), (j, x), (j, y), (i, y)}

/-- A path with exactly the given number of legal interchanges. -/
inductive SwitchPath : Board r c → Board r c → ℕ → Prop where
  | refl (A : Board r c) : SwitchPath A A 0
  | cons {A B : Board r c} {n : ℕ} (i j : Fin r) (x y : Fin c)
      (hij : i ≠ j) (hxy : x ≠ y)
      (hix : A i x = true) (hjx : A j x = false)
      (hjy : A j y = true) (hiy : A i y = false)
      (tail : SwitchPath (flipCells A (rectCells i j x y)) B n) :
      SwitchPath A B (n + 1)

/-- The corresponding rows and the corresponding columns have equal sums. -/
def SameMargins (A B : Board r c) : Prop :=
  (∀ i, (∑ x, (A i x).toNat) = ∑ x, (B i x).toNat) ∧
  (∀ x, (∑ i, (A i x).toNat) = ∑ i, (B i x).toNat)

/-- The least number of interchanges taking A to B satisfies both bounds. -/
theorem interchange_bound (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ i, SwitchPath A B i ∧ (∀ j, SwitchPath A B j → i ≤ j) ∧
      10000*i < 3551*(r*c) ∧ (i : ℝ) ≤ ((r*c : ℕ) : ℝ)*(2 - Real.pi^2/6) := by
  sorry

open Finset

def UniformBlowup (P N : Fin c → Finset (Fin r)) (k : ℕ) : Prop :=
  ∃ (R : ℕ → Finset (Fin r)) (C : ℕ → Finset (Fin c)),
    R k = R 0 ∧
    (∀ i, ∃! t, t < k ∧ i ∈ R t) ∧ (∀ x, ∃! t, t < k ∧ x ∈ C t) ∧
    (∀ t < k, k * (R t).card = r ∧ k * (C t).card = c) ∧
    (∀ t < k, ∀ x ∈ C t, P x = R t ∧ N x = R (t+1))

/-- Equality at girth at least six forces a uniform directed cycle blow-up. -/
theorem girth_equality_iff (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card)
    (g : ℕ) (hg : 0 < g)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ t < n, Arc P N (v t) (v (t + 1))) → g ≤ n) :
    g * (∑ x, ((P x).card + (N x).card)) = 4 * r * c ↔
    (g = 2 ∧ ∀ x, P x = univ ∧ N x = univ) ∨
    (g = 4 ∧ ∀ x, Disjoint (P x) (N x) ∧ P x ∪ N x = univ) ∨
    (∃ k, 3 ≤ k ∧ g = 2*k ∧ UniformBlowup P N k) := by
  sorry

noncomputable def cycleFamily (P N : Fin c → Finset (Fin r)) :
    Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))) := by
  classical
  exact univ.filter fun S => ∃ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
    2 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
    (∀ k < n, Arc P N (v k) (v (k + 1))) ∧
    S = (range n).image (fun k => (v k, v (k + 1)))

/-- A fractional packing with unit arc capacities and the asserted total weight. -/
theorem fractional_cycle_packing (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r)) :
    ∃ w : ↥(cycleFamily P N) → ℝ,
      (∀ C, 0 ≤ w C) ∧
      (∑ C, w C) = max 0
        ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (r : ℝ)) -
          imbalance P N) ∧
      ∀ e, (∑ C, if e ∈ C.val then w C else 0) ≤ 1 := by
  sorry

variable {n : ℕ}

/-- In-neighbors in a digraph given by an arbitrary relation. -/
noncomputable def incoming (A : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => A u v)

/-- Out-neighbors in a digraph given by an arbitrary relation. -/
noncomputable def outgoing (A : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun u => A v u)

/-- A degree-sensitive fractional feedback inequality for general Eulerian digraphs. -/
theorem eulerian_fractional_feedback_bound
    (A : Fin n → Fin n → Prop) (L : Fin n → Fin n → ℝ)
    (hloop : ∀ v, ¬ A v v)
    (hbal : ∀ v, (incoming A v).card = (outgoing A v).card)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (k : ℕ) (v : ℕ → Fin n),
      2 ≤ k → v k = v 0 → Set.InjOn v (Set.Iio k) →
      (∀ i < k, A (v i) (v (i + 1))) →
      1 ≤ ∑ i ∈ range k, L (v i) (v (i + 1))) :
    (∑ v, ((incoming A v).card : ℝ) * ((incoming A v).card + 1 : ℝ)) ≤
      2 * (n : ℝ) * (∑ v, ∑ u ∈ incoming A v, L u v) := by
  sorry

/-- Number of agreements in one column. -/
def colAgree (A B : Board r c) (x : Fin c) :=
  (univ.filter fun i => A i x = B i x).card

/-- Number of agreements in one row. -/
def rowAgree (A B : Board r c) (i : Fin r) :=
  (univ.filter fun x => A i x = B i x).card

/-- Round any unit-capacity fractional packing of a bipartite orientation.
Positive and negative column neighborhoods need not have the same size.
Every output member is a simple directed cycle, identified by its arc set. -/
theorem round_cycle_packing (hc : 0 < c) (P N : Fin c → Finset (Fin r))
    (hdis : ∀ x, Disjoint (P x) (N x))
    (U : Finset (Fin r)) (hU : ∀ x, P x ⊆ U ∧ N x ⊆ U)
    (w : ↥(cycleFamily P N) → ℝ) (hw : ∀ Z, 0 ≤ w Z)
    (hcap : ∀ e, (∑ Z, if e ∈ Z.val then w Z else 0) ≤ 1) :
    ∃ Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))),
      Z ⊆ cycleFamily P N ∧
      (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint ∧
      (∑ U, w U) - Real.sqrt ((U.card : ℝ) * (U.card - 1 : ℝ) *
        ((∑ x, ((P x).card + (N x).card) : ℕ) : ℝ)) / 2 ≤ Z.card := by
  sorry

/-- A uniform interchange bound with an explicit error valid for every
aspect ratio, even if the smaller dimension is fixed. -/
theorem uniform_interchange (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ n, SwitchPath A B n ∧ (∀ j, SwitchPath A B j → n ≤ j) ∧
      (n : ℝ) ≤ (r : ℝ)*c/4 -
        max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
            ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) +
        (r : ℝ)*c / Real.sqrt (Real.sqrt (max r c : ℝ)) := by
  sorry

/-- For every positive tolerance, a single threshold on the larger dimension
works for all aspect ratios and all pairs of boards with the same margins. -/
theorem asymptotic_interchange (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (r c : ℕ), 0 < r → 0 < c → N ≤ max r c →
      ∀ A B : Board r c, SameMargins A B →
      ∃ n, SwitchPath A B n ∧ (∀ j, SwitchPath A B j → n ≤ j) ∧
        (n : ℝ) ≤ (r : ℝ)*c/4 -
          max ((∑ x, (colAgree A B x : ℝ)^2)/(4*(r : ℝ)))
              ((∑ i, (rowAgree A B i : ℝ)^2)/(4*(c : ℝ))) + ε*r*c ∧
        (n : ℝ) ≤ (r : ℝ)*c/4 - (∑ x, (colAgree A B x : ℝ))^2/(4*(r : ℝ)*c) +
          ε*r*c := by
  sorry

/-- Circulant boards with fixed agreement counts require at least d(n-d) switches. -/
theorem circulant_lower_bound (n d : ℕ) (hn : 0 < n) (hd : 2*d ≤ n) :
    ∃ A B : Board n n, SameMargins A B ∧
      (∀ x, colAgree A B x = n - 2*d) ∧
      (∀ i, rowAgree A B i = n - 2*d) ∧
      (∃ k, SwitchPath A B k) ∧
      (∀ k, SwitchPath A B k → d*(n-d) ≤ k) := by
  sorry

open Finset

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def signCell (i : R) (x : C) : R → C → ℤ :=
  fun j y => if i = j ∧ x = y then 1 else 0

def signRect (i j : R) (x y : C) : R → C → ℤ :=
  (signCell i x - signCell i y) - (signCell j x - signCell j y)

/-- Only alternating rectangles, written with the positive corner first. -/
def alternatingRects (A : R → C → ℤ) : Set (R → C → ℤ) :=
  {B | ∃ i j x y, A i x = 1 ∧ A i y = -1 ∧ A j x = -1 ∧ A j y = 1 ∧
    B = signRect i j x y}

/-- Negative terms may be used only at the prescribed row o. -/
def rootedRects (A : R → C → ℤ) (o : R) : Set (R → C → ℤ) :=
  alternatingRects A ∪ {B | -B ∈ alternatingRects A ∧ ∃ x, B o x ≠ 0}

/-- Signed Brualdi–Shen with every negative summand through any chosen row.
The additive submonoid closure consists of finite sums of the given generators. -/
theorem signed_decomposition (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (o : R) : A ∈ AddSubmonoid.closure (rootedRects A o) := by
  sorry

/-- With 2(k+1) rows, the cells admit integral covers at two consecutive
multiplicities. Only alternating rectangles in A may be used. -/
theorem consecutive_covers (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (k : ℕ) (hc : Fintype.card R = 2 * (k+1)) :
    k • A ∈ AddSubmonoid.closure (alternatingRects A) ∧
    (k+1) • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  sorry

/-- Every sufficiently large integer multiplicity admits a nonnegative cover. -/
theorem eventual_covers (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (k : ℕ) (hc : Fintype.card R = 2 * (k+1)) :
    ∀ t : ℕ, k * (k-1) ≤ t → t • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  sorry

/-- Complementary boards meet the quarter-area bound exactly when the initial
signs decompose into alternating rectangles. -/
theorem antipodal_iff {r c : ℕ} (A B : Board r c)
    (anti : ∀ i x, A i x ≠ B i x) :
    (∃ n, SwitchPath A B n ∧ 4*n ≤ r*c) ↔
    (fun i x => if A i x then (1 : ℤ) else -1) ∈
      AddSubmonoid.closure (alternatingRects (fun i x => if A i x then (1 : ℤ) else -1)) := by
  sorry

/-- Duplicating rows and columns converts a cover of multiplicity b*d into
a partition, and conversely. -/
theorem product_cover_iff {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ) :
    (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1) ∈ AddSubmonoid.closure
      (alternatingRects (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1)) ↔
    (b*d) • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  sorry

/-- Replace every cell by a constant b by d block. -/
def repeatBoard {r c : ℕ} (A : Board r c) (b d : ℕ) : Board (r*b) (c*d) :=
  fun i x => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm x).1

/-- For complementary boards with equal margins, the stated repetition counts
attain the minimum possible length, one swap per four cells. -/
theorem repeated_antipodal (r c k b d : ℕ)
    (hr : r = 2 * (k+1) ∨ c = 2 * (k+1))
    (ht : k*(k-1) ≤ b*d ∨ ∃ u v : ℕ, b*d = u*k + v*(k+1))
    (A B : Board r c) (anti : ∀ i x, A i x ≠ B i x) (hm : SameMargins A B) :
    ∃ n, SwitchPath (repeatBoard A b d) (repeatBoard B b d) n ∧
      4*n = (r*b)*(c*d) ∧
      ∀ j, SwitchPath (repeatBoard A b d) (repeatBoard B b d) j → n ≤ j := by
  sorry

/-- Both signs occur in all four combinations on these two columns. -/
def crosses (B : R → C → ℤ) (x y : C) : Prop :=
  ∀ u v : ℤ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
    ∃ i, B i x = u ∧ B i y = v

/-- If the graph of pairs crossing relative to column a is a forest, every
normalized profile is balanced and there is an exact rectangle partition. -/
theorem forest_decomposition {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (a : C)
    (forest : ∀ t : Finset C, t.Nonempty → ∃ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
      crosses (fun i j => A i a * A i j) x y →
      crosses (fun i j => A i a * A i j) x z → y = z) :
    (∀ p : C → ℤ, ∑ i ∈ univ.filter (fun i => (fun x => A i a * A i x) = p), A i a = 0) ∧
    A ∈ AddSubmonoid.closure (alternatingRects A) := by
  sorry

end BipartiteFeedback
