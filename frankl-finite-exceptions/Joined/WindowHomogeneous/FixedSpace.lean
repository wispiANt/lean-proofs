module

public import Joined.WindowHomogeneous.FixedChild
public import Joined.WindowHomogeneous.FixedStart
public import Joined.WindowMerge.EdgeReading
public import Joined.WindowMerge.ResetSupport
public import Joined.WindowMerge.ResetTestKernel

@[expose] public section

/-! The experiment of a merge of `a+b` rows, with named parts, in the form used by 15.2 and 15.3. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The numerical conditions at one index. -/
structure NodeOK (N d a b : ℕ) (v : Fin N → ℝ) (τ H : ℝ) : Prop where
  geo : Geo N d a b
  win : ScoreWin N d v τ H
  centered : Window.Centered v
  H_pos : 0 < H
  tau_pos : 0 < τ
  quarter : 4*τ ≤ 1
  deep : 640*H^2 ≤ d

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ}

theorem slotA_inj' {K : ℕ} {I : Type*} {n : ℕ} [NeZero K] (h : n < K) :
    Set.InjOn (slotA K I) (Finset.range n : Set ℕ) := slotA_injOn h.le

theorem Geo.neL (g : Geo N d a b) : NeZero (pairsOf d a) :=
  ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) g.floor_lt)⟩

theorem Geo.neR (g : Geo N d a b) : NeZero (pairsOf d b) :=
  ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) g.floor_lt')⟩

/-- The rate. -/
def lev (d a b : ℕ) : ℝ := nodeRate d (a+b)

/-- The positions of the marked triples. -/
def mSlot (g : Geo N d a b) (n : Fin (⌊lev d a b+lev d a b⌋₊+1)) :
    Fin n.val × Fin 3 ↪ MergePos N d a b :=
  haveI := g.neL
  haveI := g.neR
  mergeRefSlots (lev d a b) (slotA (pairsOf d a) (InRest d a)) (slotA (pairsOf d b) (InRest d b))
    (fun i => .inl (slotA (pairsOf d a) (Fin 0) i)) (slotA_inj' g.floor_lt)
    (slotA_inj' g.floor_lt')
    (fun _ hx _ hy h => slotA_inj' (I := Fin 0) g.floor_lt hx hy (Sum.inl_injective h)) n

/-- The count and the order. -/
abbrev MRef (N d a b : ℕ) := Fin (⌊lev d a b+lev d a b⌋₊+1) × (MergePos N d a b ≃ Fin N)

abbrev mV (g : Geo N d a b) (v : Fin N → ℝ) (r : MRef N d a b) : Fin (r.1.val+1) → Fin 3 → ℝ :=
  paddedScores (mSlot g r.1) r.2 v

abbrev mPath (g : Geo N d a b) (v : Fin N → ℝ) (H : ℝ) (r : MRef N d a b) :
    Measure (Fin (r.1.val+1) → StartOneTriple) :=
  Measure.pi fun i => startOneTripleMeasure (mV g v r i) (d/lev d a b) (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)

abbrev mWt (C : Type) (α : C → ℝ) (r : MRef N d a b × C) : ℝ :=
  resetCountMass (lev d a b) r.1.1/Fintype.card (MergePos N d a b ≃ Fin N)*α r.2

abbrev mSpace (N d a b : ℕ) (C : Type) :=
  Σ r : MRef N d a b × C, Fin (r.1.1.val+1) → StartOneTriple

/-- The merge experiment. -/
def mLaw (g : Geo N d a b) (v : Fin N → ℝ) (H : ℝ) (C : Type) [Fintype C] (α : C → ℝ) :
    Measure (mSpace N d a b C) :=
  finitePathMixture (mWt C α) fun r => mPath g v H r.1

theorem NodeOK.num (h : NodeOK N d a b v τ H) :
    MergeNum N d a b v τ H (nodeRate d a) (nodeRate d b) := merge_num h.geo h.win le_rfl le_rfl

theorem NodeOK.lev_pos (h : NodeOK N d a b v τ H) : 0 < lev d a b := h.num.l_pos

theorem NodeOK.unmarked (h : NodeOK N d a b v τ H) (r : MRef N d a b) (i : Fin (r.1.val+1))
    (o : StartLetters) : 0 ≤ startUnmarkedMass (mV h.geo v r i) (d/lev d a b)
      (-((a+b:ℕ)*H)) ((a+b:ℕ)*H) (o 0) (o 1) (o 2) :=
  padded_unmarked (mSlot h.geo r.1) r.2 v _ _ _ h.num.jump i o

theorem NodeOK.range_nonneg (h : NodeOK N d a b v τ H) : 0 < ((a+b:ℕ):ℝ)*H := by
  have := h.geo.a_pos
  exact mul_pos (by exact_mod_cast (by omega : 0 < a+b)) h.H_pos

theorem NodeOK.path_prob (h : NodeOK N d a b v τ H) (r : MRef N d a b) :
    IsProbabilityMeasure (mPath h.geo v H r) := by
  have hp := h.range_nonneg
  haveI hi (i) : IsProbabilityMeasure (startOneTripleMeasure (mV h.geo v r i) (d/lev d a b)
      (-((a+b:ℕ)*H)) ((a+b:ℕ)*H)) :=
    start_one_triple_probability _ _ _ _ (by linarith)
      (div_nonneg (Nat.cast_nonneg _) h.lev_pos.le) (h.unmarked r i)
  infer_instance

theorem NodeOK.law_prob (h : NodeOK N d a b v τ H) {C : Type} [Fintype C] {α : C → ℝ}
    (h₀ : ∀ q, 0 ≤ α q) (h₁ : ∑ q, α q = 1) : IsProbabilityMeasure (mLaw h.geo v H C α) := by
  haveI := h.path_prob
  haveI := h.geo.order
  refine finite_path_mixture_prob _ _ (fun r => mul_nonneg (div_nonneg
    (reset_count_mass_nonneg _ h.lev_pos.le _) (Nat.cast_nonneg _)) (h₀ _)) ?_
  have := merge_ref_weight_sum (K₁ := pairsOf d a) (K₂ := pairsOf d b) (I₁ := InRest d a)
    (I₂ := InRest d b) (O₁ := Fin 0) (O₂ := Fin 0) (Z := FarRest N d a b) (Λ := Fin N) (lev d a b)
  rw [Fintype.sum_prod_type]
  simp only [mWt,← mul_sum,h₁,mul_one]
  exact this

theorem mSlot_kind (g : Geo N d a b) (n : Fin (⌊lev d a b+lev d a b⌋₊+1)) (i : Fin n.val)
    (j : Fin 3) : ((∃ x, mSlot g n (i,j) = .inl x) ↔ j = 0) ∧
      ((∃ x, mSlot g n (i,j) = .inr (.inl x)) ↔ j = 1) := by
  haveI := g.neL
  haveI := g.neR
  unfold mSlot mergeRefSlots
  exact shared_left _ _ _ _ _ _ i j

/-- The pool of the first group at time `s`. -/
def poolA (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (s : ℝ) : Finset (Fin N) :=
  splitA (mSlot g x.1.1.1) x.1.1.2 Sum.inl x.2 s

/-- The pool of the second group, started at `s`, at time `t`. -/
def poolB (g : Geo N d a b) {C : Type} (x : mSpace N d a b C) (s t : ℝ) : Finset (Fin N) :=
  splitB (mSlot g x.1.1.1) x.1.1.2 (Sum.inr ∘ Sum.inl) x.2 s t

end
end WindowHomogeneous
