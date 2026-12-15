module

public import BollobasScott.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Counting identities and the equivalence of the cut and coloring formulations. -/

namespace BollobasScott
open Finset

section
variable {V : Type} [DecidableEq V]

theorem meeting_add_internal [Fintype V] (H : Hypergraph V) (A : Finset V) :
    meeting H A + internal H Aᶜ = H.card := by
  have he (e : Finset V) : e ⊆ Aᶜ ↔ ¬ (e ∩ A).Nonempty := by
    simp [Finset.subset_iff, Finset.Nonempty]
  unfold meeting internal
  convert card_filter_add_card_filter_not (s := H) (fun e => (e ∩ A).Nonempty) using 2
  congr 1
  ext e
  simp [he]

end

abbrev Vertex (b l : ℕ) := Option (Fin b × Fin l)
variable {b l : ℕ}

def block (l : ℕ) (i : Fin b) : Finset (Vertex b l) :=
  univ.image fun j => some (i,j)

@[simp] theorem mem_block (i k : Fin b) (j : Fin l) :
    some (k,j) ∈ block l i ↔ i = k := by simp [block]

@[simp] theorem card_block (i : Fin b) : (block l i).card = l := by
  unfold block
  rw [card_image_of_injective _ (by intro x y; simp)]
  simp

def occ (A : Finset (Vertex b l)) (i : Fin b) := (block l i ∩ A).card

theorem parts_disjoint (A : Finset (Vertex b l)) {i k : Fin b} (h : i ≠ k) :
    Disjoint (block l i ∩ A) (block l k ∩ A) := by
  apply disjoint_left.mpr
  rintro (_ | ⟨u,v⟩) ha hb
  · simp [block] at ha
  · simp only [mem_inter, mem_block] at ha hb
    exact h (ha.1.trans hb.1.symm)

theorem sum_occ (A : Finset (Vertex b l)) :
    ∑ i, occ A i = (A.erase none).card := by
  have he : A.erase none = univ.biUnion (fun i => block l i ∩ A) := by
    ext x
    rcases x with _ | ⟨i,j⟩
    · simp [block]
    · simp
  rw [he, card_biUnion (fun i _ k _ h => parts_disjoint A h)]
  rfl

end BollobasScott

/-!
## Failure of the mixed hypergraph judicious partition bound

Bollobás–Scott, "Problems and results on judicious partitions" (2002), p. 16,
display (19), and Lin–Zeng, arXiv:2610.19800, Conjecture 1.4.

The rank is fixed before the error function is chosen. The error may be signed,
and only sufficiently large edge counts need satisfy the proposed guarantee.
-/
namespace BollobasScott
open Finset Filter Asymptotics

/-- For the edge sizes in the question, the total m is exactly ∑ mⱼ. -/
theorem sum_edgeCount {V : Type} {r : ℕ} {H : Hypergraph V}
    (hs : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ r) :
    ∑ i ∈ range r, edgeCount H (i+1) = H.card := by
  have h := sum_card_fiberwise_eq_card_filter H (range r) (fun e => e.card - 1)
  rw [filter_eq_self.mpr (by
    intro e he
    rw [mem_range]
    have := hs e he
    omega)] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  unfold edgeCount
  congr 1
  ext e
  simp only [mem_filter]
  exact and_congr_right fun he => by have := hs e he; omega

theorem benchmark_six {V : Type} {H : Hypergraph V}
    (hs : ∀ e ∈ H, e.card = 3 ∨ e.card = 6) :
    benchmark 6 H = 7 * (edgeCount H 3 : ℝ) / 8 + 63 * (edgeCount H 6 : ℝ) / 64 := by
  have hz (j : ℕ) (h₃ : j ≠ 3) (h₆ : j ≠ 6) : edgeCount H j = 0 := by
    unfold edgeCount
    rw [filter_eq_empty_iff.mpr (by
      intro e he
      have := hs e he
      omega), card_empty]
  norm_num [benchmark, sum_range_succ, hz 1 (by decide) (by decide),
    hz 2 (by decide) (by decide), hz 4 (by decide) (by decide), hz 5 (by decide) (by decide)]
  ring

end BollobasScott

namespace BollobasScott
open Finset Filter Asymptotics

theorem Good.restrict {k s r a b : ℕ} (hg : Good k s r) (ha : s ≤ a) (hb : b ≤ r) :
    Good k a b := by
  intro ε hε
  obtain ⟨M, h⟩ := hg ε hε
  exact ⟨M, fun V _ _ H hm hs => h V H hm fun e he =>
    ⟨ha.trans (hs e he).1, (hs e he).2.trans hb⟩⟩

end BollobasScott

namespace BollobasScott
open Finset Filter Asymptotics

theorem Good.sparse {k s r : ℕ} (hg : Good k s r) : Companion.Good k s r := by
  intro ε hε
  obtain ⟨M, h⟩ := hg ε hε
  exact ⟨1, one_pos, M, fun V _ _ H hm hs _ => h V H hm hs⟩

section
variable {V : Type} [Fintype V] [DecidableEq V] {H : Hypergraph V} {r : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem benchmark_eq (hs : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ r) :
    benchmark r H = (H.card : ℝ) - target 2 H := by
  have hf (e : Finset V) (he : e ∈ H) : e.card - 1 ∈ range r := by
    rw [mem_range]
    have := hs e he
    omega
  let f (e : Finset V) := 1 - (1 : ℝ) / 2^e.card
  calc
    _ = ∑ i ∈ range r, ∑ e ∈ H.filter (fun e => e.card - 1 = i), f e := by
      refine sum_congr rfl fun i _ => ?_
      have heq : H.filter (fun e => e.card - 1 = i) = H.filter (fun e => e.card = i+1) := by
        ext e
        simp only [mem_filter]
        exact and_congr_right fun he => by have := hs e he; omega
      rw [heq]
      calc
        _ = ∑ _e ∈ H.filter (fun e => e.card = i+1), (1 - (1 : ℝ) / 2^(i+1)) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
        _ = _ := sum_congr rfl fun e he => by unfold f; rw [(mem_filter.mp he).2]
    _ = ∑ e ∈ H, f e := sum_fiberwise_of_maps_to hf f
    _ = _ := by simp [f, sum_sub_distrib, target]

theorem feasible_two_iff (hs : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ r) (x : ℝ) :
    Feasible 2 H x ↔ ∃ A, benchmark r H - x ≤ score H A := by
  rw [benchmark_eq hs]
  have cut (A : Finset V) : (H.card : ℝ) - target 2 H - x ≤ score H A ↔
      (internal H A : ℝ) ≤ target 2 H + x ∧ (internal H Aᶜ : ℝ) ≤ target 2 H + x := by
    have h₁ : (meeting H A : ℝ) + internal H Aᶜ = H.card := by
      exact_mod_cast meeting_add_internal H A
    have h₂ : (meeting H Aᶜ : ℝ) + internal H A = H.card := by
      have h := meeting_add_internal H Aᶜ
      rw [compl_compl] at h
      exact_mod_cast h
    rw [score, le_min_iff]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨c,hc⟩
    let A := univ.filter fun v => c v = 0
    have h : (univ.filter fun v => c v = 1) = Aᶜ := by
      ext v
      simp only [A, mem_compl, mem_filter, mem_univ, true_and]
      omega
    exact ⟨A, (cut A).mpr ⟨hc 0, h ▸ hc 1⟩⟩
  · rintro ⟨A,hA⟩
    obtain ⟨h,g⟩ := (cut A).mp hA
    refine ⟨fun v => if v ∈ A then 0 else 1, fun i => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have he : (univ.filter fun v => (if v ∈ A then (0 : Fin 2) else 1) = 0) = A := by
        ext; simp
      rwa [he]
    · have he : (univ.filter fun v => (if v ∈ A then (0 : Fin 2) else 1) = 1) = Aᶜ := by
        ext; simp
      rwa [he]

end

/-- Turn the eventual epsilon bounds into one error function. At each edge
count take the infimum of the nonnegative admissible losses, plus one. -/
theorem bollobas_scott_rank (r : ℕ) : AsymptoticBound r ↔ Good 2 1 r := by
  constructor
  · rintro ⟨err,ho,M,h⟩ ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.mp (ho.bound hε)
    refine ⟨max M K, fun V _ _ H hm hs => (feasible_two_iff hs _).mpr ?_⟩
    obtain ⟨A,hA⟩ := h V H ((le_max_left _ _).trans hm) hs
    have he := hK H.card ((le_max_right _ _).trans hm)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)] at he
    exact ⟨A, by linarith only [neg_le_of_abs_le he,hA]⟩
  intro hg
  let S (m : ℕ) : Set ℝ := {x | 0 ≤ x ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : Hypergraph V), H.card = m → (∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ r) → Feasible 2 H x}
  have ne (m) : (S m).Nonempty := by
    refine ⟨m, Nat.cast_nonneg _, fun V _ _ H hm _ => ⟨fun _ => 0, fun i => ?_⟩⟩
    have ht : 0 ≤ target 2 H := sum_nonneg fun _ _ => by positivity
    exact (Nat.cast_le.mpr ((card_filter_le _ _).trans hm.le)).trans (le_add_of_nonneg_left ht)
  have low (m) : 0 ≤ sInf (S m) := le_csInf (ne m) fun _ hx => hx.1
  refine ⟨fun m => -(sInf (S m) + 1), isLittleO_iff.mpr ?_, 0, ?_⟩
  · intro ε hε
    obtain ⟨M,h⟩ := hg (ε/2) (by positivity)
    obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
    refine eventually_atTop.mpr ⟨max M K, fun m hm => ?_⟩
    have hS : ε/2 * m ∈ S m := by
      refine ⟨by positivity, fun V _ _ H he hs => ?_⟩
      rw [← he]
      exact h V H (he.symm ▸ (le_max_left M K).trans hm) hs
    have hu := csInf_le (show BddBelow (S m) from ⟨0, fun _ hx => hx.1⟩) hS
    have hk : 2 < (m : ℝ)*ε := (div_lt_iff₀ hε).mp
      (hK.trans_le (Nat.cast_le.mpr ((le_max_right M K).trans hm)))
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (add_nonneg (low _) zero_le_one),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  · intro V _ _ H _ hs
    obtain ⟨x,hx,hl⟩ := exists_lt_of_csInf_lt (ne H.card)
      (show sInf (S H.card) < sInf (S H.card) + 1 by linarith)
    obtain ⟨A,hA⟩ := (feasible_two_iff hs x).mp (hx.2 V H rfl hs)
    exact ⟨A, by linarith⟩

end BollobasScott

namespace BollobasScott.Companion
open Finset
/-- Supporting line at t with forward slope choose t d, written without subtraction. -/
theorem support (d t n : ℕ) :
    t.choose (d+1) + n * t.choose d ≤ n.choose (d+1) + t * t.choose d := by
  rcases le_total t n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih =>
      rw [Nat.succ_mul, Nat.choose_succ_succ' n d]
      have := Nat.choose_le_choose d h
      omega
  · suffices ∀ m, n ≤ m → m ≤ t →
        m.choose (d+1) + n * t.choose d ≤ n.choose (d+1) + m * t.choose d from this t h le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m hm ih =>
      intro hmt
      have h' := Nat.le_of_succ_le hmt
      have := Nat.choose_le_choose d h'
      specialize ih h'
      rw [Nat.succ_mul, Nat.choose_succ_succ' m d]
      omega

/-- Discrete Jensen inequality at an integer lower bound on the mean. -/
theorem choose_sum_bound (d : ℕ) {b t : ℕ} (x : Fin b → ℕ) (h : b * t ≤ ∑ i, x i) :
    b * t.choose (d+1) ≤ ∑ i, (x i).choose (d+1) := by
  have hs := sum_le_sum (s := univ) (fun i _ => support d t (x i))
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    ← sum_mul, ← mul_assoc] at hs
  have := Nat.mul_le_mul_right (t.choose d) h
  omega

end BollobasScott.Companion
