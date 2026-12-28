module

public import Joined.WindowHomogeneous.RowTail
public import Joined.WindowMerge.PoissonForwardVariance
public import Joined.WindowMerge.PoolOrientationUniform

@[expose] public section

/-! The joint law of a row at time `0` and at time `s` on the exchange path of §12, for `a = 1`.
Given the arrangement `p` at time `0`, the marked pair `i < n` with gap `g_i` has been
exchanged by time `s` with probability `((sd/l)g_i)₊`, independently (both signs of `s`). -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ}

/-- One bit for each of the first `n` pairs. -/
abbrev Marks (d n : ℕ) := ↥(slotSet d (range n)) → Bool

/-- `c = sd/l`. -/
noncomputable def pathRate (d : ℕ) (s : ℝ) : ℝ := s*d/rowRate d

noncomputable def swapProb (c : ℝ) (v : Fin N → ℝ) (i : ℕ) (p : RowPos d m ≃ Fin N) : ℝ :=
  max (c*poolSlot v i p) 0

noncomputable def markWeight (c : ℝ) (v : Fin N → ℝ) {n : ℕ} (p : RowPos d m ≃ Fin N)
    (b : Marks d n) : ℝ :=
  ∏ i, if b i = true then swapProb c v i.val.val p else 1-swapProb c v i.val.val p

/-- The arrangement after the marked exchanges. -/
def swapped {n : ℕ} (b : Marks d n) (p : RowPos d m ≃ Fin N) : RowPos d m ≃ Fin N :=
  (poolMarkPerm (extendPoolMarks _ b)).trans p

/-- `E Φ(L, arrangement at 0, arrangement at s)`. -/
noncomputable def pathMean (d m : ℕ) (v : Fin N → ℝ) (s : ℝ)
    (Φ : ℕ → (RowPos d m ≃ Fin N) → (RowPos d m ≃ Fin N) → ℝ) : ℝ :=
  ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
    arrMean fun p : RowPos d m ≃ Fin N =>
      ∑ b : Marks d n.val, markWeight (pathRate d s) v p b*Φ n p (swapped b p)

theorem swapped_swapped {n : ℕ} (b : Marks d n) (p : RowPos d m ≃ Fin N) :
    swapped b (swapped b p) = p := by
  ext x
  change ((p (poolMarkPerm _ (poolMarkPerm _ x)) : Fin N) : ℕ) = _
  congr 2
  exact swapSlots_involutive (extendPoolMarks _ b) x

theorem slot_swapped {n : ℕ} (b : Marks d n) (p : RowPos d m ≃ Fin N) (v : Fin N → ℝ)
    (i : ↥(slotSet d (range n))) : poolSlot v i.val.val (swapped b p) =
      if b i = true then -poolSlot v i.val.val p else poolSlot v i.val.val p := by
  have h₀ := i.val.isLt
  have he : extendPoolMarks _ b i.val = b i := by simp [extendPoolMarks,i.property]
  have e₁ (x : RowPos d m) : swapped b p x = p (swapSlots (extendPoolMarks _ b) x) := rfl
  unfold poolSlot
  rw [dite_eq_left h₀,dite_eq_left h₀,e₁,e₁]
  by_cases h : b i = true
  · simp only [swapSlots,Fin.eta,he,h,if_true]; ring
  · simp only [swapSlots,Fin.eta,he,h]
    simp

theorem swapped_score {n : ℕ} (b : Marks d n) (p : RowPos d m ≃ Fin N) (g : Fin N → ℝ) :
    ∑ x ∈ referencePool (swapped b p), g x = (∑ x ∈ referencePool p, g x)-
      ∑ i, if b i = true then poolSlot g i.val.val p else 0 := by
  rw [← restricted_exchange_score_difference _ b p g]
  unfold swapped
  rw [reference_pool_after_mark_perm]; ring

theorem arrMean_sum {ι : Type*} (S : Finset ι) (F : ι → (RowPos d m ≃ Fin N) → ℝ) :
    arrMean (fun p => ∑ b ∈ S, F b p) = ∑ b ∈ S, arrMean (F b) := by
  unfold arrMean; rw [sum_comm,sum_div]

theorem sum_marks {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    ∑ x : ι → Bool, ∏ i, (if x i = true then a i else b i) = ∏ i, (a i+b i) := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i x => if x = true then a i else b i)]
  exact prod_congr rfl fun i _ => by simp

/-- The weight of the marks given the final arrangement. -/
noncomputable def backWeight (c : ℝ) (v : Fin N → ℝ) {n : ℕ} (p : RowPos d m ≃ Fin N)
    (b : Marks d n) : ℝ :=
  ∏ i, if b i = true then swapProb (-c) v i.val.val p else 1-swapProb c v i.val.val p

theorem markWeight_swapped (c : ℝ) (v : Fin N → ℝ) {n : ℕ} (p : RowPos d m ≃ Fin N)
    (b : Marks d n) : markWeight c v (swapped b p) b = backWeight c v p b := by
  unfold markWeight backWeight
  refine prod_congr rfl fun i _ => ?_
  unfold swapProb
  rw [slot_swapped]
  by_cases h : b i = true <;> simp [h]

/-- The same expectation, read from the final arrangement. -/
theorem pathMean_reverse (v : Fin N → ℝ) (s : ℝ)
    (Φ : ℕ → (RowPos d m ≃ Fin N) → (RowPos d m ≃ Fin N) → ℝ) :
    pathMean d m v s Φ = ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      arrMean fun p : RowPos d m ≃ Fin N =>
        ∑ b : Marks d n.val, backWeight (pathRate d s) v p b*Φ n (swapped b p) p := by
  unfold pathMean
  refine sum_congr rfl fun n _ => ?_
  congr 1
  rw [arrMean_sum,arrMean_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← arrMean_relabel (poolMarkPerm (extendPoolMarks _ b))
    (fun p => markWeight (pathRate d s) v p b*Φ n p (swapped b p))]
  congr 1; funext p
  change markWeight _ v (swapped b p) b*Φ n (swapped b p) (swapped b (swapped b p)) = _
  rw [swapped_swapped,markWeight_swapped]

variable [NeZero d]

theorem pairWeight_slots (s : ℝ) (v : Fin N → ℝ) {n : ℕ} (hn : n ≤ d) (p : RowPos d m ≃ Fin N) :
    pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n p =
      ∏ i : ↥(slotSet d (range n)), (1-pathRate d s*poolSlot v i.val.val p) := by
  rw [prod_coe_sort (slotSet d (range n)) (fun i => 1-pathRate d s*poolSlot v i.val p)]
  unfold pairWeight pathRate
  refine (prod_nbij Fin.val (fun i hi => by simpa [slotSet] using hi)
    (Fin.val_injective.injOn) (fun i hi => ?_) fun i hi => ?_).symm
  · have hi' : i < n := by simpa using hi
    exact ⟨⟨i,hi'.trans_le hn⟩,by simpa [slotSet] using hi',rfl⟩
  · rw [poolSlot_eq v i.isLt]; ring

theorem prob_add (c : ℝ) (v : Fin N → ℝ) (i : ℕ) (p : RowPos d m ≃ Fin N) :
    swapProb (-c) v i p+(1-swapProb c v i p) = 1-c*poolSlot v i p := by
  unfold swapProb
  rw [neg_mul]
  rcases le_total 0 (c*poolSlot v i p) with h | h
  · rw [max_eq_right (by linarith),max_eq_left h]; ring
  · rw [max_eq_left (by linarith),max_eq_right h]; ring

theorem backWeight_sum (s : ℝ) (v : Fin N → ℝ) {n : ℕ} (hn : n ≤ d) (p : RowPos d m ≃ Fin N) :
    ∑ b : Marks d n, backWeight (pathRate d s) v p b =
      pairWeight v (slotL d m) (slotR d m) (-s*d/rowRate d) n p := by
  unfold backWeight
  rw [sum_marks,pairWeight_slots s v hn p]
  exact prod_congr rfl fun i _ => prob_add _ _ _ _

end WindowHomogeneous
