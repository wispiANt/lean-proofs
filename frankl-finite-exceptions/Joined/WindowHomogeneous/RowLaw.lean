module

public import Joined.WindowHomogeneous.PairStep
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

/-! The pool law of a single row (`a = 1`) at displacement `s`, and its derivative. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

/-- Positions of a row of size `d` in `N = 2d+m` labels; every row label has a partner slot. -/
abbrev RowPos (d m : ℕ) := PoolPositions d (Fin 0) (Fin m)

variable {d m N : ℕ}

/-- `E_s f`, `f` a function of the row: the actual tilted pool law of §12 for `a = 1`. -/
noncomputable def rowMean (d m : ℕ) (v : Fin N → ℝ) (l s : ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  tiltedPoolExpect (K := d) (I := Fin 0) (O := Fin m) v l (-s*d) f

def rowSlots (d m : ℕ) : Finset (RowPos d m) := univ.image Sum.inl

section
variable [NeZero d]

def slotL (d m : ℕ) [NeZero d] (i : ℕ) : RowPos d m := Sum.inl (Sum.inl (Fin.ofNat d i))
def slotR (d m : ℕ) [NeZero d] (i : ℕ) : RowPos d m := Sum.inr (Sum.inl (Fin.ofNat d i))

theorem row_slots : Slots (rowSlots d m) (slotL d m) (slotR d m) d := by
  have hi : Set.InjOn (Fin.ofNat d) (range d : Set ℕ) := by
    intro i hi j hj he
    have := congrArg Fin.val he
    simp only [Fin.ofNat] at this
    rwa [Nat.mod_eq_of_lt (by simpa using hi),Nat.mod_eq_of_lt (by simpa using hj)] at this
  refine ⟨fun i hi' j hj he => hi hi' hj ?_,fun i hi' j hj he => hi hi' hj ?_,
    fun i _ => mem_image_of_mem _ (mem_univ _),fun i _ => by simp [rowSlots,slotR]⟩
  · simpa [slotL] using he
  · simpa [slotR] using he

theorem card_rowSlots : (rowSlots d m).card = d := by
  unfold rowSlots
  rw [card_image_of_injective _ Sum.inl_injective,card_univ]
  simp

theorem poolSlot_eq (v : Fin N → ℝ) {i : ℕ} (hi : i < d) (p : RowPos d m ≃ Fin N) :
    poolSlot v i p = v (p (slotL d m i))-v (p (slotR d m i)) := by
  unfold poolSlot slotL slotR
  rw [dite_eq_left hi]
  have : Fin.ofNat d i = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [this]

theorem score_eq (v : Fin N → ℝ) (p : RowPos d m ≃ Fin N) :
    ∑ i ∈ referencePool p, v i = rowScore v (rowSlots d m) p := by
  unfold referencePool rowScore rowSlots
  rw [sum_image (fun _ _ _ _ h => Sum.inl_injective (p.injective h)),
    sum_image (fun _ _ _ _ h => Sum.inl_injective h)]

/-- The mean with a fixed number `n` of pairs. -/
noncomputable def countMean (d m : ℕ) [NeZero d] (v : Fin N → ℝ) (c : ℝ) (n : ℕ)
    (φ : ℝ → ℝ) : ℝ :=
  arrMean fun p : RowPos d m ≃ Fin N =>
    pairWeight v (slotL d m) (slotR d m) c n p*φ (rowScore v (rowSlots d m) p)

theorem rowMean_eq (v : Fin N → ℝ) (l s : ℝ) (hl : ⌊l+l⌋₊ ≤ d) (φ : ℝ → ℝ) :
    rowMean d m v l s (fun U => φ (∑ i ∈ U, v i)) =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*countMean d m v (-s*d/l) n φ := by
  unfold rowMean
  rw [← poisson_pool_joint_expectation,Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  unfold countMean arrMean
  rw [mul_div_assoc',mul_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [score_eq]
  have : ∏ j ∈ range n.val, (1+-s*d/l*poolSlot v j p) =
      pairWeight v (slotL d m) (slotR d m) (-s*d/l) n p := prod_congr rfl fun i hi => by
    rw [poolSlot_eq v (by have := mem_range.mp hi; omega)]
  rw [this]; ring

theorem countMean_one [Nonempty (RowPos d m ≃ Fin N)] (v : Fin N → ℝ) (c : ℝ) {n : ℕ}
    (hn : n ≤ d) : countMean d m v c n (fun _ => 1) = 1 := by
  refine Eq.trans ?_
    (tilted_pool_density_mass (K := d) (I := Fin 0) (O := Fin m) (α := Fin N) v c n hn)
  change _ = (∑ p : RowPos d m ≃ Fin N, (1:ℝ)*
    (∏ j ∈ range n, (1+c • poolSlot v j)) p)/(Fintype.card (RowPos d m ≃ Fin N) : ℝ)
  unfold countMean arrMean
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.prod_apply,one_mul]
  refine (mul_one _).trans ?_
  exact prod_congr rfl fun i hi => by
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    rw [poolSlot_eq v (by have := mem_range.mp hi; omega)]

/-- The fresh pair after `n` pairs. -/
noncomputable def freshMean (d m : ℕ) [NeZero d] (v : Fin N → ℝ) (c : ℝ) (φ : ℝ → ℝ)
    (n : ℕ) : ℝ :=
  arrMean fun p : RowPos d m ≃ Fin N => pairWeight v (slotL d m) (slotR d m) c n p*
    pairGap v (slotL d m) (slotR d m) n p*φ (rowScore v (rowSlots d m) p)

theorem poisson_step (l : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*poissonMass l (n+1) = l*poissonMass l n := by
  unfold poissonMass
  rw [Nat.factorial_succ]
  have : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast; field_simp; ring

end
end WindowHomogeneous
