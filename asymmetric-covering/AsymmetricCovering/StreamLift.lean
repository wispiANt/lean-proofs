module
public import AsymmetricCovering.StreamMarginal
set_option synthInstance.maxSize 4096

/-! Replace the exclusion table by any external finite experiment
with the same distribution. No extra independence inside a block. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [DecidableEq I] [Fintype I]
  [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]
variable (E G : Type) [Fintype E] [Fintype G] (n m : ℕ)
    (p : Space I K → Bool → ℝ) (l : Bool → ℝ)
    (q : Ω → ℝ) (g : Ω → Exclusions F I K U) (t : I × K → Set (Fˣ × U) → ℝ)
    (h : ∀ b, (∑ y, if g y = b then q y else 0) = mass t b)

include h in
theorem first_draw [Nonempty G] (f : Draw F I K U → List E → ℝ) :
    ∑ s : Joint (First.Draw I K) E G Ω n m, joint (First.law p l) q s *
      f (realize s.1.1 (g s.2)) (List.ofFn s.1.2.1) =
    ∑ z, world p t l z * Board.mean univ n (f z) :=
  (first_expect E G n m _ q (fun x y => f (realize x (g y)))).trans
    (world_expect p l q g t h (fun z => Board.mean univ n (f z)))

include h in
theorem second_draw [Nonempty E] (f : Draw F I K U → List G → ℝ) :
    ∑ s : Joint (First.Draw I K) E G Ω n m, joint (First.law p l) q s *
      f (realize s.1.1 (g s.2)) (List.ofFn s.1.2.2) =
    ∑ z, world p t l z * Board.mean univ m (f z) :=
  (second_expect E G n m _ q (fun x y => f (realize x (g y)))).trans
    (world_expect p l q g t h (fun z => Board.mean univ m (f z)))

include h in
theorem second_bound [Nonempty E]
    (ht : ∀ b, ∑ u, t b u = 1) (hn : ∀ b u, 0 ≤ t b u)
    (hp : ∀ b, ∑ u, p b u = 1) (hpn : ∀ b u, 0 ≤ p b u)
    (hl : ∑ u, l u = 1) (hln : ∀ u, 0 ≤ l u)
    (f : Draw F I K U → List G → ℝ) (Q : ℝ) (hf : ∀ z, Board.mean univ m (f z) ≤ Q) :
    ∑ s : Joint (First.Draw I K) E G Ω n m, joint (First.law p l) q s *
      f (realize s.1.1 (g s.2)) (List.ofFn s.1.2.2) ≤ Q := by
  rw [second_draw E G n m p l q g t h f]
  calc
    _ ≤ ∑ z, world p t l z * Q := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hf z) (world_nonneg p t l hpn hn hln z)
    _ = _ := by rw [← sum_mul,world_sum p hp t ht l hl,one_mul]

theorem joint_mark [Nonempty E] [Nonempty G] (p : ℝ)
    (hl : ∑ u, l u = 1) (hq : ∑ y, q y = 1)
    (i j : I) (z w : Space I K) (hne : (i,z) ≠ (j,w)) :
    (∑ s : Joint (First.Draw I K) E G Ω n m,
      joint (First.law (fun _ => trial p) l) q s *
      if First.marks s.1.1 i z ∧ First.marks s.1.1 j w then (1:ℝ) else 0) = p^2 :=
  (base_expect E G n m _ q hq (fun x : First.Draw I K =>
    if First.marks x i z ∧ First.marks x j w then (1:ℝ) else 0)).trans
    (mark_pair p l hl i j z w hne)

end
end AsymmetricCovering.Stream
