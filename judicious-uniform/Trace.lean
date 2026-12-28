module

public import Balance

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- Unnormalised loads, with the common factor 2^r omitted. -/
def traceLoad {V : Type} (r : ℕ) (T : Family V) (w : Finset V → ℝ)
    (x : V → ℝ) (p : ℝ) :=
  ∑ S ∈ T, w S * ((∏ i ∈ S, x i) * p^(r-S.card))

/-- Only this specialization of Theorem 2 is needed. The same weights
are used for both colours and no discount is required. -/
def CommonTrace (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      traceLoad r T w x p ≤ 1 / 2^r * ∑ S ∈ T, w S ∧
      traceLoad r T w (blue x) (1-p) ≤ 1 / 2^r * ∑ S ∈ T, w S

theorem of_common {r : ℕ} (hr : 1 ≤ r) (h : CommonTrace r) : Balanced r := by
  apply of_hubBound hr
  intro V _ _ H D he ho
  let f := fun e : Finset V => e ∩ D
  let T := H.image f
  let w := fun S => ((H.filter fun e => f e = S).card : ℝ)
  have total (g : Finset V → ℝ) :
      ∑ S ∈ T, w S * g S = ∑ e ∈ H, g (f e) := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := T)
      (fun e he => mem_image_of_mem f he) (fun e => g (f e))]
    refine sum_congr rfl fun S _ => ?_
    unfold w
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => congrArg g (mem_filter.mp he).2.symm
  have hw : ∑ S ∈ T, w S = H.card := by simpa using total (fun _ => 1)
  have ht : ∀ S ∈ T, S.card < r := by
    intro S hS
    obtain ⟨e,hh,rfl⟩ := mem_image.mp hS
    rw [← he e hh]
    exact card_lt_card ⟨inter_subset_left, fun h' => ho e hh (h'.trans inter_subset_right)⟩
  obtain ⟨x,p,hx,hp,ha,hb⟩ := h V T w ht (fun _ _ => by unfold w; positivity)
  rw [hw] at ha hb
  have eq (z : V → ℝ) (q : ℝ) :
      load H (fun i => if i ∈ D then z i else q) = traceLoad r T w z q := by
    unfold traceLoad load
    rw [total]
    refine sum_congr rfl fun e hh => ?_
    rw [← prod_inter_mul_prod_sdiff e D]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).2) ?_
    have hc : (e \ D).card = r - (f e).card := by
      rw [card_sdiff, he e hh, inter_comm]
    rw [← hc, ← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  refine ⟨fun i => if i ∈ D then x i else p, ?_, ?_, (eq x p).le.trans ha, ?_⟩
  · intro i
    dsimp only
    split
    · rcases hx i with h | h <;> simp [h]
    · exact hp
  · intro i hi
    simpa [hi] using hx i
  · have hb' := (eq (blue x) (1-p)).le.trans hb
    convert hb' using 2
    funext i
    by_cases hi : i ∈ D <;> simp [blue,hi]

end TwoColours
