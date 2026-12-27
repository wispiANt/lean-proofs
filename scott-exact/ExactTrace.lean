module

public import Saving
public import Target

@[expose] public section

/- Group the empirical law by trace, including repeated traces.
No certificate, rank range or proof of splitting is imported here. -/
noncomputable section
open Finset TwoColours
namespace ExactSplit

/-- The equal-split trace bound, with
the rank restriction left to the caller. -/
def EqualTrace (r : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
    (∑ S ∈ T, w S) = 1 →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      traceLoad r T w x p ≤ (1 - gamma T w w / 2560) / 2^r ∧
      traceLoad r T w (blue x) (1-p) ≤ (1 - gamma T w w / 2560) / 2^r

theorem empirical {r : ℕ} (h : EqualTrace r) : EqualSaving r := by
  intro V _ _ H D he ho
  by_cases hn : H = ∅
  · subst H
    refine ⟨fun _ => 0,0,?_⟩
    simp [load,valid]
  have hm : (0:ℝ) < H.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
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
  let u := fun S => w S / H.card
  have mass : ∑ S ∈ T, u S = 1 := by unfold u; rw [← sum_div,hw,div_self hm.ne']
  obtain ⟨x,p,hx,hp,ha,hb⟩ := h T u ht (fun _ _ => by unfold u w; positivity) mass
  let pairs := ((H ×ˢ H).filter fun ef => (f ef.1 ∩ f ef.2).Nonempty).card
  have g : gamma T u u * (H.card:ℝ)^2 = pairs := by
    let k := fun S U : Finset V => if Disjoint S U then (0:ℝ) else 1
    calc
      _ = ∑ S ∈ T, w S * ∑ U ∈ T, w U * k S U := by
        unfold gamma u
        rw [sum_mul]
        apply sum_congr rfl
        intro S _
        rw [sum_mul,mul_sum]
        apply sum_congr rfl
        intro U _
        unfold k
        field_simp
      _ = ∑ e ∈ H, ∑ d ∈ H, k (f e) (f d) := by
        rw [total (fun S => ∑ U ∈ T, w U * k S U)]
        exact sum_congr rfl fun e _ => total (k (f e))
      _ = pairs := by
        unfold pairs
        rw [← sum_product',← sum_boole]
        apply sum_congr rfl
        intro ef _
        unfold k
        simp [Finset.not_disjoint_iff_nonempty_inter.symm]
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
  have bound (z : V → ℝ) (q : ℝ)
      (hL : traceLoad r T u z q ≤ (1 - gamma T u u / 2560) / 2^r) :
      2^r * load H (fun i => if i ∈ D then z i else q) * H.card ≤
        (H.card:ℝ)^2 - pairs / (2560:ℝ) := by
    have eqL : traceLoad r T u z q = traceLoad r T w z q / H.card := by
      unfold traceLoad u
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [eqL,div_le_iff₀ hm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hL
    rw [eq]
    linarith only [g,mul_le_mul_of_nonneg_right hL hm.le]
  refine ⟨fun i => if i ∈ D then x i else p,p,?_,hp,?_,?_,bound x p ha,?_⟩
  · intro i
    dsimp only
    split
    · rcases hx i with h|h <;> simp [h]
    · exact hp
  · intro i hi
    simpa [hi] using hx i
  · intro i hi
    simp [hi]
  · have eb : blue (fun i => if i ∈ D then x i else p) =
        fun i => if i ∈ D then blue x i else 1-p := by
      funext i
      by_cases hi : i ∈ D <;> simp [blue,hi]
    rw [eb]
    exact bound _ _ hb

end ExactSplit
