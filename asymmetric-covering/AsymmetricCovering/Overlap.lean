module
public import AsymmetricCovering.LocalMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ye §4.3. Use subprobabilities so zero-probability live events
never require division. -/
@[expose] public section
namespace AsymmetricCovering
open Finset
noncomputable section
variable {Ω I : Type} [Fintype Ω]

theorem overlap_variance (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z ≤ 1)
    (S : Finset I) (X : Ω → I → ℝ)
    (hx : ∀ z i, i ∈ S → |X z i| ≤ 1)
    (T : I → Finset I) (L : ℝ) (ht : ∀ i ∈ S, ((T i).card : ℝ) ≤ L)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, j ∉ T i → (∑ z, p z * (X z i * X z j)) = 0) :
    ∑ z, p z * (∑ i ∈ S, X z i)^2 ≤ S.card * L := by
  classical
  let W := fun i j => ∑ z, p z * (X z i * X z j)
  have hW (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) : W i j ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hs
    intro z _
    apply mul_le_of_le_one_right (hp z)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hx z i hi)).trans (hx z j hj)
  have hr (i : I) (hi : i ∈ S) : (∑ j ∈ S, W i j) ≤ L := by
    calc
      _ ≤ ∑ j ∈ S, if j ∈ T i then (1:ℝ) else 0 := by
        refine sum_le_sum fun j hj => ?_
        split
        · exact hW i hi j hj
        · exact (hoff i hi j hj ‹_›).le
      _ ≤ _ := by
        rw [sum_boole,filter_mem_eq_inter]
        exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (ht i hi)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, W i j := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by rw [mul_comm (X z j)]
    _ ≤ _ := by
      simpa using sum_le_sum hr

/-- The error absorbs discarded indicators and the discrepancy of the
conditional mean from its target. Zero mass outside the live event suffices. -/
theorem degree_variance (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z ≤ 1)
    (S : Finset I) (X : Ω → I → ℝ) (μ : I → ℝ)
    (hx : ∀ z i, i ∈ S → X z i ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ S, μ i ∈ Set.Icc (0:ℝ) 1)
    (T : I → Finset I) (L : ℝ) (ht : ∀ i ∈ S, ((T i).card : ℝ) ≤ L)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, j ∉ T i →
      (∑ z, p z * ((X z i - μ i) * (X z j - μ j))) = 0)
    (d : Ω → ℝ) (D err : ℝ)
    (he : ∀ z, 0 < p z → |(d z - D) - ∑ i ∈ S, (X z i - μ i)| ≤ err) :
    ∑ z, p z * (d z - D)^2 ≤ 2*(S.card*L + err^2) := by
  let f := fun z i => X z i - μ i
  have hf : ∀ z i, i ∈ S → |f z i| ≤ 1 := by
    intro z i hi
    obtain ⟨a,b⟩ := hx z i hi
    obtain ⟨c,e⟩ := hm i hi
    unfold f
    rw [abs_le]
    constructor <;> linarith
  have hv := overlap_variance p hp hs S f hf T L ht hoff
  calc
    _ ≤ ∑ z, 2 * (p z * (∑ i ∈ S, f z i)^2 + p z * err^2) := by
      refine sum_le_sum fun z _ => ?_
      rcases (hp z).eq_or_lt with hz|hz
      · simp [← hz]
      rw [← mul_add,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hz.le
      have hh : |d z - D - ∑ i ∈ S, f z i| ≤ err := he z hz
      have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hh'
      linarith [sq_nonneg (d z - D - 2 * ∑ i ∈ S, f z i)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hv
        (mul_le_of_le_one_left (sq_nonneg _) hs)) (by norm_num)

theorem centered_pair (p X Y : Ω → ℝ) (u v : ℝ)
    (hx : ∑ z, p z * X z = (∑ z, p z)*u)
    (hy : ∑ z, p z * Y z = (∑ z, p z)*v)
    (hxy : ∑ z, p z * (X z * Y z) = (∑ z, p z)*(u*v)) :
    ∑ z, p z * ((X z - u)*(Y z - v)) = 0 := by
  calc
    _ = ∑ z, (p z * (X z * Y z) - (p z * X z)*v - (p z * Y z)*u + p z*(u*v)) := by
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
        hx,hy,hxy]
      ring

/-- Each test reads at most r cells, each used by at most d tests.
Within-cell dependence is unrestricted. -/
theorem test_overlap {B : Type} [DecidableEq I] [DecidableEq B] (S : Finset I)
    (read : I → Finset B) (r d : ℕ) (hr : ∀ i ∈ S, (read i).card ≤ r)
    (hd : ∀ b, (S.filter fun j => b ∈ read j).card ≤ d) (i : I) (hi : i ∈ S) :
    (S.filter fun j => ¬ Disjoint (read i) (read j)).card ≤ r*d := by
  let U := fun b => S.filter fun j => b ∈ read j
  have sub : (S.filter fun j => ¬ Disjoint (read i) (read j)) ⊆ (read i).biUnion U := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    obtain ⟨b,hi',hj'⟩ := not_disjoint_iff.mp h2
    exact mem_biUnion.mpr ⟨b,hi',mem_filter.mpr ⟨h1,hj'⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := read i) (fun b _ => hd b)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hr i hi)

theorem energy_from_vertices {E V : Type} [DecidableEq V] (G : Ω → Board E V)
    (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (U bad : Finset V) (hU : ∀ z, (G z).live ⊆ U)
    (D B L : ℝ) (hD : 0 ≤ D) (hDB : D ≤ B)
    (hd : ∀ z v, (G z).deg v ≤ B)
    (hgood : ∀ v ∈ U \ bad,
      (∑ z, (if v ∈ (G z).live then p z else 0) * ((G z).deg v - D)^2) ≤ L) :
    ∑ z, p z * (G z).energy D ≤ ((U \ bad).card:ℝ) * L + bad.card * B^2 := by
  let W := fun v => ∑ z, (if v ∈ (G z).live then p z else 0) * ((G z).deg v - D)^2
  have he (z : Ω) : p z * (G z).energy D =
      ∑ v ∈ U, (if v ∈ (G z).live then p z else 0) * ((G z).deg v - D)^2 := by
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hU z),
      Board.energy,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  change ∑ v ∈ U, W v ≤ _
  have hdj : Disjoint (U \ bad) (U ∩ bad) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have eq : (U \ bad) ∪ (U ∩ bad) = U := by ext; simp
  have hu := sum_union (f := W) hdj
  rw [eq] at hu
  rw [hu]
  apply add_le_add
  · simpa [W] using sum_le_sum hgood
  · have hb (v : V) : W v ≤ B^2 := by
      calc
        _ ≤ ∑ z, p z * B^2 := by
          apply sum_le_sum
          intro z _
          split
          · have hn : 0 ≤ (G z).deg v := Nat.cast_nonneg _
            have hw : |(G z).deg v - D| ≤ B := abs_le.mpr
              ⟨by linarith,by linarith [hd z v]⟩
            have hm := pow_le_pow_left₀ (abs_nonneg _) hw 2
            rw [sq_abs] at hm
            exact mul_le_mul_of_nonneg_left hm (hp z)
          · rw [zero_mul]; exact mul_nonneg (hp z) (sq_nonneg _)
        _ = _ := by rw [← sum_mul,hs,one_mul]
    apply (sum_le_sum (s := U ∩ bad) (fun v _ => hb v)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (sq_nonneg _)

end
end AsymmetricCovering
