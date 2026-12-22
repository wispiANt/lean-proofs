module

public import Many.Cylinders

@[expose] public section

open Finset
namespace EF.Tail
open Weighted
variable {n r t i j k a : ℕ} {p : ℝ} {G : Family n}

theorem earlier_walk {X : PointSet n} (h : First r t j (n := n) X) (hr : 0 < r) (hj : t+r*j ≤ n)
    (ij : i ≤ j) :
    let U := front n (t+r*i)
    let a := (X ∩ U).card-i
    t+r*(i+a) ≤ n ∧ (X ∩ U).card = i+a ∧ X \ U ∈ walk Uᶜ r (r*a) := by
  let U := front n (t+r*i)
  have le : t+r*i ≤ t+r*j := Nat.add_le_add_left (Nat.mul_le_mul_left _ ij) _
  have lo : i ≤ (X ∩ U).card := by
    rcases ij.eq_or_lt with e|l
    · subst j; exact h.1.ge
    exact (h.before hr l).le
  have eq := seg le X
  rw [h.1] at eq
  have bound : i+((X ∩ U).card-i) ≤ j := by unfold U at *; omega
  refine ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _).trans hj,
    (Nat.add_sub_of_le lo).symm,mem_walk.mpr ⟨fun _ he => mem_compl.mpr (mem_sdiff.mp he).2,
      t+r*j,hj,?_⟩⟩
  have tc := tail_card le hj
  rw [← Nat.mul_add,show (X ∩ U).card-i+((X \ U) ∩ front n (t+r*j)).card = j-i by
    unfold U at *; omega,Nat.mul_sub]
  omega

theorem grouped_cells (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) (hr : 0 < r)
    (I : Finset ℕ) (hi : ∀ i ∈ I, t+r*i ≤ n)
    (he : ∀ i ∈ I, ∃ X ∈ G, First r t i X)
    (mx : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ X ∈ G, First r t j X →
      (X ∩ front n (t+r*i)).card-i ≤ k)
    (big : ∀ i, t+r*i ≤ n → top (odds p) n r t i ≤ weight (odds p) G) :
    (∑ j ∈ I, weight (odds p) (cell G r t j)) ≤
      weight (odds p) G * ∑ a ∈ range (k+1), (9/8:ℝ)^a := by
  have hw : 0 < odds p := div_pos (by linarith) (by linarith)
  by_cases ne : I.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact mul_nonneg (nonneg hw _) (by positivity)
  obtain ⟨i,hI,least⟩ := exists_min_image I id ne
  let U := front n (t+r*i)
  let A := I.biUnion (cell G r t)
  let f := fun X : PointSet n => (X ∩ U).card-i
  have data (X) (hx : X ∈ A) : f X ≤ k ∧ t+r*(i+f X) ≤ n ∧
      (X ∩ U).card = i+f X ∧ X \ U ∈ walk Uᶜ r (r*f X) := by
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨fj,hh⟩ := mem_cell.mp hx
    have ij : i ≤ j := least _ hj
    refine ⟨?_,earlier_walk fj hr (hi _ hj) ij⟩
    rcases ij.eq_or_lt with e|lt
    · subst j; simp [f,U,fj.1]
    have hsub : U ⊆ front n (t+r*j) := front_mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ ij) _)
    have hm := mx i hI j hj lt _ hh (fj.restrict (by simp))
    change (X ∩ front n (t+r*j) ∩ U).card-i ≤ k at hm
    rwa [inter_assoc,inter_eq_right.mpr hsub] at hm
  rw [← cell_union hr (G := G)]
  change weight _ A ≤ _
  unfold weight
  rw [← sum_fiberwise_of_maps_to (g := f) (t := range (k+1))
    (fun X hx => mem_range.mpr (Nat.lt_succ_of_le (data X hx).1)) _,mul_sum]
  refine sum_le_sum fun a _ => ?_
  let B := A.filter fun X => f X = a
  change weight _ B ≤ weight _ G * _
  by_cases h : B.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h,show weight (odds p) (∅ : Family n) = 0 by simp [weight]]
    exact mul_nonneg (nonneg hw _) (by positivity)
  obtain ⟨X,hx⟩ := h
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  have lt := (data X hx).2.1
  rw [eq] at lt
  apply le_trans _ (mul_le_mul_of_nonneg_right (big _ lt) (by positivity))
  apply slice_bound hp hu hc lt
  intro Y hy
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  rw [← e]
  exact (data Y hy).2.2
end EF.Tail
