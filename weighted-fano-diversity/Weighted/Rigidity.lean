module

public import Weighted.Reduction

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {H F : Family n}

lemma assign_edges (F H : Family n) : ∃ f : PointSet n → PointSet n,
    (∀ X ∈ F, f X ⊆ X) ∧ (∀ X ∈ F \ residue F H, f X ∈ H) := by
  classical
  let f := fun X => if h : Contains H X then h.choose else ∅
  refine ⟨f,?_,?_⟩
  · intro X _
    unfold f
    split
    next h => exact h.choose_spec.2
    exact empty_subset _
  intro X hx
  obtain ⟨t,u⟩ := mem_sdiff.mp hx
  have h : Contains H X := by by_contra m; exact u (mem_residue.mpr ⟨t,m⟩)
  simpa only [f,dite_eq_left h] using h.choose_spec.1

lemma seven_estimate (h : TripleSystem H) (size : ∀ X ∈ F, #X = k)
    (sev : #(supp H) = 7) {Z : PointSet n} (s : Z ⊆ supp H) (sz : #Z = 3)
    (low : ∀ i ∈ Z, deg H i = 2) :
    3 * #F ≤ 4*delta F + 6*extCount n k 3 + 3*#(residue F H) := by
  obtain ⟨f,u,v⟩ := assign_edges F H
  let G := F \ residue F H
  let d := fun i => #(G.filter fun X => i ∈ f X)
  have sg : G ⊆ F := sdiff_subset
  have reg : ∑ i ∈ supp H, d i = 3 * #G := by
    unfold d
    simp only [card_filter]
    rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro X hx
    rw [← card_filter,show (supp H).filter (· ∈ f X) = f X from by
      ext i; simp; exact fun e => in_supp (v _ hx) e]
    exact h.size _ (v _ hx)
  have a : ∑ i ∈ (supp H \ Z), d i ≤ 4*delta F := by
    have e : #(supp H \ Z) = 4 := by rw [card_sdiff_of_subset s,sev,sz]
    rw [← e,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    apply le_trans _ (degree_le F i)
    apply card_le_card
    intro X hx
    obtain ⟨g,m⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sg g,u _ (sg g) m⟩
  have b : ∑ i ∈ Z, d i ≤ 6*extCount n k 3 := by
    rw [show 6*extCount n k 3 = #Z * (2 * extCount n k 3) by rw [sz]; ring,
      ← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [← low i hi]
    unfold deg
    apply contained_count (fun X hx => size X (sg (mem_filter.mp hx).1))
      (fun T ht => h.size T (mem_filter.mp ht).1)
    intro X hx
    obtain ⟨g,m⟩ := mem_filter.mp hx
    exact ⟨_,mem_filter.mpr ⟨v _ g,m⟩,u X (sg g)⟩
  rw [← sum_sdiff s] at reg
  have r : #G + #(residue F H) = #F := card_sdiff_add_card_eq_card (show residue F H ⊆ F from fun _ m => (mem_residue.mp m).1)
  omega

lemma base_score (_p : Scale n k C) (att : target n k C ≤ score C F) :
    (7-3*C)*A n k ≤ (#F : ℝ) - C*delta F := by
  unfold target score at att
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _)
    (Nat.cast_nonneg _))) att

lemma exclude_missing (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (app : Approx n k F H) (h : TripleSystem H) (att : target n k C ≤ score C F)
    (sev : #(supp H) = 7) {Z : PointSet n} (s : Z ⊆ supp H) (sz : #Z = 3)
    (low : ∀ i ∈ Z, deg H i = 2) : False := by
  have e := seven_estimate h size sev s sz low
  have t := three_inc (F := F) h (Subset.rfl : supp H ⊆ supp H)
  rw [sev] at t
  have := app.small
  have := p.triples
  have l : 3*(#F : ℝ) ≤ 7*delta F + 3*10^12*(B n k : ℝ) := by
    exact_mod_cast (by omega : 3 * #F ≤ 7 * delta F + 3 * 10^12 * B n k)
  have a : 3*(#F : ℝ) ≤ 4*delta F + 6*(A n k : ℝ) + 4*10^12*(B n k : ℝ) := by
    exact_mod_cast (by omega : 3 * #F ≤ 4*delta F + 6*A n k + 4*10^12*B n k)
  have top := base_score p att
  have pos : (0:ℝ) < B n k := by exact_mod_cast p.posB
  have tiny : (10:ℝ)^16 * B n k ≤ A n k := by exact_mod_cast p.tiny
  have lo := p.lo
  have hi := p.hi
  have d : 29*(A n k : ℝ) ≤ 10*delta F := by
    by_contra! m
    nlinarith [p.error,mul_pos (show 0 < 7-3*C by linarith) (sub_pos.mpr m)]
  have y := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr d)
  have z := mul_nonneg (sub_nonneg.mpr hi.le) (Nat.cast_nonneg (α := ℝ) (A n k))
  linarith

theorem triple_reduction (p : Scale n k C) (size : ∀ X ∈ F, #X = k)
    (meet : Cross F F) (app : Approx n k F H) (h : TripleSystem H)
    (att : target n k C ≤ score C F) : FanoForm C k F := by
  by_cases hs : 7 ≤ #(supp H)
  · apply recover p (h.plane hs ?_) size meet att app.small
    intro i hi j hj
    by_contra e
    obtain ⟨sev,Z,s,sz,low⟩ := h.missing hs hi hj e
    exact exclude_missing p size app h att sev s sz low
  obtain ⟨S,s,_,sz⟩ := exists_subsuperset_card_eq (subset_univ (supp H))
    (by omega : #(supp H) ≤ 6) (by simp; have := p.room; omega)
  exact (att.not_gt (exclude_six p size meet app h s sz)).elim
end Weighted
