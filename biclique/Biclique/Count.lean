module
public import Biclique.Hall
public import Biclique.Serial
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s M : ℕ}
abbrev board (w : Row B r M) := w.1.1
noncomputable def rows (S : Finset (Cell B r s M)) :=
  univ.filter fun w => 0 < (picked S w).card
noncomputable def onSet (T : Finset (Row B r M)) (H : Finset B) :=
  T.filter fun w => board w ∈ H
noncomputable def boards (T : Finset (Row B r M)) := T.image board
noncomputable def progression_mass (S : Finset (Cell B r s M)) (T : Finset (Row B r M)) :=
  ∑ w ∈ T, (picked S w).card
noncomputable def many (S : Finset (Cell B r s M)) :=
  univ.filter fun v => ∃ i, M ≤ (touched S v i).card + 4*r
noncomputable def inactive (S : Finset (Cell B r s M)) :=
  univ.filter fun v => (blocked S v).card = 0

variable (S : Finset (Cell B r s M))
theorem cost_bound (T : Finset (Row B r M)) :
    (rows S).card + progression_mass S T ≤ S.card + (rows S ∩ T).card := by
  have eq : ∑ w, (picked S w).card = S.card := by
    refine Eq.trans (sum_congr rfl ?_) (fiber_card S)
    intro w _; congr 1; ext; simp [picked]
  have le : (rows S \ T).card ≤ progression_mass S (rows S \ T) := by
    simpa [progression_mass] using (sum_le_sum (s := rows S \ T) (f := fun _ => 1)
      (g := fun w => (picked S w).card) fun w hw =>
        (mem_filter.mp (mem_sdiff.mp hw).1).2)
  have tot : progression_mass S (rows S \ T) + progression_mass S T ≤ S.card := by
    unfold progression_mass
    rw [← sum_union sdiff_disjoint]
    exact (sum_le_sum_of_subset (subset_univ _)).trans_eq eq
  have := card_sdiff_add_card_inter (rows S) T
  omega

theorem progression_row_count (H : Finset B) (n : ℕ)
    (h : ∀ v ∈ H, n ≤ ∑ i, (touched S v i).card) :
    H.card*n ≤ (onSet (rows S) H).card := by
  have e (v : B) : ((rows S).filter fun w => board w = v).card =
      ∑ i, (touched S v i).card := by
    simp only [rows, filter_filter,card_filter,Fintype.sum_prod_type,board,touched]
    simp [ite_and,and_comm, sum_ite_eq']
  unfold onSet
  rw [← sum_card_fiberwise_eq_card_filter,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun v hv => (h v hv).trans_eq (e v).symm

omit [Fintype B] in
theorem block_count (v : B) :
    (blocked S v).card*M ≤ ∑ i, (touched S v i).card := by
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum fun i hi => le_of_eq (mem_filter.mp hi).2.symm).trans
    (sum_le_sum_of_subset (subset_univ _))

theorem heavy_count :
    (heavy S).card*((r-4*s)*M) ≤ (onSet (rows S) (heavy S)).card := by
  apply progression_row_count
  intro v hv
  have := (mem_filter.mp hv).2
  exact (Nat.mul_le_mul_right M (show r-4*s ≤ (blocked S v).card by omega)).trans
    (block_count S v)

theorem active_count :
    ((inactive S ∪ heavy S)ᶜ).card*M ≤ (rows S \ onSet (rows S) (heavy S)).card := by
  refine (progression_row_count S _ _ ?_).trans (card_le_card ?_)
  · intro v hv
    simp [inactive] at hv
    exact (Nat.le_mul_of_pos_left M (card_pos.mpr (nonempty_iff_ne_empty.mpr hv.1))).trans (block_count S v)
  · intro w hw
    obtain ⟨h,g⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨h,fun k => mem_compl.mp g (mem_union_right _ (mem_filter.mp k).2)⟩

theorem many_count (H : Finset B) :
    (many S \ H).card*(M-4*r) ≤ (onSet (rows S) (many S \ H)).card := by
  apply progression_row_count
  intro v hv
  obtain ⟨i,hi⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
  exact (show M-4*r ≤ (touched S v i).card by omega).trans
    (single_le_sum (f := fun j => (touched S v j).card) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem dense_count :
    (dense S).card*(s*M-4*r) ≤ progression_mass S (dense S) := by
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w hw
  have := (mem_filter.mp hw).2
  omega
end Biclique
