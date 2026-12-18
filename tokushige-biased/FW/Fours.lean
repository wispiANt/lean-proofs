module

public import FW.Shift
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The rank-four correction via triple incidences, including the small-layer cutoff. -/
open Finset
namespace FW
variable {n : ℕ}

private theorem common_triples {X Y : PointSet n} (hx : X.card = 4) (hy : Y.card = 4)
    (h : X ≠ Y) : ((X.powersetCard 3) ∩ (Y.powersetCard 3)).card ≤ 1 := by
  have hlt : (X ∩ Y).card < 4 := by
    by_contra! hh
    exact h ((eq_of_subset_of_card_le inter_subset_left (hx.le.trans hh)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hy.le.trans hh)))
  have he (T) (ht : T ∈ (X.powersetCard 3) ∩ (Y.powersetCard 3)) : T = X ∩ Y := by
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    exact eq_of_subset_of_card_le (subset_inter hs (mem_powersetCard.mp hb).1) (by omega)
  exact card_le_one.mpr fun A ha B hb => (he A ha).trans (he B hb).symm

def triples (E : Family n) := E.biUnion (fun X => X.powersetCard 3)

theorem triple_moment (E : Family n) (h : ∀ X ∈ E, X.card = 4) :
    (4*E.card)^2 ≤ (triples E).card * (E.card*(E.card+3)) := by
  let f := fun (A X : PointSet n) => if A ∈ X.powersetCard 3 then 1 else 0
  let d := fun A => ∑ X ∈ E, f A X
  have he (X) (hx : X ∈ E) : X.powersetCard 3 ⊆ triples E :=
    fun A ha => mem_biUnion.mpr ⟨X,hx,ha⟩
  have hsum (X) (hx : X ∈ E) : ∑ A ∈ triples E, f A X = 4 := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (he X hx)]
    simp [card_powersetCard,h X hx]
  have ht : ∑ A ∈ triples E, d A = 4*E.card := by
    unfold d
    rw [sum_comm,sum_congr rfl hsum]
    simp [mul_comm]
  have pair (X) (hx : X ∈ E) (Y) (hy : Y ∈ E) :
      (∑ A ∈ triples E, f A X * f A Y) ≤ 1 + if Y = X then 3 else 0 := by
    by_cases eq : Y = X
    · subst Y
      have e (A) : f A X * f A X = f A X := by unfold f; split <;> simp
      simp only [e,hsum X hx,ite_true,le_refl]
    have hi : X.powersetCard 3 ∩ Y.powersetCard 3 ⊆ triples E :=
      inter_subset_left.trans (he X hx)
    have e (A) : f A X*f A Y = if A ∈ X.powersetCard 3 ∩ Y.powersetCard 3 then 1 else 0 := by
      simp only [f,mem_inter]; split_ifs <;> simp_all
    rw [sum_congr rfl (fun A _ => e A),← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr hi,ite_eq_right eq]
    simpa using common_triples (h X hx) (h Y hy) (Ne.symm eq)
  have hsq : ∑ A ∈ triples E, d A ^ 2 ≤ E.card*(E.card+3) := by
    simp only [sq,d,sum_mul,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _X ∈ E, (E.card+3) := by
        apply sum_le_sum
        intro X hx
        rw [sum_comm]
        simp_rw [mul_comm _ (f _ X)]
        apply (sum_le_sum (pair X hx)).trans
        simp [sum_add_distrib,hx]
      _ = _ := by simp
  have hc := sum_mul_sq_le_sq_mul_sq (triples E) (fun _ => 1) d
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,ht] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hsq)

theorem small_four_layer (G : Family 11) (hr : Right G)
    (h : ∀ X ∈ G, X.card = 4) (hc : G.card ≤ 30) :
    5*G.card ≤ 11*(G.filter (fun A => Fin.last 10 ∈ A)).card := by
  let l := Fin.last 10
  let E := G.filter (fun A => l ∉ A)
  let H := G.filter (fun A => l ∈ A)
  have hall : H.card + E.card = G.card := card_filter_add_card_filter_not _
  have hx : ∀ X ∈ E, X.card = 4 := fun X he => h X (mem_filter.mp he).1
  have ht : (triples E).card ≤ H.card := by
    apply card_le_card_of_injOn (fun T => insert l T)
    · intro T hT
      obtain ⟨X,hX,hs⟩ := mem_biUnion.mp hT
      obtain ⟨hs,h3⟩ := mem_powersetCard.mp hs
      have h4 := hx X hX
      obtain ⟨hg,hl⟩ := mem_filter.mp hX
      obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬X ⊆ T by
        intro h'; have := card_le_card h'; omega)
      have he : T = X.erase i := eq_of_subset_of_card_le
        (fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,hs hj⟩)
        (by rw [card_erase_of_mem hi]; omega)
      rw [he]
      exact mem_filter.mpr ⟨hr _ hg _ hi l (lt_of_le_of_ne (Fin.le_last _)
        (by rintro rfl; contradiction)) hl,mem_insert_self _ _⟩
    · have hn (A) (ha : A ∈ triples E) : l ∉ A := by
        obtain ⟨X,hX,hs⟩ := mem_biUnion.mp ha
        exact fun h => (mem_filter.mp hX).2 ((mem_powersetCard.mp hs).1 h)
      intro A ha B hb he
      simpa only [erase_insert (hn A ha),erase_insert (hn B hb)] using
        congrArg (fun X => X.erase l) he
  have hs := (triple_moment E hx).trans (Nat.mul_le_mul_right _ ht)
  change 5*G.card ≤ 11*H.card
  by_cases hz : E.card = 0
  · omega
  have hi : 16*E.card ≤ H.card*(E.card+3) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    nlinarith
  have hu : E.card ≤ 16 := by
    by_contra! h'
    have he : H.card ≤ 13 := by omega
    nlinarith
  nlinarith

end FW
