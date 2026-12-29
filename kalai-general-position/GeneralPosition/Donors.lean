module

public import GeneralPosition.Recolour

@[expose] public section

open Finset
namespace Cascade
noncomputable section
variable {α K : Type} [DecidableEq α] [Fintype K] [DecidableEq K]

theorem donor_count (D : Finset α) (c : α → K)
    (hc : ∀ k, ∃ x ∈ D, c x = k) :
    2 * Fintype.card K ≤ D.card + (singles D c).card := by
  let n := fun (E : Finset α) k => (E.filter fun x => c x = k).card
  have he (E) : ∑ k, n E k = E.card := by
    simpa [n] using sum_fiberwise_of_maps_to (s := E) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun _ => 1 : α → ℕ)
  rw [← he D,← he (singles D c),← sum_add_distrib,mul_comm,
    ← smul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro k _
  obtain ⟨x,hx,rfl⟩ := hc k
  have hp : 0 < n D (c x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  by_cases h : 2 ≤ n D (c x)
  · omega
  have hs : x ∈ singles D c := mem_singles.mpr ⟨hx,fun y hy heq =>
    card_le_one.mp (show (D.filter fun y => c y = c x).card ≤ 1 from by
      change n D (c x) ≤ 1; omega) y (mem_filter.mpr ⟨hy,heq⟩) x (mem_filter.mpr ⟨hx,rfl⟩)⟩
  have : 0 < n (singles D c) (c x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hs,rfl⟩⟩
  omega

namespace Generic
variable {I B L : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype L] [DecidableEq L] {J : Finset I} (block : I → B)
    (S : Order J L → Signs J B) (t : L) (g : ↥(Jᶜ) ↪ I)

theorem weighted_balance (p : Params I L)
    (h : ∀ i ∈ Jᶜ, ∑ l, frozen block l (S l) p * p.2 (l none) i = 0)
    (M : I → I → ℝ) (a : I) :
    ∑ u, total block S u p * evalRow J (M,p.2) u a = 0 := by
  classical
  have he : ∑ u, total block S u p * evalRow J (M,p.2) u a =
      ∑ l, frozen block l (S l) p * evalRow J (M,p.2) (l none) a := by
    simp only [total,Finset.sum_mul,Finset.sum_filter]
    rw [sum_comm]
    simp [ite_mul]
  rw [he]
  simp only [evalRow,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => by rw [← sum_mul,h i hi,zero_mul]

theorem donor_basis [Nonempty ↥(Jᶜ)] (hn : ∃ p, total block S t p ≠ 0)
    (h : ∀ p : Params I L, ∀ i ∈ Jᶜ, ∑ l, frozen block l (S l) p * p.2 (l none) i = 0) :
    ∃ (p : Params I L) (V : ↥(Jᶜ) → I → ℝ) (c : L → ↥(Jᶜ)),
      total block S t p ≠ 0 ∧ (∀ u, u ≠ t → p.2 u = V (c u)) ∧
      (∀ k i, ∑ j ∈ Jᶜ, V k j * p.1 (g i) j = if i = k then 1 else 0) ∧
      ∀ k, ∃ x ∈ univ.erase t, c x = k := by
  classical
  obtain ⟨p,hp,hm⟩ := choose_stack block S t g hn
  obtain ⟨v,hv,he⟩ := dual g p hm
  obtain ⟨q,hq,hnq,hc⟩ := total_basis block p S t v hv hp (univ.erase t)
    (notMem_erase _ _)
  have hcol (u : L) : ∃ k, u ≠ t → q.2 u = v k := by
    by_cases hu : u = t
    · exact ⟨Classical.arbitrary _,fun h => (h hu).elim⟩
    obtain ⟨k,hk⟩ := hc u (by simp [hu])
    exact ⟨k,fun _ => hk⟩
  choose c hc' using hcol
  refine ⟨q,v,c,hnq,hc',by rw [hq]; exact he,fun k => ?_⟩
  by_contra! hh
  let r := replace q t (v k)
  have hs := row_balance block S r (h r) (g k)
  rw [sum_eq_single_of_mem t (mem_univ _) ?_] at hs
  · have hr : total block S t r = total block S t q :=
      total_congr block r S t rfl (by intro u hu; simp [r,replace,hu])
    rw [hr] at hs
    exact hnq (by simpa [evalRow,r,replace,hq,he] using hs)
  intro u _ hu
  have hne := hh u (by simp [hu])
  simp [evalRow,r,replace,hu,hq,hc' u hu,he,Ne.symm hne]

end Generic
end
end Cascade
