module

public import Unequal.Induction

@[expose] public section

/-! Passage from omission weights back to product measures, and the final statement. -/

open Finset
namespace Unequal
open EF EF.Weighted
variable {r n t : ℕ} {p : Fin r → ℝ}

theorem value_eq (hp : ∀ i, 0 < p i) {d : ℕ × (Fin r → ℕ)} (hd : d.1 ≤ n) :
    value p d = (∏ i, p i^n) * nval (fun i => odds (p i)) n d := by
  unfold value nval W
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← mul_assoc, cancel_free (hp i) (Nat.sub_le _ _), Nat.sub_sub_self hd]

theorem measure_eq (hp : ∀ i, 0 < p i) (F : Fin r → Family n) :
    ∏ i, μ (p i) (F i) = (∏ i, p i^n) * total (fun i => odds (p i)) (fun i => dual (F i)) := by
  unfold total
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => measure_dual (hp i) _

theorem model_measure (hp : ∀ i, 0 < p i) {d : ℕ × (Fin r → ℕ)} {F : Fin r → Family n}
    (hd : d.1 ≤ n) (hF : Model d F) : ∏ i, μ (p i) (F i) = value p d := by
  obtain ⟨C,hC,hF⟩ := hF
  rw [measure_eq hp, value_eq hp hd]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  dsimp only
  rw [hF, dual_omissions, weight_ball, hC]

theorem model_cross (hn : t ≤ n) {d : ℕ × (Fin r → ℕ)} {F : Fin r → Family n}
    (hd : d ∈ data r n t) (hF : Model d F) : Cross t F := by
  obtain ⟨C,hC,hF⟩ := hF
  obtain ⟨h1,h2,h3⟩ := mem_data.mp hd
  apply (cross_iff hn F).mpr
  simp only [hF, dual_omissions]
  apply balls_union
  omega

theorem main (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (hc : 5/2 ≤ ∑ i, (1-p i)) : Result p n t := by
  let w := fun i => odds (p i)
  have hw (i) : 0 < w i := div_pos (by linarith [hp' i]) (hp i)
  have g : Goal w n t := by
    have := goal hr ht hn (fun i => 1-p i) (fun i => by linarith [hp' i])
      (fun i => by linarith [hp i]) hc
    simp only [sub_sub_cancel] at this
    exact this
  let P := ∏ i, p i^n
  have P0 : 0 < P := prod_pos fun i _ => pow_pos (hp i) _
  obtain ⟨d0,hd0,hm⟩ := exists_max_image (data r n t) (value p) ⟨_,star_mem hn⟩
  refine ⟨value p d0,hm,⟨d0,hd0,rfl⟩,?_,?_⟩
  · obtain ⟨C,_,hC⟩ := exists_subset_card_eq (show d0.1 ≤ (univ : PointSet n).card by
      simpa using (mem_data.mp hd0).2.1)
    have hF : Model d0 (fun i => omissions C (d0.2 i)) := ⟨C,hC,fun _ => rfl⟩
    exact ⟨_,model_cross hn hd0 hF,model_measure hp (mem_data.mp hd0).2.1 hF⟩
  intro F hF
  have hu : UnionBound (n-t) (fun i => dual (F i)) := (cross_iff hn F).mp hF
  constructor
  · obtain ⟨d,hd,le⟩ := upper hw hn g hu
    refine le_trans ?_ (hm d hd)
    rw [measure_eq hp, value_eq hp (mem_data.mp hd).2.1]
    exact mul_le_mul_of_nonneg_left le P0.le
  constructor
  · intro he
    have dom : Dom w n t (fun i => dual (F i)) := by
      intro d hd
      apply le_of_mul_le_mul_left _ P0
      have := hm d hd
      rwa [← he, measure_eq hp, value_eq hp (mem_data.mp hd).2.1] at this
    obtain ⟨d,hd,e,C,hC,hB⟩ := exact_cover hw hn dom (all_cover hw hn g hu dom)
    refine ⟨d,hd,?_,C,hC,fun i => ?_⟩
    · rw [← he, measure_eq hp, value_eq hp (mem_data.mp hd).2.1]
      exact congrArg (P*·) e
    · have := congrArg dual (hB i)
      rwa [dual_dual, ← dual_omissions, dual_dual] at this
  · rintro ⟨d,hd,e,hM⟩
    rw [model_measure hp (mem_data.mp hd).2.1 hM, e]

end Unequal
