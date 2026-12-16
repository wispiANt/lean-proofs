module

public import EMC.SpectralMixed

@[expose] public section


open Finset EMC EMC.Spec
noncomputable section
namespace EK.LocalSpec
variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem inclusion_bound (hk : 3 ≤ k) (s : Finset α) (hs : s.card = 3*k)
    (f : Finset α → ℝ) (hf : avg (layer (k-1) s) f = 0) :
    dot (layer k s) (fun B => avg (layer (k-1) B) f) (fun B => avg (layer (k-1) B) f) ≤
    ((k:ℝ)-1)*(2*k)/(k*(2*k+1)) * dot (layer (k-1) s) f f := by
  let r := fun j => ratio (k-1) k j * ratio (2*k) (2*k+1) j
  have h1 : r 1 = ((k:ℝ)-1)*(2*k)/(k*(2*k+1)) := by
    unfold r
    rw [ratio_one, ratio_one, Nat.cast_sub (by omega), div_mul_div_comm]
    push_cast
    rfl
  let L := K (k-1) s
  have hd : dot (layer k s) (fun B => avg (layer (k-1) B) f)
      (fun B => avg (layer (k-1) B) f) = dot (layer (2*k) s) (L f) (L f) := by
    refine Eq.trans ?_ (avg_disj_marginal s k (2*k) (by omega) (fun B => L f B * L f B))
    apply avg_congr
    intro X hX
    obtain ⟨h,c⟩ := mem_powersetCard.mp hX
    have e : layer (2*k) (s \ X) = {s \ X} := by
      rw [show 2*k = (s \ X).card by rw [card_sdiff_of_subset h,c]; omega,
        layer, powersetCard_self]
    rw [e, avg, sum_singleton, card_singleton, Nat.cast_one, div_one]
    unfold L K
    rw [Finset.sdiff_sdiff_eq_self h]
  let P := fun g X => r 1 * g X - K (2*k) s (L g) X
  have he (g h : Finset α → ℝ) :
      dot (layer (k-1) s) (P g) h = r 1 * dot (layer (k-1) s) g h -
        dot (layer (2*k) s) (L h) (L g) := by
    unfold P
    rw [sub, scale, dotK]
  rw [hd, ← h1, ← sub_nonneg, ← he]
  refine psd P ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer (2*k) s)]
  intro j hj _ g hg
  have hb : r j ≤ r 1 := mul_le_mul (ratio_antitone (by omega) hj)
    (ratio_antitone (by omega) hj) (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  refine ⟨_,sub_nonneg.mpr hb,hg.lead (fun i => r 1 - r i) ?_⟩
  intro B hB hc
  unfold P L
  rw [sub,scale,(hg.applyK (l:=2*k) (by omega)).dotK_inc (by omega) hB hc,
    hg.dotK_inc (by omega) hB hc, show s.card-(k-1) = 2*k+1 by omega,
    show s.card-2*k = k by omega, signed,signed]
  rw [← mul_assoc ((-1:ℝ)^B.card * _), mul_mul_mul_comm ((-1:ℝ)^B.card),
    ← mul_pow, neg_one_mul, neg_neg, one_pow]
  unfold r
  ring

end EK.LocalSpec
