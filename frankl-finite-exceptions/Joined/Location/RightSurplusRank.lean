module

public import Joined.Location.LocalRankLaw
public import Joined.Location.RightSurplus
public import Joined.Location.RightSurplusConditioning

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The fallback on a surplus rank has mean at least the old rank whose
suffix is full. The preceding part is compared after forcing the largest
remaining labels, which preserves the number of ones. -/
theorem right_surplus_rank_ge {b b' N k l : ℕ}
    (hb : b' ≤ b) (hbL : b ≤ b'+l) (hl : l ≤ N)
    (hk : k ≤ b') (f : Test (b'+l)) (hf : ShiftedTest (d := k+l) f) :
    let A := initialSegment (b'+l) b
    smean A (k+(b-b')) (fun X => f (X ∪ Aᶜ)) ≤
      expectation ((slice (b+N) (k+l)).filter (fun X => prefixCount b X = k))
        (rightmostDeletion (Nat.add_le_add_right hk l) (Nat.add_le_add hb hl) f) := by
  intro A
  have h := surplus_forced_prefix_mean hb hbL hk f hf
  change smean A (k+(b-b')) (fun X => f (X ∪ Aᶜ)) ≤ _ at h
  refine h.trans ?_
  let G := rightmostDeletion (Nat.add_le_add_right hk l) (Nat.add_le_add hb hl) f
  let F (X : Row b) (Y : Row N) := G (joinParts X Y)
  rw [local_rank_mean]
  change _ ≤ smean (univ : Row b) k (fun X => smean (univ : Row N) l (F X))
  have he :
      smean (univ : Row b) k (fun X => smean (univ : Row N) l (F X)) =
        smean (univ : Row N) l (fun Y => smean (univ : Row b) k (fun X => F X Y)) := by
    simp_rw [smean_eq,← sum_div,div_div]
    rw [sum_comm,mul_comm]
  rw [he]
  let a := expectation (slice b' k) (fun X => f (joinParts X (univ : Row l)))
  change a ≤ _
  rw [← smean_const (M := (univ : Row N)) (by simpa using hl : l ≤ (univ : Row N).card) a]
  apply smean_mono
  intro Y _ hY
  have h := right_surplus_prefix_mean hb hl hk Y hY f hf
  have hE (g : Test b) : expectation (slice b k) g = smean (univ : Row b) k g := by
    rw [smean_eq]
    simp only [expectation,slice,card_powersetCard]
  rw [hE] at h
  exact h

/-- Conditional mean on the last feasible rank with every outside
label present. The outside slice is a singleton. -/
theorem full_suffix_rank_mean {L b k d : ℕ} (hb : b ≤ L) (hD : k+(L-b) = d)
    (f : Test L) :
    let A := initialSegment L b
    expectation ((slice L d).filter (fun X => prefixCount b X = k)) f =
      smean A k (fun X => f (X ∪ Aᶜ)) := by
  intro A
  let a : Parameters := ⟨0,0,L,d⟩
  let B : Split a := ⟨b,k⟩
  have he : B.rank ((k:ℤ)-B.K) = (slice L d).filter (fun X => prefixCount b X = k) := by
    ext X
    simp only [Split.rank,Split.offset,B,a,mem_filter,sub_self,sub_eq_zero,Int.natCast_inj]
  have hA : Aᶜ.card = L-b := by
    unfold A
    rw [card_compl,Fintype.card_fin,card_initialSegment hb]
  have hs := sum_rank B k (L-b) hD f
  rw [he] at hs
  change (_ : ℝ) = ∑ p ∈ A.powersetCard k ×ˢ Aᶜ.powersetCard (L-b), f (p.1 ∪ p.2) at hs
  rw [← hA,powersetCard_self,sum_product] at hs
  simp only [sum_singleton] at hs
  have hCard : ((slice L d).filter (fun X => prefixCount b X = k)).card = A.card.choose k := by
    have hc := sum_rank B k (L-b) hD (fun _ => (1:ℕ))
    rw [he] at hc
    change (∑ X ∈ (slice L d).filter (fun X => prefixCount b X = k), (1:ℕ)) =
      ∑ p ∈ A.powersetCard k ×ˢ Aᶜ.powersetCard (L-b), (1:ℕ) at hc
    rw [← hA,powersetCard_self] at hc
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_product,card_singleton,card_powersetCard,Nat.cast_id] using hc
  rw [expectation,smean_eq,hCard,hs]

/-- A surplus rank of the enlarged slice pays the mean of the last
feasible rank of the original slice. -/
theorem right_surplus_full_suffix_ge {b b' N k l : ℕ}
    (hb : b' ≤ b) (hbL : b ≤ b'+l) (hl : l ≤ N)
    (hk : k ≤ b') (f : Test (b'+l)) (hf : ShiftedTest (d := k+l) f) :
    expectation ((slice (b'+l) (k+l)).filter (fun X => prefixCount b X = k+(b-b'))) f ≤
      expectation ((slice (b+N) (k+l)).filter (fun X => prefixCount b X = k))
        (rightmostDeletion (Nat.add_le_add_right hk l) (Nat.add_le_add hb hl) f) := by
  rw [full_suffix_rank_mean hbL (show (k+(b-b'))+(b'+l-b) = k+l by omega)]
  exact right_surplus_rank_ge hb hbL hl hk f hf


/-- Cast-free statement of the surplus comparison for arbitrary
population lengths whose part sizes have been identified. -/
theorem right_surplus_rank_generic {L M d b b' N k l : ℕ}
    (hL : L = b'+l) (hM : M = b+N) (hd : d = k+l)
    (hb : b' ≤ b) (hbL : b ≤ L) (hl : l ≤ N)
    (hk : k ≤ b') (f : Test L) (hf : ShiftedTest (d := d) f) :
    expectation ((slice L d).filter (fun X => prefixCount b X = d-(L-b))) f ≤
      expectation ((slice M d).filter (fun X => prefixCount b X = k))
        (rightmostDeletion (show d ≤ L by omega) (show L ≤ M by omega) f) := by
  subst L
  subst M
  subst d
  rw [show k+l-(b'+l-b) = k+(b-b') by omega]
  exact right_surplus_full_suffix_ge hb hbL hl hk f hf

theorem right_surplus_rank_actual {L d i b k : ℕ}
    (hd : d ≤ L) (hb : b ≤ L) (hk : k ≤ d) (hN : d-k ≤ L+i-b)
    (hsurplus : L-b < d-k) (f : Test L) (hf : ShiftedTest (d := d) f) :
    expectation ((slice L d).filter (fun X => prefixCount b X = d-(L-b))) f ≤
      expectation ((slice (L+i) d).filter (fun X => prefixCount b X = k))
        (rightmostDeletion hd (Nat.le_add_right L i) f) := by
  exact right_surplus_rank_generic (b' := L-(d-k)) (N := L+i-b) (l := d-k)
    (by omega) (by omega) (by omega) (by omega) hb hN (by omega) f hf


end Window.Location
