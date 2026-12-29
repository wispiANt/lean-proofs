module

public import GeneralPosition.Double
public import GeneralPosition.Donors

@[expose] public section

open Finset
namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def high (b : Fin r) : Prop :=
  3 * transverse f.X f.x ≤ (∑ i, rowRank (f.A i)) + (rowRank (f.A b)+1).choose 2

open Classical in
theorem exit_slots (G : Finset f.Slot) (hG : G.card = transverse f.X f.x) :
    3 * transverse f.X f.x ≤ (∑ i, rowRank (f.A i)) +
      (G.filter fun s => f.high s.1).card := by
  classical
  let _ := f.finite.fintype
  obtain ⟨J,hJ,hn⟩ := f.frame_exists
  let e : ↥(Jᶜ) ≃ ↥G := Fintype.equivOfCardEq (by simp only [Fintype.card_coe,hJ,hG])
  let g : ↥(Jᶜ) ↪ f.Slot := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨S,p,hp,he,hs⟩ := expansion (f := f) hJ
  let l : Order J ↥f.U := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn])
  let t := l none
  have ht : 0 < total Sigma.fst S t p :=
    sum_pos (fun i _ => hp i) ⟨l,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have : Nonempty ↥(Jᶜ) := by
    have h := f.transverse_ge_two
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Jᶜ.card by omega)
    exact ⟨⟨k,hk⟩⟩
  obtain ⟨q,V,c,hq,hc,hv,hd⟩ := donor_basis Sigma.fst S t g ⟨p,ht.ne'⟩ he
  let D := univ.erase t
  let Z := singles D c
  have hz : 3 * transverse f.X f.x ≤ (∑ i, rowRank (f.A i)) + Z.card := by
    have h := donor_count D c hd
    have hD : D.card = f.U.ncard - 1 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rw [Fintype.card_coe,hJ,hD,f.count] at h
    have := f.double
    unfold Z
    omega
  apply hz.trans
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn (fun x => g (c x))
  · intro x hx
    let b := (g (c x)).1
    refine mem_filter.mpr ⟨(e (c x)).property,?_⟩
    choose F hF hf using fun l => hs l b
    have heq (u) (z : Params f.Slot ↥f.U) : total Sigma.fst F u z = total Sigma.fst S u z :=
      sum_congr rfl fun l _ => (hF l z).symm
    have hb (z : Params f.Slot ↥f.U) (i) :
        ∑ u, total Sigma.fst F u z * evalRow J (q.1,z.2) u (g i) = 0 := by
      simp_rw [heq]
      exact weighted_balance Sigma.fst S z (he z) q.1 _
    rw [← heq,← groups_sum F t b] at hq
    obtain ⟨A,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨hnt,_,hA,l',a,he',hdet⟩ := group_witness (b := b) hf ha
    obtain ⟨y,hy,hy'⟩ := assigned_hits l' a b hdet
      (he' ▸ hA) (g (c x)) rfl
    rw [he'] at hy
    have hyt : y ≠ t := by rintro rfl; contradiction
    have hcy : c x = c y := by
      by_contra hne
      exact hy' (by simp [evalRow,hc y hyt,hv,hne])
    have hyx := (mem_singles.mp hx).2 y (mem_erase.mpr ⟨hyt,mem_univ _⟩) hcy.symm
    have hbound := single_bound hv (b := b) hf hb hc ha
      ⟨x,mem_inter.mpr ⟨hyx ▸ hy,hx⟩⟩
    exact hz.trans (Nat.add_le_add_left hbound _)
  · intro x hx y hy hxy
    exact (mem_singles.mp hy).2 x (mem_singles.mp hx).1 (g.injective hxy)


theorem exit_low (R : Finset (Fin r)) (hr : ∀ i ∈ R, ¬ f.high i)
    (h : (∑ i, rowRank (f.A i)) < 3 * transverse f.X f.x) :
    2 * transverse f.X f.x + (∑ i ∈ R, rowRank (f.A i)) ≤ ∑ i, rowRank (f.A i) := by
  classical
  let L := f.slots R
  let m := transverse f.X f.x
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq (min_le_right m L.card)
  obtain ⟨G,hG,_,hg⟩ := exists_subsuperset_card_eq (subset_univ D)
    (hcard.trans_le (min_le_left _ _)) (by
      rw [card_univ,f.slot_count]
      exact f.excess.le)
  have he := f.exit_slots G hg
  have hs : G.filter (fun s => f.high s.1) ⊆ G \ D := by
    intro s hs
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    exact mem_sdiff.mpr ⟨hs,fun hd => hr s.1 (mem_filter.mp (hD hd)).2 hh⟩
  have hl := card_le_card hs
  rw [card_sdiff_of_subset hG,hg] at hl
  change D.card = min (transverse f.X f.x) (f.slots R).card at hcard
  rw [f.slots_card R] at hcard
  unfold m at hl
  omega

theorem exit (j : ℕ)
    (h : (∑ i, rowRank (f.A i)) + j.choose 2 < 3 * transverse f.X f.x) :
    2 * transverse f.X f.x ≤ ∑ i : Fin r with j ≤ rowRank (f.A i), rowRank (f.A i) := by
  classical
  let H := univ.filter fun i => j ≤ rowRank (f.A i)
  have hl : ∀ i ∈ Hᶜ, ¬ f.high i := by
    intro i hi
    have hlt : rowRank (f.A i) < j := by simpa [H] using hi
    have hle := Nat.choose_le_choose 2 (show rowRank (f.A i)+1 ≤ j from hlt)
    unfold high
    omega
  have hh := f.exit_low Hᶜ hl (by omega)
  rw [← sum_add_sum_compl H] at hh
  exact Nat.le_of_add_le_add_right hh

theorem exit_max (B : ℕ) (hb : ∀ i, rowRank (f.A i) ≤ B) :
    3 * transverse f.X f.x ≤ (∑ i, rowRank (f.A i)) + (B+1).choose 2 := by
  by_contra! hn
  have h := f.exit (B+1) hn
  have he : (univ.filter fun i => B+1 ≤ rowRank (f.A i)) = ∅ := by
    ext i
    simp [hb i]
  rw [he,sum_empty] at h
  have := f.transverse_ge_two
  omega

end
end Cascade.Failure
