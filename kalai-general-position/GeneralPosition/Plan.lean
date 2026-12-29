module

public import GeneralPosition.Direct

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Scalar Receiver
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
    {Y S P : Finset (Point d)} {i : Fin r} {c b : ℕ} {L : Family d r}

theorem Lists.receiver (h : f.Lists J Y L) (hg : Y ⊆ f.X) (hf : f.Floor J Y c)
    (hi : i ∈ J) (he : Edge f.X f.x (L i) S) : Nonempty (f.Receiver J Y S i c) := by
  have hs := he.subset.trans (h.sub i hi)
  exact ⟨⟨Classical.choice (he.left.chart f.gp (hs.trans hg)),f.gp,hs.trans hg,he.left⟩,
    hi,hg,hs,hf⟩

theorem Lists.full_pool (h : f.Lists J Y L) (hi : i ∈ J) (he : Edge f.X f.x (L i) S) :
    ∃ P, Ready (f := f) (J := J) (Y := Y) (S := S) (i := i) P ∧ L i \ S ⊆ P ∧
      (spare J Y L).card + (L i \ S).card = P.card := by
  let D := spare J Y L
  have hd : Disjoint D (L i) := disjoint_left.mpr fun x hx hl =>
    (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hl⟩)
  let P := D ∪ (L i \ S)
  have hp : P ⊆ Y \ S := union_subset (fun x hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hs => disjoint_left.mp hd hx (he.subset hs)⟩)
    (sdiff_subset_sdiff (h.sub i hi) Subset.rfl)
  refine ⟨P,⟨hp,L,⟨?_,(h.remove hi).sep⟩,(h.remove hi).edge⟩,subset_union_right,
    (card_union_of_disjoint (hd.mono_right sdiff_subset)).symm⟩
  intro j hj x hx
  obtain ⟨hy,hn⟩ := mem_sdiff.mp ((h.remove hi).sub j hj hx)
  refine mem_sdiff.mpr ⟨hy,fun hm => ?_⟩
  rcases mem_union.mp hm with hs|hP
  · exact hn (he.subset hs)
  rcases mem_union.mp hP with hD|hL
  · exact (mem_sdiff.mp hD).2 (mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,hx⟩)
  exact hn (mem_sdiff.mp hL).1

theorem Lists.remaining (h : f.Lists J Y L) (hi : i ∈ J)
    {L' : Family d r} (hl : f.Lists (J.erase i) (Y \ (S ∪ P)) L')
    {M w : ℕ} (hm : M ≤ (spare J Y L).card)
    (hs : S.card + rowRank (S : Set (Point d)) = d+1)
    (hp : P.card ≤ w+(rowRank (S : Set (Point d))+1)) :
    M-w ≤ (spare (J.erase i) (Y \ (S ∪ P)) L').card := by
  have hh := hl.spare_card
  have he := h.spare_card
  have hj := card_erase_add_one hi
  have hc : Y.card ≤ (Y \ (S ∪ P)).card + (S.card + P.card) := by
    rw [← card_sdiff_add_card_inter Y (S ∪ P)] -- only the cardinality on the left
    exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans (card_union_le _ _)) _
  have hz : (J.erase i).card * (d+2) + (d+2) = J.card * (d+2) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,hj]
  omega

theorem request_size {g t : ℕ} (h : 1+(g-1)*(g-2) ≤ t*(t-1)) : g ≤ t := by
  by_contra! hn
  have := Nat.mul_le_mul (show t ≤ g-1 by omega) (show t-1 ≤ g-2 by omega)
  omega

theorem plan_sound (hb : transverse f.X f.x ≤ b) (ps : List (ℕ × List ℕ))
    {M X : ℕ} (h : f.Lists J Y L) (hg : Y ⊆ f.X) (hf : f.Floor J Y c)
    (hm : M ≤ (spare J Y L).card) (hp : plan b c ps J.card M X = true)
    (hi : i ∈ J) (he : Edge f.X f.x (L i) S) :
    Request (f := f) (J := J) (S := S) (Y := Y) (c := c) b X := by
  induction ps generalizing J Y L M X i S with
  | nil =>
    obtain ⟨W⟩ := h.receiver hg hf hi he
    obtain ⟨P,hr,ha,hsize⟩ := h.full_pool hi he
    have hc := he.anchor f.gp
    have hd := hc.1
    rw [W.row.supp.rank] at hd
    have hh := W.direct hb hr ha hc (show M+1+rowRank (S : Set (Point d)) ≤ P.card by omega)
    simp only [plan,decide_eq_true_eq] at hp
    unfold Request
    dsimp only at hh ⊢
    omega
  | cons step ps ih =>
    obtain ⟨w,us⟩ := step
    simp only [plan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hp
    obtain ⟨⟨hw,hc⟩,hs⟩ := hp
    let j := us.length+2
    let N := up X (j*(j-1))
    let g := up (N-(M-w)) (J.card-1)
    obtain ⟨W⟩ := h.receiver hg hf hi he
    have hsup : W.Supply w N := by
      intro P p hP hsize
      obtain ⟨hp,L',hl⟩ := hP.1
      let Z := Y \ (S ∪ P)
      have hh := h.remaining hi hl hm W.row.size hsize
      change N ≤ (f.strict (J.erase i) Z).card
      rcases hs with hsmall|⟨⟨ht,_⟩,hplan⟩
      · exact hsmall.trans (hh.trans (card_le_card hl.spare_strict))
      have hf' : f.Floor (J.erase i) Z c := by
        intro B hB hs j hj
        have hw := hB.add W.sub (sdiff_subset_sdiff Subset.rfl subset_union_left)
        have heq := hf _ hw (by
          intro a ha
          by_cases han : a = i
          · simpa [han] using W.row.supp
          rw [Function.update_of_ne han]
          exact hs a (mem_erase.mpr ⟨han,ha⟩)) j (mem_erase.mp hj).2
        rwa [Function.update_of_ne (mem_erase.mp hj).1] at heq
      have hrel (a) (ha : a ∈ J.erase i) : g ≤ (L' a ∩ f.strict (J.erase i) Z).card := by
        obtain ⟨T,he'⟩ := hl.edge a ha
        change plan b c ps (J.card-1) (M-w) (1+(g-1)*(g-2)) = true at hplan
        rw [← card_erase_of_mem hi] at hplan
        have hbr := ih hl (sdiff_subset.trans hg) hf' hh hplan ha he'
        exact (request_size (g := g) (hbr.trans (min_le_left _ _))).trans
          (card_le_card (inter_subset_inter_right he'.subset))
      have hcount := hl.release_count g hrel
      rw [card_erase_of_mem hi] at hcount
      have hu : N-(M-w) ≤ g*(J.card-1) := up_le_mul (by omega)
      rw [mul_comm g] at hu
      unfold Z at *
      omega
    obtain ⟨p,hp⟩ := W.start he (h.sub i hi) (h.remove hi)
    have hh := charged hb us hc hsup hp (by rw [(he.anchor f.gp).1,W.row.supp.rank])
    have hu : X ≤ j*(j-1)*N := by
      rw [mul_comm _ N]
      exact up_le_mul (by unfold j; exact Nat.mul_pos (by omega) (by omega))
    exact hu.trans hh

end Cascade.Failure
