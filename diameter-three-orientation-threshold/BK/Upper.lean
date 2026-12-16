module

public import BK.Pair
public import BK.Singleton

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {G : Graph n} {x y : V n} {H : Finset (V n)}

lemma reducePair (hn : RangeOK n t) (he : ∀ z, z ∈ H ↔ z ≠ x ∧ z ≠ y)
    (ne : x ≠ y) (sz : H.card+2=n)
    (ka : 2 ≤ (nb G H x).card + if G.adj x y then 1 else 0)
    (kb : 2 ≤ (nb G H y).card + if G.adj x y then 1 else 0)
    (sx : 5*(nb G H x).card < n) (sy : 5*(nb G H y).card < n)
    (budget : cost G H + (if G.adj x y then 6 else 8) ≤
      2*((nb G H x).card+(nb G H y).card)) : Wins G := by
  by_cases e : G.adj x y
  · rw [if_pos e] at budget ka kb
    by_cases a : (nb G H x).card = 1
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb G H x).card by omega)
      obtain ⟨bh,xb⟩ := mem_nb.mp hb
      exact singletonLow hn (H := H) (x := y) (y := x)
        (fun z => (he z).trans and_comm) sz (G.sym e) bh xb sy (by omega)
    by_cases b : (nb G H y).card = 1
    · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (nb G H y).card by omega)
      obtain ⟨ch,yc⟩ := mem_nb.mp hc
      exact singletonLow hn he sz e ch yc sx (by omega)
    exact pairLow hn he ne sz (by omega) (by omega) (by omega) (by rw [if_pos e]; exact budget)
  rw [if_neg e] at ka kb
  exact pairLow hn he ne sz (by omega) (by omega) (by rw [if_neg e] at budget; omega) budget

lemma dropNb (G : Graph n) (hy : y ∈ H) (x : V n) :
    (nb G H x).card = (nb G (H.erase y) x).card + if G.adj x y then 1 else 0 := by
  have e : nb G (H.erase y) x = (nb G H x).erase y := by ext; simp; grind
  rw [e]
  split
  · next h => exact (card_erase_add_one (mem_nb.mpr ⟨hy,h⟩)).symm
  · next h => simp [erase_eq_of_notMem (show y ∉ nb G H x by simp [h])]

lemma nbSelf (G : Graph n) (H : Finset (V n)) (x : V n) :
    nb G (H.erase x) x = nb G H x := by
  ext z; simp; grind [Graph.loop]

/-- Minimum degree two suffices. Pick any vertex below n/16, then any remaining
vertex below n/5 if one exists. No sorting of the degrees is required. -/
theorem sufficient (hn : RangeOK n t) (md : ∀ z, 2 ≤ (nb G univ z).card)
    (h : (n-2).choose 2 + 4 ≤ size G) : Wins G := by
  have big := hn.large
  have cost0 := (threshold G (by omega)).mp h
  by_cases high : ∀ a, n ≤ 16*(nb G univ a).card
  · exact dense hn cost0 high
  push Not at high
  obtain ⟨x,hx⟩ := high
  let K := (univ : Finset (V n)).erase x
  have ke (z) : z ∈ K ↔ z ≠ x := by simp [K]
  have ks : K.card + 1 = n := by simpa [V,K] using card_erase_add_one (mem_univ x)
  have budget : cost G K + 10 ≤ 2*K.card + 2*(nb G univ x).card := by
    have d := deg (G := G) (mem_univ x)
    rw [card_univ, Fintype.card_fin] at d
    rw [del G (mem_univ x)] at cost0
    unfold K at *
    omega
  by_cases high' : ∀ z ∈ K, n ≤ 5*(nb G univ z).card
  · apply oneLow hn ke ks
    · unfold K; rw [nbSelf]; exact md x
    · unfold K; rw [nbSelf]; exact hx
    · unfold K; rw [nbSelf]; exact budget
    · intro z hz
      have := high' z hz
      have := dropNb G (mem_univ x) z
      unfold K
      split at this <;> omega
  push Not at high'
  obtain ⟨y,hy,sy⟩ := high'
  have ne := ((ke y).mp hy).symm
  let H := K.erase y
  have he (z) : z ∈ H ↔ z ≠ x ∧ z ≠ y := by simp [H,K,and_comm]
  have hs : H.card+2=n := by unfold H; have := card_erase_add_one hy; omega
  have dx : (nb G univ x).card = (nb G H x).card + if G.adj x y then 1 else 0 := by
    have := dropNb G hy x
    rwa [show nb G K x = nb G univ x from nbSelf ..] at this
  have dy : (nb G univ y).card = (nb G H y).card + if G.adj x y then 1 else 0 := by
    unfold H
    rw [nbSelf,show G.adj x y ↔ G.adj y x from ⟨G.sym,G.sym⟩]
    exact dropNb G (mem_univ x) y
  have ydeg := deg (G := G) hy
  rw [del G hy] at budget
  change cost G H + _ + _ ≤ _ at budget
  rw [← show nb G H y = nb G K y from nbSelf ..] at ydeg
  exact reducePair (G := G) hn he ne hs (dx ▸ md x) (dy ▸ md y)
    (by omega) (by omega) (by split <;> split at dx <;> first | contradiction | omega)
