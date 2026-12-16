module

public import Dow.ColorWindow
public import Dow.TransportMatching
public import Dow.ColorArc

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

theorem near_smooth (H : Finset (ZMod p)) (t : ZMod p) (v L : ℕ) (ht : t ≠ 0)
    (hv : 2 ≤ v) (hlo : 10^25 * v ≤ #H) (hhi : 10^25 * v + #H ≤ p)
    (hL : 998*(v-1) ≤ 1000*L) (_hL' : L ≤ 10*v)
    (h : 1000 * loss H (L • t) ≤ 1002 * (v-1))
    (hs : ∀ i : ℕ, i < L → loss H (i • t) ≤ 130 * v) :
    ∃ (x : ZMod p) (l : ℕ), l ≤ p ∧ #(H \ arc x t l) + #(arc x t l \ H) ≤ 2000 * v := by
  obtain ⟨S,ha,hb,hc⟩ := smooth_level (by omega) hs
  have hne : S.Nonempty := by
    by_contra! hh
    rw [hh, sdiff_empty] at ha
    omega
  have hnu : S ≠ univ := by
    rintro rfl
    rw [← compl_eq_univ_sdiff, card_compl, ZMod.card] at hb
    omega
  have h1 : loss S t ≤ 1 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (3*L) hh
    omega
  obtain ⟨x,l,hl,rfl⟩ := one_loss_arc ht hne hnu h1
  exact ⟨x,l,hl,by omega⟩

private lemma window_good {H : Finset (ZMod p)} {t : ZMod p} {v L : ℕ}
    (hv : 2 ≤ v) (hlo : 10^25 * v ≤ #H) (hL : L ≤ 5000*v)
    (hs : ∀ i : ℕ, i < L → loss H (i • t) ≤ 10^6 * v) :
    ∃ x, winCount Hᶜ t L x ≤ (v-1)/2000 := by
  by_contra! h
  have hb := (sum_le_sum (s := H) (fun x _ => Nat.succ_le_of_lt (h x))).trans (winCount_bound hs)
  rw [sum_const, smul_eq_mul] at hb
  have hc := Nat.mul_le_mul hlo (show v ≤ 2000 * (((v-1)/2000)+1) by omega)
  have hd := Nat.mul_le_mul_right (10^6 * v) hL
  nlinarith

theorem window_span (H : Finset (ZMod p)) (t : ZMod p) (v L : ℕ) (ht : t ≠ 0)
    (hv : 2 ≤ v) (hlo : 10^25 * v ≤ #H) (hhi : 10^25 * v + #H ≤ p)
    (hL : L ≤ 5000*v) (h : 1000 * loss H (L • t) ≤ 1002 * (v-1))
    (hs : ∀ i : ℕ, i < L → loss H (i • t) ≤ 10^6 * v) :
    1000 * L ≤ 1003 * (v-1) := by
  obtain ⟨x,hx⟩ := window_good hv hlo hL hs
  have hc : 10^25 * v ≤ #Hᶜ := by rw [card_compl, ZMod.card]; omega
  obtain ⟨y,hy⟩ := window_good (t := t) hv hc hL (by simpa only [loss_compl] using hs)
  rw [compl_compl] at hy
  let T := Ico ((v-1)/2000) (L - (v-1)/2000)
  have hsub : T ⊆ range L := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.sub_le ..))
  have hpos (i : ℕ) (hi : i ∈ T) : 1 ≤ loss (superLevel H t L i) t := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    apply prime_loss_pos _ _ _ ht
    · exact ⟨x,mem_superLevel.mpr (by have := winCount_compl H t L x; omega)⟩
    · have hnu : y ∉ superLevel H t L i := fun h' => by have := mem_superLevel.mp h'; omega
      simpa [ZMod.card] using card_lt_card (ssubset_iff_of_subset (subset_univ _)
        |>.mpr ⟨y, mem_univ _, hnu⟩)
  have hh := (sum_le_sum hpos).trans ((sum_le_sum_of_subset hsub).trans
    (superLevel_variation H t L))
  simp only [sum_const, smul_eq_mul, mul_one, T, Nat.card_Ico] at hh
  omega

end Dow
