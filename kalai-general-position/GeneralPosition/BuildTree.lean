module

public import GeneralPosition.TreeLoss
public import GeneralPosition.Extend
public import GeneralPosition.Prepare

@[expose] public section

open Finset Classical
namespace Cascade.Failure
open Binary
variable {d r k q c t l : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
    {Y : Finset (Point d)} {L : Family d r}

/-- Cut off the current layer, construct the lower layers on the remaining
rows, and then extend their lists across the cut. -/
theorem build_layers (hq : 8 ≤ q) (hc : 7 ≤ c) (hd : 400000 ≤ transverse f.X f.x)
    (hu : transverse f.X f.x ≤ 2^(2^q)) (hw : weight q^4*c^6 ≤ transverse f.X f.x)
    (ht : c*t ≤ transverse f.X f.x) (hn : transverse f.X f.x ≤ 64*c^2*t)
    (h1 : 1 ≤ l) (h2 : l ≤ q) (hl : f.Lists J Y L) (hg : Y ⊆ f.X) (hf : f.Floor J Y c)
    (hs : 2*transverse f.X f.x ≤ c*(spare J Y L).card)
    (hj : need q t l ≤ J.card) (hj' : J.card ≤ t) :
    ∃ m, f.Layer J Y q l (width q t l) m ∧ transverse f.X f.x ≤ 25*m^2 ∧
      c*t ≤ loss (q-l)*m := by
  induction l generalizing J Y L with
  | zero => omega
  | succ l ih =>
    have ha := (need_add h2 t).trans hj
    obtain ⟨I,Z,N,hI,hcut,hN,hsp⟩ := hl.cut hg hf
      (show width q t (l+1) ≤ J.card by omega)
    rw [← hsp] at hs
    rw [← hI]
    obtain rfl | h := Nat.eq_zero_or_pos l
    · obtain ⟨m,hm,hm₁,hm₂⟩ := first_size hd
      have hi := (card_le_card hcut.sub).trans hj'
      exact ⟨m,hcut.prepare hN hc hs ((Nat.mul_le_mul_left _ hi).trans ht) hm₁ hm q,
        hm₂,start_loss hq hu ht hm⟩
    have he : (J \ I).card = J.card-I.card := card_sdiff_of_subset hcut.sub
    obtain ⟨m,hly,hm,hloss⟩ := ih h (by omega) hN (hcut.small.trans hg) hcut.floor hs
      (by omega) (by omega)
    obtain ⟨hdw,htw⟩ := widths hq hc hw hn l
    have hex : ∃ p : ℕ, c*(width q t l*m) ≤ 16*p^2 := by
      refine ⟨c*(width q t l*m),?_⟩
      generalize c*(width q t l*m) = a
      nlinarith
    let p := Nat.find hex
    have hp : c*(width q t l*m) ≤ 16*p^2 := Nat.find_spec hex
    have hD : 0 < transverse f.X f.x := by omega
    refine ⟨p,hcut.promote hc hD h h2 hly (exceptional hw hdw hm)
      (fun _ h => Nat.find_min' hex h),next_size hD hw hdw hm hp,?_⟩
    rw [show q-l = q-(l+1)+1 by omega] at hloss htw
    exact advance hloss htw hp

end Cascade.Failure
