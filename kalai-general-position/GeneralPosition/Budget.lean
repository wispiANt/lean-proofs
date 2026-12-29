module

public import GeneralPosition.Charge
public import GeneralPosition.Greedy

@[expose] public section

open Finset Classical
namespace Cascade.Failure.Receiver
open Scalar
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
  {Y S P : Finset (Point d)} {i : Fin r} {c : ℕ}
  (W : f.Receiver J Y S i c)

def Supply (w L : ℕ) :=
  ∀ P p, W.State P p → P.card ≤ w + (rowRank (S : Set (Point d))+1) →
    L ≤ (candidates f J Y S i P).card

def Request (b X : ℕ) :=
  let t := (S ∩ f.strict J Y).card
  X ≤ min (t*(t-1)) (cap b c)

variable {W} {b L w j : ℕ}

theorem iterate (hb : transverse f.X f.x ≤ b) (hj : j ≤ c+1)
    (H : ℕ → ℝ) (hh : Schedule H (b-c) c L 2 j c)
    (hs : W.Supply w L) {P : Finset (Point d)} {p : Point d → ℝ} (h : W.State P p)
    (hp : H (W.values P p) + P.card < (w : ℝ) + (rowRank (S : Set (Point d)) + 1 : ℕ) + 1) :
    Request (f := f) (J := J) (S := S) (Y := Y) (c := c) b (j*(j-1)*L) := by
  let v := W.values P p
  have hbounds := h.bounds
  have hv : v ≤ b-c := by unfold v;omega
  obtain ⟨hn,a,ha,ha',hsl,hstop⟩ := hh v hbounds.1 hv
  have hsize : P.card ≤ w+(rowRank (S : Set (Point d))+1) := by
    have he : (P.card : ℝ) < (w : ℝ) + (rowRank (S : Set (Point d)) + 1 : ℕ) + 1 := by
      change H v + _ < _ at hp
      linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast he)
  rcases h.step a ha with more|done
  · obtain ⟨y,hy,q,hq,hgain⟩ := more
    have hny : y ∉ P := fun h =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_union_right _ h)
    have hpos : 0 < c+2-a := by omega
    have hnext := hq.bounds
    let t := W.values (insert y P) q
    change v + (c+2-a) ≤ t at hgain
    have ht := hsl t (by omega) (by unfold t;omega)
    have he : (1:ℝ) ≤ ((t:ℝ) - v) / (↑(c+2-a) : ℝ) := by
      rw [le_div_iff₀ (by positivity),one_mul,le_sub_iff_add_le,add_comm]
      exact_mod_cast hgain
    apply iterate hb hj H hh hs hq
    rw [card_insert_of_notMem hny,Nat.cast_add,Nat.cast_one]
    change H t + _ < _
    change H v + _ < _ at hp
    linarith
  have hle := (Nat.mul_le_mul_left (a*(a-1)) (hs P p h hsize)).trans done
  have he : a = j := hstop.resolve_right (not_lt.mpr (hle.trans (min_le_right _ _)))
  subst a
  exact hle.trans (min_le_min le_rfl (Nat.mul_le_mul hv (Nat.add_le_add_right hv _)))
termination_by b - W.values P p
decreasing_by unfold t v at *; omega

theorem charged (hb : transverse f.X f.x ≤ b)
    (us : List ℕ) (hc : charge b c L us 2 c ((w+1)*1000000-1) = true)
    (hs : W.Supply w L) {p : Point d → ℝ} (h : W.State P p)
    (hp : P.card = rowRank (S : Set (Point d))+1) :
    let k := us.length+2
    Request (f := f) (J := J) (S := S) (Y := Y) (c := c) b (k*(k-1)*L) := by
  obtain ⟨hj,hm,H,hH,hh⟩ := charge_sound us (by decide) le_rfl hc
  dsimp only
  rw [add_comm us.length]
  apply iterate hb hj H hh hs h
  have hlt : H c < (w:ℝ)+1 := by
    have hl : (↑((w+1)*1000000-1 : ℕ) : ℝ) < ((w:ℝ)+1)*1000000 := by
      exact_mod_cast (show (w+1)*1000000-1 < (w+1)*1000000 by omega)
    linarith
  obtain ⟨_,a,_,_,ha,_⟩ := hh c le_rfl hm
  obtain ⟨hv,hv'⟩ := h.bounds
  have he := ha _ hv (by omega)
  have hn := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hv : (c:ℝ) ≤ W.values P p))
    (Nat.cast_nonneg (α := ℝ) (c+2-a))
  rw [hp]
  linarith

end
end Cascade.Failure.Receiver
