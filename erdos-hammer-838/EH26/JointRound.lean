module

public import EH26.AssembleEstimate

/-! Grid control for *both* entropy and numerator.  We need a uniform
entropy floor on the positive side.  The clipped score alone does not
ensure it.  Use the same denominator and term count as the old grid. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core

private theorem parts {B L E d r : Rat}
    (hb : 1 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ E) (hd : 0 ≤ d)
    (h : error B L E d < r) :
    E < r ∧ 2*B*E + 4*B*L*d < r := by
  have p := Rat.mul_le_mul_of_nonneg_right hb he
  have q := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ B by grind) hl) hd
  have s := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ B by grind) hl) he
  unfold error at h
  grind

private theorem down_tv {u : Menu} {p : Point} {J : Nat} (hp : u.Domain p) (hj : 0 < J) :
    TV u.d.entries p.w (p.round J).w ≤ 0 := by
  apply Rat.le_trans (b:=total u.d.entries (fun _ => 0))
  · apply total_le
    intro i hi
    change pos (down J (p.w i) - p.w i) ≤ 0
    have e := (down_bounds J hj _ (hp.1.1 i hi)).2.1
    unfold pos
    split <;> grind
  · rw [total_const, Rat.mul_zero]; exact Rat.le_refl

/-- Rounding preserves one-sided margins, individually. -/
theorem rounded {u : Menu} {B r : Rat} {p : Point} {n : Nat}
    (h : u.Regular B) (hp : u.Domain p) (hn : 0 < n) (hr : 0 < r) :
    let q := p.round (u.mesh B n r)
    let f := u.d.sample (atom n)
    q ∈ u.grid (u.mesh B n r) ∧ (f p).S ≤ (f q).S + r ∧ (f q).N ≤ (f p).N + r := by
  let ℓ := level B n
  let t := precision B ℓ r
  let J := u.mesh B n r
  let E := suffixError (delta t) (t+ℓ) ℓ
  have hj : 0 < J := Menu.mesh_pos ..
  have hb := h.pos
  have ha := h.size
  have hz := Rat.natCast_nonneg (a:=n)
  have hl : 0 ≤ ℓ := by unfold ℓ level; grind
  have h1 : 2*((padded u.d.letters).length : Rat) ≤ ℓ := by unfold ℓ level; grind
  have h2 : 4*(n:Rat) ≤ (t:Rat)+ℓ := by
    have ht := Rat.natCast_nonneg (a:=t)
    unfold ℓ level
    grind
  have hd := (delta_square t (precision_ok B ℓ r hr).1).1
  have a : u.d.Controls (atom n) B ℓ (2*n) ((t:Rat)+ℓ) 0 (delta t) J :=
    ⟨atom_bound n hn _ h2,hj,hb,Rat.add_nonneg Rat.natCast_nonneg hl,hl,hd,
     h.letters,h.labels,by grind,denominator_bound _ _ _ _ (by omega),
     denominator_bound _ _ _ _ (by omega),h.lengths⟩
  have he : 0 ≤ E := Rat.mul_nonneg (Rat.mul_nonneg (by decide) hd) (by grind)
  have hv := u.d.round_admissible p (u.admissible hp) J hj
  have z := anchors n hn _ _ h1
  have ch := u.d.charge_round p (u.admissible hp) a
    (u.d.range_of_anchors _ (u.admissible hp) a z) (u.d.range_of_anchors _ hv a z)
  have e := parts hb hl he hd (precision_modulus B ℓ r (by grind) hl hr)
  have g (j : Nat) : u.d.charge (atom n) p j ≤ ℓ := by
    have y := Menu.charge_upper h hp hn j
    unfold ℓ level
    grind
  have w := numerator_change u.d.entries p.w (p.round J).w u.d.chains
    (u.d.charge (atom n) p) (u.d.charge (atom n) (p.round J)) B ℓ E (delta t)
    (by grind) hl he h.lengths (fun j => (ch j).1) g hv.1 hv.2.1
    (Rat.le_trans (down_tv hp hj) (by grind))
  exact ⟨u.grid_covers h _ p hp,
    Rat.le_trans (ch 0).2 (Rat.add_le_add_left.mpr (Rat.le_of_lt e.1)),
    Rat.le_trans w (Rat.add_le_add_left.mpr (Rat.le_of_lt e.2))⟩

theorem truncate {u : Menu} {B r : Rat} {p : Point} {m : Nat}
    (h : u.Regular B) (hp : u.Domain p) (hr : 0 < r) (hm : terms B r ≤ m) :
    let f := fun n => u.d.sample (atom n) p
    (f m).S ≤ (f (terms B r)).S + r ∧ (f (terms B r)).N ≤ (f m).N + r := by
  let n := terms B r
  let E := volumeError B n
  have b := h.pos
  have hb : 0 ≤ B := by grind
  have he : 0 ≤ E := Rat.mul_nonneg (by grind) (Rat.le_of_lt (radius_pos n))
  have e := parts b (show 0 ≤ 2*B by grind) he Rat.le_refl (terms_ok B r hr)
  have pn := terms_pos B r
  have pm := Nat.lt_of_lt_of_le pn hm
  have ch := Menu.charge_cauchy h hp pn hm
  have zero : TV u.d.entries p.w p.w ≤ 2*0 := by
    unfold TV
    apply Rat.le_trans (b:=total u.d.entries (fun _ => 0))
    · apply total_le
      intro i _
      unfold Erdos838.Core.pos
      split <;> grind
    · rw [total_const]; grind
  have w := numerator_change u.d.entries p.w p.w u.d.chains
    (u.d.charge (atom m) p) (u.d.charge (atom n) p) B (2*B) E 0
    hb (by grind) he h.lengths (fun j => (ch j).2) (Menu.charge_upper h hp pm)
    hp.1.1 hp.1.2.1 zero
  exact ⟨Rat.le_trans (ch 0).1 (Rat.add_le_add_left.mpr (Rat.le_of_lt e.1)),
    Rat.le_trans w (Rat.add_le_add_left.mpr (Rat.le_of_lt e.2))⟩

end EH26.Joint
