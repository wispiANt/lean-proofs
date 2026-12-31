module

public import AlonThree.DirectoryTester
public import AlonThree.RiseRates

@[expose] public section

/-! # Fixed data for one descent

Only the geometry enters the tester. The permutations, the splitting of
the exterior lists and the addresses within a block can all be fixed later.
-/

namespace AlonThree.Descent
open Slots Nested ShortClauses Finset Filter Stage
open scoped Classical

namespace Setup
abbrev S (v τ : ℕ) := Fin (2^(τ/v^4))
abbrev R (v τ : ℕ) := Fin (2^(τ-10*v))
abbrev W (b v : ℕ) : ℕ := 2^(10*growth b*v)
abbrev I (b v : ℕ) := Fin (W b v)
abbrev r (b v : ℕ) := 20000*(b+1)*v
abbrev H (b v τ : ℕ) : ℕ := 2^(τ-500*growth b*v)
abbrev cost (τ : ℕ) := 500*(3*τ)^2
end Setup

open Setup

structure Setup (b v τ : ℕ) (X : Type) [Fintype X] (color : X → Fin 3) (D loss : ℕ) where
  C : Type
  K : Type
  J : Type
  [fc : Fintype C]
  [fk : Fintype K]
  [fj : Fintype J]
  [dc : DecidableEq C]
  [dk : DecidableEq K]
  [dj : DecidableEq J]
  geo : Geo (S v τ) C K (Fin 3)
  P : Packing geo J (2^(3*r b v))
  roster : Roster C (R v τ) Unit
  g : Quota C
  m : Marking (R v τ) (Name C (Fin 3) J K) (I b v) (8*H b v τ) (cost τ)
  tester : Tester C (Record (P.directory.data roster g m)) Record.active D loss (Fintype.card X)
  units : Fintype.card C = 2^τ
  indices : Fintype.card K = 2^(τ+2*r b v)
  places : Fintype.card J = 2^(τ-r b v)
  senders : (send roster).card = 2^(τ-10*v)
  quota : 2*g.h = H b v τ
  groups : Fintype.card J ≤ 2*g.h
  jobs : 8*(2*g.h) ≤ 8*H b v τ
  exceptional : ∀ σ, (univ.filter fun c => ¬geo.allowed σ c).card +
    2*2^(τ-1000*v^2) ≤ g.h+1
  small : 2*cost τ ≤ 2^(8*v)/4
  mesh : 4*cost τ*2^(8*growth b*v) ≤ W b v

attribute [instance] Setup.fc Setup.fk Setup.fj Setup.dc Setup.dk Setup.dj

namespace Setup

variable {b v τ D loss : ℕ} {X : Type} [Fintype X] {color : X → Fin 3}

def layout (u : Setup b v τ X color D loss)
    (perm : S v τ → u.C → Equiv.Perm X)
    (preserve : ∀ σ c x, color (perm σ c x) = color x)
    (slot : S v τ → u.C → Equiv.Perm (Fin D)) :
    Placement.Layout (S v τ) u.C u.K X (Fin D) :=
  ⟨u.geo,color,perm,preserve,slot⟩

private theorem half_quota (C : Type) [Fintype C] (units : Fintype.card C = 2^τ)
    (span : 2*r b v ≤ τ) (large : 8 ≤ r b v) (gap : r b v ≤ 1000*v^2) :
    ∃ g : Quota C, 2*g.h = H b v τ ∧ 2^(τ-r b v) ≤ 2*g.h ∧
      3*2^(τ-r b v) + 2*2^(τ-1000*v^2) ≤ g.h+1 := by
  have eq : r b v = 2*(500*growth b*v) := by unfold r growth; ring
  let h := 2^(τ-500*growth b*v-1)
  have hh : 2*h = H b v τ := by
    rw [mul_comm,show h = 2^(τ-500*growth b*v-1) from rfl,← pow_succ]
    unfold H
    rw [Nat.sub_add_cancel (by omega)]
  have strict : 2*h < Fintype.card C := by
    rw [hh,units]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨g,hg,_⟩ := Quota.split C h 0 strict
  refine ⟨g false,?_,?_,?_⟩ <;> rw [hg]
  · exact hh
  · rw [hh]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have fit : 8*2^(τ-r b v) ≤ h := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have few : (2:ℕ)^(τ-1000*v^2) ≤ 2^(τ-r b v) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

end Setup

/-- Uniform threshold for the complete directory before splitting lists. -/
theorem eventual_setup (b F : ℕ) (hb : 500000 ≤ b) :
    ∀ᶠ v : ℕ in atTop, ∀ τ : ℕ, v^8 ≤ τ → τ ≤ v^F →
      ∀ (X : Type) [Fintype X] (color : X → Fin 3) (D loss : ℕ),
      (2^τ)^b ≤ D → Fintype.card X ≤ D → 2^(16*v) ≤ loss →
      Nonempty (Setup b v τ X color D loss) := by
  filter_upwards [ScaleBounds.eventual_layout F, ScaleBounds.eventual_polylog F 4000 3 2,
    eventual_directory_tester F, eventually_ge_atTop (2^22*(5*b+5))]
    with v layout poly test big τ hl hu X _ color D loss hd hx hloss
  have hv : 8 ≤ v := by norm_num at big; omega
  have hf : 1 ≤ growth b := by unfold growth; omega
  have hfv : 500*growth b ≤ v := by unfold growth; norm_num at big; omega
  have low := (Nat.le_self_pow (by decide : 8 ≠ 0) v).trans hl
  obtain ⟨upper,_,mesh,seat⟩ := layout τ (growth b) hl hu hf hfv
  have small : 2*cost τ ≤ 2^(8*v)/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show 2*cost τ*4 = 4000*(3*τ)^2 by unfold cost; ring]
    exact (poly τ (by omega) hu).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have span : 2*r b v ≤ τ := by
    have hl' : 2*(20000*(b+1)) ≤ v := by
      rw [← mul_assoc]
      exact (Nat.mul_le_mul (by decide : 2*20000 ≤ 2^22) (by omega : b+1 ≤ 5*b+5)).trans big
    unfold r
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right v hl').trans
      ((show v*v ≤ v^8 by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)).trans hl)
  have large : 8 ≤ r b v := hv.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have gap : r b v ≤ 1000*v^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num at big; omega)
  have pieces : Fintype.card (I b v) ≤ 2^τ := by
    rw [Fintype.card_fin]
    refine Nat.pow_le_pow_right (by decide) (le_trans ?_ span)
    unfold r
    rw [← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by unfold growth; omega)
  have wide : 32 ≤ Fintype.card (I b v) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      ((show 5 ≤ v by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨C,K,J,fc,fk,fj,geo,P,units,indices,places,_,few⟩ :=
    Placement.geometry b v τ big ((Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8)).trans hl)
      upper
  have ks : Fintype.card K ≤ (2^τ)^2 := by
    rw [indices,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold r at span; omega)
  obtain ⟨g,quota,groups,allow⟩ := Setup.half_quota C units span large gap
  have gj : Fintype.card J ≤ 2*g.h := places.le.trans groups
  have jobs : 8*(2*g.h) ≤ 8*H b v τ := by rw [quota]
  obtain ⟨roster,count⟩ := Slots.roster C (R v τ) (by
    rw [Fintype.card_fin,units]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have names := directory_names g (K := K) (J := J) (by omega : 3 ≤ τ) units.le ks gj
  have cap : 8*H b v τ < 2^(3*τ) := by
    unfold H
    rw [show (8:ℕ) = 2^3 by decide,← pow_add]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have room : 2*(3*τ)*(8*H b v τ)*(Fintype.card (I b v))^4*(1000*(3*τ)) ≤
      Fintype.card (R v τ) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    refine le_trans ?_ seat
    change 2*(3*τ)*(8*H b v τ)*(W b v)^4*(1000*(3*τ)) ≤
      20000*(3*τ)^2*(8*H b v τ)*(W b v)^4
    rw [show 2*(3*τ)*(8*H b v τ)*(W b v)^4*(1000*(3*τ)) =
      2000*(3*τ)^2*(8*H b v τ)*(W b v)^4 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have mark := have_marking (R v τ) (Name C (Fin 3) J K) (I b v) (3*τ) (8*H b v τ)
    (by omega) (by unfold H; positivity) cap names wide room
  rw [show 3*τ*(500*(3*τ)) = cost τ by unfold cost; ring] at mark
  obtain ⟨m⟩ := mark
  let a : Placement.Layout (S v τ) C K X (Fin D) :=
    ⟨geo,color,fun _ _ => Equiv.refl _,fun _ _ _ => rfl,fun _ _ => Equiv.refl _⟩
  obtain ⟨T⟩ := test τ b hl hu hb (S v τ) K C X J (I b v) (R v τ) D _ _ _ loss
    a P roster m g ⟨0,by positivity⟩
    (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
    units.le ks pieces gj jobs hd hx hloss
  refine ⟨⟨C,K,J,geo,P,roster,g,m,T,units,indices,places,?_,quota,gj,jobs,?_,small,?_⟩⟩
  · exact count.trans (Fintype.card_fin _)
  · intro σ
    exact (Nat.add_le_add_right (few σ) _).trans allow
  · rw [show 4*cost τ = 2000*(3*τ)^2 by unfold cost; ring]
    exact mesh

end AlonThree.Descent
