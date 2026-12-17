module
public import Biclique.Layout
public import Biclique.Seed
public import Biclique.Menu
@[expose] public section
namespace Biclique
open Finset
open scoped Classical

def HasLayout {B : Type} [Fintype B] (X Y : Family B) (D r s k : ℕ) :=
  ∃ (I C Γ : Type) (_ : Fintype I) (_ : Fintype C) (_ : Fintype Γ)
    (site : I → B) (menu : I → Finset C) (g : C → Γ),
      Nonempty (Layout X Y D r s k site menu g)

theorem realize {A : Type} [Fintype A] {X Y : Family A} {R s n d D k : ℕ}
    (h : Loom X Y R s n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (hr : 1 ≤ R) (hs : 1 ≤ s) (hD : 2 ≤ D)
    (big : 50*(D*R)*s*(6*(D*R)+30*(D*R)^2) < k)
    (layout : HasLayout (substFamily X (whole D)) (substFamily Y (singletons D))
      D (D*R) s k) : IsLeast {b | Budget k b} (2*k-1) ∧ Sharp k := by
  obtain ⟨I,C,Γ,ii,ic,ig,site,menu,g,⟨l⟩⟩ := layout
  have lp := product h (serial (D := D)) hr hs (by omega) le_rfl (by omega)
  rw [mul_comm R,mul_one,mul_one,mul_one] at lp
  have dr := Nat.le_mul_of_pos_right D hr
  have rp : 1 ≤ D*R := by omega
  have sm : 15*(D*R)^2 < k := by
    have b := Nat.le_mul_of_pos_left (6*(D*R)+30*(D*R)^2)
      (show 0 < 50*(D*R)*s from Nat.mul_pos (by omega) hs)
    omega
  apply exact_of_words
  apply boards_to_words lp l.colors l.cell l.support (right_support lp hs l.matchData)
  intro S bl br
  by_cases b : S.card ≤ 2*k
  · obtain ⟨c⟩ := layout_counts l hs sm b bl br
    exact joint lp hd hn halfSerial dr rp hs big
      (fun V H v hh => no_unique_lift h hs (by omega) hD V H v.le hh) b c
  omega

def replication (R s : ℕ) :=
  let C := 1000*R
  let B := 300*s*C*(C+1)
  10^6*s*C*B

def LayoutGoal : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (X Y : Family A),
    Loom X Y (11^300) (8^300) (91^300) (88^300) →
    let D := replication (11^300) (8^300)
    ∃ K : ℕ, ∀ k ≥ K, HasLayout (substFamily X (whole D)) (substFamily Y (singletons D))
      D (D*11^300) (8^300) k

set_option exponentiation.threshold 301 in
theorem eventual_of_layouts (make : LayoutGoal) :
    ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    IsLeast {b | Budget k b} (2*k-1) ∧ Sharp k := by
  obtain ⟨A,ia,na,X,Y,h⟩ := powers seed 299
  obtain ⟨K,hK⟩ := make A X Y h
  let D := replication (11^300) (8^300)
  let r := D*11^300
  let t := 50*r*8^300*(6*r+30*r^2)
  refine ⟨max 4 (max K (t+1)),le_max_left _ _,fun k hk => ?_⟩
  have b := (le_max_right _ _).trans hk
  exact realize h (by decide) (by decide) (by decide) (by decide) (D := D)
    (by unfold D; decide) ((le_max_right _ _).trans b) (hK k ((le_max_left _ _).trans b))
end Biclique
