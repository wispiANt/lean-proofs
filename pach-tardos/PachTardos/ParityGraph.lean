module

public import PachTardos.Paint

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}

variable {d : Fin (b k)} {v : Word b}

structure Rows (t : ℕ) (A B : Row b) (u : Word b) (i j k : Fin n) (d : Fin (b k))
    (J : Finset (Fin n)) (z : Word b) (s e f : ℕ) : Prop extends Layout b i j k J t s where
  colors : e+f = 1
  cross : agree t A B
  left : compress u k d A = parity i j z s e
  right : compress u k d B = parity i j z s f

namespace Rows
variable (g : Rows t A B u i j k d J z s e f)
include g

lemma flip : Rows t B A u i j k d J z s f e :=
  ⟨g.toLayout,by rw [Nat.add_comm,g.colors],symm g.cross,g.right,g.left⟩

lemma correct (hE : LST.Seed J s E) :
    ∃ x ∈ A, err J x z = E ∧ color i j x = e := by
  obtain ⟨a,ha⟩ := g.bits.choose_left z (show e < 2 by have := g.colors;omega)
  obtain ⟨x,hx,he,hi,hj,_⟩ := g.paint g.left hE.1 (update z i a) z z
    (by simp [fee,ha,hE.2])
  exact ⟨x,hx,he,(matching hi hj).trans ha⟩

lemma correct_partner (hE : LST.Seed J s E) (x w : Word b) :
    ∃ y ∈ B, dist J y z = s ∧ color i j y = f ∧ Disjoint E (err J y z) ∧ Far x y ∧ Far w y := by
  obtain ⟨F,hF,hd⟩ := room (s := s) (by have := g.spare;omega) hE
  obtain ⟨a,ha⟩ := g.bits.choose_left z (show f < 2 by have := g.colors;omega)
  obtain ⟨y,hy,he,hi,hj,hfar⟩ := g.paint g.right hF.1 (update z i a) x w
    (by simp [fee,ha,hF.2])
  exact ⟨y,hy,(congrArg card he).trans hF.2,(matching hi hj).trans ha,by rwa [he],hfar⟩

lemma same_support (hx : x ∈ A) (hw : w ∈ A) (hc : color i j x = e)
    (hc' : color i j w = e) (hs : dist J x z = s) (he : err J x z = err J w z) : x k = w k := by
  obtain ⟨y,hy,hy',hcy,hd,fx,fw⟩ :=
    g.correct_partner (show LST.Seed J s (err J x z) from ⟨err_sub,hs⟩) x w
  have hsw : dist J w z = s := (congrArg card he.symm).trans hs
  have := g.colors
  exact (g.force_one g.cross hx hy fx hd (by omega) (by omega)).trans
    (g.force_one (z := z) g.cross hw hy fw (by rwa [← he]) (by omega) (by omega)).symm

lemma opposite_pattern (x : Word b) :
    ∃ v : Word b, v i ≠ x i ∧ v j ≠ x j ∧ color i j v = color i j x := by
  choose v hv using fun l => different (g.valid.2 l) (x l)
  exact ⟨v,hv i,hv j,g.bits.opposite (hv i) (hv j)⟩

/-- An incorrect opposite pattern leaves room for one exchange even at t = 2. -/
lemma exchange_same (hx : x ∈ A) (hw : w ∈ A) (hc : color i j x = e)
    (hs : dist J x z = s) (hw' : dist J w z = s)
    (hi : w i = x i) (hj : w j = x j) (hd : (err J x z \ err J w z).card ≤ 1) :
    x k = w k := by
  by_cases h0 : s = 0
  · exact g.same_support hx hw hc ((matching hi hj).trans hc) hs
      ((card_eq_zero.mp (hs.trans h0)).trans (card_eq_zero.mp (hw'.trans h0)).symm)
  have := g.spare
  obtain ⟨D,hD,hxD,hwD⟩ := room_two (r := s) (s := s-1) (by omega) (by omega)
    ⟨err_sub,hs⟩ ⟨err_sub,hw'⟩ hd
  obtain ⟨v,hvi,hvj,hvc⟩ := g.opposite_pattern x
  have hn : color i j v ≠ f := by have := g.colors;omega
  obtain ⟨y,hy,he,hi',hj',fx,fw⟩ := g.paint g.right hD.1 v x w
    (by rw [fee,if_neg hn,hD.2];omega)
  have hy' : dist J y z = s-1 := (congrArg card he).trans hD.2
  exact (g.force_both (z := z) g.cross hx hy fx (by rwa [he]) (by omega)
    (by rwa [hi']) (by rwa [hj'])).trans
    (g.force_both (z := z) g.cross hw hy fw (by rwa [he]) (by omega)
      (by rwa [hi',hi]) (by rwa [hj',hj])).symm

lemma exchange (hx : x ∈ A) (hw : w ∈ A) (hc : color i j x = e)
    (hc' : color i j w = e) (hs : dist J x z = s) (hw' : dist J w z = s)
    (hd : (err J x z \ err J w z).card ≤ 1) : x k = w k := by
  obtain ⟨v,hv,he,hi,hj,_⟩ := g.paint g.left (show err J w z ⊆ J from err_sub) x x x
    (by simp [fee,hc];exact hw')
  have hv' : dist J v z = s := (congrArg card he).trans hw'
  exact (g.exchange_same hx hv hc hs hv' hi hj (by rwa [he])).trans
    (g.same_support hv hw ((matching hi hj).trans hc) hc' hv' he)

lemma connected (hx : x ∈ A) (hw : w ∈ A) (hc : color i j x = e)
    (hc' : color i j w = e) (hs : dist J x z = s) (hw' : dist J w z = s) : x k = w k := by
  let R := fun E => ∀ v ∈ A, err J v z = E → color i j v = e → x k = v k
  have hh : R (err J w z) := by
    refine LST.seed_connected R ?_ (show LST.Seed J s (err J x z) from ⟨err_sub,hs⟩)
      ⟨err_sub,hw'⟩ ?_
    · intro E F hE hF hd ih v hv hev hpv
      obtain ⟨q,hq,hqe,hqc⟩ := g.correct hE
      exact (ih q hq hqe hqc).trans (g.exchange hq hv hqc hpv
        ((congrArg card hqe).trans hE.2) ((congrArg card hev).trans hF.2) (by rwa [hqe,hev]))
    · exact fun v hv he hvc => g.same_support hx hv hc hvc hs he.symm
  exact hh w hw rfl hc'
end Rows
end PT.W
