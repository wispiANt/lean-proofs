module
public import AsymmetricCovering.Actions
import Mathlib.Tactic.FieldSimp

/-! Ye, Lemma 11. Line winners are functions because an accepted
matching uses each line vertex at most once. Only necessary conditions
for a recorded arrival are encoded here. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
noncomputable section

variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
variable [DecidableEq I] [Fintype I] (T : Tower F I K)

/-- Partial matching lookups may be filled arbitrarily on unused lines. -/
structure Tables (F I K U : Type) [Field F] where
  marked : I → Space I K → Prop
  permit : Action F I K U → Prop
  exclude : Action F I K U → Prop
  apart : ∀ e, permit e → ¬ exclude e
  firstWin : I → Dir F I → Space I K → K → Space I K
  secondWin : I → (I → U) → Dir F I → Space I K → I → K → Space I K

variable (R : Tables F I K U)

def dest (z : Space I K) (e : Action F I K U) := z + ray T.frame e.1 e.2.1

def original (h : I) (z : Space I K) (c : I → U) (e : Action F I K U)
    (out : Color I K U) : Prop :=
  out.1 = h + T.jump e.1 ∧ out.2.2 = total (c + bump e.1.1 e.2.2) ∧
  T.dest z e = R.firstWin out.1 e.1 (foot T.frame e.1 (T.dest z e)) out.2.1 ∧
  ∀ a : Dir F I, a.1 ≠ e.1.1 →
    ¬ R.marked out.1 (mark T.frame e.1 a (T.dest z e) out.2.1)

def proposal (h : I) (z : Space I K) (c : I → U) (e : Action F I K U)
    (out : Color I K U) (a : Dir F I) : Prop :=
  a.1 ≠ e.1.1 ∧ R.permit e ∧ out.1 = h + T.jump e.1 ∧
  out.2.1 = height T.frame a (T.dest z e) ∧
  out.2.2 = away (c + bump e.1.1 e.2.2) a.1 ∧
  R.marked out.1 (foot T.frame a (T.dest z e))

def reserved (h : I) (z : Space I K) (c : I → U) (e : Action F I K U)
    (out : Color I K U) (a : Dir F I) : Prop :=
  a = e.1 ∧ ∃ κ : I, κ ≠ 0 ∧ out.1 = h + T.jump a + κ ∧
    out.2.2 = total (c + bump a.1 e.2.2) ∧
    R.marked out.1 (T.testMark κ (T.dest z e) out.2.1 a) ∧
    R.exclude (T.mate κ a,offset T.frame a (T.mate κ a) (T.dest z e) out.2.1,
      (c + bump a.1 e.2.2) a.1) ∧
    T.dest z e = R.secondWin (h + T.jump a) (c + bump a.1 e.2.2) a
      (foot T.frame a (T.dest z e)) κ out.2.1

/-- The potential record reconstructed from an output and a direction. -/
def forced (z : Space I K) (c : I → U) (out : Color I K U) (a b : Dir F I) :
    Action F I K U :=
  (b,offset T.frame a b z out.2.1,out.2.2 - away c a.1)

variable {T R} {z : Space I K} {c : I → U} {h : I} {δ : Fˣ}
  {e f : Action F I K U} {out : Color I K U} {a : Dir F I}

theorem proposal_recover (he : T.proposal R h z c e out a) (hd : e.1.2 = δ) :
    let b := T.indicated (out.1-h) δ
    a.1 ≠ b.1 ∧ R.marked out.1 (mark T.frame a b z out.2.1) ∧
      e = T.forced z c out a b ∧ R.permit e := by
  obtain ⟨hr,hp,hh,hw,hs,hm⟩ := he
  have hb : T.indicated (out.1-h) δ = e.1 := by
    rw [hh,add_sub_cancel_left,← hd,T.indicate_jump]
  dsimp only
  rw [hb]
  have hn : e.1 ≠ a := fun eq => hr (congrArg Prod.fst eq.symm)
  have hx : offset T.frame a e.1 z out.2.1 = e.2.1 := by
    rw [offset,hw,dest,height_translate,add_sub_cancel_left,mul_div_cancel_left₀ _
      (sub_ne_zero.mpr (T.frame.inj.ne hn))]
  refine ⟨hr,?_,?_,hp⟩
  · rw [mark,hx]; exact hm
  · rw [forced,hx,hs,away_move _ _ _ _ hr,add_sub_cancel_left]

theorem reserved_recover (he : T.reserved R h z c e out a) (hd : e.1.2 = δ) :
    let b := T.indicated (out.1-h) δ
    a.1 ≠ b.1 ∧ R.marked out.1 (mark T.frame a b z out.2.1) ∧
      R.exclude (T.forced z c out a b) := by
  obtain ⟨ha,κ,hκ,hh,hs,hm,hx,_⟩ := he
  have hb : T.indicated (out.1-h) δ = T.mate κ a := by
    rw [hh,add_assoc,add_sub_cancel_left,← hd,← ha,indicate_second]
  dsimp only
  rw [hb]
  have ht : T.dest z e = z + ray T.frame a e.2.1 := by rw [dest,ha]
  rw [ht,(T.tests_along hκ a _).1] at hm
  refine ⟨T.mate_row hκ a,hm,?_⟩
  rw [forced,hs,recover_short]
  rw [ht,offset,height_translate,sub_self,zero_mul,add_zero] at hx
  exact hx

theorem reserved_unique (he : T.reserved R h z c e out a)
    (hf : T.reserved R h z c f out a) : e = f := by
  obtain ⟨ha,κ,_,hh,hs,_,_,hw⟩ := he
  obtain ⟨hb,kap,_,hg,ht,_,_,hu⟩ := hf
  have hk : κ = kap := add_left_cancel (hh.symm.trans hg)
  have hx : e.2.2 = f.2.2 := by
    rw [total_move] at hs ht
    exact add_left_cancel (hs.symm.trans ht)
  rw [dest,← ha,foot_translate,hk,hx] at hw
  rw [dest,← hb,foot_translate] at hu
  have hl := ray_inj T.frame a (add_left_cancel (hw.trans hu.symm))
  exact Prod.ext (ha.symm.trans hb) (Prod.ext hl hx)

theorem original_unique (he : T.original R h z c e out)
    (hf : T.original R h z c f out) (hd : e.1.2 = f.1.2) : e = f := by
  obtain ⟨hh,hs,hw,_⟩ := he
  obtain ⟨hg,ht,hu,_⟩ := hf
  have hj : T.jump e.1 = T.jump f.1 := add_left_cancel (hh.symm.trans hg)
  have ha : e.1 = f.1 := by
    calc
      _ = T.indicated (T.jump e.1) e.1.2 := (T.indicate_jump _).symm
      _ = _ := by rw [hj,hd,indicate_jump]
  rw [total_move] at hs ht
  rw [dest,ha,foot_translate] at hw
  rw [dest,foot_translate] at hu
  exact Prod.ext ha (Prod.ext (ray_inj T.frame _ (add_left_cancel (hw.trans hu.symm)))
    (add_left_cancel (hs.symm.trans ht)))

def other (T : Tower F I K) (R : Tables F I K U) (h : I) (z : Space I K) (c : I → U)
    (e : Action F I K U) (out : Color I K U) (a : Dir F I) :=
  T.proposal R h z c e out a ∨ T.reserved R h z c e out a

theorem other_mark (he : T.other R h z c e out a) (hd : e.1.2 = δ) :
    let b := T.indicated (out.1-h) δ
    a.1 ≠ b.1 ∧ R.marked out.1 (mark T.frame a b z out.2.1) := by
  rcases he with hp|hr
  · have hx := proposal_recover hp hd
    exact ⟨hx.1,hx.2.1⟩
  · have hx := reserved_recover hr hd
    exact ⟨hx.1,hx.2.1⟩

theorem incompatible (he : T.proposal R h z c e out a)
    (hf : T.reserved R h z c f out a) (hd : e.1.2 = f.1.2) : False := by
  have hn := (reserved_recover hf rfl).2.2
  have hx := (proposal_recover he hd).2.2
  exact R.apart e hx.2 (hx.1.symm ▸ hn)

theorem other_unique (he : T.other R h z c e out a)
    (hf : T.other R h z c f out a) (hd : e.1.2 = f.1.2) : e = f := by
  rcases he with hp|hr <;> rcases hf with hp'|hr'
  · exact (proposal_recover hp hd).2.2.1.trans (proposal_recover hp' rfl).2.2.1.symm
  · exact (incompatible hp hr' hd).elim
  · exact (incompatible hp' hr hd.symm).elim
  · exact reserved_unique hr hr'

theorem no_other (he : T.original R h z c e out)
    (hf : T.other R h z c f out a) (hd : f.1.2 = e.1.2) : False := by
  obtain ⟨hh,_,_,hx⟩ := he
  have hb : T.indicated (out.1-h) e.1.2 = e.1 := by
    rw [hh,add_sub_cancel_left,indicate_jump]
  have ha := other_mark hf hd
  dsimp only at ha
  rw [hb] at ha
  have hn : e.1 ≠ a := fun eq => ha.1 (congrArg Prod.fst eq.symm)
  apply hx a ha.1
  rw [dest,mark_along T.frame hn,mark_symm T.frame hn]
  exact ha.2

open scoped Classical
theorem records_bound [Fintype Fˣ] (S : Finset (Action F I K U))
    (hd : ∀ e ∈ S, e.1.2 = δ)
    (hr : ∀ e ∈ S, T.original R h z c e out ∨ ∃ a, T.other R h z c e out a) :
    let b := T.indicated (out.1-h) δ
    S.card ≤ max 1 (univ.filter fun a : Dir F I =>
      a.1 ≠ b.1 ∧ R.marked out.1 (mark T.frame a b z out.2.1)).card := by
  classical
  by_cases hw : ∃ e ∈ S, T.original R h z c e out
  · obtain ⟨e,he,ho⟩ := hw
    have hu : ∀ f ∈ S, f = e := by
      intro f hf
      have hs := (hd f hf).trans (hd e he).symm
      rcases hr f hf with h1|⟨a,h2⟩
      · exact original_unique h1 ho hs
      · exact (no_other ho h2 hs).elim
    exact (card_le_one.mpr fun f hf g hg => (hu f hf).trans (hu g hg).symm).trans
      (le_max_left _ _)
  have ha : ∀ e ∈ S, ∃ a, T.other R h z c e out a := by
    intro e he
    exact (hr e he).resolve_left fun h1 => hw ⟨e,he,h1⟩
  choose! f hf using ha
  apply le_trans _ (le_max_right _ _)
  apply card_le_card_of_injOn f
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,other_mark (hf e he) (hd e he)⟩
  · intro e he g hg heq
    have he' := hf e he
    rw [heq] at he'
    exact other_unique he' (hf g hg) ((hd e he).trans (hd g hg).symm)

end
end AsymmetricCovering.Geometry.Tower
