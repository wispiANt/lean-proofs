module

public import EH26.BandDense

/-! Tracks for the displacement and the finite supplement. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry
open EH25.Opt (cap)

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {x y : Point} {i t : Nat}

open Classical in
noncomputable def past (i : Nat) (x : Point) := P.xs.filter fun z => decide (Reversal F i z x)

theorem past_iff {z : Point} :
    z ∈ P.past i x ↔ z ∈ P.xs ∧ Reversal F i z x := by
  classical
  simp [past]

noncomputable def track (i : Nat) (x : Point) := F.maximum (P.past i x) i + 1

theorem track_bound (hx : x ∈ P.xs) (hi : i < F.q) :
    0 < P.track i x ∧ P.track i x ≤ cap k := by
  refine ⟨Nat.succ_pos _,Nat.le_trans ?_ (F.bounded_max P.sub hi)⟩
  apply F.extend P.sub (ys:=P.past i x) List.filter_sublist hx
  intro z hz
  have a := (P.past_iff.mp hz).2
  exact ⟨fun e => Rat.ne_of_lt a.1 (congrArg Point.x e),a.2⟩

theorem track_order (hx : x ∈ P.xs) (hy : y ∈ P.xs) (h : Reversal F i x y) :
    P.track i x < P.track i y := by
  have s : (P.past i x).Sublist (P.past i y) := by
    apply Geo.ordered_sublist ((F.valid.sub P.sub).order.sublist List.filter_sublist)
      ((F.valid.sub P.sub).order.sublist List.filter_sublist)
    intro z hz
    obtain ⟨a,b⟩ := P.past_iff.mp hz
    exact P.past_iff.mpr ⟨a,P.reverse_trans a hx hy b h⟩
  apply Nat.succ_lt_succ
  apply F.extend (xs:=P.past i y) (List.Sublist.trans List.filter_sublist P.sub) s
    (P.past_iff.mpr ⟨hx,h⟩)
  intro z hz
  have a := (P.past_iff.mp hz).2
  exact ⟨fun e => Rat.ne_of_lt a.1 (congrArg Point.x e),a.2⟩

theorem together (hx : x ∈ P.xs) (hy : y ∈ P.xs) (same : P.track i x = P.track i y) :
    P.rank i x < P.rank i y ↔ P.rank (i+1) x < P.rank (i+1) y := by
  rw [P.rank_order hx hy,P.rank_order hx hy]
  by_cases hx' : x = y
  · subst y; unfold Frame.Precedes; grind
  have ne := Frame.distinct F.valid.order (P.sub.subset hx) (P.sub.subset hy) hx'
  constructor
  · intro a
    apply Classical.byContradiction
    intro no
    have b := (F.flip _ _ _ (Ne.symm ne)).mpr no
    have := P.track_order hx hy ((F.change i x y).mp ⟨a,b⟩)
    omega
  · intro b
    apply Classical.byContradiction
    intro no
    have a := (F.flip _ _ _ (Ne.symm ne)).mpr no
    have := P.track_order hy hx ((F.change i y x).mp ⟨a,b⟩)
    omega

/-- J represents membership of the public sample in a label interval. -/
noncomputable def supplement {A : Type} (i : Nat) (J : Point → A → Bool) (x : Point) (a : A) :=
  if J x a then 0 else P.track i x

theorem support {A : Type} {J : Point → A → Bool} {a : A}
    (hx : x ∈ P.xs) (hy : y ∈ P.xs) (hi : i < F.q)
    (interval : ∀ z ∈ P.xs, ∀ w ∈ P.xs, P.Separated t i z w → J z a → J w a → False)
    (same : P.supplement i J x a = P.supplement i J y a)
    (ne : x ≠ y) (edge : F.edge x y = i) : P.square t i x = P.square t i y := by
  apply Classical.byContradiction
  intro no
  have l := P.track_bound hx hi
  have r := P.track_bound hy hi
  unfold supplement at same
  rcases F.valid.order.compare (P.sub.subset hx) (P.sub.subset hy) ne with lt|lt
  · have e : P.Separated t i x y := ⟨⟨lt,edge⟩,no⟩
    have := interval x hx y hy e
    have := P.track_order hx hy e.1
    split at same <;> split at same <;> grind
  have e : P.Separated t i y x := ⟨⟨lt,(F.symm y x).trans edge⟩,Ne.symm no⟩
  have := interval y hy x hx e
  have := P.track_order hy hx e.1
  split at same <;> split at same <;> grind

end EH26.Band.Posterior
