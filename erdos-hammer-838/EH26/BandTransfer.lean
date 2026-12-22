module

public import EH26.BandBuild

/-! Band heights, clipped entropy intervals, and the bridge to
Extract.Bands via actual retained representatives. -/

@[expose] public section
namespace EH26.Band.Frame
open Erdos838.Geometry Geo Geo.Words Geo.Words.Game.Marker EH25.Geo.Cutting Extract
open EH25.Opt (mBase cap)

variable {k d : Nat} (F : Frame k d) {xs : List Point}

theorem lower (sub : xs ⊆ F.pts) (o : Ordered xs) :
    (xs.length-1)*F.width ≤ sumGap F.gap xs := by
  induction xs with
  | nil => simp [sumGap]
  | cons a xs ih =>
    cases xs with
    | nil => simp [sumGap]
    | cons b xs =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp o
      have e := F.apart a (sub (by simp)) b (sub (by simp)) (lt b (by simp))
      have l := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) tail
      simp only [List.length_cons,Nat.add_sub_cancel] at l ⊢
      rw [sumGap,Nat.succ_mul]
      omega

def height (i : Nat) (s : Bool) := F.charge i s / F.width + 1

theorem limited (sub : xs.Sublist F.pts) {i : Nat} (hi : i < F.q)
    (same : InBand F.edge i xs) (s : Bool) : Budget xs (dir s) (F.height i s) := by
  intro ys sy h
  have a := sy.trans sub
  have b := (F.valid.sub a).order
  have l := F.lower a.subset b
  have u := F.runs i hi s ys a.subset b
    (fun x hx y hy => same x (sy.subset hx) y (sy.subset hy)) h
  have := (Nat.le_div_iff_mul_le F.wide).mpr (Nat.le_trans l u)
  unfold height
  omega

theorem bounded (sub : xs.Sublist F.pts) {i : Nat} (hi : i < F.q)
    (same : InBand F.edge i xs) : xs.length ≤ cap k := by
  have t := cup_cap (F.valid.sub sub) (F.limited sub hi same true) (F.limited sub hi same false)
  apply Nat.le_trans t
  apply Nat.pow_le_pow_right (by decide)
  have a := Nat.div_mul_le_self (F.charge i true) F.width
  have b := Nat.div_mul_le_self (F.charge i false) F.width
  have e := Nat.le_trans (Nat.add_le_add a b) (F.localBound i hi)
  rw [← Nat.add_mul] at e
  have := Nat.le_of_mul_le_mul_right e F.wide
  unfold height
  omega

def windows (pd : 0 < d) (Z : Nat) (pZ : 0 < Z) : Intervals k where
  Z := Z
  many := pZ
  mass := (F.pts.length.log2:Rat)/d
  upper := by
    have p := Rat.natCast_pos.mpr pd
    exact Geo.div_upper p (by rw [Rat.one_mul]; exact Rat.natCast_le_natCast.mpr F.size)
  lower := by
    have p := Rat.natCast_pos.mpr pd
    have m := Rat.natCast_pos.mpr (show 0 < mBase k by unfold mBase; omega)
    have a := Rat.natCast_le_natCast.mpr F.large
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at a
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
    apply Rat.le_of_mul_le_mul_right _ m
    have z := Rat.div_mul_cancel (a:=2) (Rat.ne_of_gt m)
    have t := congrArg (fun y : Rat => y * d) z
    grind

def budget (i : Nat) : Rat := ((F.charge i true + F.charge i false : Nat):Rat)

/-- Input specific to the retained drawing, independent of the
global geometric bounds. -/
structure Drawn (i : Nat) (a : Copy) (R : Drawing) : Prop where
  support : R.Support a
  mem : ∀ x, x ≤ a.code.last → R.point x ∈ F.pts
  pair : ∀ x y, x < y → y ≤ a.code.last → F.edge (R.point x) (R.point y) = i
  split : ∀ x y, x < y → y ≤ a.code.last →
    (price k (a.code.edge x y) - eta k) * d ≤ (F.gap (R.point x) (R.point y):Rat)

theorem mapped (r : Nat → Point) (ys : List Nat) :
    lengthSum (fun x y => (F.gap (r x) (r y) : Rat)) ys = (sumGap F.gap (ys.map r):Rat) := by
  induction ys with
  | nil => simp [sumGap,lengthSum]
  | cons x xs ih =>
    cases xs with
    | nil => simp [sumGap,lengthSum]
    | cons y xs => rw [lengthSum,ih]
                   simp only [List.map_cons]
                   rw [sumGap.eq_1 (g:=F.gap) (a:=r x),Rat.natCast_add]

def charges {i : Nat} {a : Copy} {R : Drawing} (hi : i < F.q) (ok : F.Drawn i a R) :
    Charges k d a R (F.budget i) where
  support := ok.support
  gap x y := F.gap (R.point x) (R.point y)
  bound s := F.charge i s
  split := ok.split
  budgeted s ys sub hom := by
    rw [F.mapped]
    apply Rat.natCast_le_natCast.mpr
    have hy (x) (hx : x ∈ ys) := Nat.le_of_lt_succ (List.mem_range.mp (sub.subset hx))
    have ord := List.Pairwise.sublist sub List.pairwise_lt_range
    have o : Ordered (ys.map R.point) :=
      List.pairwise_map.mpr (ord.imp_of_mem (fun {x y} _ h lt => ok.support.left x y lt (hy y h)))
    refine F.runs i hi s _ ?_ o ?_ hom
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ok.mem x (hy x hx)
    · intro p hp q hq lt
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hq
      apply ok.pair _ _ _ (hy _ hy')
      rcases Nat.lt_trichotomy x y with h|h|h
      · exact h
      · subst y; grind
      · have := ok.support.left y x h (hy x hx); grind
  combined := by rw [budget,Rat.natCast_add]; exact Rat.le_refl

def bands (P : Population k) (hk : 8 ≤ k) (band : P.T → Nat)
    (eq : P.scale * d = F.q) (inside : ∀ t, band t < F.q)
    (balanced : ∀ i < F.q, (F.q:Rat)*EH25.Geo.freq P.c.trees band i = P.c.trees.length)
    (observed : ∀ t, P.keep t → ∃ R, F.Drawn (band t) (P.copy t) R) : Bands P d := by
  apply Bands.of_counts P hk d F.q band F.budget F.many eq _ inside balanced _ _ F.summed
  · have e := Rat.natCast_le_natCast.mpr F.small
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using e
  · exact fun _ _ => Rat.natCast_nonneg
  · intro t ht
    obtain ⟨R,h⟩ := observed t ht
    exact ⟨R,⟨F.charges (inside t) h⟩⟩

end EH26.Band.Frame
