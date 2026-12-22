module

public import EH26.NoiseBits

/-! If two cells on a current chain differ, the older threshold tests
all agree with the horizontal order after a predictable sign change. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

theorem jump {a : List Nat} {i : Nat} (hi : i ∈ R.S.times) {x y}
    (hx : x ∈ R.xs) (hy : y ∈ R.xs) (h : (R.event a i).base y = (R.event a i).base x)
    (lt : (R.event a i).cell y < (R.event a i).cell x) (j : Nat) :
    R.signed a i j y ≤ R.signed a i j x ∧
    (src T j ≤ i/F.q → R.pay a i j x → R.val j x ≠ R.val j y →
      1 ≤ R.signed a i j x - R.signed a i j y) := by
  have e := (R.same hy hx h).1
  have w := R.orient_past a i j y hy x hx e
  have p := R.fixed_prediction _ (R.val j) y hy x hx e
  unfold signed center
  rw [p,w]
  unfold orient
  by_cases used : src T j ≤ i/F.q ∧ R.pay a i j x
  · rw [if_pos used]
    let u := src T j
    let b := side T j
    let B := R.page u x
    have eq := R.fixed used.1 e
    have cy := R.label hy u
    rw [eq] at cy
    have cx := R.label hx u
    have hb : b < 2 := Nat.mod_lt _ (by decide)
    obtain ⟨left,edge⟩ := R.S.edge R.w hi hy hx ((R.S.base_eq R.w hy hx _ _).mp h) lt
    change y.1.2.x < x.1.2.x at left
    change F.edge y.1.2 x.1.2 = i%F.q at edge
    have v : R.val j y = (if j%T < B.bin b y.1.2 then 1 else 0) := by
      unfold val page
      rw [eq]; rfl
    have t : R.val j x = (if j%T < B.bin b x.1.2 then 1 else 0) := rfl
    by_cases dir : R.active u x + b ≤ i%F.q
    · rw [if_pos dir]
      have m := B.ordered b hb _ cy _ cx (.inl ⟨left,edge.symm ▸ dir⟩)
      rw [v,t]
      clear w p
      split <;> split <;> grind
    rw [if_neg dir]
    have m := B.ordered b hb _ cx _ cy (.inr ⟨left,by
      rw [F.symm,edge]
      exact Nat.lt_of_not_le dir⟩)
    rw [v,t]
    clear w p
    split <;> split <;> grind
  rw [if_neg used]
  simp only [Rat.zero_mul,Rat.le_refl,true_and]
  exact fun h t => False.elim (used ⟨h,t⟩)

theorem active_of_diff {u r : Nat} {x y : Row}
    (h : x.1.1.take u = y.1.1.take u)
    (ne : (R.stage u x).cell r x.1.2 ≠ (R.stage u y).cell r y.1.2) :
    r = R.active u x := by
  apply Classical.byContradiction
  intro v
  have t : r ≠ R.active u y := by rw [← R.active_eq (Nat.le_refl u) h]; exact v
  exact ne (((R.page u x).inactive r v x.1.2).trans
    ((R.page u y).inactive r t y.1.2).symm)

theorem detect {u r : Nat} (hu : u < R.n) {x y} (hx : x ∈ R.xs) (hy : y ∈ R.xs)
    (h : x.1.1.take u = y.1.1.take u)
    (ne : (R.stage u x).cell r x.1.2 ≠ (R.stage u y).cell r y.1.2) :
    ∃ j ∈ List.range R.bits.count, src T j = u ∧ R.val j x ≠ R.val j y := by
  have act := R.active_of_diff h ne
  have e := R.fixed (Nat.le_refl u) h.symm
  let B := R.page u x
  have v := R.label hy u
  rw [e] at v
  have g : ∃ b < 2, B.bin b x.1.2 ≠ B.bin b y.1.2 := by
    apply Classical.byContradiction
    intro f
    have same (b) (hb : b < 2) : B.bin b x.1.2 = B.bin b y.1.2 :=
      Classical.byContradiction fun m => f ⟨_,hb,m⟩
    apply ne
    unfold stage
    rw [e,act]
    exact B.read _ _ (same 0 (by decide)) (same 1 (by decide))
  obtain ⟨b,hb,q⟩ := g
  let z := min (B.bin b x.1.2) (B.bin b y.1.2)
  have p := B.bound b hb _ (R.label hx u)
  have t := B.bound b hb _ v
  obtain ⟨j,hj,s,f,r⟩ := R.id_at hu hb (show z < T from by unfold z; omega)
  refine ⟨_,hj,s,?_⟩
  unfold val page
  rw [s,f,r,e]
  change (if z < B.bin b x.1.2 then (1:Rat) else 0) ≠
    (if z < B.bin b y.1.2 then 1 else 0)
  unfold z
  split <;> split
  · omega
  · decide
  · decide
  · omega

end EH26.Noise.Run
