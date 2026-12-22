module

public import EH26.NoiseDrift

/-! Two banks of threshold bits per ordinary test, independent of the
selection. A weight is nonzero only for two distinct selected bands. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

def src (T j : Nat) := j/T/2
def side (T j : Nat) := j/T%2
def val (j : Nat) (x : Row) : Rat :=
  if j%T < (R.page (src T j) x).bin (side T j) x.1.2 then 1 else 0

def bits : Bits R.xs where
  count := R.n*2*T
  T := R.n
  h := R.hist
  f := R.val
  refines := by
    intro i _ x hx y hy e
    apply (Laws.code_eq _ _ hx hy).mpr
    exact Machine.shrink (z:=x.1) (w:=y.1) (Nat.le_succ i)
      ((Laws.code_eq _ _ hx hy).mp e)
  bit := by
    intro j _ x _
    unfold val
    split <;> simp
  fromBand j := R.active (src T j)
  toBand := R.active

def pay (a : List Nat) (i j : Nat) (x : Row) :=
  decide (i%F.q = R.active (i/F.q) x) &&
    Bits.both F.q (R.active (src T j) x) (R.active (i/F.q) x) a

def orient (a : List Nat) (i j : Nat) (x : Row) : Rat :=
  if src T j ≤ i/F.q ∧ R.pay a i j x then
    if R.active (src T j) x + side T j ≤ i%F.q then 1 else -1
  else 0

def signed (a : List Nat) (i j : Nat) := R.center (i/F.q) (R.orient a i j) (R.val j)

theorem active_eq {x y : Row} {u b : Nat} (le : u ≤ b)
    (h : x.1.1.take b = y.1.1.take b) : R.active u x = R.active u y := by
  unfold active stage
  rw [R.fixed le h]

theorem orient_past (a : List Nat) (i j : Nat) : R.Past (i/F.q) (R.orient a i j) := by
  intro x _ y _ h
  by_cases e : src T j ≤ i/F.q
  · unfold orient pay
    rw [R.active_eq e h,R.active_eq (Nat.le_refl _) h]
  simp [orient,e]

theorem signed_readable (a : List Nat) (i j : Nat) : R.Readable (i/F.q) (R.signed a i j) := by
  intro x hx
  by_cases e : src T j ≤ i/F.q
  · refine ⟨fun z => R.orient a i j x * ((if j%T <
        (R.page (src T j) x).bin (side T j) z then 1 else 0) -
        forecast R.xs R.hist (R.val j) (i/F.q) x),?_⟩
    intro y hy h
    unfold signed center
    rw [R.orient_past a i j y hy x hx h,R.fixed_prediction _ _ y hy x hx h]
    unfold val page
    rw [R.fixed e h]
  refine ⟨fun _ => 0,?_⟩
  intro y _ _
  simp [signed,center,orient,e]

def debit (a : List Nat) (i j : Nat) (x : Row) :=
  if R.pay a i j x then change R.xs R.hist (R.val j) (i/F.q) x else 0

theorem cost (a : List Nat) {i} (hi : i ∈ R.S.times) (j : Nat) :
    total R.xs (fun x => R.signed a i j x * rank R.xs (R.event a i) x) ≤
      3 * total R.xs (R.debit a i j) := by
  apply R.drift a hi _ _ (R.pay a i j) (R.orient_past a i j) _ (R.signed_readable a i j)
  intro x _
  unfold orient
  grind

theorem id_at {u b z : Nat} (hu : u < R.n) (hb : b < 2) (hz : z < T) :
    ∃ j ∈ List.range R.bits.count, src T j = u ∧ side T j = b ∧ j%T = z := by
  let j := z+(b+u*2)*T
  have p : 0 < T := by omega
  have e : j/T = b+u*2 := by
    rw [show j = z + T*(b+u*2) from by unfold j; rw [Nat.mul_comm T],Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt hz,Nat.zero_add]
  refine ⟨j,List.mem_range.mpr ?_,?_,?_,?_⟩
  · change j < R.n*2*T
    rw [← Nat.div_lt_iff_lt_mul p,e]; omega
  · rw [src,e]; omega
  · rw [side,e]; omega
  · rw [show j = z + T*(b+u*2) from by unfold j; rw [Nat.mul_comm T],Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hz]

end EH26.Noise.Run
