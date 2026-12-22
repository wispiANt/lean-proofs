module

public import EH26.EnumGraph

/-! Implicit differentiation in the graph argument. The derivative in X
cannot also vanish on the whole line for a shortest relation. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

def dx : Nat → Bi → Bi
  | _, [] => []
  | n, z::l => zscale n z :: dx (n+1) l

def partialX (l : Bi) := dx 1 l.tail

theorem dx_len (l : Bi) (n : Nat) : (dx n l).length = l.length := by
  induction l generalizing n <;> simp_all [dx]

theorem dx_zero (l : Bi) (t : R) (n : Nat) (hn : 0 < n)
    (h : atT (dx n l) t = 0) : atT l t = 0 := by
  induction l generalizing n with
  | nil => exact P.ext (atT_nil t)
  | cons z l ih =>
    rw [dx] at h
    have w := P.split_zero.mp h
    apply P.split_zero.mpr
    refine ⟨?_,ih (n+1) (by omega) w.2⟩
    have f : val (zscale n z) t = 0 := w.1
    rw [scale_val] at f
    exact (Lean.Grind.Field.of_mul_eq_zero f).resolve_left (cast_nz (by omega))

theorem dx_step (z : Z) (l : Bi) (t x : R) :
    atT (partialX (z::l)) t x = atT l t x + x * atT (partialX l) t x := by
  have h (p : Bi) (k : Nat) : atT (dx (k+1) p) t x =
      atT (dx k p) t x + atT p t x := by
    induction p generalizing k with
    | nil => rw [dx,dx,atT_nil]; grind
    | cons a p ih =>
      rw [dx,dx,atT_step,atT_step,atT_step,scale_val,scale_val,ih,Int.natCast_succ,cast_add,cast_one]
      grind
  cases l with
  | nil => simp only [partialX,List.tail_cons,List.tail_nil,dx,atT_nil]; grind
  | cons a l =>
    change atT (dx 1 (a::l)) t x = atT (a::l) t x + x * atT (dx 1 l) t x
    rw [dx,atT_step,atT_step,scale_val,h l 1,Int.natCast_one,cast_one]
    grind

theorem regular {a b : R} (ha : Algebraic a) (hb : Algebraic b) :
    ∃ l, On a b l ∧ restrictLine a b (partialX l) ≠ 0 := by
  obtain ⟨l,hl,m⟩ := least List.length _ (on_exists ha hb)
  refine ⟨l,hl,fun z => ?_⟩
  obtain ⟨⟨t,nt⟩,e⟩ := hl
  have w := congrArg (fun f : P R => f t) e
  rw [line_val,P.val_zero] at w
  cases l with
  | nil => exact nt (P.ext (atT_nil _))
  | cons p l =>
    have k : atT (partialX (p::l)) t ≠ 0 := by
      intro g
      have r := dx_zero l t 1 (by decide) g
      rw [atT_step,r,P.val_zero] at w
      apply nt; apply P.ext; intro x
      rw [atT_step,r,P.val_zero]
      grind
    have := m _ ⟨⟨t,k⟩,z⟩
    simp only [partialX,List.tail_cons,dx_len,List.length_cons] at this
    omega

def dt (c : Int) (l : Bi) : Bi := l.map (sec c)

theorem slope_line (a b : R) (l : Bi) (c : Int) :
    P.slope (cast c) (restrictLine a b l) (cast c) =
      restrictLine a b (dt c l) (cast c) + restrictLine a b (partialX l) (cast c) * b := by
  induction l with
  | nil =>
    have z : P.slope (cast c) (0 : P R) = 0 :=
      P.slope_eq (by intro y; simp only [P.val_zero]; grind)
    change P.slope _ 0 _ = (0 : P R) _ + (0 : P R) _ * _
    rw [z,P.val_zero]; grind
  | cons p l ih =>
    let t := cast c
    let r := restrictLine a b l
    let d := polynomial (sec c p) + P.C b * r + P.C (line a b t) * P.slope t r
    have k : P.slope t (restrictLine a b (p::l)) = d := by
      apply P.slope_eq; intro y
      have m := P.tangent t r y
      have w := sec_val c p y
      rw [← at_int] at w
      change val p y + line a b y * r y =
        val p t + line a b t * r t + (y-t)*d y
      unfold d
      simp only [P.val_add,P.val_mul,P.val_C,line_eq]
      change val p y + _ = val p t + _ + (y-t)*(val (sec c p) y + _ + _)
      change val p y = val p t + (y-t)*val (sec c p) y at w
      grind
    rw [k,line_val a b (partialX _),dx_step,← line_val,← line_val]
    change d t = val (sec c p) t + line a b t * restrictLine a b (dt c l) t + _
    unfold d
    simp only [P.val_add,P.val_mul,P.val_C]
    change val (sec c p) t + b * r t + line a b t * P.slope t r t = _ + (r t + _) * _
    change P.slope t r t = _ at ih
    rw [ih]
    unfold t r
    grind

end EH26.Sweep.Scalar.Field.Uni.R.Enum
