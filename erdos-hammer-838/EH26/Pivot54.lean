module

public import EH26.Cert50Pivot

/-! Bridge the rational column test to the integer negative
cones read from paired reports. Both sides use one row. -/

@[expose] public section
namespace EH26.Frame.Pivot54
open Std Lean.Grind Linear Cert50 Sweep Sweep.Flags

variable {J I : Type}

/-- Evaluate an integer row separately at each symbol and basis coordinate. -/
def combine (gs : List (Flags.Col J I)) (p : Row) : Flags.Col J I :=
  fun j i => Linear.dot p (gs.map fun x => x j i)

theorem step (x : Flags.Col J I) (gs : List (Flags.Col J I)) (m : Int) (p : Row) :
    combine (x::gs) (m::p) = add (mul m x) (combine gs p) := by
  funext j i
  simp only [combine,List.map_cons,Linear.dot,Ring.zsmul_eq_intCast_mul,add,plus,mul,Flags.times]

theorem member (gs : List (Flags.Col J I)) (p : Row) : Span gs (combine gs p) := by
  induction p generalizing gs with
  | nil => exact .nil
  | cons m p ih =>
    cases gs with
    | nil => exact .nil
    | cons x gs =>
      rw [step]
      exact .sum (.scale _ (.gen List.mem_cons_self))
        (generated gs (ih gs) (q := Span (x::gs)) .nil
          (fun _ h => .gen (List.mem_cons_of_mem _ h)) (fun _ _ => Span.sum)
          (fun r _ => Span.scale r))

private theorem denominator (r : Rat) : r * (r.den : Rat) = (r.num : Rat) := by
  have e := Rat.divInt_eq_div r.num r.den
  rw [Rat.num_divInt_den,Rat.intCast_natCast] at e
  conv => lhs; lhs; rw [e]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)))

/-- A common *positive* multiplier clears every coordinate, including
both halves of a paired column, regardless of repetitions in gs. -/
theorem clears (gs : List (Flags.Col J I)) {x} (h : Span gs x) :
    ∃ n : Nat, 0 < n ∧ ∃ p : Row, combine gs p = mul n x := by
  induction h with
  | nil =>
    refine ⟨1,by decide,[],?_⟩
    funext j i
    simp [combine,Linear.dot,mul,Flags.times,zero]
  | @gen x hx =>
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hx
    refine ⟨1,by decide,Valued.unit k,?_⟩
    funext j i
    simp [combine,Valued.unit_dot,Valued.coordinate,List.getElem?_eq_getElem hk,e,mul,Flags.times]
  | @sum x y _ _ ih ik =>
    obtain ⟨n,hn,p,hp⟩ := ih
    obtain ⟨m,hm,q,hq⟩ := ik
    refine ⟨n*m,Nat.mul_pos hn hm,sum (Linear.times m p) (Linear.times n q),?_⟩
    funext j i
    have a := congrFun (congrFun hp j) i
    have b := congrFun (congrFun hq j) i
    simp only [combine,dot_sum,dot_times,Ring.zsmul_eq_intCast_mul,Rat.intCast_natCast,
      Rat.natCast_mul,add,mul,Flags.times,plus] at a b ⊢
    rw [a,b]
    grind
  | @scale r x _ ih =>
    obtain ⟨n,hn,p,hp⟩ := ih
    refine ⟨n*r.den,Nat.mul_pos hn (Nat.pos_of_ne_zero r.den_nz),Linear.times r.num p,?_⟩
    funext j i
    have a := congrFun (congrFun hp j) i
    simp only [combine,dot_times,Ring.zsmul_eq_intCast_mul,Rat.natCast_mul,mul,Flags.times] at a ⊢
    rw [a,← denominator]
    grind

variable {G H : Type} [IntModule G] [LT G] [IntModule H] [LT H]
  {d : Directions I} {ls rs : List J} {gs : List (Flags.Col J I)}

/-- One side of a representation. Only columns in the specified span need
have a meaningful interpretation. No relation to the other side is assumed. -/
structure Side (d : Directions I) (ls : List J) (gs : List (Flags.Col J I))
    (G : Type) [IntModule G] [LT G] where
  value : Flags.Col J I → G
  additive : ∀ x y, Span gs x → Span gs y → value (add x y) = value x + value y
  negative : ∀ x, Span gs x → (d.leading x ls = some false ↔ value x < 0)
  positive : ∀ x, Span gs x → (d.leading x ls = some true ↔ 0 < value x)

namespace Side
variable (s : Side d ls gs G)

theorem at_zero : s.value (zero J I) = 0 := by
  have h := s.additive _ _ .nil .nil
  have e : add (zero J I) (zero J I) = zero J I := by
    funext j i; simp [add,plus,zero]; grind
  rw [e] at h
  grind

theorem nat_mul (n : Nat) {x} (hx : Span gs x) :
    s.value (mul n x) = n • s.value x := by
  induction n with
  | zero =>
    have e : mul (0 : Nat) x = zero J I := by funext j i; simp [mul,Flags.times,zero]
    rw [e,s.at_zero,NatModule.zero_nsmul]
  | succ n ih =>
    have e : mul (n+1 : Nat) x = add (mul n x) x := by
      funext j i
      simp only [mul,Flags.times,add,plus,Rat.natCast_add]
      grind
    rw [e,s.additive _ _ (.scale _ hx) hx,ih,NatModule.add_one_nsmul]

theorem int_mul (m : Int) {x} (hx : Span gs x) :
    s.value (mul m x) = m • s.value x := by
  match m with
  | (n : Nat) => rw [Rat.intCast_natCast,IntModule.zsmul_natCast_eq_nsmul,s.nat_mul n hx]
  | -(n+1 : Nat) =>
    have e : add (mul (-(n+1 : Nat) : Int) x) (mul (n+1 : Nat) x) = zero J I := by
      funext j i
      simp only [mul,Flags.times,add,plus,zero,Rat.intCast_neg,Rat.intCast_natCast]
      grind
    have h := s.additive (.scale _ hx) (.scale _ hx)
      (x := mul (-(n+1 : Nat) : Int) x) (y := mul (n+1 : Nat) x)
    rw [e,s.at_zero,s.nat_mul _ hx] at h
    rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    grind

theorem combine_eq (ts : List (Flags.Col J I)) (sub : ∀ x ∈ ts, Span gs x) (p : Row) :
    s.value (combine ts p) = Linear.dot p (ts.map s.value) := by
  induction p generalizing ts with
  | nil => exact s.at_zero
  | cons m p ih =>
    cases ts with
    | nil => exact s.at_zero
    | cons x ts =>
      have hx := sub x List.mem_cons_self
      have rest := fun y hy => sub y (List.mem_cons_of_mem x hy)
      have ht : Span gs (combine ts p) :=
        generated ts (member ts p) .nil rest (fun _ _ => Span.sum) (fun r _ => Span.scale r)
      rw [step,s.additive _ _ (.scale _ hx) ht,s.int_mul _ hx,ih _ rest,List.map_cons,Linear.dot]

end Side

variable [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]

private theorem scale {n : Nat} (hn : 0 < n) (x y : G) :
    n • x < n • y ↔ x < y := by
  cases n with
  | zero => contradiction
  | succ n => exact scale_lt n

/-- Any list spanning the paired occurrences can be used for the two
report vectors. No matching of the catalog and report enumeration orders
is needed. The pairing within each column must be preserved. -/
theorem check_iff (s : Side d ls gs G) (t : Side d rs gs H)
    (ts : List (Flags.Col J I)) (same : ∀ x, Span ts x ↔ Span gs x) :
    d.check ls rs gs = true ↔ cone (ts.map s.value) = cone (ts.map t.value) := by
  have sub : ∀ x ∈ ts, Span gs x := fun x hx => (same x).mp (.gen hx)
  rw [d.check_iff]
  constructor
  · intro agree
    funext p
    apply propext
    have h := (same _).mp (member ts p)
    unfold cone
    rw [← s.combine_eq ts sub,← t.combine_eq ts sub,← s.negative _ h,← t.negative _ h,agree _ h]
  · intro eq x hx
    obtain ⟨n,hn,p,hp⟩ := clears ts ((same x).mpr hx)
    have neg := comparison eq p []
    have pos := comparison eq [] p
    simp only [← s.combine_eq ts sub,← t.combine_eq ts sub,hp,s.nat_mul _ hx,t.nat_mul _ hx,
      show combine ts [] = zero J I from rfl,s.at_zero,t.at_zero] at neg pos
    have a : d.leading x ls = some false ↔ d.leading x rs = some false := by
      rw [s.negative _ hx,t.negative _ hx,← scale hn (s.value x) 0,← scale hn (t.value x) 0,
        NatModule.nsmul_zero,NatModule.nsmul_zero]
      exact neg
    have b : d.leading x ls = some true ↔ d.leading x rs = some true := by
      rw [s.positive _ hx,t.positive _ hx,← scale hn 0 (s.value x),← scale hn 0 (t.value x),
        NatModule.nsmul_zero,NatModule.nsmul_zero]
      exact pos
    generalize d.leading x ls = l, d.leading x rs = r at a b ⊢
    rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;>
      simp_all only [Option.some.injEq,reduceCtorEq,iff_false,iff_true,not_true_eq_false]

end EH26.Frame.Pivot54
