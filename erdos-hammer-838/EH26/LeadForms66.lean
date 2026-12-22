module

public import EH26.Basis66
public import EH26.EnumBasis

/-! Rational cuts at a size in a divisible ordered group. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.LeadForms66
open Std Lean.Grind Group54 Basis66 Describe61 Sweep.Flags Linear
open Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical
variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] {g x y : G} (div : Divisible G) (hg : 0 < g)

def unit (q : Rat) : G := (single hg).read div (fun _ => q)

theorem unit_add (q r : Rat) : unit div hg (q+r) = unit div hg q + unit div hg r :=
  Layer.additive _ _ stable_rat _ _

theorem unit_int (m : Int) : unit div hg m = m • g := Basis64.read_int div hg m

theorem unit_zero : unit div hg 0 = 0 := by
  simpa [IntModule.zero_zsmul] using unit_int div hg 0

theorem unit_one : unit div hg 1 = g := by
  simpa [IntModule.one_zsmul] using unit_int div hg 1

theorem unit_lt {q r : Rat} (h : q < r) : unit div hg q < unit div hg r := by
  have t : sgn (r-q) = polarity (unit div hg (r-q)) :=
    Layer.polarity_eq (single hg) div stable_rat (fun _ => r-q)
  rw [sgn_pos (by grind : 0 < r-q)] at t
  have e := unit_add div hg (r-q) q
  rw [show r-q+q = r by grind] at e
  unfold polarity at t
  split at t <;> grind

/-- Open comparisons avoid choosing a convention at a rational endpoint. -/
structure Lead (x : G) (a : R) : Prop where
  lo : ∀ q, rat q < a → unit div hg q < x
  hi : ∀ q, a < rat q → x < unit div hg q

theorem exists_lead (h : Bounded (magnitude x) g) : ∃ a, Lead div hg x a := by
  obtain ⟨n,hn⟩ := h
  let S := fun a => ∃ q, a = rat q ∧ unit div hg q ≤ x
  have lower : S (rat (-((n:Int):Rat))) := by
    refine ⟨_,rfl,?_⟩
    rw [← Rat.intCast_neg,unit_int,IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    unfold magnitude at hn
    split at hn <;> grind
  have upper : R.Upper S (rat (n:Int)) := by
    rintro _ ⟨q,rfl,hq⟩
    apply Classical.byContradiction
    intro bad
    have lt := unit_lt div hg ((R.lt_rat ..).mp (show rat (n:Int) < rat q by grind))
    rw [unit_int,IntModule.zsmul_natCast_eq_nsmul] at lt
    unfold magnitude at hn
    split at hn <;> grind
  obtain ⟨a,up,least⟩ := R.complete S ⟨_,lower⟩ ⟨_,upper⟩
  refine ⟨a,?_,?_⟩
  · intro q hq
    apply Classical.byContradiction
    intro bad
    have : a ≤ rat q := by
      apply least
      rintro _ ⟨r,rfl,hr⟩
      apply Classical.byContradiction
      intro k
      have := unit_lt div hg ((R.lt_rat ..).mp (show rat q < rat r by grind))
      grind
    grind
  · intro q hq
    apply Classical.byContradiction
    intro bad
    have := up (rat q) ⟨q,rfl,by grind⟩
    grind

variable {div hg} {a b : R}

theorem Lead.add (h : Lead div hg x a) (k : Lead div hg y b) :
    Lead div hg (x+y) (a+b) := by
  constructor
  · intro q u
    obtain ⟨r,v,w⟩ := R.dense (show rat q - b < a by grind)
    have t := k.lo (q-r) (by rw [← R.sub_rat]; grind)
    have s := h.lo _ w
    have e := unit_add div hg (q-r) r
    rw [show q-r+r = q by grind] at e
    grind
  · intro q u
    obtain ⟨r,v,w⟩ := R.dense (show a < rat q - b by grind)
    have t := k.hi (q-r) (by rw [← R.sub_rat]; grind)
    have s := h.hi _ v
    have e := unit_add div hg (q-r) r
    rw [show q-r+r = q by grind] at e
    grind

theorem Lead.neg (h : Lead div hg x a) : Lead div hg (-x) (-a) := by
  have eq (q : Rat) : unit div hg (-q) + unit div hg q = 0 := by
    rw [← unit_add,show -q+q = 0 by grind,unit_zero]
  constructor
  · intro q u
    have := h.hi (-q) (by rw [← R.neg_rat]; grind)
    have := eq q
    grind
  · intro q u
    have := h.lo (-q) (by rw [← R.neg_rat]; grind)
    have := eq q
    grind

theorem Lead.zero : Lead div hg 0 0 := by
  constructor
  · intro q u
    rw [← unit_zero div hg]
    exact unit_lt div hg ((R.lt_rat q 0).mp u)
  · intro q u
    rw [← unit_zero div hg]
    exact unit_lt div hg ((R.lt_rat 0 q).mp u)

theorem Lead.nat (h : Lead div hg x a) (n : Nat) : Lead div hg (n • x) (n • a) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul]; exact .zero
  | succ n ih => rw [NatModule.add_one_nsmul,NatModule.add_one_nsmul]; exact ih.add h

theorem Lead.int (h : Lead div hg x a) (m : Int) : Lead div hg (m • x) (m • a) := by
  match m with
  | (n : Nat) => simp only [IntModule.zsmul_natCast_eq_nsmul]; exact h.nat n
  | -(n+1 : Nat) =>
    simp only [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul]
    exact (h.nat _).neg

theorem Lead.tiny (h : Lead div hg x 0) : Tiny (magnitude x) g := by
  intro n
  have t := h.nat n
  rw [NatModule.nsmul_zero] at t
  have u := t.hi 1 R.pos_one
  have v := t.neg.hi 1 (by rw [AddCommGroup.neg_zero]; exact R.pos_one)
  rw [unit_one] at u v
  rw [← mag_nat,magnitude]
  split <;> grind

theorem Lead.sign (h : Lead div hg x a) (low : x ≠ 0 → Bounded g (magnitude x)) :
    polarity a = polarity x := by
  rcases LinearOrder.trichotomy a 0 with lt | eq | gt
  · have t := h.hi 0 lt
    rw [unit_zero] at t
    unfold polarity
    grind
  · subst a
    have : x = 0 := Classical.byContradiction fun nz =>
      (tiny_iff _ _).mp h.tiny (low nz)
    rw [this]
    simp [polarity]
  · have t := h.lo 0 gt
    rw [unit_zero] at t
    unfold polarity
    grind

inductive Paired (P : G → R → Prop) : List G → List R → Prop where
  | nil : Paired P [] []
  | cons {x a xs ys} : P x a → Paired P xs ys → Paired P (x::xs) (a::ys)

theorem row_lead {Y : List G} {Z : List R} (h : Paired (Lead div hg) Y Z)
    (p : Row) : Lead div hg (dot p Y) (dot p Z) := by
  induction h generalizing p with
  | nil => rw [Linear.empty,Linear.empty]; exact .zero
  | cons h _ ih =>
    cases p with
    | nil => exact .zero
    | cons m p => exact (h.int m).add (ih p)

open R.Enum (cast)
theorem combine_cons (u v : Nat → Rat) (f t : Nat → R)
    (e : ∀ i, u (i+1) = v i) (b : ∀ i, f (i+1) = t i) (n : Nat) :
    R.Enum.combine f u (n+1) = rat (u 0) * f 0 + R.Enum.combine t v n := by
  induction n with
  | zero => simp only [R.Enum.combine]; grind
  | succ n ih =>
    rw [R.Enum.combine,ih,e,b]; conv => rhs; rhs; rw [R.Enum.combine]
    grind

/-- Convert a dependence in the exact scalar checker's format to an integer row. -/
theorem clear_row (Z : List R) (f : Nat → R)
    (hf : ∀ i h, f i = Z[i]'h) (u : Nat → Rat) :
    ∃ p : Row, ∃ m : Int, 0 < cast m ∧
      dot p Z = cast m * R.Enum.combine f u Z.length ∧
      (Vanish p Z.length → ∀ i, i < Z.length → u i = 0) := by
  induction Z generalizing f u with
  | nil => exact ⟨[],1,by rw [R.Enum.cast_one]; exact R.pos_one,
      by rw [Linear.empty,List.length_nil,R.Enum.combine]; grind, by simp⟩
  | cons a Z ih =>
    obtain ⟨p,m,pos,eq,v⟩ := ih (fun i => f (i+1)) (fun i h => hf (i+1) (by simp [h]))
      (fun i => u (i+1))
    let d : Int := (u 0).den
    have dp : 0 < cast d := R.rat_den _
    refine ⟨(u 0).num * m :: Linear.times d p,d*m,
      by rw [R.Enum.cast_mul]; exact R.mul_pos dp pos,?_,?_⟩
    · rw [List.length_cons,combine_cons u (fun i => u (i+1)) f (fun i => f (i+1))
        (fun _ => rfl) (fun _ => rfl),hf 0 (by simp),List.getElem_cons_zero,
        Linear.dot,dot_times,eq,Ring.zsmul_eq_intCast_mul,Ring.zsmul_eq_intCast_mul]
      change cast ((u 0).num * m) * a + cast d * _ = _
      rw [R.Enum.cast_mul,R.Enum.cast_mul]
      have h : rat (u 0) * cast d = cast (u 0).num := R.rat_num _
      grind
    · simp only [Vanish,List.length_cons,List.take_succ_cons,List.forall_mem_cons,
        Linear.times,← List.map_take,List.forall_mem_map]
      rintro ⟨h,b⟩ i hi
      cases i with
      | zero =>
        have nz : m ≠ 0 := by intro e; rw [e,R.Enum.cast_zero] at pos; grind
        have z := (Int.mul_eq_zero.mp h).resolve_right nz
        have k := (u 0).num_divInt_den
        rw [Rat.divInt_eq_div,z] at k
        rw [Rat.div_def] at k; simpa [Rat.zero_mul] using k.symm
      | succ i =>
        have nz : d ≠ 0 := by intro e; rw [e,R.Enum.cast_zero] at dp; grind
        exact v (fun z hz => (Int.mul_eq_zero.mp (b z hz)).resolve_left nz) i (by omega)

variable (div hg)
theorem leads (Y : List G) (h : ∀ y ∈ Y, Bounded (magnitude y) g) :
    ∃ Z : List R, Paired (Lead div hg) Y Z := by
  induction Y with
  | nil => exact ⟨[],.nil⟩
  | cons y Y ih =>
    obtain ⟨a,ha⟩ := exists_lead div hg (h y List.mem_cons_self)
    obtain ⟨Z,hZ⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨a::Z,.cons ha hZ⟩

variable {div hg} {Y : List G} {Z : List R}

theorem lengths (h : Paired (Lead div hg) Y Z) : Y.length = Z.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem independent (h : Paired (Lead div hg) Y Z) (free : Free g Y)
    (f : Nat → R) (hf : ∀ i h, f i = Z[i]'h) (u : Nat → Rat)
    (zero : R.Enum.combine f u Z.length = 0) : ∀ i, i < Z.length → u i = 0 := by
  obtain ⟨p,m,_,eq,v⟩ := clear_row Z f hf u
  apply v
  rw [zero,Semiring.mul_zero] at eq
  have t := row_lead h p
  rw [eq] at t
  rw [← lengths h]
  exact free p t.tiny

variable (div hg)
theorem step {X : List G} {rs : List Row} (s : Step X g rs) :
    ∃ Z : List R, Z.length = rs.length ∧ Paired (Lead div hg) (Basis66.values X rs) Z ∧
      (∀ p, polarity (dot p Z) = polarity (dot p (Basis66.values X rs))) ∧
      (∀ f : Nat → R, (∀ i h, f i = Z[i]'h) → ∀ u,
        R.Enum.combine f u Z.length = 0 → ∀ i, i < Z.length → u i = 0) := by
  obtain ⟨Z,h⟩ := leads div hg (Basis66.values X rs) (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact (s.sizes _ hp).1)
  exact ⟨Z,by rw [← lengths h]; simp [Basis66.values],h,
    fun p => (row_lead h p).sign (s.bounds hg p).2,independent h s.independent⟩

end EH26.Frame.LeadForms66
