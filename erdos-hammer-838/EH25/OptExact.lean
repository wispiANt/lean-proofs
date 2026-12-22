module

public import EH25.OptBits

/-!
Exact binary quantities as powers: (p,d) denotes −log₂(p)/d. All
operations on these codes, including comparison, are rational. Match
relates a code to a sequence of numerical approximants.
-/

@[expose] public section
namespace EH25.Opt.Log

variable {f g h k : Seq}

theorem Same.eq (a : ∀ n, 0 < n → f n = g n) : Same f g := by
  constructor <;> apply below <;> intro n hn <;> rw [a n hn] <;> exact Rat.le_refl

theorem Same.symm (a : Same f g) : Same g f := ⟨a.2,a.1⟩

theorem Same.sub (a : Same f g) (b : Same h k) :
    Same (fun n => f n - h n) (fun n => g n - k n) := by
  obtain ⟨⟨C,u⟩,⟨D,v⟩⟩ := a
  obtain ⟨⟨E,w⟩,⟨F,z⟩⟩ := b
  constructor
  · refine ⟨C+F,fun n hn => ?_⟩
    specialize u n hn
    specialize z n hn
    grind
  · refine ⟨D+E,fun n hn => ?_⟩
    specialize v n hn
    specialize w n hn
    grind

theorem Below.selectMax (a : Below f g) (b : Below h g) :
    Below (fun n => max (f n) (h n)) g := by
  obtain ⟨C,u⟩ := a
  obtain ⟨D,v⟩ := b
  refine ⟨max C D,fun n hn => ?_⟩
  specialize u n hn
  specialize v n hn
  change (n:Rat)*((if f n ≤ h n then h n else f n) - g n) ≤ if C ≤ D then D else C
  split <;> split <;> grind

private theorem series_gap {x y : Rat} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (n : Nat) (hn : 0 < n) : y-x ≤ series x n - series y n := by
  have p := Rat.pow_nonneg (n:=n) (show 0 ≤ 1-y by grind)
  have t : (1-y)^n ≤ 1-y := by
    cases n with
    | zero => omega
    | succ m =>
      have := Rat.mul_le_mul_of_nonneg_right
        (power_unit (1-y) (by grind) (by grind) m) (show 0 ≤ 1-y by grind)
      rw [Rat.pow_succ]
      grind
  have z := Rat.mul_le_mul_of_nonneg_left t (show 0 ≤ y-x by grind)
  have e := (increment n x y hx hxy hy).1
  by_cases hz : 0 < y
  · apply Rat.le_of_mul_le_mul_left _ hz
    generalize (1-y)^n = v at *
    grind
  · have : x = y := by grind
    rw [this]
    grind

theorem reflects {x y : Rat} (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : Below (series x) (series y)) : y ≤ x := by
  rcases Rat.le_total (a:=y) (b:=x) with a | a
  · exact a
  have := h.limit 1 (y-x) (fun n hn => series_gap hx hy a n hn)
  grind

structure Bit where
  p : Rat
  d : Nat

namespace Bit
variable {a b : Bit}

structure Match (a : Bit) (f : Seq) : Prop where
  pos : 0 < a.p
  unit : a.p ≤ 1
  den : 0 < a.d
  same : Same (series a.p) (fun n => (a.d:Rat)*f n*norm n)

def zero : Bit := ⟨1,1⟩

theorem zero_match : zero.Match (fun _ => 0) := by
  refine ⟨by decide,by decide,by decide,Same.eq ?_⟩
  intro n _
  simp [zero,series_one]

def point (x : Rat) : Bit := if x = 0 then zero else ⟨x^x.num.toNat,x.den⟩

private theorem rat_num (x : Rat) (hx : 0 ≤ x) :
    (x.num.toNat:Rat) = (x.den:Rat)*x := by
  have hz := Rat.num_nonneg.mpr hx
  have e := Rat.divInt_eq_div x.num x.den
  rw [Rat.num_divInt_den,Rat.intCast_natCast,← Int.toNat_of_nonneg hz,Rat.intCast_natCast] at e
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  have t := Rat.div_mul_cancel (a:=(x.num.toNat:Rat)) (Rat.ne_of_gt hp)
  rw [← e] at t
  exact t.symm.trans (Rat.mul_comm _ _)

theorem point_match {x : Rat} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (point x).Match (fun n => atom n x) := by
  unfold point
  split
  · subst x
    simp only [atom,Rat.zero_mul,Rat.div_def]
    exact zero_match
  · have hp : 0 < x := by grind
    refine ⟨Rat.pow_pos hp,power_unit x hx hu _,Nat.pos_of_ne_zero x.den_nz,
      (power_same hp hu _).trans (Same.eq ?_)⟩
    intro n hn
    dsimp only
    rw [Rat.mul_assoc (x.den:Rat),atom_mul n hn,rat_num x hx,Rat.mul_assoc]

def times (w : Rat) (a : Bit) : Bit := ⟨a.p^w.num.toNat,a.d*w.den⟩

theorem Match.times (a' : a.Match f) {w : Rat} (hw : 0 ≤ w) :
    (times w a).Match (fun n => w*f n) := by
  refine ⟨Rat.pow_pos a'.pos,power_unit _ (Rat.le_of_lt a'.pos) a'.unit _,
    Nat.mul_pos a'.den (Nat.pos_of_ne_zero w.den_nz),?_⟩
  exact ((power_same a'.pos a'.unit w.num.toNat).trans
    (a'.same.scale _ Rat.natCast_nonneg)).trans (Same.eq (by
      intro n _
      simp only [Bit.times, Rat.natCast_mul,rat_num w hw]
      grind))


def rescale (a : Bit) (m : Nat) : Bit := ⟨a.p^m,a.d*m⟩

theorem Match.rescale (a' : a.Match f) {m : Nat} (hm : 0 < m) :
    (Bit.rescale a m).Match f := by
  refine ⟨Rat.pow_pos a'.pos,power_unit _ (Rat.le_of_lt a'.pos) a'.unit _,
    Nat.mul_pos a'.den hm,?_⟩
  exact ((power_same a'.pos a'.unit m).trans
    (a'.same.scale _ Rat.natCast_nonneg)).trans (Same.eq (by
      intro n _
      simp only [Bit.rescale, Rat.natCast_mul]
      grind))

def add (a b : Bit) : Bit := ⟨a.p^b.d * b.p^a.d,a.d*b.d⟩

private theorem common (x : a.Match f) (y : b.Match g) :
    Same (series (a.p^b.d)) (fun n => ((a.d*b.d : Nat):Rat)*f n*norm n) ∧
    Same (series (b.p^a.d)) (fun n => ((a.d*b.d : Nat):Rat)*g n*norm n) := by
  refine ⟨(x.rescale y.den).same,?_⟩
  rw [Nat.mul_comm]
  exact (y.rescale x.den).same

theorem Match.add (x : a.Match f) (y : b.Match g) :
    (a.add b).Match (fun n => f n+g n) := by
  have l := x.rescale y.den
  have r := y.rescale x.den
  have t := Rat.mul_le_mul_of_nonneg_right l.unit (Rat.le_of_lt r.pos)
  rw [Rat.one_mul] at t
  obtain ⟨u,v⟩ := common x y
  refine ⟨Rat.mul_pos l.pos r.pos,Rat.le_trans t r.unit,l.den,?_⟩
  exact ((product_same l.pos l.unit r.pos r.unit).trans (u.add v)).trans (Same.eq (by
    intro n _
    simp only [Bit.add]
    grind))

def sub (a b : Bit) : Bit := ⟨a.p^b.d / b.p^a.d,a.d*b.d⟩

theorem Match.sub (x : a.Match f) (y : b.Match g) (e : ∀ n, 0 < n → g n ≤ f n) :
    (a.sub b).Match (fun n => f n-g n) := by
  have l := x.rescale y.den
  have r := y.rescale x.den
  obtain ⟨u,v⟩ := common x y
  have h : b.p^a.d ≥ a.p^b.d := by
    apply reflects (Rat.le_of_lt r.pos) l.unit
    refine v.1.trans ((below ?_).trans u.2)
    intro n hn
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (e n hn) Rat.natCast_nonneg)
      (Rat.le_of_lt (norm_pos n hn))
  have hp : 0 < a.p^b.d/b.p^a.d := Rat.mul_pos l.pos (Rat.inv_pos.mpr r.pos)
  have hd : a.p^b.d/b.p^a.d*b.p^a.d = a.p^b.d := Rat.div_mul_cancel (Rat.ne_of_gt r.pos)
  have hu : a.p^b.d/b.p^a.d ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ (show 0 < b.p^a.d from r.pos)
    rw [hd,Rat.one_mul]
    exact h
  have z := product_same hp hu (show 0 < b.p^a.d from r.pos) r.unit
  rw [hd] at z
  refine ⟨hp,hu,l.den,?_⟩
  have w := (z.symm.trans u).sub v
  exact (Same.eq (by intro n _; dsimp only [Bit.sub]; grind)).trans
    (w.trans (Same.eq (by intro n _; dsimp only [Bit.sub]; grind)))


private theorem scaleMax (m n : Nat) (hn : 0 < n) (x y : Rat) :
    (m:Rat)*max x y*norm n = max (m*x*norm n) (m*y*norm n) := by
  have z : 0 ≤ norm n := Rat.le_of_lt (norm_pos n hn)
  have hm := Rat.natCast_nonneg (a:=m)
  change (m:Rat)*(if x ≤ y then y else x)*norm n =
    if m*x*norm n ≤ m*y*norm n then m*y*norm n else m*x*norm n
  split
  · next h => rw [if_pos (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left h hm) z)]
  · next h =>
      have e := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (show y ≤ x by grind) hm) z
      split <;> grind

def larger (a b : Bit) : Bit := ⟨min (a.p^b.d) (b.p^a.d),a.d*b.d⟩

theorem Match.larger (x : a.Match f) (y : b.Match g) :
    (a.larger b).Match (fun n => max (f n) (g n)) := by
  obtain ⟨u,v⟩ := common x y
  have lp : 0 < a.p^b.d := (x.rescale y.den).pos
  have rp : 0 < b.p^a.d := (y.rescale x.den).pos
  have lh : a.p^b.d ≤ 1 := (x.rescale y.den).unit
  have rh : b.p^a.d ≤ 1 := (y.rescale x.den).unit
  unfold Bit.larger
  have e : min (a.p^b.d) (b.p^a.d) = if a.p^b.d ≤ b.p^a.d then a.p^b.d else b.p^a.d := rfl
  rw [e]
  split
  · next h =>
      refine ⟨lp,lh,Nat.mul_pos x.den y.den,?_⟩
      have s := u.2.selectMax (v.2.trans (order (Rat.le_of_lt lp) rh h))
      constructor
      · apply u.1.trans
        apply below
        intro n hn
        rw [scaleMax _ _ hn]
        rw [show ∀ x y : Rat, max x y = if x ≤ y then y else x from fun _ _ => rfl]
        split <;> grind
      · apply Below.trans _ s
        apply below
        intro n hn
        rw [scaleMax _ _ hn]
        exact Rat.le_refl
  · next h =>
      refine ⟨rp,rh,Nat.mul_pos x.den y.den,?_⟩
      have s := (u.2.trans (order (Rat.le_of_lt rp) lh (Rat.le_of_lt (Rat.not_le.mp h)))).selectMax v.2
      constructor
      · apply v.1.trans
        apply below
        intro n hn
        rw [scaleMax _ _ hn]
        rw [show ∀ x y : Rat, max x y = if x ≤ y then y else x from fun _ _ => rfl]
        split <;> grind
      · apply Below.trans _ s
        apply below
        intro n hn
        rw [scaleMax _ _ hn]
        exact Rat.le_refl

end Bit
end EH25.Opt.Log
