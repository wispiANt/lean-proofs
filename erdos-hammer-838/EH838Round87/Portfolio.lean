module

public import EH838Round87.CorridorEntropy
public import EH26.Half86.GraphSound

/-!
Reweighting finite upper certificates. Multiplicities may be arbitrarily
large. The construction needs only the original entropy rows, even when
the repeated tree would exceed the alphabet cap at its original horizon.
-/

@[expose] public section
namespace EH838Upper.Portfolio
open Half Half.Tr Half.Graph EH25.Opt Erdos838.Core EH25.Opt.Log
open EH838Upper.Corridor

/-- Choose the auxiliary mesh after building the tree. Beyond the last test
all block entropy is zero, so larger mesh indices add no constraints. -/
theorem uncapped {L a b : Nat} {T : Tr Lf} (g : Good L a b T) (b0 : 0 < b)
    {ρ s s' y : Rat} (hρ : 0 ≤ ρ) (s0 : 0 < s) (ss : s < s') (hy : 0 < y)
    (up : ∃ N, ∀ n ≥ N, ∀ j ≤ b, 1 ≤ j → E 0 T n - E j T n ≤ ρ*j)
    (lo : ∃ N, ∀ n ≥ N, s' ≤ E 0 T n) (fin : ρ*L < y*s^2) :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat y := by
  let k := 8 + b + T.size
  have hk : 8 ≤ k := by unfold k; omega
  have hb : b < k := by unfold k; omega
  have hs : T.size - 1 < cap k := by
    have big : k ≤ mBase k := Nat.le_trans (by omega : k ≤ 4*k) (Nat.le_max_right _ _)
    have cube : mBase k ≤ (mBase k)^3 := by
      have e := Nat.pow_le_pow_right (n:=mBase k) (by omega) (by decide : 1 ≤ 3)
      simpa only [Nat.pow_one] using e
    unfold cap
    have t := Nat.lt_two_pow_self (n:=10+2*(mBase k)^3)
    have : T.size ≤ k := by unfold k; omega
    omega
  apply EH26.Flat82.upper_bound
  refine bound_of_tree hk g hb hs hρ s0 ss hy ?_ lo fin
  obtain ⟨N,h⟩ := up
  refine ⟨N, fun n hn j _ j1 => ?_⟩
  by_cases e : j ≤ b
  · exact h n hn j e j1
  have h1 := h n hn b (Nat.le_refl _) b0
  rw [g.closed (Nat.le_refl _) n] at h1
  rw [g.closed (by omega : b ≤ j) n]
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (by omega : b ≤ j)) hρ)

/-- Units of entropy are 1/F. Width j is stored at index j−1. -/
structure Row where
  len : Nat
  lo : Nat
  up : List Nat

def Realizes (F b : Nat) (r : Row) : Prop :=
  ∃ a T, Good r.len a b T ∧ Lo T ((r.lo:Rat)/F) ∧
    ∀ j v : Nat, r.up[j]? = some v → Up (j+1) T ((v:Rat)/F)

def Row.add (r t : Row) : Row :=
  ⟨r.len + t.len, r.lo + t.lo, List.zipWith (·+·) r.up t.up⟩

def Row.times (r : Row) (m : Nat) : Row :=
  ⟨r.len*m, r.lo*m, r.up.map (·*m)⟩

variable {F b : Nat} {r t : Row}

theorem add_cost (x y F : Nat) :
    ((x+y:Nat):Rat)/F = (x:Rat)/F + (y:Rat)/F := by
  rw [Rat.natCast_add,Rat.div_def,Rat.div_def,Rat.div_def,Rat.add_mul]

theorem Realizes.add (hr : Realizes F b r) (ht : Realizes F b t) :
    Realizes F b (r.add t) := by
  obtain ⟨x,A,u,la,ua⟩ := hr
  obtain ⟨y,B,v,lb,ub⟩ := ht
  refine ⟨x+y,join r.len 1 A B,pin_good u v,?_,?_⟩
  · unfold Lo
    simp only [Row.add, add_cost]
    exact (la.add lb).trans (pin_entropy u v 0).2
  · intro j z hz
    simp only [Row.add,List.getElem?_zipWith] at hz
    cases e : r.up[j]? <;> cases f : t.up[j]? <;> simp [e,f] at hz
    subst z
    unfold Up
    rw [add_cost]
    have first := Half.Below.sub (pin_entropy u v 0).1 (pin_entropy u v (j+1)).2
    refine first.trans ((below ?_).trans ((ua j _ e).add (ub j _ f)))
    intro n _
    grind

theorem repeat_step (r : Row) (m : Nat) : r.times (m+1) = (r.times m).add r := by
  have h (l : List Nat) : l.map (·*(m+1)) = List.zipWith (·+·) (l.map (·*m)) l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]; rw [Nat.mul_succ]
  simp only [Row.add,Row.times,h]; rw [Nat.mul_succ,Nat.mul_succ]

theorem Realizes.times (hr : Realizes F b r) {m : Nat} (hm : 0 < m) :
    Realizes F b (r.times m) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [Row.times] using hr
    rw [repeat_step]
    exact (ih (by omega)).add hr

abbrev Mix := List (Nat × Nat)

def valid (c : Cert) (b : Nat) (xs : Mix) : Bool :=
  xs.all fun ⟨i,m⟩ => decide (i < c.n ∧ 0 < m ∧ (c.tab.get i).stage ≤ b)

def assemble (t : Tab) (b : Nat) : Mix → Row
  | [] => ⟨0,0,List.replicate b 0⟩
  | (i,m)::xs =>
    let v := t.get i
    ((Row.mk v.len v.lo v.up).times m).add (assemble t b xs)

/-- Evaluation of the mixture uses one integer multiply per stage and
component, independent of the number of copies denoted by the integer. -/
theorem realize (c : Cert) (all : c.Upto c.n) (p0 : 0 < c.prec) (g0 : 0 < c.gain)
    (xs : Mix) (ok : valid c b xs = true) :
    Realizes (c.prec*c.gain) b (assemble c.tab b xs) := by
  induction xs with
  | nil =>
    refine ⟨0,leaf ⟨fun _ => 0,1⟩,⟨trivial,?_,rfl,?_⟩,?_,?_⟩
    · intro x hx
      simp only [leaves,List.mem_singleton] at hx
      subst x
      exact ⟨rfl,fun _ => Nat.le_refl _,fun _ => Nat.zero_le _,fun _ _ => rfl⟩
    · intro x hx
      simp only [leaves,List.mem_singleton] at hx
      subst x
      decide
    · simp only [assemble,show ((0:Nat):Rat) = 0 from rfl,Rat.div_def,Rat.zero_mul]
      exact leaf_lo ⟨fun _ => 0,1⟩ rfl
    · intro j v _
      exact leaf_up _ _ (quot_nonneg _ _)
  | cons o xs ih =>
    obtain ⟨i,m⟩ := o
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hi,hm,hb⟩,rest⟩ := ok
    obtain ⟨T,S⟩ := spec_all p0 g0 all i hi
    let v := c.tab.get i
    have h : Realizes (c.prec*c.gain) b ⟨v.len,v.lo,v.up⟩ :=
      ⟨v.ones,T,⟨S.good.wf.weaken hb,S.good.path,S.good.unit,S.good.pos⟩,S.lo,S.up⟩
    exact (h.times hm).add (ih rest)

/-- Final rational comparison. The largest stage is b. -/
def wins (r : Row) (F b rho num den : Nat) : Bool :=
  decide (0 < b ∧ 0 < num ∧ 0 < den ∧ r.up.length = b ∧ 1 < r.lo ∧
    rho*r.len*F*den < num*(r.lo-1)^2) && under rho 1 r.up

/-- Integer to rational conversion follows Half.Graph.bound_of_graph.
Here we choose the alphabet cap only after constructing the tree. -/
theorem upper {rho num den : Nat} (h : Realizes F b r) (pos : 0 < F)
    (ok : wins r F b rho num den = true) :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat ((num:Rat)/den) := by
  simp only [wins,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨b0,yn0,yd0,ul,l1,fin⟩,hu⟩ := ok
  obtain ⟨a,T,g,low,high⟩ := h
  have F0 : (0:Rat) < F := Rat.natCast_pos.mpr pos
  have yd' : (0:Rat) < den := Rat.natCast_pos.mpr yd0
  have yn' : (0:Rat) < num := Rat.natCast_pos.mpr yn0
  have half : ∀ {x y : Nat}, x < y → ∃ z : Rat, 0 < z ∧ (x:Rat)/F + z ≤ (y:Rat)/F := by
    intro x y h
    refine ⟨1/F, (Rat.lt_div_iff F0).mpr (by rw [Rat.zero_mul]; decide), ?_⟩
    have h := Rat.natCast_le_natCast.mpr (show x+1 ≤ y from h)
    rw [Rat.natCast_add] at h
    refine le_div F0 ?_
    have a := Rat.div_mul_cancel (a:=(x:Rat)) (Rat.ne_of_gt F0)
    have b := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt F0)
    rw [Rat.add_mul, a, b]; exact h
  refine uncapped g b0 (ρ:=(rho:Rat)/F) (s:=((r.lo-1 : Nat):Rat)/F)
    (s':=((r.lo-1 : Nat):Rat)/F + 1/(2*F)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact quot_nonneg _ _
  · refine (Rat.lt_div_iff F0).mpr ?_
    rw [Rat.zero_mul]; exact Rat.natCast_pos.mpr (by omega)
  · have : (0:Rat) < 1/(2*F) := (Rat.lt_div_iff (by grind)).mpr (by rw [Rat.zero_mul]; decide)
    grind
  · refine (Rat.lt_div_iff yd').mpr ?_
    rwa [Rat.zero_mul]
  · have q := common (b+1) (P:=fun j n => 1 ≤ j → E 0 T n - E j T n ≤ (rho:Rat)/F*j) (by
      intro j hj
      by_cases j0 : j = 0
      · exact ⟨0, fun _ _ h => by omega⟩
      · obtain ⟨v, hv⟩ : ∃ v, r.up[j-1]? = some v := ⟨r.up[j-1]'(by omega), List.getElem?_eq_getElem _⟩
        have lt := under_get 1 _ hu (j-1) v hv
        rw [show 1+(j-1) = j by omega] at lt
        have u := high (j-1) v hv
        rw [show j-1+1 = j by omega] at u
        obtain ⟨z, z0, zl⟩ := half lt
        obtain ⟨N, hN⟩ := Below.eventual u z0
        refine ⟨N, fun n hn _ => Rat.le_trans (hN n hn) (Rat.le_trans zl ?_)⟩
        rw [Rat.natCast_mul]
        have : (rho:Rat)*(j:Rat)/F = (rho:Rat)/F*j := by grind
        rw [this]; exact Rat.le_refl)
    obtain ⟨N, hN⟩ := q
    exact ⟨N, fun n hn j hj j1 => hN n hn j (by omega) j1⟩
  · have z0 : (0:Rat) < 1/(2*F) := (Rat.lt_div_iff (by grind)).mpr (by rw [Rat.zero_mul]; decide)
    obtain ⟨N, hN⟩ := Below.eventual low z0
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    have e : ((r.lo-1 : Nat):Rat) + 1 = r.lo := by
      have := Rat.natCast_add (r.lo-1) 1
      rw [show r.lo - 1 + 1 = r.lo by omega] at this
      exact this.symm
    have f : (r.lo:Rat)/F = ((r.lo-1 : Nat):Rat)/F + 1/(2*F) + 1/(2*F) := by
      rw [← e]
      have := Rat.ne_of_gt F0
      grind
    rw [f] at h
    grind
  · have q := Rat.natCast_lt_natCast.mpr fin
    simp only [Rat.natCast_mul, cast_pow] at q
    have FF : (0:Rat) < (F:Rat)^2*den := by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      exact Rat.mul_pos (Rat.mul_pos F0 F0) yd'
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt FF)
    have a := Rat.ne_of_gt F0
    have b := Rat.ne_of_gt yd'
    have e1 : (rho:Rat)/F*r.len*((F:Rat)^2*den) = (rho:Rat)*r.len*F*den := by grind
    have e2 : (num:Rat)/den*(((r.lo-1 : Nat):Rat)/F)^2*((F:Rat)^2*den) = (num:Rat)*((r.lo-1 : Nat):Rat)^2 := by
      have x := Rat.div_mul_cancel (a:=((r.lo-1 : Nat):Rat)) a
      have y := Rat.div_mul_cancel (a:=(num:Rat)) b
      generalize ((r.lo-1 : Nat):Rat)/F = w at *
      generalize (num:Rat)/den = z at *
      rw [← x, ← y]; grind
    rw [e1, e2]; exact q

theorem reprice (c : Cert) (all : c.Upto c.n) (b : Nat) (xs : Mix)
    (rho num den : Nat) (ok : valid c b xs = true)
    (p0 : 0 < c.prec) (g0 : 0 < c.gain)
    (win : wins (assemble c.tab b xs) (c.prec*c.gain) b rho num den = true) :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat ((num:Rat)/den) :=
  upper (realize c all p0 g0 xs ok) (Nat.mul_pos p0 g0) win

end EH838Upper.Portfolio
