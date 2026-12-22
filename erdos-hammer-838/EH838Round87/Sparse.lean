module

public import EH838Round87.Dilation

/-!
Each rise in a cumulative entropy bound becomes a single charge at its
dilated stage. A certificate need only check prefixes of these events,
even when the common stage denominator is too large for a dense array.
-/

@[expose] public section
namespace EH838Upper.Sparse
open Half Half.Tr Half.Graph EH25.Opt Erdos838.Core EH25.Opt.Log
open EH838Upper.Portfolio EH838Upper.Dilation

abbrev Events := List (Nat × Nat)

def cost (j : Nat) : Events → Nat
  | [] => 0
  | (s,x)::es => (if s ≤ j then x else 0) + cost j es

theorem append (j : Nat) (xs ys : Events) :
    cost j (xs ++ ys) = cost j xs + cost j ys := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => simp only [List.cons_append,cost,ih,Nat.add_assoc]

/- A structurally recursive merge for kernel reduction. Any fuel or pass
count preserves charges. If either is too small the prefix test may be
more conservative, but it cannot certify a false bound. -/
def merge : Nat → Events → Events → Events
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    bif Nat.ble x.1 y.1 then x :: merge n xs (y::ys)
    else y :: merge n (x::xs) ys

theorem merge_cost (j n : Nat) (xs ys : Events) :
    cost j (merge n xs ys) = cost j xs + cost j ys := by
  induction n generalizing xs ys with
  | zero => exact append j xs ys
  | succ n ih =>
    cases xs with
    | nil => simp [merge,cost]
    | cons x xs =>
      cases ys with
      | nil => simp [merge,cost]
      | cons y ys =>
        rw [merge]
        cases h : Nat.ble x.1 y.1 <;> simp only [Bool.cond_true,Bool.cond_false,cost,ih] <;> omega

def pairs : List Events → List Events
  | x::y::zs => merge 65536 x y :: pairs zs
  | l => l

theorem pairs_cost (j : Nat) : ∀ l, cost j (pairs l).flatten = cost j l.flatten
  | [] => rfl
  | [_] => rfl
  | x::y::zs => by
    simp only [pairs,List.flatten_cons,append,merge_cost,pairs_cost j zs,Nat.add_assoc]

def passes : Nat → List Events → Events
  | 0, l => l.flatten
  | n+1, l => passes n (pairs l)

theorem passes_cost (j n : Nat) (l : List Events) : cost j (passes n l) = cost j l.flatten := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [passes,ih,pairs_cost]

def ordered (xs : Events) := passes 16 (xs.map fun x => [x])

theorem ordered_cost (j : Nat) (xs : Events) : cost j (ordered xs) = cost j xs := by
  rw [ordered,passes_cost]
  have h : (xs.map fun x => [x]).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]

def rises (d : Nat) : Nat → Nat → List Nat → Events
  | _, _, [] => []
  | i, u, v::vs =>
    if u < v then (d*i,v-u) :: rises d (i+1) v vs
    else rises d (i+1) u vs

theorem paid {i u k v d j : Nat} {vs : List Nat} (h : vs[k]? = some v)
    (le : d*(i+k) ≤ j) : v ≤ u + cost j (rises d i u vs) := by
  induction vs generalizing k i u with
  | nil => simp at h
  | cons x xs ih =>
    have pi : d*i ≤ j := Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_add_right _ _)) le
    rw [rises]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst x
      split
      · rw [cost,ite_eq_left pi]; omega
      · omega
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      rw [show i+(k+1) = i+1+k by omega] at le
      split
      · have := ih (u:=x) h le
        rw [cost,ite_eq_left pi]; omega
      · exact ih h le

def prefixes (rho : Nat) : Nat → Events → Bool
  | _, [] => true
  | a, (s,x)::es => Nat.blt (a+x) (rho*s) && prefixes rho (a+x) es

/-- Prefix checks imply a bound at every stage. Sorting only makes the
test less conservative. The last event at or below j pays for all of them. -/
theorem under_cost {rho a : Nat} {xs : Events} (ok : prefixes rho a xs = true)
    (j : Nat) (h : a < rho*j) : a + cost j xs < rho*j := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    simp only [prefixes,Bool.and_eq_true,Nat.blt_eq] at ok
    rw [cost]
    split
    · rename_i le
      have := ih ok.2 (Nat.lt_of_lt_of_le ok.1 (Nat.mul_le_mul_left rho le))
      omega
    · by_cases e : a+v < rho*j
      · have := ih ok.2 e
        omega
      · have z : cost j xs = 0 := by
          have aux {l : Events} {m : Nat} (chk : prefixes rho m l = true) (b : rho*j ≤ m) :
              cost j l = 0 := by
            induction l generalizing m with
            | nil => rfl
            | cons y ys recu =>
              obtain ⟨t,w⟩ := y
              simp only [prefixes,Bool.and_eq_true,Nat.blt_eq] at chk
              have gt : ¬ t ≤ j := fun q => by
                have := Nat.mul_le_mul_left rho q
                omega
              rw [cost,ite_eq_right gt,recu chk.2 (by omega)]
          exact aux ok.2 (by omega)
        omega

def dense (b : Nat) (xs : Events) := (List.range b).map fun i => cost (i+1) xs

theorem dense_get (b : Nat) (xs : Events) {i v : Nat} (h : (dense b xs)[i]? = some v) :
    v = cost (i+1) xs := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp [dense]

theorem dense_under (b rho : Nat) (xs : Events) (pos : 0 < rho)
    (ok : prefixes rho 0 (ordered xs) = true) :
    under rho 1 (dense b xs) = true := by
  have h (j : Nat) (hj : 0 < j) : cost j xs < rho*j := by
    have t := under_cost ok j (Nat.mul_pos pos hj)
    rw [ordered_cost j xs,Nat.zero_add] at t
    exact t
  suffices v : ∀ (l : List Nat) (m : Nat), (∀ i x : Nat, l[i]? = some x → x < rho*(m+i)) →
      under rho m l = true by
    exact v _ _ fun i x hx => by rw [dense_get b xs hx,Nat.add_comm 1]; exact h _ (by omega)
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro m H
    rw [under,Bool.and_eq_true,Nat.blt_eq]
    refine ⟨H 0 x rfl,ih _ ?_⟩
    intro i y hy
    rw [show m+1+i = m+(i+1) by omega]
    exact H (i+1) y hy

def multiply (m : Nat) (xs : Events) : Events := xs.map fun x => (x.1,x.2*m)

theorem multiple_cost (m j : Nat) (xs : Events) :
    cost j (multiply m xs) = cost j xs * m := by
  induction xs with
  | nil => simp [multiply,cost]
  | cons x xs ih =>
    rw [show multiply m (x::xs) = (x.1,x.2*m)::multiply m xs from rfl,cost,cost,ih,Nat.add_mul]
    split <;> simp

structure Summary where
  len : Nat
  lo : Nat
  events : Events

def Summary.row (b : Nat) (s : Summary) : Row :=
  ⟨s.len,s.lo,dense b s.events⟩

def Summary.plus (u v : Summary) : Summary :=
  ⟨u.len+v.len,u.lo+v.lo,u.events ++ v.events⟩

theorem plus_row (b : Nat) (u v : Summary) :
    (u.plus v).row b = (u.row b).add (v.row b) := by
  have h (l : List Nat) :
      l.map (fun i => cost (i+1) (u.events ++ v.events)) =
      List.zipWith (·+·) (l.map (fun i => cost (i+1) u.events)) (l.map (fun i => cost (i+1) v.events)) := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,append]
  simp only [Summary.row,Summary.plus,Row.add,dense,h]

/-- Share the original, unscaled jump list between all uses of a record. -/
def stamped (d : Nat) (up : List Nat) : Events :=
  (rises 1 1 0 up).map fun x => (d*x.1,x.2)

theorem stamp_eq (d : Nat) (up : List Nat) : stamped d up = rises d 1 0 up := by
  suffices h : ∀ i u, (rises 1 i u up).map (fun x => (d*x.1,x.2)) = rises d i u up from h 1 0
  induction up with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    intro i u
    simp only [rises]
    split <;> simp only [List.map_cons, Nat.one_mul, ih]

def component (r : Rec) (d m : Nat) : Summary :=
  ⟨d*r.len*m,r.lo*m,multiply m (stamped d r.up)⟩

theorem single {r : Rec} {d m F b : Nat} {T : Tr Lf} (g : Spec r F T)
    (hd : 0 < d) (hm : 0 < m) (size : d*r.stage ≤ b)
    (hu : r.stage ≤ r.up.length) (fp : 0 < F) :
    Realizes F b ((component r d m).row b) := by
  have e : (component r d m).row b =
      (Row.mk (d*r.len) r.lo (dense b (rises d 1 0 r.up))).times m := by
    simp only [component,stamp_eq,Summary.row,Row.times,dense,List.map_map,Function.comp_def,multiple_cost]
  rw [e]
  apply Realizes.times _ hm
  have gd := good hd g.good
  refine ⟨d*r.ones,dilate d T,⟨gd.wf.weaken size,gd.path,gd.unit,gd.pos⟩,?_,?_⟩
  · unfold Lo
    rw [entropy hd,Nat.zero_div]
    exact g.lo
  intro i v hv
  have eq := dense_get b (rises d 1 0 r.up) hv
  unfold Up
  rw [entropy hd,entropy hd,Nat.zero_div]
  let j := min ((i+1)/d) r.stage
  have hE : E ((i+1)/d) T = E j T := by
    unfold j
    rcases Nat.le_total ((i+1)/d) r.stage with h|h
    · rw [Nat.min_eq_left h]
    rw [Nat.min_eq_right h]
    exact funext fun n => (g.good.closed h n).trans (g.good.closed (Nat.le_refl _) n).symm
  rw [hE]
  by_cases j0 : j = 0
  · apply below
    intro n _
    rw [j0,Rat.sub_self]
    exact quot_nonneg _ _
  have jp : 0 < j := Nat.pos_of_ne_zero j0
  have jl : j ≤ r.stage := Nat.min_le_right _ _
  have hj : j-1 < r.up.length := by omega
  have H := List.getElem?_eq_getElem hj
  have u := g.up (j-1) _ H
  rw [show j-1+1 = j by omega] at u
  refine u.trans (below ?_)
  intro n _
  have h := paid (i:=1) (u:=0) (d:=d) (j:=i+1) H (by
    rw [show 1+(j-1) = j by omega,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (Nat.min_le_left _ _))
  rw [Nat.zero_add,← eq] at h
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr fp)))

abbrev Parts := List (Nat × Nat × Nat)

def certifies (c : Cert) (b : Nat) (parts : Parts) : Bool :=
  parts.all fun ⟨i,d,m⟩ =>
    let r := c.tab.get i
    decide (i < c.n ∧ 0 < d ∧ 0 < m ∧ d*r.stage ≤ b ∧ r.stage ≤ r.up.length)

def evaluate (t : Tab) : Parts → Summary
  | [] => ⟨0,0,[]⟩
  | (i,d,m)::xs => (component (t.get i) d m).plus (evaluate t xs)

theorem combine {c : Cert} (all : c.Upto c.n) (p0 : 0 < c.prec) (g0 : 0 < c.gain)
    {b : Nat} {ps : Parts} (ok : certifies c b ps = true) :
    Realizes (c.prec*c.gain) b ((evaluate c.tab ps).row b) := by
  induction ps with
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
    · simp only [evaluate,Summary.row,show ((0:Nat):Rat) = 0 from rfl,Rat.div_def,Rat.zero_mul]
      exact leaf_lo ⟨fun _ => 0,1⟩ rfl
    · intro j v _
      exact leaf_up _ _ (quot_nonneg _ _)
  | cons item xs ih =>
    obtain ⟨i,d,m⟩ := item
    simp only [certifies,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hi,hd,hm,hb,hu⟩,rest⟩ := ok
    obtain ⟨T,S⟩ := spec_all p0 g0 all i hi
    rw [evaluate,plus_row]
    exact (single S hd hm hb hu (Nat.mul_pos p0 g0)).add (ih rest)

/-- No dense array or exponent proportional to the tree size is evaluated. -/
def winsSparse (s : Summary) (F b rho num den : Nat) : Bool :=
  decide (0 < b ∧ 0 < num ∧ 0 < den ∧ 0 < rho ∧ 1 < s.lo ∧
    rho*s.len*F*den < num*(s.lo-1)^2) &&
    prefixes rho 0 (ordered s.events)

theorem certify (c : Cert) (all : c.Upto c.n) (b : Nat) (xs : Parts)
    (rho num den : Nat) (ok : certifies c b xs = true)
    (p0 : 0 < c.prec) (g0 : 0 < c.gain)
    (win : winsSparse (evaluate c.tab xs) (c.prec*c.gain) b rho num den = true) :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat ((num:Rat)/den) := by
  apply Portfolio.upper (rho:=rho) (combine all p0 g0 ok) (Nat.mul_pos p0 g0)
  simp only [winsSparse,Bool.and_eq_true,decide_eq_true_eq] at win
  obtain ⟨⟨hb,hn,hd,hr,hl,ht⟩,hp⟩ := win
  rw [wins,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hb,hn,hd,by simp [Summary.row,dense],hl,ht⟩,dense_under _ _ _ hr hp⟩

end EH838Upper.Sparse
