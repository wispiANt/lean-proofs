module

public import EH26.FrameRows

/-! Extend values from integer rows to columns. A list of k unknown entries
of a divisible group without torsion solves any family of row equations
whose integer relations all hold among the prescribed values. -/

@[expose] public section
namespace EH26.Frame.Free80
open Std Lean.Grind Linear

section dot
variable {G : Type} [IntModule G]

theorem dot_append (p : Row) (xs ys : List G) :
    dot p (xs ++ ys) = dot p xs + dot (p.drop xs.length) ys := by
  induction xs generalizing p with
  | nil => rw [List.nil_append,empty,AddCommMonoid.zero_add]; rfl
  | cons x xs ih =>
    cases p with
    | nil => simp only [List.drop_nil]; exact (AddCommMonoid.zero_add _).symm
    | cons m p =>
      rw [List.cons_append,dot,ih,dot,List.length_cons,List.drop_succ_cons]
      exact (AddCommMonoid.add_assoc _ _ _).symm

def coef (p : Row) (j : Nat) : Int := p[j]?.getD 0

theorem dot_cons (p : Row) (x : G) (xs : List G) :
    dot p (x::xs) = coef p 0 • x + dot p.tail xs := by
  cases p with
  | nil => simp only [coef,List.tail_nil,dot]; simp [IntModule.zero_zsmul,AddCommMonoid.zero_add]
  | cons m p => rfl

theorem coef_tail (p : Row) (j : Nat) : coef p.tail j = coef p (j+1) := by
  cases p <;> simp [coef]

/-- A weighted sum. -/
def tot : List (Int × G) → G
  | [] => 0
  | t::ts => t.1 • t.2 + tot ts

theorem tot_append (ss ts : List (Int × G)) : tot (ss ++ ts) = tot ss + tot ts := by
  induction ss with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons s ss ih => rw [List.cons_append,tot,tot,ih,AddCommMonoid.add_assoc]

variable {X : Type}

theorem tot_add (ts : List X) (m : X → Int) (f g : X → G) :
    tot (ts.map fun t => (m t,f t + g t)) =
      tot (ts.map fun t => (m t,f t)) + tot (ts.map fun t => (m t,g t)) := by
  induction ts with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons t ts ih =>
    simp only [List.map_cons,tot,ih,IntModule.zsmul_add]
    grind

theorem tot_mul (ts : List X) (n : Int) (m : X → Int) (f : X → G) :
    tot (ts.map fun t => (n * m t,f t)) = n • tot (ts.map fun t => (m t,f t)) := by
  induction ts with
  | nil => exact (IntModule.zsmul_zero _).symm
  | cons t ts ih => simp only [List.map_cons,tot,ih,IntModule.zsmul_add,IntModule.mul_zsmul]

/-- The total coefficient of a column. -/
def mix (ts : List (Int × Row × G)) (j : Nat) : Int := (ts.map fun t => t.1 * coef t.2.1 j).sum

def summed (ts : List (Int × Row × G)) : G := tot (ts.map fun t => (t.1,t.2.2))

omit [IntModule G] in
theorem mix_append (ss ts : List (Int × Row × G)) (j : Nat) :
    mix (ss ++ ts) j = mix ss j + mix ts j := by
  induction ss with
  | nil => simp [mix]
  | cons s ss ih =>
    simp only [mix,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    rw [ih,Int.add_assoc]

omit [IntModule G] in
theorem mix_scale (n : Int) (ts : List (Int × Row × G)) (j : Nat) :
    mix (ts.map fun t => (n * t.1,t.2)) j = n * mix ts j := by
  induction ts with
  | nil => simp [mix]
  | cons t ts ih =>
    simp only [mix,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.mul_add,Int.mul_assoc]

theorem summed_scale (n : Int) (ts : List (Int × Row × G)) :
    summed (ts.map fun t => (n * t.1,t.2)) = n • summed ts := by
  simpa only [summed,List.map_map,Function.comp_def] using tot_mul ts n (·.1) (·.2.2)

/-- A relation among rows is a relation among their values on any list. -/
theorem relation (ts : List (Int × Row)) (xs : List G)
    (zero : ∀ j < xs.length, (ts.map fun t => t.1 * coef t.2 j).sum = 0) :
    tot (ts.map fun t => (t.1,dot t.2 xs)) = 0 := by
  induction xs generalizing ts with
  | nil =>
    clear zero
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,tot,ih,empty,IntModule.zsmul_zero,AddCommMonoid.add_zero]
  | cons x xs ih =>
    have rest := ih (ts.map fun t => (t.1,t.2.tail)) (by
      intro j hj
      simpa only [List.map_map,Function.comp_def,coef_tail] using
        zero (j+1) (by simpa using hj))
    have head : tot (ts.map fun t => (t.1,coef t.2 0 • x)) =
        (ts.map fun t => t.1 * coef t.2 0).sum • x := by
      clear zero rest
      induction ts with
      | nil => exact (IntModule.zero_zsmul _).symm
      | cons t ts ih =>
        simp only [List.map_cons,tot,ih,List.sum_cons,IntModule.add_zsmul,IntModule.mul_zsmul]
    simp only [List.map_map,Function.comp_def] at rest
    simp only [dot_cons]
    rw [tot_add ts (·.1),head,rest,zero 0 (by simp),IntModule.zero_zsmul,AddCommMonoid.add_zero]
end dot

/-- No torsion. Ordered groups have none. -/
def Free (G : Type) [IntModule G] : Prop := ∀ (n : Int) (x : G), n ≠ 0 → n • x = 0 → x = 0

theorem free_ordered {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] : Free G := by
  have pos (n : Nat) (x : G) (h : (n+1) • x = 0) : x = 0 := by
    have z : (n+1) • (0:G) = 0 := NatModule.nsmul_zero _
    rcases LinearOrder.trichotomy x 0 with lt | eq | gt
    · have := (scale_lt n).mpr lt
      rw [h,z] at this
      exact False.elim (Preorder.lt_irrefl _ this)
    · exact eq
    have := (scale_lt n).mpr gt
    rw [h,z] at this
    exact False.elim (Preorder.lt_irrefl _ this)
  intro n x nz h
  match n with
  | 0 => exact False.elim (nz rfl)
  | (n+1 : Nat) =>
    rw [IntModule.zsmul_natCast_eq_nsmul] at h
    exact pos n x h
  | -(n+1 : Nat) =>
    rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul] at h
    exact pos n x (by grind)

variable {G : Type} [IntModule G]

theorem divide (div : Divisible G) (n : Int) (nz : n ≠ 0) (x : G) : ∃ y, n • y = x := by
  match n with
  | 0 => exact False.elim (nz rfl)
  | (n+1 : Nat) =>
    obtain ⟨y,h⟩ := div n x
    exact ⟨y,by rw [IntModule.zsmul_natCast_eq_nsmul]; exact h⟩
  | -(n+1 : Nat) =>
    obtain ⟨y,h⟩ := div n (-x)
    refine ⟨y,?_⟩
    rw [IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul,h]
    exact AddCommGroup.neg_neg x

/-- Remove the first unknown from a family of equations. -/
theorem lifted (P : Row → G → Prop) (y : G) (ts : List (Int × Row × G))
    (all : ∀ t ∈ ts, ∃ r h, P r h ∧ t.2.1 = r.tail ∧ t.2.2 = h - coef r 0 • y) :
    ∃ us : List (Int × Row × G), (∀ u ∈ us, P u.2.1 u.2.2) ∧
      (∀ j, mix ts j = mix us (j+1)) ∧ summed ts = summed us - mix us 0 • y := by
  induction ts with
  | nil =>
    refine ⟨[],by simp,fun _ => rfl,?_⟩
    simp only [summed,mix,List.map_nil,tot,List.sum_nil,IntModule.zero_zsmul]
    grind
  | cons t ts ih =>
    obtain ⟨us,ok,rows,val⟩ := ih fun u hu => all u (List.mem_cons_of_mem _ hu)
    obtain ⟨r,h,p,er,eh⟩ := all t List.mem_cons_self
    refine ⟨(t.1,r,h)::us,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact p
      exact ok u hu
    · intro j
      have := rows j
      simp only [mix,List.map_cons,List.sum_cons] at this ⊢
      rw [this,er,coef_tail]
    · simp only [summed,mix,List.map_cons,List.sum_cons,tot] at val ⊢
      rw [val,eh,IntModule.add_zsmul,IntModule.mul_zsmul]
      have e : t.1 • (h - coef r 0 • y) = t.1 • h - t.1 • coef r 0 • y := by
        rw [AddCommGroup.sub_eq_add_neg,IntModule.zsmul_add,IntModule.zsmul_neg,
          ← AddCommGroup.sub_eq_add_neg]
      rw [e]
      grind

/-- **Extension of values.** The equations `dot r V = h` for all prescribed
pairs have a common solution with k entries as soon as every integer
relation among the rows is a relation among the values. -/
theorem solve (div : Divisible G) (free : Free G) (k : Nat) (P : Row → G → Prop)
    (ok : ∀ ts : List (Int × Row × G), (∀ t ∈ ts, P t.2.1 t.2.2) →
      (∀ j < k, mix ts j = 0) → summed ts = 0) :
    ∃ V : List G, V.length = k ∧ ∀ r h, P r h → dot r V = h := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨[],rfl,fun r h p => ?_⟩
    have := ok [(1,r,h)] (by simpa using p) (by simp)
    simp only [summed,List.map_cons,List.map_nil,tot,IntModule.one_zsmul,
      AddCommMonoid.add_zero] at this
    rw [this,empty]
  | succ k ih =>
    have first : ∃ y : G, ∀ ts : List (Int × Row × G), (∀ t ∈ ts, P t.2.1 t.2.2) →
        (∀ j < k, mix ts (j+1) = 0) → summed ts = mix ts 0 • y := by
      by_cases ex : ∃ ts : List (Int × Row × G), (∀ t ∈ ts, P t.2.1 t.2.2) ∧
          (∀ j < k, mix ts (j+1) = 0) ∧ mix ts 0 ≠ 0
      · obtain ⟨us,hu,zu,nz⟩ := ex
        obtain ⟨y,hy⟩ := divide div _ nz (summed us)
        refine ⟨y,fun ts ht zt => ?_⟩
        have both := ok (ts.map (fun t => (mix us 0 * t.1,t.2)) ++
            us.map fun t => (-mix ts 0 * t.1,t.2)) (by
          intro t mem
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem; exact ht u m
          obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem; exact hu u m) (by
          intro j hj
          rw [mix_append,mix_scale,mix_scale]
          cases j with
          | zero => rw [Int.neg_mul,Int.mul_comm (mix ts 0)]; omega
          | succ j => rw [zt j (by omega),zu j (by omega)]; simp)
        have split : summed (ts.map (fun t => (mix us 0 * t.1,t.2)) ++
            us.map fun t => (-mix ts 0 * t.1,t.2)) =
            mix us 0 • summed ts + (-mix ts 0) • summed us := by
          rw [← summed_scale,← summed_scale]
          simp only [summed,List.map_append,tot_append]
        rw [split,← hy] at both
        have cancel : mix us 0 • (summed ts - mix ts 0 • y) = 0 := by
          rw [AddCommGroup.sub_eq_add_neg,IntModule.zsmul_add,IntModule.zsmul_neg,
            ← IntModule.mul_zsmul,Int.mul_comm,IntModule.mul_zsmul]
          rw [IntModule.neg_zsmul] at both
          exact both
        have := free _ _ nz cancel
        grind
      · refine ⟨0,fun ts ht zt => ?_⟩
        have z : mix ts 0 = 0 := Classical.byContradiction fun nz => ex ⟨ts,ht,zt,nz⟩
        rw [z,IntModule.zero_zsmul]
        refine ok ts ht fun j hj => ?_
        cases j with
        | zero => exact z
        | succ j => exact zt j (by omega)
    obtain ⟨y,hy⟩ := first
    obtain ⟨V,len,all⟩ := ih (fun r' h' => ∃ r h, P r h ∧ r' = r.tail ∧ h' = h - coef r 0 • y) (by
      intro ts ht zt
      obtain ⟨us,hu,rows,val⟩ := lifted P y ts ht
      rw [val,hy us hu fun j hj => (rows j).symm.trans (zt j hj)]
      grind)
    refine ⟨y::V,by rw [List.length_cons,len],fun r h p => ?_⟩
    rw [dot_cons,all _ _ ⟨r,h,p,rfl,rfl⟩]
    grind

end EH26.Frame.Free80
