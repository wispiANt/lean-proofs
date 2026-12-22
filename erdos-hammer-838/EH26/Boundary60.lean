module

public import EH26.Direct59
public import EH26.Group58
public import EH26.Physical58
public import EH26.Pivot58Symbols
public import EH26.Search58
public import EH26.Terminal57Fixed

/-! Rational reconstruction at a pass boundary. A full report
determines the signs and joint type of all reconstructed field marks,
including dependencies between marks from different subwords. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Boundary60
open Std Lean.Grind Trajectory Cert50 Linear
variable {G H C : Type} [IntModule G] [IntModule H]
  {X u : List G} {Y v : List H}

def Ratio (X : List G) (Y : List H) (a : G) (b : H) :=
  ∃ n : Nat, 0 < n ∧ ∃ p : Row, dot p X = n • a ∧ dot p Y = n • b

theorem Ratio.add {a c : G} {b d : H} (h : Ratio X Y a b) (k : Ratio X Y c d) :
    Ratio X Y (a+c) (b+d) := by
  obtain ⟨n,hn,p,hp,ep⟩ := h
  obtain ⟨m,hm,q,hq,eq⟩ := k
  refine ⟨n*m,Nat.mul_pos hn hm,sum (times m p) (times n q),?_,?_⟩ <;>
    simp only [dot_sum,dot_times,hp,ep,hq,eq,IntModule.zsmul_natCast_eq_nsmul,
      ← NatModule.mul_nsmul,Nat.mul_comm m n,NatModule.nsmul_add]

theorem Ratio.scale {a : G} {b : H} (h : Ratio X Y a b) (i : Int) :
    Ratio X Y (i • a) (i • b) := by
  obtain ⟨n,hn,p,hp,ep⟩ := h
  refine ⟨n,hn,times i p,?_,?_⟩ <;>
    simp only [dot_times,hp,ep,← IntModule.zsmul_natCast_eq_nsmul,
      ← IntModule.mul_zsmul,Int.mul_comm i]

def Rational (X : List G) (Y : List H) (u : List G) (v : List H) :=
  u.length = v.length ∧ ∀ p, Ratio X Y (dot p u) (dot p v)

theorem rational (h : Project X Y u v) : Rational X Y u v := by
  refine ⟨h.1,fun p => ?_⟩
  obtain ⟨q,a,b⟩ := h.2 p
  exact ⟨1,by decide,q,by rw [a,NatModule.one_nsmul],by rw [b,NatModule.one_nsmul]⟩

theorem nil : Rational X Y [] [] :=
  rational ⟨rfl,fun p => ⟨[],(empty p).symm,(empty p).symm⟩⟩

theorem Rational.append {u' : List G} {v' : List H} (h : Rational X Y u v)
    (k : Rational X Y u' v') : Rational X Y (u ++ u') (v ++ v') := by
  refine ⟨by simp [h.1,k.1],fun p => ?_⟩
  rw [append_dot,append_dot,h.1]
  exact (h.2 _).add (k.2 _)

theorem Rational.cons {a : G} {b : H} (h : Rational X Y u v) (k : Ratio X Y a b) :
    Rational X Y (a::u) (b::v) := by
  refine ⟨by simp [h.1],fun p => ?_⟩
  cases p with
  | nil => exact h.2 []
  | cons i p => exact (k.scale i).add (h.2 p)

theorem Rational.same [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
    [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
    (h : Rational X Y u v) (e : cone X = cone Y) : cone u = cone v := by
  funext p
  obtain ⟨n,hn,q,a,b⟩ := h.2 p
  cases n with
  | zero => contradiction
  | succ n =>
    have z := comparison e q []
    rw [a,b,show dot [] X = 0 by rfl,show dot [] Y = 0 by rfl,
        ← NatModule.nsmul_zero (n+1) (M:=G),← NatModule.nsmul_zero (n+1) (M:=H),
        scale_lt,scale_lt] at z
    exact propext z

def Match (X : List G) (Y : List H) (a : Marks G) (b : Marks H) :=
  a.map Prod.fst = b.map Prod.fst ∧ Rational X Y (nonzero a) (nonzero b)

theorem fill (d : Divisible G) (e : Divisible H) (pr : Project X Y u v)
    (rows : List (EH26.Sweep.Scalar.Field.Sign × Threshold)) :
    Match X Y (rows.map fun a => (a.1,root d u a.2))
      (rows.map fun a => (a.1,root e v a.2)) := by
  refine ⟨by simp [Function.comp_def],?_⟩
  induction rows with
  | nil => exact nil
  | cons a rows ih =>
    by_cases h : a.1 = .zero
    · simpa only [List.map_cons,Cert50.nonzero,List.filterMap_cons,h,if_true] using ih
    obtain ⟨p,hp,ep⟩ := pr.2 a.2.2
    have k : Ratio X Y (root d u a.2) (root e v a.2) :=
      ⟨a.2.1+1,by omega,p,by rw [hp,root_eq],by rw [ep,root_eq]⟩
    simpa only [List.map_cons,Cert50.nonzero,List.filterMap_cons,if_neg h] using ih.cons k

theorem collect (xs : List C) (f : C → Marks G) (g : C → Marks H)
    (atEach : ∀ x ∈ xs, Match X Y (f x) (g x)) :
    Match X Y (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact ⟨rfl,nil⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := atEach x (.head _)
    obtain ⟨c,d⟩ := ih (fun y hy => atEach y (.tail _ hy))
    refine ⟨by rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,a,c],?_⟩
    simp only [List.flatMap_cons,Cert50.nonzero,List.filterMap_append]
    exact b.append d

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]

def Agree (a : Marks G) (b : Marks H) :=
  a.map Prod.fst = b.map Prod.fst ∧ cone (Cert50.nonzero a) = cone (Cert50.nonzero b)

theorem reconstruct (r : Recipe C) (d : Divisible G) (e : Divisible H)
    (c : Index → C) (xs : List Index) (a : Entries G) (b : Entries H)
    (ms : Marks G) (ns : Marks H)
    (same : (Value55.template c xs a ms).report = (Value55.template c xs b ns).report) :
    Agree (r.back d (Value55.template c xs a ms)).tests
      (r.back e (Value55.template c xs b ns)).tests := by
  simp only [Value55.template,Slate.report,List.map_map,Function.comp_def,List.flatMap_map,
    Report.mk.injEq,List.cons.injEq,true_and] at same
  obtain ⟨sig,⟨lc,ls⟩,lin⟩ := same
  have lt : (Cert50.nonzero ms).length = (Cert50.nonzero ns).length := by
    rw [← Word53.count_ok,← Word53.count_ok,sig]
  have lsite (i : Index) (hi : i ∈ xs) : (a.site i).length = (b.site i).length :=
    List.map_inj_left.mp ls i hi
  have len : (xs.flatMap a.site).length = (xs.flatMap b.site).length := by
    simp only [List.length_flatMap,ls]
  let L := Cert50.nonzero ms ++ a.common ++ xs.flatMap a.site
  let R := Cert50.nonzero ns ++ b.common ++ xs.flatMap b.site
  have first : (Cert50.nonzero ms ++ a.common).length =
      (Cert50.nonzero ns ++ b.common).length := by simp [lc,lt]
  have common : Project L R a.common b.common :=
    (Project.head first).trans (Project.tail lt lc)
  have sites : Project L R (xs.flatMap a.site) (xs.flatMap b.site) := Project.tail first len
  have k (us : List Index) (hu : us ∈ parts xs) :
      Project L R (a.common ++ us.flatMap a.site) (b.common ++ us.flatMap b.site) :=
    common.append (Project.collect us _ _ fun i hi =>
      Project.pick xs _ _ lsite sites i ((parts_mem.mp hu).subset hi))
  have mk := collect (X:=L) (Y:=R) (parts xs)
    (fun us => (r.table (us.map c)).map fun t => (t.1,root d (a.common ++ us.flatMap a.site) t.2))
    (fun us => (r.table (us.map c)).map fun t => (t.1,root e (b.common ++ us.flatMap b.site) t.2))
    (fun us hu => fill d e (k us hu) _)
  simp only [Recipe.back,Value55.template,parts_map,List.flatMap_map,Recipe.fill,
    List.map_map,Function.comp_def]
  exact ⟨mk.1,mk.2.same lin⟩

end EH26.Frame.Boundary60
