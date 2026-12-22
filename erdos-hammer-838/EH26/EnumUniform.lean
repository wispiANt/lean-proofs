module

public import EH26.EnumReplace

/-! Uniform one-sided stability for high-degree algebraic parameters,
including all rational translates and rational matrix specializations. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Tree
variable {x : R} {C : List R} {k d : Nat}

theorem rat_term {e : Env R} (h : Simple [] e) (s : Term) :
    ∃ q, s.eval (ops R) e = rat q := by
  induction s with
  | int n => exact ⟨n,rfl⟩
  | var l i j => exact (h l i j).resolve_left (by simp)
  | add a b i j =>
    obtain ⟨u,g⟩ := i; obtain ⟨v,f⟩ := j
    exact ⟨u+v,by rw [Term.eval,g,f]; exact add_rat ..⟩
  | mul a b i j =>
    obtain ⟨u,g⟩ := i; obtain ⟨v,f⟩ := j
    exact ⟨u*v,by rw [Term.eval,g,f]; exact mul_rat ..⟩

theorem rat_vec (l : List R) (h : ∀ a ∈ l, ∃ q, a = rat q) :
    ∃ v : Vec l.length, ∀ y, P.H l y = read y l.length v := by
  induction l with
  | nil => exact ⟨fun _ => 0,ev_nil⟩
  | cons a l ih =>
    obtain ⟨u,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨v,t⟩ := ih fun b k => h _ (List.mem_cons_of_mem _ k)
    refine ⟨Fin.cases u v,fun y => ?_⟩
    change rat u + y * P.H l y = read y (l.length+1) (Fin.cases u v)
    rw [t,read]; simp

theorem high_nz {s : Term} (a : Algebraic x) {e : Env R} (f : Free C)
    (h : Simple C e) (k : High x (Poly.collect (0,0) s).length)
    (m : special e s ≠ 0) : special e s x ≠ 0 := by
  intro w
  obtain ⟨b,g,z,u⟩ := rationalize a f h w m
  let l := Poly.spec (ops R) b (Poly.collect (0,0) s)
  obtain ⟨v,t⟩ := rat_vec l (by
    intro y hy; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy; exact rat_term g p)
  have q : read x l.length v = 0 := (t x).symm.trans z
  have z' := k (clear l.length v).1 (by rw [clear_len]; simp [l]) (by rw [clear_eq,q]; grind)
  apply u; apply P.ext; intro y
  change P.H l y = 0
  rw [t,show v = _ from funext (clear_zero _ _ z'),read_zero]

def size (t : Tree Bool) := ((atoms t).map (fun s => (Poly.collect (0,0) s).length)).sum

theorem high_tree {e : Env R} (f : Free C) (h : Simple C e) (a : Algebraic x)
    (t : Tree Bool) (k : High x (size t)) (u : accepts (put e (0,0) x) t) :
    P.Near false x (fun y => accepts (put e (0,0) y) t) := by
  apply (fixed_tree (e:=e) x t ?_).mono (fun _ m => m.trans u)
  intro s hs
  have l : (Poly.collect (0,0) s).length ≤ size t := by
    unfold size
    have bound (a : Nat) (b : List Nat) (h : a ∈ b) : a ≤ b.sum := by
      induction b with
      | nil => contradiction
      | cons r l ih => rw [List.sum_cons]; rcases List.mem_cons.mp h with rfl|t
                       · omega
                       · have := ih t; omega
    apply bound
    exact List.mem_map_of_mem hs
  have r : High x (Poly.collect (0,0) s).length := fun _ v => k _ (Nat.le_trans v l)
  simp only [← special_eq]
  by_cases m : special e s = 0
  · obtain ⟨y,w⟩ := P.next false x
    exact ⟨y,w,fun _ _ _ => by rw [m]; rfl⟩
  exact (P.near_unit ivt false (high_nz a f h r m)).mono (fun _ b => P.sign_eq b)

def castM (v : Matrix Rat k d) : Matrix R k d := fun i j => rat (v i j)

def context (C : List R) (z : R) (v : Matrix R k d) : Env R :=
  fun n i j => if n = 0 then base C n i j
    else if n = 1 then z else extend (ops R) v zeroEnv 0 i j

theorem simple_context (C : List R) (q : Rat) (v : Matrix Rat k d) :
    Simple C (context C (rat q) (castM v)) := by
  intro n i j
  unfold context; split
  · unfold base; split
    · cases h : C[j]? with
      | none => exact .inr ⟨0,rfl⟩
      | some y => exact .inl (List.mem_of_getElem? h)
    · exact .inr ⟨0,rfl⟩
  · split
    · exact .inr ⟨q,rfl⟩
    · simp only [extend]; split
      · split
        · exact .inr ⟨v _ _,rfl⟩
        · exact .inr ⟨0,rfl⟩
      · exact .inr ⟨0,rfl⟩

def Family (C : List R) (p : R → Matrix R k d → Prop) :=
  ∀ {A : Type} (e : A → Env R), Gives e C → ∀ u, Fn e u →
    ∀ v, Mat e v → Rel e (fun a => p (u a) (v a))

theorem uniform {p : R → Matrix R k d → Prop} (f : Free C) (g : Family C p) :
    ∃ n : Nat, ∀ x, Algebraic x → High x n → ∀ q : Rat, ∀ v : Matrix Rat k d,
      p (x + rat q) (castM v) → P.Near false (x + rat q) (fun t => p t (castM v)) := by
  let A := R × R × Matrix R k d
  let E (a : A) := put (context C a.2.1 a.2.2) (0,0) a.1
  have h : Gives E C := by
    intro y hy
    obtain ⟨j,r,v⟩ := List.mem_iff_getElem.mp hy
    exact ⟨.var 0 1 j,fun a => by
      simp [Term.eval,E,put,context,base,List.getElem?_eq_getElem r,v]⟩
  have u : Fn E (fun a => a.1 + a.2.1) := (Fn.var E 0 0 0).add (Fn.var E 1 0 0)
  have w : Mat E (fun a => a.2.2) := fun i j =>
    ⟨.var 2 i j,fun a => by simp [Term.eval,E,put,context,extend]⟩
  obtain ⟨s,b⟩ := g E h _ u _ w
  refine ⟨size (compile s),fun x a k q v z => ?_⟩
  have y (r : R) := (compile_iff library.laws _ s).trans (b (r,rat q,castM v))
  obtain ⟨t,l,m⟩ := high_tree f (simple_context C q v) a _ k ((y x).mpr z)
  change x < t at l
  refine ⟨t+rat q,show x + rat q < t+rat q by grind,fun d r g => ?_⟩
  change x + rat q < d at r
  change d < t + rat q at g
  have z := (y (d-rat q)).mp (m _ (show x < d-rat q by grind) (show d-rat q < t by grind))
  change p (d-rat q + rat q) (castM v) at z
  rwa [show d-rat q + rat q = d by grind] at z

end EH26.Sweep.Scalar.Field.Uni.R.Enum
