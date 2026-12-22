module

public import EH26.ProbeCodec
public import EH26.Run70

/-! Total enumeration of finite expression trees for any positive label width. -/

@[expose] public section
namespace EH26.Frame.Expr70
open Sweep.Scalar.Field.Uni.R.Enum.Code Truth67
open Codec (nat rational)
variable (a : Nat)

def label : Codec (Fin (a+1)) :=
  nat.image (fun i => ⟨i%(a+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (fun i => ⟨i.val,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩)

def read : Nat → Nat → Expr (a+1)
  | 0,_ => .empty
  | fuel+1,i =>
    let p := (split i).2
    let leaf := ((label a).pair rational.lists)
    match (split i).1 with
    | 0 => .empty
    | 1 => let v := leaf.atIndex p; .common v.1 v.2
    | 2 => let v := leaf.atIndex (split p).2; .role (split p).1 v.1 v.2
    | _ => .sum (read fuel (split p).1) (read fuel (split p).2)

theorem covers (e : Expr (a+1)) : ∃ n, ∀ k ≥ n, ∃ i, read a k i = e := by
  induction e with
  | empty =>
    refine ⟨0,fun k _ => ⟨join 0 0,?_⟩⟩
    cases k <;> simp [read,split_join]
  | common j v =>
    obtain ⟨p,h⟩ := ((label a).pair rational.lists).full (j,v)
    refine ⟨1,fun k hk => ⟨join 1 p,?_⟩⟩
    cases k with
    | zero => omega
    | succ => simp only [read,split_join,h]
  | role i j v =>
    obtain ⟨p,h⟩ := ((label a).pair rational.lists).full (j,v)
    refine ⟨1,fun k hk => ⟨join 2 (join i p),?_⟩⟩
    cases k with
    | zero => omega
    | succ => simp only [read,split_join,h]
  | sum x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m+1,?_⟩
    rintro (_|k) hk
    · omega
    obtain ⟨p,hp⟩ := hn k (by omega)
    obtain ⟨q,hq⟩ := hm k (by omega)
    exact ⟨join 3 (join p q),by simp only [read,split_join,hp,hq]⟩

def expr : Codec (Expr (a+1)) where
  atIndex i := read a (split i).1 (split i).2
  full e := by
    obtain ⟨n,h⟩ := covers a e
    obtain ⟨i,g⟩ := h n (Nat.le_refl _)
    exact ⟨join n i,by simp only [split_join,g]⟩

end EH26.Frame.Expr70
