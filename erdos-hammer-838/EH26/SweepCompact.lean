module

public import EH26.SweepTrim
public import EH26.SweepWord

/-! Executable alternative to the raw tower bounds. Trim after every
projection, and decide by reachability on the actual input alphabet. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes
variable {X A : Type}

namespace Small

def tight (d : Small X) (alphabet : List X) := @DFA.trim _ d.m d.eq alphabet

theorem tight_accepts (d : Small X) (alphabet : List X) (xs : List X)
    (h : Over (fun x => x ∈ alphabet) xs) :
    (d.tight alphabet).m.accepts xs = d.m.accepts xs :=
  @DFA.trim_accepts _ d.m d.eq alphabet xs h

end Small

namespace Formula

def extended (alphabet : List (Letter A)) := product alphabet DFA.bits.list

def next (v : Nat) (alphabet : List (Letter A)) := (extended alphabet).map (replace v)

theorem ext_mem (alphabet : List (Letter A)) (f : Nat → Letter A) (n : Nat)
    (h : Over (fun x => x ∈ alphabet) ((List.range n).map f)) (b : Nat → Bool) :
    Over (fun x => x ∈ extended alphabet) ((List.range n).map fun i => (f i,b i)) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact prod_mem (h _ (List.mem_map_of_mem hi)) (DFA.bits.all _)

theorem next_mem (v : Nat) (alphabet : List (Letter A)) {xs : List (Letter A × Bool)}
    (h : Over (fun x => x ∈ extended alphabet) xs) :
    Over (fun x => x ∈ next v alphabet) (xs.map (replace v)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (h _ hy)

def body (v : Nat) (d : Small (Letter A)) :=
  (Small.singleton (Prod.snd (α := Letter A) (β := Bool))).combine
    (d.relabel (replace v)) (· && ·)

def quantify (v : Nat) (alphabet : List (Letter A)) (d : Small (Letter A)) :=
  ((body v d).tight (extended alphabet)).project alphabet

theorem quantify_eq (v : Nat) (alphabet : List (Letter A)) (d : Small (Letter A))
    (e : DFA (Letter A))
    (h : ∀ (n : Nat) (f : Nat → Letter A),
      Over (fun x => x ∈ next v alphabet) ((List.range n).map f) →
      d.m.accepts ((List.range n).map f) = e.accepts ((List.range n).map f))
    (n : Nat) (f : Nat → Letter A)
    (mem : Over (fun x => x ∈ alphabet) ((List.range n).map f)) :
    (quantify v alphabet d).m.accepts ((List.range n).map f) =
      (existsAt v e).accepts ((List.range n).map f) := by
  rw [quantify,Small.project_accepts _ _ _ mem,existsAt]
  apply Bool.eq_iff_iff.mpr
  rw [DFA.project_range,DFA.project_range]
  apply exists_congr
  intro b
  have hb := ext_mem alphabet f n mem b
  rw [Small.tight_accepts _ _ _ hb]
  change ((DFA.singleton Prod.snd).combine (d.m.relabel (replace v)) (· && ·)).accepts _ =
    true ↔ _
  have hm := next_mem v alphabet hb
  rw [List.map_map] at hm
  simp only [DFA.combine_accepts,DFA.relabel_accepts,List.map_map,h n _ hm]

variable [DecidableEq A]

def compact : Formula A → List (Letter A) → Small (Letter A)
  | color v a, _ => Small.hit fun x => x.2 v && decide (x.1 = a)
  | eq v w, _ => Small.hit fun x => x.2 v && x.2 w
  | lt v w, _ => (Small.avoid (fun x => x.2 v) (fun x => x.2 w)).neg
  | neg p, alphabet => (p.compact alphabet).neg
  | both p q, alphabet => ((p.compact alphabet).combine (q.compact alphabet) (· && ·)).tight alphabet
  | bind v p, alphabet => quantify v alphabet (p.compact (next v alphabet))

theorem compact_eq (p : Formula A) (alphabet : List (Letter A)) (n : Nat) (f : Nat → Letter A)
    (mem : Over (fun x => x ∈ alphabet) ((List.range n).map f)) :
    (p.compact alphabet).m.accepts ((List.range n).map f) =
      p.compile.accepts ((List.range n).map f) := by
  induction p generalizing alphabet f n with
  | color | eq | lt => rfl
  | neg p ih => exact congrArg (!·) (ih alphabet n f mem)
  | both p q ip iq =>
    rw [compact,Small.tight_accepts _ _ _ mem,compile]
    simp only [Small.combine,DFA.combine_accepts,ip _ _ _ mem,iq _ _ _ mem]
  | bind v p ih => exact quantify_eq _ _ _ _ (ih _) _ _ mem

def plain (x : A) : Letter A := (x,fun _ => false)

def small (p : Formula A) (alphabet : Enum A) :=
  (p.compact (alphabet.list.map plain)).relabel plain

def decideAll (p : Formula A) (alphabet : Enum A) :=
  let d := p.small alphabet
  @DFA.allPositive _ d.m d.eq alphabet.list

theorem decideAll_iff (p : Formula A) (alphabet : Enum A) :
    p.decideAll alphabet = true ↔
      ∀ n, 0 < n → ∀ c : Nat → A, holds n c (fun _ => n) p := by
  rw [← valid_iff,valid,DFA.universal_iff _ _ alphabet.all]
  rw [decideAll]
  let d := p.small alphabet
  rw [@DFA.allPositive_iff _ d.m d.eq _ alphabet.all]
  refine forall_congr' fun xs => forall_congr' fun hp => ?_
  cases xs with
  | nil => simp at hp
  | cons a xs =>
    let ys := a::xs
    let c := fun i : Nat => ys[i]?.getD a
    have e : (List.range ys.length).map c = ys := by
      apply List.ext_getElem
      · simp
      intro i hi hj
      simp [c,List.getElem?_eq_getElem hj]
    have mem : Over (fun x => x ∈ alphabet.list.map plain)
        ((List.range ys.length).map (plain ∘ c)) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (alphabet.all (c i))
    have agree := compact_eq p _ _ _ mem
    rw [← List.map_map,e] at agree
    change ((p.compact _).m.relabel plain).accepts ys = true ↔
      (p.compile.relabel plain).accepts ys = true
    rw [DFA.relabel_accepts,DFA.relabel_accepts,agree]

end Formula
end EH26.Sweep
