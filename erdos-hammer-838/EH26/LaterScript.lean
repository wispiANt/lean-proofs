module

public import EH26.LaterPosterior

/-! Synchronize up to the ordinary question at a chosen instant.
All subsequent tests may differ. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

open Cells.Scale (dyad pos)
variable {n : Nat} {P : X → Prop} {u : X → Nat} {A B : Script X}
    {ls js rs : List Nat} {i : Nat}

theorem walk (h : Interlock A B u js)
    (p : Paid A.xs P (B.pre B.times) u n)
    (a : A.times = ls++js++i::rs) (b : B.times = ls++js++i::rs)
    (f : Refines A.xs (A.pre ls) (B.pre ls))
    (stop : ∀ x ∈ A.xs, P x → ∀ y ∈ A.xs, P y → B.key i y = B.key i x → x = y) :
    At (dyad n) P A.xs (A.pre ls) (B.pre ls) (A.run (js++i::rs)) (B.run (js++i::rs)) := by
  have d := Rat.le_of_lt (pos n)
  induction js generalizing ls with
  | nil =>
    rw [List.append_nil] at a b
    have g := inlet A B a b h.population (h.refine i)
    rw [List.nil_append,Script.run,List.flatMap_cons,Script.run,List.flatMap_cons,
      Script.step,Script.step,List.append_assoc,List.append_assoc]
    apply enter d f (plain _ _ _) (plain _ _ _) g
    apply done g
    intro x hx px y hy py e
    exact stop x hx px y hy py
      ((B.inlet b (h.population.symm ▸ hx) (h.population.symm ▸ hy)).mp e)
  | cons j js ih =>
    have ca : A.times = ls++j::(js++i::rs) := by simp [a]
    have cb : B.times = ls++j::(js++i::rs) := by simp [b]
    have g := inlet A B ca cb h.population (h.refine j)
    have sa : A.pre (ls++[j]) = (A.pre ls ++ A.ask j) ++ A.split j := by
      rw [Script.pre_append]; simp [Script.run,Script.step]
    have sb : B.pre (ls++[j]) = (B.pre ls ++ B.ask j) ++ A.split j := by
      rw [Script.pre_append]; simp [Script.run,Script.step,h.splits]
    have h' : Interlock A B u js := { h with
      recover := fun _ m => h.recover _ (List.mem_cons_of_mem _ m) }
    have v := ih h' (ls:=ls++[j]) (by simp [a]) (by simp [b])
      (by rw [sa,sb]; exact extend g _)
    rw [sa,sb] at v
    have front (D : Script X) : D.run (j::js ++ i::rs) =
        D.ask j ++ (D.split j ++ D.run (js++i::rs)) := by
      rw [List.cons_append,Script.run,List.flatMap_cons,Script.step,List.append_assoc]
      rfl
    rw [front,front,h.splits]
    apply enter d f (plain _ _ _) (plain _ _ _) g
    apply grow d g (plain _ _ _) _ v
    intro l r split x hx ok
    change A.split j = _ at split
    have eq : B.pre B.times = ((B.pre ls ++ B.ask j) ++ l) ++ (r ++ B.run (js++i::rs)) := by
      rw [cb,Script.pre_append]
      simp [Script.run,Script.step,h.splits,split]
    rw [eq] at p
    apply price p _ x hx ok
    intro z hz y hy e word
    obtain ⟨key,same⟩ := (agree_append ..).mp e
    have m := (B.inlet cb (h.population.symm ▸ hz) (h.population.symm ▸ hy)).mp key
    exact (agree_append ..).mpr ⟨(A.inlet ca hz hy).mpr
      (h.recover j List.mem_cons_self _ hz _ hy m word),same⟩

theorem script (h : Interlock A B u js) (p : Paid A.xs P (B.pre B.times) u n)
    (a : A.times = js++i::rs) (b : B.times = js++i::rs) (x : X) (hx : x ∈ A.xs)
    (stop : ∀ x ∈ A.xs, P x → ∀ y ∈ A.xs, P y → B.key i y = B.key i x → x = y) :
    Bound (dyad n) P A.xs A.xs (A.pre A.times) (B.pre B.times) := by
  let gate (D : Script X) := tests D.xs false D.gate
  have e (D : Script X) : D.pre [] = gate D := by simp [gate,Script.pre,Script.run]
  have f : Refines A.xs (gate A) (gate B) := by
    intro z hz y hy eq
    exact (reads _ _ _ (h.population.symm ▸ hz) (h.population.symm ▸ hy)).mpr
      (h.gate _ hz _ hy ((reads _ _ _ hz hy).mp eq))
  have v := walk h p (ls:=[]) (rs:=rs) (i:=i) (by simp [a]) (by simp [b]) (by rw [e,e]; exact f) stop
  rw [e,e] at v
  have g : At (dyad n) P A.xs [] [] (gate A ++ A.run (js++i::rs))
      (gate B ++ B.run (js++i::rs)) :=
    enter (Rat.le_of_lt (pos _)) (fun _ _ _ _ t => t) (plain _ _ _) (plain _ _ _) f v
  have w := g x hx
  rw [show pool [] A.xs x = A.xs from List.filter_eq_self.mpr (fun _ _ => rfl)] at w
  rw [a,b]
  exact w

end EH26.Later
