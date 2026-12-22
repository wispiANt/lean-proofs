module

public import EH26.Vector51

/-! Interpret field sentences and total endpoints in a varying environment. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Trajectory Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K} {E : X → Env K}
  {G : Y → Env K} {p q : X → Prop} {f g : X → K}

theorem evalFn (t : Term) (e : X → Env K) (h : ∀ d i j, Fn A E (fun x => e x d i j)) :
    Fn A E (fun x => t.eval (ops K) (e x)) := by
  induction t with
  | var d i j => exact h d i j
  | int z => exact Fn.int z
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem extended {k d : Nat} (e : X → Env K) (w : X → Matrix K k d)
    (h : ∀ l i j, Fn A E (fun x => e x l i j))
    (hw : ∀ i j, Fn A E (fun x => w x i j)) (l i j : Nat) :
    Fn A E (fun x => extend (ops K) (w x) (e x) l i j) := by
  cases l with
  | succ l => exact h l i j
  | zero =>
    by_cases a : i < k
    · by_cases b : j < d
      · simp only [extend,dif_pos a,dif_pos b]; exact hw _ _
      simp only [extend,dif_pos a,dif_neg b]; exact Fn.int 0
    simp only [extend,dif_neg a]; exact Fn.int 0

theorem pureDef (t : Sentence) (e : X → Env K) (h : ∀ d i j, Fn A E (fun x => e x d i j)) :
    Def A E (fun x => t.holds (ops K) (e x)) := by
  induction t generalizing X with
  | truth b =>
    exact atom (.pure (.truth b)) (fun _ => 0) (fun _ => Iff.rfl)
  | equal a b => exact (evalFn a e h).eq (evalFn b e h)
  | less a b => exact (evalFn a e h).lt (evalFn b e h)
  | neg _ ih => exact (ih e h).neg
  | both _ _ a b => exact (a e h).both (b e h)
  | ex k d t ih =>
    let xs := (List.finRange k).flatMap (fun i => (List.finRange d).map (fun j => (i,j)))
    have full : ∀ i, i ∈ xs := by simp [xs,List.finRange]
    let R := fun (x : X) (w : Fin k × Fin d → K) =>
      t.holds (ops K) (extend (ops K) (fun i j => w (i,j)) (e x))
    refine Def.congr (arrayEx xs full (p:=R) ?_) ?_
    · intro Y G g r read w hw
      exact ih (fun y => extend (ops K) (fun i j => w y (i,j)) (e (g y)))
        (extended (fun y => e (g y)) (fun y i j => w y (i,j))
          (fun l i j => (h l i j).reindex g r read) (fun i j => hw (i,j)))
    intro x
    exact ⟨fun ⟨w,m⟩ => ⟨fun i j => w (i,j),m⟩,fun ⟨w,m⟩ => ⟨fun j => w j.1 j.2,m⟩⟩

theorem Fn.endpoint (t : Sentence) (e : X → Env K) (h : ∀ d i j, Fn A E (fun x => e x d i j)) :
    Fn A E (fun x => Fiber.endpoint t (e x)) := by
  exact (pureDef (Fiber.graph t) (fun x : X × K => Fiber.push x.2 (e x.1))
    (extended (E:=push E) (fun x => e x.1) (fun x (_ _ : Fin 1) => x.2)
      (fun d i j => (h d i j).up) (fun _ _ => Fn.top))).congr
        (fun x => Fiber.graph_ok t (e x.1) x.2)

end EH26.Frame.Local51
