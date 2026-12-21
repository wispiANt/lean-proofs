module

public import BM.FrameRank
public import BM.Definable

@[expose] public section

/-! Singular pivots cause no arbitrary choices in a uniform witness.
The same sequence of polynomial operations works on every relabelling. -/
namespace BM.Pivot
open Lean.Grind EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {I F : Type} [Lean.Grind.Field F] {fs : List (Row I F)} {is js : List I}

inductive Built (fs : List (Row I F)) (is : List I) : Row I F → Prop
  | base {f} (h : f ∈ fs) : Built fs is f
  | pivot {p f i} (hp : Built fs is p) (hf : Built fs is f)
      (hi : i ∈ is) : Built fs is (kill p i f)

theorem Built.span {f : Row I F} (h : Built fs is f) : Span fs f := by
  induction h with
  | base h => exact .base h
  | pivot _ _ _ a b => exact a.kill_mem b _

theorem Built.weaken {f : Row I F} (h : Built fs is f) (k : is ⊆ js) : Built fs js f := by
  induction h with
  | base h => exact .base h
  | pivot _ _ m a b => exact .pivot a b (k m)

theorem Free.witness {i : I} (h : Free fs (i::is)) :
    ∃ f, Built fs is f ∧ (∀ j ∈ is, f j = 0) ∧ f i ≠ 0 := by
  induction is generalizing fs with
  | nil =>
    obtain ⟨f,hf,_,nz⟩ := h.2
    obtain ⟨p,hp,np⟩ := hf.nz nz
    exact ⟨_,.base hp,by simp,np⟩
  | cons j js ih =>
    have k := h.perm (List.Perm.cons i (List.perm_cons_append_cons (l₁:=js) (l₂:=[]) j (by simp)))
    obtain ⟨p,hp,np⟩ : ∃ p ∈ fs, p j ≠ 0 := by
      obtain ⟨f,hf,_,nz⟩ := h.1.2
      exact hf.nz nz
    have tail : Free fs (i::js) := by
      have a := h.perm (List.Perm.swap j i js)
      exact a.1
    obtain ⟨f,hf,z,n⟩ := ih (tail.restrict (gs:=fs) (p:=p) (fun _ m => .inr m) np k)
    have a : Built fs (j::js) f ∧ f j = 0 := by
      clear z n
      induction hf with
      | base m =>
        obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
        exact ⟨.pivot (.base hp) (.base mg) (.head _),by unfold kill; grind⟩
      | pivot _ _ m a b =>
        exact ⟨.pivot a.1 b.1 (List.mem_cons_of_mem _ m),by unfold kill; grind⟩
    exact ⟨_,a.1,List.forall_mem_cons.mpr ⟨a.2,z⟩,n⟩

variable [LT F] {X : Type} {e : X → Env F}

theorem Built.graph {f : Row I F} (h : Built fs is f) (q : X → I)
    (a : ∀ g ∈ fs, Graph e (fun x => g (q x)))
    (b : ∀ i ∈ is, ∀ g ∈ fs, Graph e (fun _ => g i)) :
    Graph e (fun x => f (q x)) := by
  induction h generalizing q with
  | base m => exact a _ m
  | @pivot p g i _ _ m u v =>
    exact ((u (fun _ => i) (b i m)).mul (v q a)).sub
      ((v (fun _ => i) (b i m)).mul (u q a))

theorem zero_same {f : X → F} (h : Graph e f) (k : Uniform e) (x y : X) :
    f x = 0 ↔ f y = 0 := by
  have q := h.preserve k x y (.equal (.var 0 0 0) (.int 0))
  simpa only [Sentence.holds,Term.eval,adj_eval,ops,Lean.Grind.Ring.intCast_zero] using q

def At (x y : I) : Bool → I := fun b => if b then x else y

theorem graph_congr {u v : X → F} (h : Graph e u) (eq : u = v) : Graph e v := eq ▸ h

theorem Built.transport {f : Row I F} (h : Built fs is f) (e : Bool → Env F)
    (r : I → I → Prop) (link : ∀ i ∈ is, ∃ j ∈ js, r i j)
    (a : ∀ i j, r i j → ∀ g ∈ fs, Graph e (fun b => g (At i j b))) :
    ∃ g, Built fs js g ∧ ∀ i j, r i j → Graph e (At (f i) (g j)) := by
  induction h with
  | base m =>
    refine ⟨_,.base m,fun i j hij => ?_⟩
    apply graph_congr (a i j hij _ m)
    funext b; cases b <;> rfl
  | @pivot p f i _ _ m u v =>
    obtain ⟨p',a',up⟩ := u
    obtain ⟨f',b',vf⟩ := v
    obtain ⟨j,mj,rij⟩ := link i m
    refine ⟨_,.pivot a' b' mj,fun s t rst => ?_⟩
    apply graph_congr (((up i j rij).mul (vf s t rst)).sub
      ((vf i j rij).mul (up s t rst)))
    funext b; cases b <;> rfl

theorem Free.transport (h : Free fs is) (e : Bool → Env F) (k : Uniform e)
    (len : is.length = js.length)
    (a : ∀ i j (l : Nat), is[l]? = some i → js[l]? = some j →
        ∀ g ∈ fs, Graph e (fun b => g (At i j b))) :
    Free fs js := by
  induction is generalizing js with
  | nil => rw [List.length_eq_zero_iff.mp len.symm]; trivial
  | cons i xs ih =>
    cases js with
    | nil => simp at len
    | cons j ys =>
      have le : xs.length = ys.length := by simpa using len
      obtain ⟨f,hf,z,n⟩ := h.witness
      let rel := fun s t => ∃ l : Nat, (i::xs)[l]? = some s ∧ (j::ys)[l]? = some t
      have link : ∀ s ∈ xs, ∃ t ∈ ys, rel s t := by
        intro s ms
        obtain ⟨l,b,rfl⟩ := List.getElem_of_mem ms
        exact ⟨ys[l]'(by omega),List.getElem_mem _,l+1,by simp [b],by simp [show l < ys.length by omega]⟩
      obtain ⟨g,hg,pg⟩ := hf.transport e rel link (fun s t ⟨l,u,v⟩ => a s t l u v)
      refine ⟨ih h.1 le (fun s t l => a s t (l+1)),g,hg.span,?_,?_⟩
      · intro t m
        obtain ⟨l,b,rfl⟩ := List.getElem_of_mem m
        have bl : l < xs.length := by omega
        exact (zero_same (pg xs[l] ys[l] ⟨l+1,by simp [bl],by simp [b]⟩) k true false).mp (z _ (List.getElem_mem _))
      · exact mt (zero_same (pg i j ⟨0,rfl,rfl⟩) k true false).mpr n

end BM.Pivot
