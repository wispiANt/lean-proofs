module

public import EH26.EnumLogic

/-! Definable points and minimal lists of real parameters. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {A : Type} {e : A → Env R} {u : A → R} {C D : List R}
variable {x : R} {k d : Nat} {m : Matrix R k d}
def Def (C : List R) (x : R) :=
  ∀ {A : Type} (e : A → Env R), Gives e C → ∀ u, Fn e u → Rel e (fun a => u a = x)

def Defines (C : List R) (m : Matrix R k d) :=
  ∀ {A : Type} (e : A → Env R), Gives e C → ∀ v, Mat e v → Rel e (fun a => v a = m)

def Free (C : List R) :=
  ∀ (l : List R) (t : R) (r : List R), C = l ++ t::r → ¬Def (l++r) t

theorem Free.tail {t : R} (h : Free (t::C)) : Free C := by
  rintro l x r rfl u
  exact h (t::l) x r rfl fun e c => u e (fun _ k => c _ (List.mem_cons_of_mem _ k))

theorem Free.head {t : R} (h : Free (t::C)) : ¬Def C t := h [] t C rfl

theorem Def.ofAlg (h : Algebraic x) : Def C x := by
  obtain ⟨i,v⟩ := isolate h
  rintro A e _ u ⟨s,w⟩
  exact ⟨i.pin s,fun a => by rw [Isolator.pin_iff,w,v]⟩

theorem Def.substitute {p : A → R → Prop} (h : Def C x) (g : Gives e C)
    (v : ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
      ∀ y, Fn f y → Rel f (fun b => p (r b) (y b))) :
    Rel e (fun a => p a x) := by
  apply (Rel.ex (P:=fun a y => y = x ∧ p a y) (e:=e) ?_).congr (by simp)
  exact fun f r s y z => (h f (s.gives g) y z).both (v f r s y z)

theorem Def.empty (h : Def [] x) : Algebraic x := by
  let e (m : Matrix R 1 1) := extend (ops R) m zeroEnv
  obtain ⟨p,w⟩ := h e (by simp [Gives]) (fun m => m 0 0) (Fn.var e 0 0 0)
  have r : (Sentence.ex 1 1 p).holds (ops R) zeroEnv :=
    ⟨fun _ _ => x,(w _).mpr rfl⟩
  obtain ⟨m,v,a⟩ := (algebraic_matrix p).mp r
  rw [← (w m).mp v]; exact a _ _

theorem defined_iff : Defines C m ↔ ∀ i j, Def C (m i j) := by
  constructor
  · intro h i j A e c u v
    apply (Rel.block (P:=fun a w => w = m ∧ w i j = u a) (e:=e) ?_).congr (by simp [eq_comm])
    exact fun f r s w z => (h f (s.gives c) w z).both ((z i j).eq (s v))
  · intro h A e c w z
    have r := Rel.allList (R.coordinates k d) (fun a u => w a u.1 u.2 = m u.1 u.2)
      (fun i _ => h _ _ e c _ (z i.1 i.2))
    exact r.congr fun a => ⟨fun l => funext (fun i => funext (fun j =>
      l (i,j) (coord_mem _))),by intro t; simp [t]⟩

theorem defines_nil (h : Defines [] m) : ∀ i j, Algebraic (m i j) :=
  fun i j => Def.empty ((defined_iff.mp h) i j)

theorem defines_some (m : Matrix R k d) : ∃ C, Defines C m := by
  refine ⟨(R.coordinates k d).map (fun u => m u.1 u.2),defined_iff.mpr ?_⟩
  intro i j A e c u v
  exact v.eq (c _ (List.mem_map.mpr ⟨(i,j),coord_mem _,rfl⟩))

def base (C : List R) : Env R := fun _ i j => if i = 1 then C[j]?.getD 0 else 0
def fiber (C : List R) (t : R) := put (base C) (0,0) t

theorem Fn.base (c : Gives e C) (n i j : Nat) : Fn e (fun _ => base C n i j) := by
  unfold Enum.base
  by_cases h : i = 1
  · simp only [h,if_true]
    cases k : C[j]? with
    | none => exact Fn.zero e
    | some y => exact c y (List.mem_of_getElem? k)
  · simp only [if_neg h]; exact Fn.zero e

theorem Fn.fiber (c : Gives e C) (h : Fn e u) (n i j : Nat) :
    Fn e (fun a => Enum.fiber C (u a) n i j) := by
  unfold Enum.fiber put
  by_cases v : n = 0 ∧ (i,j) = (0,0)
  · simp only [if_pos v]; exact h
  · simp only [if_neg v]; exact Fn.base c n i j

theorem provided (C : List R) (u : A → R) : Gives (fun a => fiber C (u a)) C := by
  intro x h
  obtain ⟨j,r,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨.var 0 1 j,by intro a; simp [Term.eval,fiber,put,base,List.getElem?_eq_getElem r,e]⟩

theorem Fn.extend {v : A → Matrix R k d} {w : A → Env R}
    (z : Mat e v) (h : ∀ n i j, Fn e (fun a => w a n i j)) (n i j : Nat) :
    Fn e (fun a => Scalar.extend (ops R) (v a) (w a) n i j) := by
  cases n with
  | succ n => exact h n i j
  | zero =>
    by_cases a : i < k
    · by_cases b : j < d
      · simp only [Scalar.extend,dif_pos a,dif_pos b]; exact z _ _
      · simp only [Scalar.extend,dif_pos a,dif_neg b]; exact Fn.zero e
    · simp only [Scalar.extend,dif_neg a]; exact Fn.zero e

theorem parametrize (h : Defines (x::C) m) :
    ∃ H : R → Matrix R k d → Prop, (∀ w, H x w ↔ w = m) ∧
      ∀ {A : Type} (e : A → Env R), Gives e C → ∀ u, Fn e u →
        ∀ v, Mat e v → Rel e (fun a => H (u a) (v a)) := by
  let f (t : R) (w : Matrix R k d) := extend (ops R) w (fiber C t)
  have c : Gives (f x) (x::C) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | k
    · exact Fn.var _ 1 0 0
    · obtain ⟨t,s⟩ := provided C (fun _ : Matrix R _ _ => x) y k
      exact ⟨t.up,fun w => by rw [show f x w = _ from rfl,Term.up_eval]; exact s w⟩
  have r : Mat (f x) id := fun i j => ⟨.var 0 i j,fun a => by simp [Term.eval,f,extend]⟩
  obtain ⟨s,w⟩ := h _ c _ r
  refine ⟨fun t v => s.holds (ops R) (f t v),w,?_⟩
  intro A e g u a v b
  exact Rel.atSentence (env:=fun i => f (u i) (v i))
    (Fn.extend (w:=fun i => fiber C (u i)) b (Fn.fiber g a)) s

theorem irredundant (h : Defines C m) (minimal : ∀ D, Defines D m → C.length ≤ D.length) :
    Free C := by
  intro l t r z ht
  subst C
  have g : Defines (t::(l++r)) m := by
    intro A e c
    exact h e (fun x u => c x (by simp at *; grind))
  obtain ⟨H,w,u⟩ := parametrize g
  have d : Defines (l++r) m := by
    intro A e c v a
    exact (ht.substitute (p:=fun i y => H y (v i)) c
      (fun f _ s y b => u f (s.gives c) y b _ (s.mat a))).congr (fun i => w _)
  have := minimal _ d; simp at this; omega

end EH26.Sweep.Scalar.Field.Uni.R.Enum
