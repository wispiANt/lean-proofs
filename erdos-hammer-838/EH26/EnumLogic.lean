module

public import EH26.EnumHigh

/-! A semantic interface to the scalar language. Contexts may vary,
and extension of a context transports all previously represented terms. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {A B : Type} {e : A → Env R} {f : B → Env R}
variable {u v : A → R} {p q : A → Prop} {k d : Nat} {C : List R}

def Fn (e : A → Env R) (u : A → R) := ∃ s : Term, ∀ a, s.eval (ops R) (e a) = u a
def Rel (e : A → Env R) (p : A → Prop) :=
  ∃ s : Sentence, ∀ a, s.holds (ops R) (e a) ↔ p a
def Gives (e : A → Env R) (C : List R) := ∀ x ∈ C, Fn e (fun _ => x)
def Mat (e : A → Env R) (m : A → Matrix R k d) := ∀ i j, Fn e (fun a => m a i j)
def Sub (e : A → Env R) (f : B → Env R) (r : B → A) :=
  ∀ ⦃u⦄, Fn e u → Fn f (fun b => u (r b))

theorem Fn.var (e : A → Env R) (n i j : Nat) : Fn e (fun a => e a n i j) :=
  ⟨.var n i j,fun _ => rfl⟩
theorem Fn.int (e : A → Env R) (i : Int) : Fn e (fun _ => cast i) :=
  ⟨.int i,fun _ => rfl⟩
theorem Fn.zero (e : A → Env R) : Fn e (fun _ => 0) := Fn.int e 0
theorem Fn.add (hu : Fn e u) (hv : Fn e v) : Fn e (fun a => u a + v a) := by
  obtain ⟨s,h⟩ := hu; obtain ⟨t,k⟩ := hv
  exact ⟨.add s t,fun a => by rw [Term.eval,h,k]; rfl⟩
theorem Fn.mul (hu : Fn e u) (hv : Fn e v) : Fn e (fun a => u a * v a) := by
  obtain ⟨s,h⟩ := hu; obtain ⟨t,k⟩ := hv
  exact ⟨.mul s t,fun a => by rw [Term.eval,h,k]; rfl⟩
theorem Fn.eq (hu : Fn e u) (hv : Fn e v) : Rel e (fun a => u a = v a) := by
  obtain ⟨s,h⟩ := hu; obtain ⟨t,k⟩ := hv
  exact ⟨.equal s t,fun a => by rw [Sentence.holds,h,k]⟩
theorem Fn.lt (hu : Fn e u) (hv : Fn e v) : Rel e (fun a => u a < v a) := by
  obtain ⟨s,h⟩ := hu; obtain ⟨t,k⟩ := hv
  exact ⟨.less s t,fun a => by rw [Sentence.holds,h,k]; rfl⟩

theorem Rel.congr (h : Rel e p) (t : ∀ a, p a ↔ q a) : Rel e q := by
  obtain ⟨s,h⟩ := h; exact ⟨s,fun a => (h a).trans (t a)⟩
theorem Rel.both (h : Rel e p) (l : Rel e q) : Rel e (fun a => p a ∧ q a) := by
  obtain ⟨s,h⟩ := h; obtain ⟨t,k⟩ := l
  exact ⟨.both s t,fun a => and_congr (h a) (k a)⟩
theorem Rel.neg (h : Rel e p) : Rel e (fun a => ¬p a) := by
  obtain ⟨s,h⟩ := h; exact ⟨.neg s,fun a => not_congr (h a)⟩
theorem Rel.imp (h : Rel e p) (l : Rel e q) : Rel e (fun a => p a → q a) :=
  (h.both l.neg).neg.congr (by intro; grind)
theorem Rel.either (h : Rel e p) (l : Rel e q) : Rel e (fun a => p a ∨ q a) :=
  (h.neg.both l.neg).neg.congr (by intro; grind)
theorem Rel.allList {I : Type} (l : List I) (q : A → I → Prop)
    (h : ∀ i ∈ l, Rel e (fun a => q a i)) : Rel e (fun a => ∀ i ∈ l, q a i) := by
  induction l with
  | nil => exact ⟨.truth true,by simp [Sentence.holds]⟩
  | cons i l ih =>
    exact ((h i List.mem_cons_self).both (ih fun _ t => h _ (List.mem_cons_of_mem _ t))).congr
      (by simp)

theorem Fn.atTerm {env : A → Env R} (h : ∀ n i j, Fn e (fun a => env a n i j)) (s : Term) :
    Fn e (fun a => s.eval (ops R) (env a)) := by
  induction s with
  | int n => exact Fn.int _ _
  | var n i j => exact h n i j
  | add s t hs ht => exact hs.add ht
  | mul s t hs ht => exact hs.mul ht

open Tree
theorem Rel.tree {env : A → Env R} (h : ∀ n i j, Fn e (fun a => env a n i j)) (g : Tree Bool) :
    Rel e (fun a => accepts (env a) g) := by
  induction g with
  | leaf b => exact ⟨.truth b,fun _ => Iff.rfl⟩
  | ask s t ih =>
    have v := Fn.atTerm h s
    have r := (((v.lt (Fn.zero e)).both (ih .neg)).either
      (((v.eq (Fn.zero e)).both (ih .zero)).either (((Fn.zero e).lt v).both (ih .pos))))
    apply r.congr; intro a
    unfold accepts
    rw [run_ask]
    change _ ↔ run _ _ (t (sign (s.eval (ops R) (env a)))) = true
    unfold sign; split <;> grind

theorem Rel.atSentence {env : A → Env R} (h : ∀ n i j, Fn e (fun a => env a n i j)) (s : Sentence) :
    Rel e (fun a => s.holds (ops R) (env a)) :=
  (Rel.tree h (compile s)).congr (fun _ => compile_iff library.laws _ _)

theorem Sub.gives {r : B → A} (s : Sub e f r) (h : Gives e C) : Gives f C :=
  fun _ t => s (h _ t)
theorem Sub.mat {r : B → A} {m : A → Matrix R k d} (s : Sub e f r) (h : Mat e m) :
    Mat f (fun b => m (r b)) := fun i j => s (h i j)
theorem Sub.comp {D : Type} {g : D → Env R} {r : B → A} {t : D → B}
    (s : Sub e f r) (w : Sub f g t) : Sub e g (fun a => r (t a)) := fun _ h => w (s h)

theorem Rel.block {P : A → Matrix R k d → Prop}
    (h : ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
      ∀ m : B → Matrix R k d, Mat f m → Rel f (fun b => P (r b) (m b))) :
    Rel e (fun a => ∃ m, P a m) := by
  let f (p : A × Matrix R k d) := extend (ops R) p.2 (e p.1)
  have s : Sub e f Prod.fst := by
    rintro _ ⟨t,v⟩
    exact ⟨t.up,fun b => by rw [show f b = _ from rfl,Term.up_eval,v]⟩
  have k' : Mat f Prod.snd := fun i j =>
    ⟨.var 0 i j,fun b => by simp [f,Term.eval,extend]⟩
  obtain ⟨t,v⟩ := h f _ s _ k'
  exact ⟨.ex k d t,fun a => exists_congr (fun m => v (a,m))⟩

theorem Rel.ex {P : A → R → Prop}
    (h : ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
      ∀ u : B → R, Fn f u → Rel f (fun b => P (r b) (u b))) :
    Rel e (fun a => ∃ x, P a x) := by
  have r := Rel.block (k:=1) (d:=1) (e:=e) (P:=fun a m => P a (m 0 0))
    (fun f r s m k => h f r s _ (k 0 0))
  exact r.congr fun _ => ⟨by rintro ⟨m,z⟩; exact ⟨_,z⟩,by rintro ⟨x,z⟩; exact ⟨fun _ _ => x,z⟩⟩

theorem Rel.all {P : A → R → Prop}
    (h : ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
      ∀ u : B → R, Fn f u → Rel f (fun b => P (r b) (u b))) :
    Rel e (fun a => ∀ x, P a x) :=
  (Rel.ex (P:=fun a x => ¬P a x) (fun f r s u k => (h f r s u k).neg)).neg.congr (by simp)

end EH26.Sweep.Scalar.Field.Uni.R.Enum
