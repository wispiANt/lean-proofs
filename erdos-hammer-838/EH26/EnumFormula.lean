module

public import EH26.EnumRegular

/-! Definability of regularity, quantified over all real weights. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

variable {A : Type} {e : A → Env R} {C : List R} {k d : Nat}
    {H : R → Matrix R k d → Prop} {l : Block k d} {u v : A → R}

theorem Rel.every {P : A → Matrix R k d → Prop}
    (h : ∀ {B : Type} (f : B → Env R) (r : B → A), Sub e f r →
      ∀ m : B → Matrix R k d, Mat f m → Rel f (fun b => P (r b) (m b))) :
    Rel e (fun a => ∀ m, P a m) :=
  (Rel.block (P:=fun a m => ¬P a m) (fun f r s m k => (h f r s m k).neg)).neg.congr (by simp)

theorem Fn.dot {m : A → Matrix R k d} {q : A → Matrix R 1 l.length}
    (g : Mat e m) (w : Mat e q) (n : Nat) : Fn e (fun a => dot (m a) l (q a) n) := by
  induction n with
  | zero => exact Fn.zero _
  | succ n ih =>
    rw [show (fun a => Enum.dot (m a) l (q a) (n+1)) =
      (fun a => Enum.dot (m a) l (q a) n + weight (q a) n * pick (m a) l 0 n) from rfl]
    apply ih.add
    by_cases t : n < l.length
    · simp only [weight,pick,dif_pos t]; exact (w _ _).mul (g _ _)
    · simp only [weight,pick,dif_neg t]; exact (Fn.zero e).mul (Fn.zero e)

theorem Family.vanish (h : Family C H) (l : Block k d) : Family C (Vanish H l) := by
  intro A e g u a q w
  apply Rel.every
  intro B f r s m z
  exact (h f (s.gives g) _ (s a) _ z).imp ((Fn.dot (l:=l) z (s.mat w) _).eq (Fn.zero f))

theorem Family.interval {p : R → Matrix R k d → Prop} (h : Family C p)
    (g : Gives e C) (a : Fn e u) (b : Fn e v)
    {q : A → Matrix R k d} (w : Mat e q) :
    Rel e (fun i => HoldsOn (u i) (v i) (fun t => p t (q i))) := by
  unfold HoldsOn
  apply Rel.all
  intro B f r s x z
  exact ((s a).lt z).imp ((z.lt (s b)).imp (h f (s.gives g) _ z _ (s.mat w)))

theorem Family.somewhere {p : R → Matrix R k d → Prop} (h : Family C p)
    (g : Gives e C) (a : Fn e u) (b : Fn e v)
    {q : A → Matrix R k d} (w : Mat e q) :
    Rel e (fun i => Somewhere (u i) (v i) (fun t => p t (q i))) := by
  unfold Somewhere
  apply Rel.ex
  intro B f r s x z
  apply Rel.ex
  intro D j t i y l
  have o := s.comp i
  exact ((o a).lt (i z)).both (((i z).lt l).both
    ((l.lt (o b)).both (Family.interval (p:=p) h (o.gives g) (i z) l (o.mat w))))

theorem Family.regular (h : Family C H) (l : Block k d) : Unary C (Regular H l) := by
  intro A e g u k
  unfold Regular
  apply Rel.ex
  intro B f r s x z
  apply Rel.ex
  intro D j t i y b
  have o := s.comp i
  refine ((i z).lt (o k)).both (((o k).lt b).both ?_)
  apply Rel.every
  intro E m a v q w
  let p := Vanish H l
  have h' : Family C p := Family.vanish (H:=H) h l
  have r := v.gives (o.gives g)
  exact (Family.somewhere (p:=p) h' r (v (i z)) (v b) w).imp
    (Family.interval (p:=p) h' r (v (i z)) (v b) w)

theorem regular_generic (h : Family C H) {x : R} (f : ¬Def C x) (l : Block k d) :
    Regular H l x := by
  apply Classical.byContradiction; intro u
  have w : Unary C (fun t => ¬Regular H l t) :=
    fun e c u v => (Family.regular (H:=H) h l e c u v).neg
  obtain ⟨y,r,g⟩ := generic (C:=C) (p:=fun t => ¬Regular H l t) w f u
  obtain ⟨t,a,b,k⟩ := dense_regular H l (show x < y from r)
  exact (g t a b) k

end EH26.Sweep.Scalar.Field.Uni.R.Enum
