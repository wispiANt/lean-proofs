module

public import EH26.JointSubsequence
public import EH26.SlackSupply

/-! Finite sums on the Cauchy quotient, and the repeated-label presentation of a posterior. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X Y : Type}

theorem limits {q r : Nat → Rat} {a b : R} (p : Approaches q a)
    (u : Approaches r b) (e : ∀ n, q n = r n) : a = b := by
  obtain ⟨x,rfl,rfl⟩ := p
  obtain ⟨y,rfl,rfl⟩ := u
  exact R.same e

theorem closed {q r : Nat → Rat} {a b : R} (p : Approaches q a)
    (u : Approaches r b) (e : ∀ n, q n ≤ r n) : a ≤ b := by
  change ¬ b < a
  intro h
  obtain ⟨n,v⟩ := (u.lt p h).some
  exact Rat.not_le.mpr v (e n)

theorem mesh_zero {s : Nat → Nat} (h : ∀ n, n ≤ s n) :
    Approaches (fun n => R.mesh (s n)) 0 := by
  have small (e : Rat) (p : 0 < e) : Eventually (fun n => R.mesh (s n) < e) := by
    obtain ⟨N,k⟩ := R.fine p
    exact ⟨N,fun i hi => k _ (Nat.le_trans hi (h i))⟩
  have c : Cauchy (fun n => R.mesh (s n)) := by
    intro e p
    obtain ⟨N,a⟩ := small e p
    exact ⟨N,fun i hi j _ => by have := a i hi; have := R.mesh_pos (s j); grind⟩
  let f : Seq := ⟨_,c⟩
  refine ⟨f,rfl,Quotient.sound (s:=Seq.equiv) (a:=f) (b:=Seq.const 0) ?_⟩
  constructor
  · rintro ⟨e,p,a⟩
    obtain ⟨n,b⟩ := a.some
    change e ≤ 0 - R.mesh (s n) at b
    have := R.mesh_pos (s n)
    grind
  · rintro ⟨e,p,a⟩
    obtain ⟨n,b,u⟩ := (a.and (small e p)).some
    change e ≤ R.mesh (s n) - 0 at b
    grind

theorem snil (f : X → R) : sumR [] f = 0 := rfl
theorem scons (x : X) (xs : List X) (f : X → R) :
    sumR (x::xs) f = f x + sumR xs f := rfl

theorem seq_sum (xs : List X) (f g : X → R) (e : ∀ x ∈ xs, f x = g x) :
    sumR xs f = sumR xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scons,scons,e x List.mem_cons_self,ih (fun _ h => e _ (List.mem_cons_of_mem _ h))]

theorem sadd (xs : List X) (f g : X → R) :
    sumR xs (fun x => f x + g x) = sumR xs f + sumR xs g := by
  induction xs with
  | nil => simp only [snil]; grind
  | cons x xs ih => simp only [scons,ih]; grind

theorem smul (xs : List X) (a : R) (f : X → R) :
    sumR xs (fun x => a * f x) = a * sumR xs f := by
  induction xs with
  | nil => simp only [snil]; grind
  | cons x xs ih => simp only [scons,ih]; grind

theorem sright (xs : List X) (f : X → R) (a : R) :
    sumR xs (fun x => f x * a) = sumR xs f * a := by
  induction xs with
  | nil => simp only [snil]; grind
  | cons x xs ih => simp only [scons,ih]; grind

theorem szero (xs : List X) : sumR xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [scons,ih]; grind

theorem swap (xs : List X) (ys : List Y) (f : X → Y → R) :
    sumR xs (fun x => sumR ys (f x)) = sumR ys (fun y => sumR xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [snil,szero]
  | cons x xs ih => simp only [scons,ih,sadd]

theorem srat (xs : List X) (f : X → Rat) :
    sumR xs (fun x => rat (f x)) = rat (total xs f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [scons,ih,R.add_rat,total]

theorem snn (xs : List X) (f : X → R) (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumR xs f := by
  induction xs with
  | nil => rw [snil]; grind
  | cons x xs ih =>
    rw [scons]
    have := h x List.mem_cons_self
    have := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    grind

theorem expand (xs : List X) (p : X → Rat)
    (pos : ∀ x ∈ xs, 0 < p x) (unit : total xs p = 1) :
    ∃ ys : List X, ys ⊆ xs ∧ 0 < (ys.length:R) ∧ ∀ f : X → R,
      sumR ys f = (ys.length:R) * sumR xs (fun x => rat (p x) * f x) := by
  obtain ⟨s,ps,c⟩ := Registers.enumerate (sumLaw xs p pos unit)
  obtain ⟨ys,e,u,v⟩ := c 1
  refine ⟨ys,fun _ m => in_sumLaw.mp (u _ m),
    (R.lt_rat 0 _).mpr (Rat.natCast_pos.mpr (by rw [e,Nat.one_mul]; exact ps)),?_⟩
  intro f
  let g := fun n x => near (f x) n
  have a : Approaches (fun n => total ys (g n)) (sumR ys f) :=
    Approaches.sum (f:=g) (fun _ _ => Approaches.approx _)
  have b : Approaches (fun n => total xs (fun x => p x * g n x))
      (sumR xs (fun x => rat (p x) * f x)) :=
    Approaches.sum (f:=fun n x => p x * g n x)
      (fun _ _ => (Approaches.fixed _).mul (Approaches.approx _))
  apply limits a ((Approaches.fixed ys.length).mul b)
  intro n
  rw [v,mean_sumLaw,e]

end EH26.Slack.Construction
