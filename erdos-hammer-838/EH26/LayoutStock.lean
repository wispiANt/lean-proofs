module

public import EH26.LayoutEntries

/-! Round real masses downward and choose a common denominator divisible by the target mesh. The denominator-clearing argument adapts ProductStock and RegisterEnumerate. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

open Lean.Grind.OrderedRing
open Analytic (nnProd leSum subSum constSum mapSum label avg cell unit castLe invEq reduce)
open EH25.Opt (cap)
variable {k d t i T r : Nat} {F : Frame k d} {P : Posterior F}

variable {X : Type}

private theorem denominator (x : Rat) (hx : 0 ≤ x) :
    (x.num.toNat:Rat) = (x.den:Rat)*x := by
  have hz := Rat.num_nonneg.mpr hx
  have e := Rat.divInt_eq_div x.num x.den
  rw [Rat.num_divInt_den,Rat.intCast_natCast,← Int.toNat_of_nonneg hz,Rat.intCast_natCast] at e
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz)
  have t := Rat.div_mul_cancel (a:=(x.num.toNat:Rat)) (Rat.ne_of_gt hp)
  rw [← e] at t
  exact t.symm.trans (Rat.mul_comm _ _)

theorem cat (xs ys : List X) (f : X → R) :
    sumR (xs ++ ys) f = sumR xs f + sumR ys f := by
  induction xs with
  | nil => rw [List.nil_append,snil]; grind
  | cons x xs ih => rw [List.cons_append,scons,scons,ih]; grind

theorem fill (xs : List X) (w : X → Rat) (h : ∀ x ∈ xs, 0 ≤ w x) :
    ∃ s : Nat, 0 < s ∧ ∀ n : Nat, ∃ ys : List X, ys ⊆ xs ∧
      ∀ f : X → R, sumR ys f = rat ((n*s:Nat):Rat)*sumR xs (fun x => rat (w x)*f x) := by
  induction xs with
  | nil =>
    exact ⟨1,by decide,fun _ => ⟨[],by simp,fun _ => by rw [snil,snil]; grind⟩⟩
  | cons x xs ih =>
    obtain ⟨s,ps,c⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    let y := w x
    have e := denominator y (h x List.mem_cons_self)
    refine ⟨s*y.den,Nat.mul_pos ps (Nat.pos_of_ne_zero y.den_nz),fun n => ?_⟩
    obtain ⟨ys,z,t⟩ := c (n*y.den)
    let m := n*s*y.num.toNat
    refine ⟨List.replicate m x ++ ys,?_,fun f => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with l|l
      · rw [List.eq_of_mem_replicate l]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (z l)
    · have a : sumR (List.replicate m x) f = rat (m:Rat)*f x := by
        rw [seq_sum _ _ (fun _ => f x) (fun j hj => congrArg f (List.eq_of_mem_replicate hj)),
          constSum,List.length_replicate]
      rw [cat,a,t,scons]
      simp only [m,Rat.natCast_mul,e,← R.mul_rat]
      unfold y
      grind

theorem thin (xs : List X) (w : X → R) (pos : ∀ x ∈ xs, 0 < w x)
    (normal : sumR xs w = 1) (T : Nat) (ε : R) (p : 0 < ε) (u : ε ≤ 1) :
    ∃ U : Nat, 0 < U ∧ ∃ es : List X, es ⊆ xs ∧
      rat (((T*U:Nat)):Rat) * (1-ε) ≤ rat (es.length:Rat) ∧
      ∀ f : X → R, (∀ x ∈ xs, 0 ≤ f x) →
        sumR es f ≤ rat ((T*U:Nat):Rat) * sumR xs (fun x => w x * f x) := by
  have ex (x : X) : ∃ a : Rat, x ∈ xs → (1-ε)*w x ≤ rat a ∧ rat a ≤ w x ∧ 0 ≤ a := by
    by_cases m : x ∈ xs
    · have z := pos x m
      have b := R.mul_pos p z
      obtain ⟨a,l,h⟩ := R.dense (show (1-ε)*w x < w x by grind)
      have := nnProd (show 0 ≤ 1-ε by grind) (show 0 ≤ w x by grind)
      exact ⟨a,fun _ => ⟨by grind,by grind,Rat.le_of_lt ((R.lt_rat 0 _).mp (show (0:R) < rat a by grind))⟩⟩
    exact ⟨0,fun b => False.elim (m b)⟩
  let q := fun x => (ex x).choose
  have lim (x) (hx : x ∈ xs) : (1-ε)*w x ≤ rat (q x) ∧ rat (q x) ≤ w x ∧ 0 ≤ q x :=
    (ex x).choose_spec hx
  obtain ⟨U,pu,g⟩ := fill xs q (fun x hx => (lim x hx).2.2)
  obtain ⟨es,sub,h⟩ := g T
  have n : 0 ≤ rat ((T*U:Nat):Rat) := castLe Rat.natCast_nonneg
  refine ⟨U,pu,es,sub,?_,?_⟩
  · have b := leSum (l:=xs) (f:=fun x => (1-ε)*w x) (g:=fun x => rat (q x))
      (fun x hx => (lim x hx).1)
    rw [smul,normal] at b
    have h₁ := h (fun _ => 1)
    have e (a : R) : a*1 = a := by grind
    rw [constSum] at h₁
    simp only [e] at h₁ b
    rw [h₁]
    exact mul_le_mul_of_nonneg_left b n
  · intro f nn
    rw [h]
    exact mul_le_mul_of_nonneg_left (leSum fun x hx =>
      mul_le_mul_of_nonneg_right (lim x hx).2.1 (nn _ hx)) n

end EH26.Slack.Construction
