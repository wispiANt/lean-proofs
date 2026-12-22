module

public import EH26.Field47
public import EH26.MinimalChoice

/-! A single minimum supplies all coordinate tests at successive
cuts. The choice of minimum precedes the choice of cuts. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 Cells Field47 EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C : Type} (M : Model C)

structure Room (p q : Index → Prop) : Prop where
  nested : ∀ i, p i → q i
  after : ∃ J : Window, ∀ i, q i → i ≤ J.a
  between : ∃ J : Window, (∀ i, p i → i ≤ J.a) ∧ ∀ i, J.In i → q i

def A (cuts : Nat → Index → Prop) := baseField M.r.X M.r.Z M.r.base cuts

theorem localData (h : Minimal M) (v : List M.F) (y : M.F) (xs : List M.F)
    (eq : M.vs = v ++ y::xs) (cuts : Nat → Index → Prop) (n : Nat)
    (room : Room (cuts n) (cuts (n+1))) :
    Word46.Local (assign (focus M.r v y xs (cuts n) (cuts (n+1)))) (A M cuts) n xs := by
  let d := focus M.r v y xs (cuts n) (cuts (n+1))
  have good : Good M.r (v ++ y::xs) := eq ▸ M.good
  exact ⟨fields d M.r.base cuts n xs rfl rfl rfl,
    laterBase d M.r.base cuts n xs rfl rfl,
    bounded M.r v y xs (cuts n) (cuts (n+1)) good,good.paint,good.full,room.after,room.between,
    nested d room.nested,supportP d,supportQ d,good.box y (by simp),
    targets M.r v y xs (cuts n) (cuts (n+1)) good,same M.r v y xs (cuts n) (cuts (n+1)) good,h v y xs eq (cuts n) (cuts (n+1))⟩

theorem sequence (h : Minimal M) (cuts : Nat → Index → Prop) (n : Nat)
    (xs v : List M.F) (eq : M.vs = v ++ xs)
    (room : ∀ i, n ≤ i → i < n+xs.length → Room (cuts i) (cuts (i+1))) :
    Word46.Sequence C (A M cuts) n xs := by
  induction xs generalizing n v with
  | nil => trivial
  | cons y xs ih =>
    simp only [List.length_cons] at room
    refine ⟨⟨_,rfl,localData M h v y xs eq cuts n (room n (by omega) (by omega))⟩,
      ih (n+1) (v++[y]) (by simpa using eq) ?_⟩
    exact fun i a b => room i (by omega) (by omega)

def Stack (cuts : Nat → Index → Prop) :=
  ∃ bs, bs.length = M.vs.length ∧ (∀ b ∈ bs, Fiber.Available (A M cuts) M.vs.length b) ∧
    Inside bs M.vs ∧ OpenStack bs ∧ Forces (Fiber.language (A M cuts)) 0 M.vs bs

theorem force (h : Minimal M) (cuts : Nat → Index → Prop)
    (inc : ∀ n i, cuts n i → cuts (n+1) i)
    (room : ∀ i, i < M.vs.length → Room (cuts i) (cuts (i+1))) : Stack M cuts := by
  have s := sequence M h cuts 0 M.vs [] rfl (fun i _ l => room i (by simpa using l))
  simpa only [Nat.zero_add,Stack] using!
    Word46.force M.iv (base_mono M.r.X M.r.Z M.r.base cuts inc) s

theorem result :
    ∃ N, Reach M N ∧ Minimal N ∧ N.vs.length ≤ M.vs.length ∧
      ∀ cuts : Nat → Index → Prop, (∀ n i, cuts n i → cuts (n+1) i) →
        (∀ i, i < N.vs.length → Room (cuts i) (cuts (i+1))) → Stack N cuts := by
  obtain ⟨N,r,h,k⟩ := choose M
  exact ⟨N,r,h,k M .start,force N h⟩

end EH26.Frame.Min47
