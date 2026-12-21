module

public import EH26.TrajectoryProfile

@[expose] public section

/-! A fixed countable dense index order with no endpoints. Every
cone of its binary tree contains every final record. -/
noncomputable section
namespace EH26.Trajectory
open Std EH26.Sweep.Scalar.Field.Uni

structure Index where
  path : List Bool

namespace Index

def below : List Bool → List Bool → Prop
  | [], [] => False
  | [], b::_ => b = true
  | a::_, [] => a = false
  | a::xs, b::ys => if a = b then below xs ys else a = false

theorem irrefl (x : List Bool) : ¬below x x := by
  induction x <;> simp_all [below]

theorem total (x y : List Bool) : below x y ∨ x = y ∨ below y x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .inr (.inl rfl)
    | cons b ys => cases b <;> simp [below]
  | cons a xs ih =>
    cases y with
    | nil => cases a <;> simp [below]
    | cons b ys => cases a <;> cases b <;> simp [below,ih]

theorem trans (x y z : List Bool) : below x y → below y z → below x z := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [below]
    | cons b ys =>
      cases z with
      | nil => cases b <;> simp [below]
      | cons c zs => cases b <;> cases c <;> simp [below]
  | cons a xs ih =>
    cases y with
    | nil =>
      cases z with
      | nil => simp [below]
      | cons c zs => cases a <;> cases c <;> simp [below]
    | cons b ys =>
      cases z with
      | nil => cases a <;> cases b <;> simp [below]
      | cons c zs => cases a <;> cases b <;> cases c <;> simp [below] <;> exact ih _ _

instance : LT Index := ⟨fun x y => below x.path y.path⟩
instance : LE Index := ⟨fun x y => ¬y < x⟩
instance : IsLinearOrder Index where
  le_refl x := irrefl x.path
  le_trans x y z h k t := by
    rcases total y.path z.path with p|e|p
    · exact h (trans _ _ _ p t)
    · change below z.path x.path at t
      exact h (e.symm ▸ t : below y.path x.path)
    exact k p
  le_antisymm x y h k := by
    cases x; cases y
    exact congrArg Index.mk (((total _ _).resolve_left k).resolve_right h)
  le_total x y := by
    by_cases h : y < x
    · exact .inr (fun p => irrefl _ (trans _ _ _ h p))
    exact .inl h
instance : LawfulOrderLT Index where
  lt_iff x y := by
    change x < y ↔ (¬y < x) ∧ ¬¬x < y
    exact ⟨fun t => ⟨fun h => irrefl _ (trans _ _ _ t h),fun k => k t⟩,
      fun h => Classical.byContradiction h.2⟩

def number : List Bool → Nat
  | [] => 0
  | false::xs => 2 * number xs + 1
  | true::xs => 2 * number xs + 2

theorem number_inj (x y : List Bool) (e : number x = number y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys => cases b <;> simp [number] at e <;> omega
  | cons a xs ih =>
    cases y with
    | nil => cases a <;> simp [number] at e <;> omega
    | cons b ys =>
      cases a <;> cases b <;> simp [number] at e ⊢ <;> first | omega | exact ih _ (by omega)

theorem countable : ∃ f : Index → Nat, ∀ x y, f x = f y → x = y := by
  refine ⟨fun i => number i.path,?_⟩
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Index.mk (number_inj _ _ h)

theorem wings (xs : List Bool) :
    (∃ p, ∀ q, below (p ++ q) xs) ∧ (∃ p, ∀ q, below xs (p ++ q)) := by
  induction xs with
  | nil => exact ⟨⟨[false],fun _ => rfl⟩,⟨[true],fun _ => rfl⟩⟩
  | cons b xs ih =>
    obtain ⟨⟨p,h⟩,⟨r,k⟩⟩ := ih
    exact ⟨⟨b::p,fun q => by simpa [below] using h q⟩,
      ⟨b::r,fun q => by simpa [below] using k q⟩⟩

theorem cone (xs ys : List Bool) (h : below xs ys) :
    ∃ p, ∀ q, below xs (p ++ q) ∧ below (p ++ q) ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact False.elim h
    | cons b ys =>
      obtain ⟨p,k⟩ := (wings ys).1
      exact ⟨b::p,fun q => ⟨h,by simpa [below] using k q⟩⟩
  | cons a xs ih =>
    obtain ⟨p,k⟩ := (wings xs).2
    cases ys with
    | nil => exact ⟨a::p,fun q => ⟨by simpa [below] using k q,h⟩⟩
    | cons b ys =>
      by_cases e : a = b
      · subst b
        obtain ⟨r,t⟩ := ih ys (by simpa [below] using h)
        exact ⟨a::r,fun q => by simpa [below] using t q⟩
      exact ⟨a::p,fun q => ⟨by simpa [below] using k q,by simpa [below,e] using h⟩⟩

variable {A : Type}
def painted (c : Index → A) : Prop :=
  (∀ x y : Index, x < y → ∀ a, ∃ z, x < z ∧ z < y ∧ c z = a) ∧
  (∀ x : Index, ∀ a, ∃ y z, y < x ∧ x < z ∧ c y = a ∧ c z = a)

theorem paint (d : A) (l : List A) (full : ∀ a, a ∈ l) : ∃ c : Index → A, painted c := by
  let c (x : Index) := l[x.path.length % l.length]?.getD d
  have rich (p : List Bool) (a : A) : ∃ q : List Bool, c ⟨p ++ q⟩ = a := by
    obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp (full a)
    have k : p.length ≤ i + p.length*l.length := by
      have t := Nat.mul_le_mul_left p.length (show 1 ≤ l.length by omega)
      omega
    refine ⟨List.replicate (i+p.length*l.length-p.length) false,?_⟩
    simp only [c,List.length_append,List.length_replicate,Nat.add_sub_of_le k,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt m,List.getElem?_eq_getElem m,Option.getD_some]
  refine ⟨c,?_,?_⟩
  · intro x y lt a
    obtain ⟨p,h⟩ := cone _ _ lt
    obtain ⟨q,e⟩ := rich p a
    exact ⟨⟨p ++ q⟩,(h q).1,(h q).2,e⟩
  · intro x a
    obtain ⟨⟨p,h⟩,⟨r,k⟩⟩ := wings x.path
    obtain ⟨q,e⟩ := rich p a
    obtain ⟨s,t⟩ := rich r a
    exact ⟨⟨p ++ q⟩,⟨r ++ s⟩,h q,k s,e,t⟩

theorem colored (s : Schedule A) : ∃ c : Index → A, painted c := by
  cases s with
  | start => exact paint () [()] (by simp)
  | play _ l => exact paint l.dummy l.new l.allB

end Index

theorem lemmaII2 {A : Type} {s : Schedule A} {T : EndTest A} (h : Unbounded s R T) :
    ∃ c : Index → A, Index.painted c ∧ ∃ U : Ultra (List (Task Index)), P.IVT (U.Power R) ∧
      ∃ v : Index → Tape (U.Power R), Profile s T c v := by
  obtain ⟨c,k⟩ := Index.colored s
  exact ⟨c,k,real_profile h c⟩

end EH26.Trajectory
