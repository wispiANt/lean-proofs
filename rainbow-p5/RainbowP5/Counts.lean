module

public import RainbowP5.Paths

@[expose] public section
namespace RainbowP5

variable {V W : Type}

def tally (l : List V) (f : V → Nat) := (l.map f).sum

@[simp] theorem tally_nil (f : V → Nat) : tally [] f = 0 := rfl
@[simp] theorem tally_cons (x : V) (l : List V) (f : V → Nat) :
    tally (x :: l) f = f x + tally l f := by simp [tally]

theorem tally_add (l : List V) (f g : V → Nat) :
    tally l (fun x => f x + g x) = tally l f + tally l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [tally_cons, ih]; omega

theorem tally_const (l : List V) (n : Nat) :
    tally l (fun _ => n) = l.length * n := by
  induction l <;> simp_all [Nat.add_mul, Nat.add_comm]

theorem tally_le (l : List V) {f g : V → Nat} (h : ∀ x, f x ≤ g x) :
    tally l f ≤ tally l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x) ih

theorem exchange (l : List V) (r : List W) (f : V → W → Nat) :
    tally l (fun x => tally r (f x)) = tally r (fun y => tally l (fun x => f x y)) := by
  induction l with
  | nil => simp [tally_const]
  | cons x l ih => simp only [tally_cons, tally_add, ih]

open Classical in
noncomputable def flag (p : Prop) : Nat := if p then 1 else 0

theorem flag_eq {p : Prop} (hp : p) : flag p = 1 := by simp [flag,hp]
theorem flag_ne {p : Prop} (hp : ¬p) : flag p = 0 := by simp [flag,hp]

theorem singleton (l : List V) (hl : l.Nodup) (v : V) :
    tally l (fun x => flag (x = v)) = flag (v ∈ l) := by
  induction l with
  | nil => simp [flag]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    rw [tally_cons, ih hn]
    by_cases h : x = v
    · subst x; simp [flag, hx]
    · rw [show (v ∈ x :: l) = (v ∈ l) by simp [Ne.symm h],flag_ne h,Nat.zero_add]

theorem exceptional (l : List V) (hl : l.Nodup) (b : List V) :
    tally l (fun y => flag (y ∈ b)) ≤ b.length := by
  induction b with
  | nil =>
    have e : (fun y : V => flag (y ∈ ([] : List V))) = fun _ => 0 := by
      funext y; simp [flag]
    rw [e,tally_const]; simp
  | cons x b ih =>
    calc
      _ ≤ tally l (fun y => flag (y = x) + flag (y ∈ b)) := by
        apply tally_le; intro y
        simp only [List.mem_cons,flag]; split <;> split <;> split <;> grind
      _ ≤ _ := by
        rw [tally_add,singleton l hl,List.length_cons]
        unfold flag at *; split <;> omega

def square (l : List V) (f : V → V → Nat) := tally l fun x => tally l (f x)

theorem square_add (l : List V) (f g : V → V → Nat) :
    square l (fun x y => f x y + g x y) = square l f + square l g := by
  simp only [square,tally_add]

noncomputable def Graph.ordered (G : Graph V) (l : List V) (c : Color) :=
  square l fun x y => flag (G.edge c x y)

noncomputable def capacity (l : List V) (t : V → Label) (c : Color) :=
  square l fun x y => flag (permits c (t x) (t y))

end RainbowP5
