module

public import EH26.Basis49Comb

/-! Monomials in an exponent box. Multiplication adds side lengths
and the number of listed products counts repetitions. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std
variable {F : Type} [Field F] {A : F → Prop} {Y γ : List F} {x y : F} {d e : Nat}

def pw (x : F) : Nat → F
  | 0 => 1
  | i+1 => x * pw x i

theorem pw_add (x : F) (i j : Nat) : pw x (i+j) = pw x i * pw x j := by
  induction i with
  | zero => rw [Nat.zero_add,pw,Semiring.one_mul]
  | succ i ih => rw [Nat.succ_add,pw,pw,ih,Semiring.mul_assoc]

def box (d : Nat) : List F → List F
  | [] => [1]
  | x::xs => (List.range (d+1)).flatMap fun i => (box d xs).map (pw x i * ·)

theorem length_box (d : Nat) (Y : List F) : (box d Y).length = (d+1)^Y.length := by
  induction Y with
  | nil => simp [box]
  | cons y Y ih =>
    have l (L : List Nat) :
        (L.flatMap fun i => (box d Y).map (pw y i * ·)).length = L.length * (box d Y).length := by
      induction L with
      | nil => simp
      | cons i L hi =>
        rw [List.flatMap_cons,List.length_append,List.length_map,hi,List.length_cons,Nat.succ_mul,
          Nat.add_comm]
    rw [box,l,List.length_range,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem mem_box {z : F} : z ∈ box d (x :: Y) ↔
    ∃ i, i ≤ d ∧ ∃ u ∈ box d Y, pw x i * u = z := by
  simp only [box,List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff]

theorem box_one (d : Nat) (Y : List F) : (1 : F) ∈ box d Y := by
  induction Y with
  | nil => exact .head _
  | cons y Y ih => exact mem_box.mpr ⟨0,Nat.zero_le _,1,ih,Semiring.one_mul _⟩

theorem box_tail (x : F) (h : y ∈ box d Y) : y ∈ box d (x::Y) :=
  mem_box.mpr ⟨0,Nat.zero_le _,y,h,Semiring.one_mul _⟩

theorem box_var (m : x ∈ Y) : x ∈ box 1 Y := by
  induction Y with
  | nil => contradiction
  | cons y Y ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact mem_box.mpr ⟨1, Nat.le_refl _,1,box_one _ _,by simp [pw,Semiring.mul_one]⟩
    exact box_tail _ (ih m)

theorem box_mono (h : d ≤ e) : box d Y ⊆ box e Y := by
  intro z m
  induction Y generalizing z with
  | nil => exact m
  | cons y Y ih =>
    obtain ⟨i,r,u,mu,rfl⟩ := mem_box.mp m
    exact mem_box.mpr ⟨i,Nat.le_trans r h,u,ih mu,rfl⟩

theorem box_mul (hx : x ∈ box d Y) (hy : y ∈ box e Y) : x*y ∈ box (d+e) Y := by
  induction Y generalizing x y with
  | nil => simp [box] at hx hy; simp [box,hx,hy,Semiring.mul_one]
  | cons z Y ih =>
    obtain ⟨i,r,u,m,rfl⟩ := mem_box.mp hx
    obtain ⟨j,s,v,n,rfl⟩ := mem_box.mp hy
    exact mem_box.mpr ⟨i+j,Nat.add_le_add r s,u*v,ih m n,by rw [pw_add]; grind⟩

def Degree (A : F → Prop) (Y : List F) (d : Nat) (x : F) := Comb A (box d Y) x

theorem Degree.mono (h : Degree A Y d x) (le : d ≤ e) : Degree A Y e x :=
  Comb.mono h (box_mono le)

theorem Degree.mul (p : Degree A Y d x) (q : Degree A Y e y) : Degree A Y (d+e) (x*y) := by
  unfold Degree at *
  induction p with
  | zero => rw [Semiring.zero_mul]; exact .zero
  | gen m =>
    induction q with
    | zero => rw [Semiring.mul_zero]; exact .zero
    | gen n => exact .gen (box_mul m n)
    | add _ _ u v => rw [Semiring.left_distrib]; exact .add u v
    | @scale a z k _ u =>
      rw [show ∀ b, b * (a * z) = a * (b * z) from by intro; grind]
      exact .scale k u
  | add _ _ u v => rw [Semiring.right_distrib]; exact .add u v
  | scale k _ u => rw [Semiring.mul_assoc]; exact .scale k u

theorem Degree.pw (p : Degree A Y d x) (i : Nat) : Degree A Y (d*i) (Basis49.pw x i) := by
  induction i with
  | zero => exact Comb.gen (box_one _ _)
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,Basis49.pw]
    exact p.mul ih

theorem Poly.degree (p : Poly A Y x) : ∃ d, Degree A Y d x := by
  induction p with
  | @const x hx =>
    refine ⟨0,?_⟩
    have t := Comb.scale hx (Comb.gen (box_one 0 Y))
    rwa [Semiring.mul_one] at t
  | var m => exact ⟨1,Comb.gen (box_var m)⟩
  | add _ _ u v =>
    obtain ⟨d,q⟩ := u
    obtain ⟨e,r⟩ := v
    exact ⟨d+e,Comb.add (q.mono (by omega)) (r.mono (by omega))⟩
  | mul _ _ u v =>
    obtain ⟨d,q⟩ := u
    obtain ⟨e,r⟩ := v
    exact ⟨d+e,q.mul r⟩

theorem box_degrees (p : ∀ x ∈ γ, Poly A Y x) :
    ∃ e, ∀ d, ∀ x ∈ box d γ, Degree A Y (e*d) x := by
  induction γ with
  | nil =>
    refine ⟨0,fun d x m => ?_⟩
    have : x = 1 := List.mem_singleton.mp m
    exact this.symm ▸ Comb.gen (box_one _ _)
  | cons z γ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    obtain ⟨k,hk⟩ := a.degree
    obtain ⟨l,hl⟩ := ih b
    refine ⟨k+l,fun d x m => ?_⟩
    obtain ⟨i,r,u,mu,rfl⟩ := mem_box.mp m
    rw [Nat.add_mul]
    exact ((hk.pw i).mono (Nat.mul_le_mul_left k r)).mul (hl d _ mu)

end EH26.Frame.Basis49
