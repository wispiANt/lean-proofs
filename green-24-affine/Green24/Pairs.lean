module

public import Green24.Base

@[expose] public section

namespace Green24

def weight (p : Copy) := p.1 + 2*p.2

def Fits (B U V : List Int) (p : Copy) : Prop :=
  p.1 ∈ B ∧ p.2 ∈ B ∧
    ((∃ z ∈ B, weight p = 3*z) ∨ weight p ∈ U ∨ weight p ∈ V)

structure Data (B U V : List Int) (P : List Copy) : Prop where
  nb : B.Nodup
  nu : U.Nodup
  nv : V.Nodup
  ru : ∀ x ∈ U, x%3 = 1
  rv : ∀ x ∈ V, x%3 = 2
  pos : 0 < B.length
  nonempty : 0 < U.length + V.length
  np : P.Nodup
  fits : ∀ p ∈ P, Fits B U V p

def Budget (m u v total : Nat) : Prop :=
  total + H (m-u) + H (m-v) ≤ m*m + bonus m u v

abbrev Slice (P : List Copy) (e : Int) := row weight e P
abbrev cnt (P : List Copy) (e : Int) := (Slice P e).length

@[simp] theorem in_row {α : Type} {f : α → Int} {L : List α} {e : Int} {x : α} :
    x ∈ row f e L ↔ x ∈ L ∧ f x % 3 = e := by simp [row]

theorem mapBound {α β : Type} [DecidableEq β] {L : List α} {R : List β}
    (nd : L.Nodup) (f : α → β)
    (into : ∀ a ∈ L, f a ∈ R)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    L.length ≤ R.length := by
  rw [← List.length_map (f := f)]
  apply lengthBound
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact nd.imp_of_mem fun ha hb ne e => ne (inj _ ha _ hb e)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact into _ ha

def rect (A B : List Int) : List Copy := A.flatMap fun x => B.map fun y => (x,y)

@[simp] theorem mem_rect {A B : List Int} {p : Copy} :
    p ∈ rect A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  cases p
  simp [rect]

@[simp] theorem len_rect (A B : List Int) :
    (rect A B).length = A.length * B.length := by
  induction A with
  | nil => simp [rect]
  | cons a A ih => simp [rect] at *; grind

variable {B U V : List Int} {P : List Copy}

theorem Data.inside (D : Data B U V P) {p : Copy} (hp : p ∈ Slice P 0) :
    ∃ z ∈ B, weight p = 3*z := by
  obtain ⟨h,r⟩ := in_row.mp hp
  rcases (D.fits p h).2.2 with h|h|h
  · exact h
  · have := D.ru _ h; omega
  · have := D.rv _ h; omega

theorem Data.first (D : Data B U V P) {p : Copy} (hp : p ∈ Slice P 1) :
    weight p ∈ U := by
  obtain ⟨h,r⟩ := in_row.mp hp
  rcases (D.fits p h).2.2 with ⟨z,_,e⟩|h|h
  · omega
  · exact h
  · have := D.rv _ h; omega

theorem Data.second (D : Data B U V P) {p : Copy} (hp : p ∈ Slice P 2) :
    weight p ∈ V := by
  obtain ⟨h,r⟩ := in_row.mp hp
  rcases (D.fits p h).2.2 with ⟨z,_,e⟩|h|h
  · omega
  · have := D.ru _ h; omega
  · exact h

def K (m : Nat) := H m + 1 + if m = 7 then 1 else 0

theorem Data.diagonal (D : Data B U V P) :
    cnt P 0 ≤ (copies B).length + B.length := by
  let f : Copy → Copy := fun q => (q.1 + 3*q.2,q.1)
  let Q := (copies B).map f ++ B.map fun x => (x,x)
  have sub : ∀ p ∈ Slice P 0, p ∈ Q := by
    intro p hp
    obtain ⟨z,hz,e⟩ := D.inside hp
    obtain ⟨a,b,_⟩ := D.fits p (in_row.mp hp).1
    unfold weight at e
    apply List.mem_append.mpr
    by_cases eq : p.1 = p.2
    · exact .inr (List.mem_map.mpr ⟨p.2,b,Prod.ext eq.symm rfl⟩)
    · left
      apply List.mem_map.mpr
      refine ⟨(p.2,z-p.2),?_,Prod.ext (by dsimp [f]; omega) rfl⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨(p.2,z),mem_square _ _ |>.mpr ⟨b,hz⟩,rfl⟩,?_⟩
      apply decide_eq_true
      dsimp
      exact ⟨by omega,by rw [show p.2 + 3*(z-p.2) = p.1 by omega]; exact a⟩
  have bound := lengthBound (show (Slice P 0).Nodup from D.np.filter _) sub
  simp only [Q,List.length_append,List.length_map] at bound
  exact bound

/-- The signed maximum at the current size pays for internal pairs,
including up to one diagonal pair per element. -/
theorem Data.internal (D : Data B U V P)
    (st : StrengthenedBelow B.length) : cnt P 0 ≤ K B.length := by
  have bound := D.diagonal
  have cap := (maximum_of_strengthened _ st D.pos).1 B D.nb rfl _
    ((counts_iff B D.nb _).mpr rfl)
  have ge : B.length ≤ B.length*B.length/3 + 1 := by
    have : 3*B.length ≤ B.length * B.length + 3 := by
      by_cases h : B.length ≥ 3
      · exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
      have : B.length = 1 ∨ B.length = 2 := by have := D.pos; omega
      rcases this with h|h <;> rw [h] <;> decide
    omega
  unfold K H
  unfold target at cap
  omega


def Z (a b c : Nat) := a*b + b*c + c*a
def overlap (a b c : Nat) := min a b + min b c + min c a

theorem z_le (a b c : Nat) : Z a b c ≤ H (a+b+c) := by
  have sq (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
    rcases Nat.le_total x y with h|h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      have : (x+z)*(x+z) = x*x+2*(x*z)+z*z := by grind
      rw [this, Nat.mul_add]; omega
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      have : (y+z)*(y+z) = y*y+2*(z*y)+z*z := by grind
      rw [this, Nat.add_mul]; omega
  have := sq a b
  have := sq b c
  have := sq c a
  have e : (a+b+c)*(a+b+c) = a*a+b*b+c*c+2*(a*b+b*c+c*a) := by grind
  unfold H Z
  omega

def Total (B : List Int) := Z (size B 0) (size B 1) (size B 2)
def Match (B : List Int) := overlap (size B 0) (size B 1) (size B 2)

theorem total_le (B : List Int) : Total B ≤ H B.length := by
  have h := z_le (size B 0) (size B 1) (size B 2)
  unfold size at h
  rw [rows] at h
  exact h

def slot (P : List Copy) (e j : Int) := row Prod.snd j (Slice P e)

theorem slot_mem (D : Data B U V P) {e i j : Int} (ij : i = (j+e)%3)
    {p : Copy} (hp : p ∈ slot P e j) :
    p.1 ∈ row id i B ∧ p.2 ∈ row id j B := by
  obtain ⟨h,r⟩ := in_row.mp hp
  obtain ⟨a,s⟩ := in_row.mp h
  obtain ⟨x,y,_⟩ := D.fits p a
  unfold weight at s
  exact ⟨in_row.mpr ⟨x,by dsimp; omega⟩, in_row.mpr ⟨y,r⟩⟩

theorem slot_cap (D : Data B U V P) {e i j : Int} (ij : i = (j+e)%3) :
    (slot P e j).length ≤ size B i * size B j := by
  unfold size
  rw [← len_rect]
  exact lengthBound ((D.np.filter _).filter _) fun _ h => mem_rect.mpr (slot_mem D ij h)

theorem slot_width (D : Data B U V P) {e i j : Int} (ij : i = (j+e)%3)
    {W : List Int} (toW : ∀ p ∈ Slice P e, weight p ∈ W) :
    (slot P e j).length ≤ min (size B i) (size B j) * W.length := by
  have nd : (slot P e j).Nodup := (D.np.filter _).filter _
  have x := mapBound (R := rect (row id i B) W) nd (fun p => (p.1,weight p))
    (fun p h => mem_rect.mpr ⟨(slot_mem D ij h).1,toW _ (in_row.mp h).1⟩)
    (by intro p _ q _ eq; simp [weight] at eq; exact Prod.ext eq.1 (by omega))
  have y := mapBound (R := rect (row id j B) W) nd (fun p => (p.2,weight p))
    (fun p h => mem_rect.mpr ⟨(slot_mem D ij h).2,toW _ (in_row.mp h).1⟩)
    (by intro p _ q _ eq; simp [weight] at eq; exact Prod.ext (by omega) eq.1)
  rw [len_rect] at x y
  rcases Nat.le_total (size B i) (size B j) with h|h
  · rw [Nat.min_eq_left h]; exact x
  · rw [Nat.min_eq_right h]; exact y

theorem Data.inside_cap (D : Data B U V P) :
    cnt P 0 + 2 * Total B ≤ B.length*B.length := by
  have r := rows Prod.snd (Slice P 0)
  have s := rows id B
  have aux (j : Int) (hj : j = (j+0)%3) := slot_cap D hj
  have := aux 0 rfl
  have := aux 1 rfl
  have := aux 2 rfl
  unfold slot size at *
  unfold cnt Total Z size
  rw [← s]
  grind

theorem Data.outside_cap (D : Data B U V P) {e : Int} (he : e = 1 ∨ e = 2)
    {W : List Int} (toW : ∀ p ∈ Slice P e, weight p ∈ W) :
    cnt P e ≤ Total B ∧ cnt P e ≤ Match B * W.length := by
  have aux (i j : Int) (h : i = (j+e)%3) := And.intro (slot_cap D h) (slot_width D h toW)
  unfold cnt Total Z Match overlap
  rw [← rows Prod.snd (Slice P e)]
  rcases he with rfl|rfl
  · have := aux 1 0 rfl
    have := aux 2 1 rfl
    have := aux 0 2 rfl
    unfold slot at *
    simp only [Nat.mul_comm (size B 1) (size B 0),Nat.mul_comm (size B 2) (size B 1),
      Nat.mul_comm (size B 0) (size B 2),Nat.min_comm (size B 1) (size B 0),
      Nat.min_comm (size B 2) (size B 1),Nat.min_comm (size B 0) (size B 2),Nat.add_mul] at *
    omega
  · have := aux 2 0 rfl
    have := aux 0 1 rfl
    have := aux 1 2 rfl
    unfold slot at *
    simp only [Nat.add_mul]
    omega

end Green24
