module

public import Green24.Kernel
public import Green24.Descent

@[expose] public section

namespace Green24

/-- A cell records the two second digits of a chosen parity and the
whole opposite parity. The target cells use the digits of -w. -/
structure Cell where
  x : Nat
  y : Nat
  d : Nat
deriving Repr, DecidableEq

def Cell.c (a : Cell) := a.x+a.y
def Cell.mass (a : Cell) := a.c+a.d

def parity (p x : Int) := decide (x%2=p)
def digit (p x : Int) := decide (x%4=p)
def major (p : Int) (A : List Int) := A.filter (parity p)
def minor (p : Int) (A : List Int) := A.filter fun x => !parity p x
def low (p : Int) (A : List Int) := (major p A).filter (digit p)
def high (p : Int) (A : List Int) := (major p A).filter fun x => !digit p x

def cell (p : Int) (A : List Int) : Cell :=
  ⟨(low p A).length,(high p A).length,(minor p A).length⟩

@[simp] theorem cell_c (p : Int) (A : List Int) :
    (cell p A).c = (major p A).length := cut_length _ (digit p)
@[simp] theorem cell_mass (p : Int) (A : List Int) :
    (cell p A).mass = A.length := by
  rw [Cell.mass,cell_c]
  exact cut_length A (parity p)

def joint (i j w : Cell) :=
  smaller (kernel i.c j.mass w.c)
    (kernel i.x j.c w.x + kernel i.y j.c w.y +
     kernel i.x j.d w.y + kernel i.y j.d w.x) + kernel i.d j.mass w.d

/-- For x in the chosen parity the second digit of -(x+2y)
agrees with x exactly when y has the chosen parity. -/
private theorem bits {x y p : Int} (px : parity p x = true) :
    digit p (-(x+2*y)) = (digit p x == parity p y) := by
  simp [parity,digit] at *
  by_cases a : x%4=p <;> by_cases b : y%2=p <;> simp [a,b] <;> omega

private theorem first_bit (x y p : Int) : parity p (-(x+2*y)) = parity p x := by
  simp [parity]

/-- Bound the two contributions from one second digit of x. -/
private theorem refined {A B T : List Int} {P : List Copy}
    (p : Int) (nd : P.Nodup) (ok : ∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B ∧ -weight q ∈ T)
    (b : Bool) (bit : ∀ q ∈ P, parity p q.1 = true ∧ digit p q.1 = b) :
    P.length ≤ kernel A.length (major p B).length
      (if b then (low p T).length else (high p T).length) +
      kernel A.length (minor p B).length
      (if b then (high p T).length else (low p T).length) := by
  let f (q : Copy) := parity p q.2
  have aux (t : Bool) (S R : List Int)
      (hs : ∀ x ∈ B, parity p x = t → x ∈ S)
      (hr : ∀ x ∈ T, parity p x = true → digit p x = (b == t) → x ∈ R) :
      (P.filter (fun q => f q == t)).length ≤ kernel A.length S.length R.length := by
    rw [← List.length_map (f := fun x : Int => -x) (as := R)]
    apply kernel_cap (nd.filter _)
    intro q h
    obtain ⟨hq,e⟩ := List.mem_filter.mp h
    have eq : parity p q.2 = t := by simpa [f] using e
    obtain ⟨x,y,w⟩ := ok _ hq
    obtain ⟨a,d⟩ := bit _ hq
    refine ⟨x,hs _ y eq,List.mem_map.mpr ⟨_,hr _ w ?_ ?_,by simp⟩⟩
    · exact (first_bit _ _ _).trans a
    · unfold weight
      rw [bits a,d,eq]
  rw [← cut_length P f]
  apply Nat.add_le_add
  · have h := aux true (major p B) (if b then low p T else high p T)
      (fun x hx e => List.mem_filter.mpr ⟨hx,e⟩)
      (by intro x hx a d; cases b <;> simp [low,high,major,hx,a,d])
    simpa [apply_ite List.length] using h
  · have h := aux false (minor p B) (if b then high p T else low p T)
      (fun x hx e => List.mem_filter.mpr ⟨hx,by simp [e]⟩)
      (by intro x hx a d; cases b <;> simp [low,high,major,hx,a,d])
    cases b <;> simpa using h

theorem digit_bound {A B T : List Int} {P : List Copy}
    (p : Int) (nd : P.Nodup) (ok : ∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B ∧ -weight q ∈ T) :
    P.length ≤ joint (cell p A) (cell p B) (cell p T) := by
  let f (q : Copy) := parity p q.1
  let Q := P.filter f
  let R := P.filter (fun q => !f q)
  have qok : ∀ q ∈ Q, q.1 ∈ major p A ∧ q.2 ∈ B ∧ -weight q ∈ major p T := by
    intro q h
    obtain ⟨hq,e⟩ := List.mem_filter.mp h
    obtain ⟨x,y,w⟩ := ok q hq
    exact ⟨List.mem_filter.mpr ⟨x,e⟩,y,List.mem_filter.mpr ⟨w,(first_bit _ _ _).trans e⟩⟩
  have simple {L : List Copy} (S W : List Int) (nl : L.Nodup)
      (h : ∀ q ∈ L, q.1 ∈ S ∧ q.2 ∈ B ∧ -weight q ∈ W) :
      L.length ≤ kernel S.length B.length W.length := by
    rw [← List.length_map (f := fun x : Int => -x) (as := W)]
    apply kernel_cap nl
    intro q hq
    obtain ⟨x,y,w⟩ := h _ hq
    exact ⟨x,y,List.mem_map.mpr ⟨_,w,by simp⟩⟩
  have qa := simple _ _ (nd.filter _) qok
  have rb : R.length ≤ kernel (minor p A).length B.length (minor p T).length := by
    apply simple _ _ (nd.filter _)
    intro q h
    obtain ⟨hq,e⟩ := List.mem_filter.mp h
    obtain ⟨x,y,w⟩ := ok q hq
    exact ⟨List.mem_filter.mpr ⟨x,e⟩,y,List.mem_filter.mpr ⟨w,by unfold weight; rw [first_bit]; exact e⟩⟩
  let g (q : Copy) := digit p q.1
  have part (b : Bool) :
      let L := Q.filter fun q => g q == b
      let S := if b then low p A else high p A
      L.length ≤ kernel S.length (major p B).length
        (if b then (low p T).length else (high p T).length) +
        kernel S.length (minor p B).length
        (if b then (high p T).length else (low p T).length) := by
    apply refined p ((nd.filter _).filter _) _ b
    · intro q h
      obtain ⟨hq,d⟩ := List.mem_filter.mp h
      obtain ⟨a,e⟩ := List.mem_filter.mp hq
      exact ⟨e,by simpa [g] using d⟩
    · intro q h
      obtain ⟨hq,d⟩ := List.mem_filter.mp h
      obtain ⟨a,e⟩ := List.mem_filter.mp hq
      obtain ⟨x,y,w⟩ := ok q a
      refine ⟨?_,y,w⟩
      have z : digit p q.1 = b := by simpa [g] using d
      have u : q.1 ∈ major p A := List.mem_filter.mpr ⟨x,e⟩
      cases b <;> simp [low,high,u,z]
  have l := part true
  have h := part false
  simp at l h
  have a : Q.length + R.length = P.length := cut_length _ _
  have b := cut_length Q g
  unfold joint
  rw [smaller_eq]
  simp only [cell_c,cell_mass]
  unfold cell
  dsimp only
  rw [← a]
  apply Nat.add_le_add _ rb
  refine Nat.le_min.mpr ⟨qa,?_⟩
  rw [← b]
  exact Nat.le_trans (Nat.add_le_add l h) (by omega)


structure Profile where
  a : Cell
  b : Cell
  c : Cell
deriving Repr

def Profile.sum (h : Profile) : Cell :=
  ⟨h.a.x+h.b.x+h.c.x,h.a.y+h.b.y+h.c.y,h.a.d+h.b.d+h.c.d⟩

def Profile.inner (h : Profile) :=
  joint h.a h.a h.sum + joint h.b h.b h.sum + joint h.c h.c h.sum

def Profile.left (h : Profile) (w : Cell) :=
  joint h.b h.a w + joint h.c h.b w + joint h.a h.c w

def Profile.right (h : Profile) (w : Cell) :=
  joint h.c h.a w + joint h.a h.b w + joint h.b h.c w

def profile (p : Int) (B : List Int) : Profile :=
  ⟨cell p (row id 0 B),cell p (row id 1 B),cell p (row id 2 B)⟩

private theorem row_filter (r : Int) (B : List Int) (f : Int → Bool) :
    row id r (B.filter f) = (row id r B).filter f := by
  simp only [row,List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

theorem profile_sum (p : Int) (B : List Int) :
    (profile p B).sum = cell p B := by
  have x := rows id (low p B)
  have y := rows id (high p B)
  have d := rows id (minor p B)
  simp only [low,high,major,minor,row_filter] at x y d
  unfold profile Profile.sum cell
  dsimp only
  rw [show (low p (row id 0 B)).length + (low p (row id 1 B)).length +
      (low p (row id 2 B)).length = _ from x]
  congr 1

def negs (W : List Int) := W.map fun w => -w
def triple (B : List Int) := B.map fun z => -(3*z)

theorem triple_cell (p : Int) (B : List Int) : cell p (triple B) = cell p B := by
  have a : (parity p ∘ (fun z => -(3*z))) = parity p := by
    funext z; simp [parity]; omega
  have b : (digit p ∘ (fun z => -(3*z))) = digit p := by
    funext z; simp [digit]; omega
  have d : ((fun x => !parity p x) ∘ (fun z => -(3*z))) = (fun x => !parity p x) :=
    congrArg (fun f x => !f x) a
  have e : ((fun x => !digit p x) ∘ (fun z => -(3*z))) = (fun x => !digit p x) :=
    congrArg (fun f x => !f x) b
  simp only [cell,low,high,minor,major,triple,List.filter_map,a,b,d,e,List.length_map]

variable {B U V : List Int} {P : List Copy}

theorem Data.profile_caps (D : Data B U V P) (p : Int) :
    let h := profile p B
    cnt P 0 ≤ h.inner ∧ cnt P 1 ≤ h.left (cell p (negs U)) ∧
    cnt P 2 ≤ h.right (cell p (negs V)) := by
  have aux (e i j : Int) (ij : i = (j+e)%3) (T : List Int)
      (toT : ∀ q ∈ Slice P e, -weight q ∈ T) :
      (slot P e j).length ≤ joint (cell p (row id i B)) (cell p (row id j B)) (cell p T) := by
    apply digit_bound p ((D.np.filter _).filter _)
    intro q h
    obtain ⟨a,b⟩ := slot_mem D ij h
    exact ⟨a,b,toT q (in_row.mp h).1⟩
  have t : ∀ q ∈ Slice P 0, -weight q ∈ triple B := by
    intro q h
    obtain ⟨z,hz,eq⟩ := D.inside h
    exact List.mem_map.mpr ⟨z,hz,by rw [eq]⟩
  have u : ∀ q ∈ Slice P 1, -weight q ∈ negs U :=
    fun q h => List.mem_map.mpr ⟨_,D.first h,rfl⟩
  have v : ∀ q ∈ Slice P 2, -weight q ∈ negs V :=
    fun q h => List.mem_map.mpr ⟨_,D.second h,rfl⟩
  dsimp only
  unfold cnt
  rw [← rows Prod.snd (Slice P 0), ← rows Prod.snd (Slice P 1), ← rows Prod.snd (Slice P 2)]
  refine ⟨?_, Nat.add_le_add (Nat.add_le_add (aux 1 1 0 rfl _ u) (aux 1 2 1 rfl _ u))
    (aux 1 0 2 rfl _ u), Nat.add_le_add (Nat.add_le_add (aux 2 2 0 rfl _ v)
    (aux 2 0 1 rfl _ v)) (aux 2 1 2 rfl _ v)⟩
  rw [Profile.inner,profile_sum,← triple_cell p B]
  exact Nat.add_le_add (Nat.add_le_add (aux 0 0 0 rfl _ t) (aux 0 1 1 rfl _ t))
    (aux 0 2 2 rfl _ t)

end Green24
