module

public import Green24.Branch

@[expose] public section

namespace Green24

variable {B U V : List Int} {P : List Copy}

def block (p e : Int) (a b : Bool) (P : List Copy) :=
  ((Slice P e).filter (fun q => parity p q.1 == a)).filter
    (fun q => parity p q.2 == b)

def col (p : Int) (a : Bool) (B : List Int) := B.filter fun x => parity p x == a

@[simp] theorem col_true (p : Int) (B : List Int) : col p true B = major p B := by
  simp [col,major]

@[simp] theorem col_false (p : Int) (B : List Int) : col p false B = minor p B := by
  simp [col,minor]

theorem block_nd (D : Data B U V P) (p e : Int) (a b : Bool) :
    (block p e a b P).Nodup := ((D.np.filter _).filter _).filter _

theorem block_mem (D : Data B U V P) {p e : Int} {a b : Bool}
    {q : Copy} (hq : q ∈ block p e a b P) :
    q.1 ∈ col p a B ∧ q.2 ∈ col p b B ∧ q ∈ Slice P e := by
  obtain ⟨h,y⟩ := List.mem_filter.mp hq
  obtain ⟨t,x⟩ := List.mem_filter.mp h
  obtain ⟨i,j,_⟩ := D.fits q (in_row.mp t).1
  exact ⟨List.mem_filter.mpr ⟨i,x⟩,List.mem_filter.mpr ⟨j,y⟩,t⟩

theorem blocks (P : List Copy) (p e : Int) :
    cnt P e = (block p e true true P).length + (block p e true false P).length +
      ((block p e false true P).length + (block p e false false P).length) := by
  have both (L : List Copy) (f : Copy → Bool) :
      (L.filter fun x => f x == true).length +
      (L.filter fun x => f x == false).length = L.length := by
    simpa using cut_length L f
  unfold block cnt
  rw [both _ (fun q => parity p q.2),both _ (fun q => parity p q.2),both _ (fun q => parity p q.1)]

theorem block_inside (D : Data B U V P) {p : Int} {a b : Bool}
    {q : Copy} (h : q ∈ block p 0 a b P) :
    q.1 ∈ col p a B ∧ q.2 ∈ col p b B ∧
      ∃ z ∈ col p a B, weight q = 3*z := by
  obtain ⟨x,y,t⟩ := block_mem D h
  obtain ⟨z,hz,e⟩ := D.inside t
  have eq : parity p z = parity p q.1 := by
    unfold weight at e
    simp [parity]; omega
  exact ⟨x,y,z,List.mem_filter.mpr ⟨hz,by rw [eq]; exact (List.mem_filter.mp x).2⟩,e⟩

theorem block_external (D : Data B U V P) {W : List Int} {e : Int} (p : Int)
    (nw : W.Nodup) (r : ∀ w ∈ W, w%3 = e) (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
    External (col p true B) (major p W) e (block p e true true P) := by
  refine ⟨nw.filter _,block_nd D _ _ _ _,fun w h => r _ (List.mem_filter.mp h).1,?_⟩
  intro q h
  obtain ⟨x,y,t⟩ := block_mem D h
  have eq : parity p (weight q) = parity p q.1 := by simp [parity,weight]
  exact ⟨x,y,List.mem_filter.mpr ⟨toW _ t,by rw [eq]; simpa using (List.mem_filter.mp x).2⟩⟩

def dot (A B : List Int) :=
  size A 0 * size B 0 + size A 1 * size B 1 + size A 2 * size B 2

theorem cross_rows (D : Data B U V P) (p : Int) (a b : Bool) :
    (block p 0 a b P).length ≤ dot (col p a B) (col p b B) := by
  let L := block p 0 a b P
  have cap (i : Int) : (row Prod.fst i L).length ≤ size (col p a B) i * size (col p b B) i := by
    unfold size
    rw [← len_rect]
    apply lengthBound ((block_nd D p 0 a b).filter _)
    intro q h
    obtain ⟨hq,r⟩ := in_row.mp h
    obtain ⟨x,y,z,_,e⟩ := block_inside D hq
    unfold weight at e
    exact mem_rect.mpr ⟨in_row.mpr ⟨x,r⟩,in_row.mpr ⟨y,by dsimp; omega⟩⟩
  rw [← rows Prod.fst (block p 0 a b P)]
  exact Nat.add_le_add (Nat.add_le_add (cap 0) (cap 1)) (cap 2)

/-- Opposite second digits for x and z when x and y differ in parity. -/
theorem cross_digits (D : Data B U V P) (p : Int) :
    let d := (col p false B).length
    (block p 0 false true P).length ≤ d*d/2 := by
  let S := col p false B
  let lo (x : Int) := decide (x%4 < 2)
  let A := S.filter lo
  let E := S.filter fun x => !lo x
  let f (q : Copy) : Copy := (q.1,weight q / 3)
  have into : ∀ q ∈ block p 0 false true P, f q ∈ rect A E ++ rect E A := by
    intro q h
    obtain ⟨x,y,z,hz,e⟩ := block_inside D h
    have a : q.1%2 ≠ p := by simpa [parity] using (List.mem_filter.mp x).2
    have b : q.2%2 = p := by simpa [parity] using (List.mem_filter.mp y).2
    have v : weight q / 3 = z := by omega
    unfold weight at e
    change q.1 ∈ S at x
    change z ∈ S at hz
    simp [f,v,A,E,lo,x,hz]
    have diff : (q.1-z)%4 = 2 := by
      have : z%2 ≠ q.2%2 := by omega
      have eq : q.1-z = 2*(z-q.2) := by omega
      rw [eq]; omega
    have r := Int.emod_add_mul_ediv (q.1-z) 4
    have rx := Int.emod_add_mul_ediv q.1 4
    have rz := Int.emod_add_mul_ediv z 4
    omega
  have h := mapBound (block_nd D p 0 false true) f into (by
    intro q h r g eq
    obtain ⟨_,_,z,_,e⟩ := block_inside D h
    obtain ⟨_,_,w,_,u⟩ := block_inside D g
    simp [f,weight] at eq
    unfold weight at e u
    exact Prod.ext eq.1 (by omega))
  rw [List.length_append,len_rect,len_rect,Nat.mul_comm E.length A.length] at h
  have s : A.length+E.length = S.length := cut_length S lo
  have sq (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
    rcases Nat.le_total x y with h|h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      have : (x+(x+z))*(x+(x+z)) = 4*(x*(x+z))+z*z := by grind
      omega
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      have : (y+z+y)*(y+z+y) = 4*((y+z)*y)+z*z := by grind
      omega
  have u := sq A.length E.length
  rw [s] at u
  change _ ≤ S.length*S.length/2
  omega

def penalty (P : List Copy) (p e : Int) (B W : List Int) :=
  (block p e true true P).length - allowance (major p B).length (major p W).length

/-- The budget for the branch test with both positive parts retained.
Dropping the penalties gives the second internal bound of EXACT (4). -/
theorem Data.branch (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (cp : 0 < (major p B).length) (dp : 0 < (minor p B).length) :
    let c := (major p B).length
    let d := (minor p B).length
    cnt P 0 + penalty P p 1 B U + penalty P p 2 B V ≤
      K c + K d + dot (major p B) (minor p B) + d*d/2 := by
  have s : (major p B).length + (minor p B).length = B.length := cut_length _ _
  have cs : StrengthenedBelow ((col p true B).length+1) :=
    shorter (by rw [col_true]; omega) st
  have ds : StrengthenedBelow (col p false B).length :=
    shorter (by rw [col_false]; omega) st
  have t := branch_gain cs (D.nb.filter _) (by simpa using cp)
    (block_nd D p 0 true true) (fun _ h => block_inside D h)
    (block_external D p D.nu D.ru (fun _ => D.first))
    (block_external D p D.nv D.rv (fun _ => D.second))
  have q := bound_internal ds (D.nb.filter _) (by simpa using dp)
    (block_nd D p 0 false false) (fun _ h => block_inside D h)
  have a := cross_rows D p true false
  have b := cross_digits D p
  simp only [col_true,col_false] at t q a b
  dsimp only
  unfold penalty
  rw [blocks P p 0]
  omega

end Green24
