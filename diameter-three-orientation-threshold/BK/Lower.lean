module

public import BK.Base

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n : ℕ} {x y a b z : V n} {G : Graph n} {D : Reln n}

/-- The clique omits x and y. The extra edges form a-x-y-b. -/
def ear (x y a b : V n) : Graph n where
  adj u v := u ≠ v ∧ ((u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y) ∨
    (u=a ∧ v=x) ∨ (u=x ∧ v=a) ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x) ∨
    (u=y ∧ v=b) ∨ (u=b ∧ v=y))
  sym := by intros; grind
  loop := by simp

lemma stubborn (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x)
    (by' : b ≠ y) (ab : a ≠ b) (zx : z ≠ x) (zy : z ≠ y) (za : z ≠ a)
    (zb : z ≠ b) : Sturdy (ear x y a b) := by
  intro P i j hi hj c d
  by_contra! no
  have same (u v : V n) (e : (ear x y a b).adj u v) :
      (P u ↔ P v) ∨ (u=c ∧ v=d) ∨ (v=c ∧ u=d) := by
    have := fun h k => no u v h k e
    have := fun h k => no v u h k ((ear x y a b).sym e)
    grind
  have tri (u v w : V n) (e : (ear x y a b).adj u v)
      (f : (ear x y a b).adj v w) (g : (ear x y a b).adj w u) : P u ↔ P v := by
    have := same u v e
    have := same v w f
    have := same w u g
    have := e.1
    have := f.1
    have := g.1
    grind
  have pab := tri a b z (by simp [ear]; grind) (by simp [ear]; grind) (by simp [ear]; grind)
  have pax := same a x (by simp [ear]; grind)
  have pxy := same x y (by simp [ear]; grind)
  have pyb := same y b (by simp [ear]; grind)
  have const (u : V n) : P u ↔ P a := by
    by_cases special : u=x ∨ u=y ∨ u=a ∨ u=b
    · grind
    exact tri u a b (by simp [ear]; grind) (by simp [ear]; grind) (by simp [ear]; grind)
  exact hj ((const j).mpr ((const i).mp hi))

lemma earSize (hn : 5 ≤ n) (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x)
    (by' : b ≠ y) : size (ear x y a b) = (n-2).choose 2 + 3 := by
  let G := ear x y a b
  let K := (univ : Finset (V n)).erase x
  let H := K.erase y
  have ky : y ∈ K := by simp [K,xy.symm]
  have ex : nb G univ x = {a,y} := by ext; simp [G,ear]; grind
  have ey : nb G K y = {b} := by ext; simp [G,ear,K]; grind
  have e : cost G H = 0 := by
    apply sum_eq_zero
    intro u hu
    simp [H,K] at hu
    apply card_eq_zero.mpr
    ext; simp [G,ear,H,K]; grind
  have f := formula G (by omega)
  have k := deg (G := G) (mem_univ x)
  have l := deg (G := G) ky
  rw [ex,card_univ,Fintype.card_fin] at k
  simp [ay] at k
  rw [ey,card_singleton] at l
  have ks : K.card + 1 = n := by simpa [V,K] using card_erase_add_one (mem_univ x)
  rw [del G (mem_univ x),del G ky,e] at f
  change size G = _
  unfold size
  omega

lemma exits (h : Three D x y) (ne : x ≠ y) : ∃ c, D x c := by
  rcases h with (e|e|⟨c,e,_⟩)|⟨c,e,_⟩
  · contradiction
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩

lemma backwards (h : Three D x y) : Three (fun a b => D b a) y x := by
  rcases h with (e|e|⟨c,i,j⟩)|⟨c,i,e|j|⟨d,j,k⟩⟩
  · exact .inl (.inl e.symm)
  · exact .inl (.inr (.inl e))
  · exact .inl (.inr (.inr ⟨_,j,i⟩))
  · subst c; exact .inl (.inr (.inl i))
  · exact .inl (.inr (.inr ⟨_,j,i⟩))
  · exact .inr ⟨_,k,.inr (.inr ⟨_,j,i⟩)⟩

lemma forced (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x)
    (by' : b ≠ y) (ab : a ≠ b) (zx : z ≠ x) (zy : z ≠ y) (za : z ≠ a)
    (zb : z ≠ b) (o : Orients (ear x y a b) D)
    (h : ∀ i j, Three D i j) (e : D x y) : False := by
  have xf (u) (k : D u x) : u = a := by
    have r := (o.1 _ _).mpr (.inl k)
    have := o.2 _ _ e
    simp [ear] at r
    grind
  have yf (u) (k : D y u) : u = b := by
    have r := (o.1 _ _).mpr (.inl k)
    have := o.2 _ _ e
    simp [ear] at r
    grind
  obtain ⟨i,hi⟩ := exits (backwards (h y x)) xy
  obtain ⟨j,hj⟩ := exits (h y x) xy.symm
  change D i x at hi
  have ea := xf i hi
  have eb := yf j hj
  subst i j
  have xo (u) (k : D x u) : u = y := by
    have r := (o.1 _ _).mpr (.inl k)
    have := o.2 _ _ hi
    simp [ear] at r
    grind
  have yi (u) (k : D u y) : u = x := by
    have r := (o.1 _ _).mpr (.inl k)
    have := o.2 _ _ hj
    simp [ear] at r
    grind
  have ba : D b a := by
    have k := h y x
    unfold Three Two at k
    grind
  have only (u) (k : D a u) : u=x := by
    have r := h u y
    have := o.2 _ _ ba
    have := o.2 _ _ k
    unfold Three Two at r
    grind
  have k := h a z
  unfold Three Two at k
  grind

lemma obstruction (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x)
    (by' : b ≠ y) (ab : a ≠ b) (zx : z ≠ x) (zy : z ≠ y) (za : z ≠ a)
    (zb : z ≠ b) : ¬ Wins (ear x y a b) := by
  rintro ⟨D,o,h⟩
  rcases (o.1 x y).mp (by simp [ear,xy]) with e|e
  · exact forced xy ax ay bx by' ab zx zy za zb o h e
  · have rev : Orients (ear x y a b) (fun u v => D v u) :=
      ⟨fun i j => (o.1 i j).trans or_comm,fun i j => o.2 j i⟩
    exact forced xy ax ay bx by' ab zx zy za zb rev (fun i j => backwards (h j i)) e

theorem sharpness (hn : 5 ≤ n) : ∃ G : Graph n, Sturdy G ∧
    size G = (n-2).choose 2 + 3 ∧ ¬ Wins G := by
  let x : V n := ⟨0,by omega⟩
  let y : V n := ⟨1,by omega⟩
  let a : V n := ⟨2,by omega⟩
  let b : V n := ⟨3,by omega⟩
  let z : V n := ⟨4,by omega⟩
  refine ⟨ear x y a b,stubborn (z := z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    earSize hn ?_ ?_ ?_ ?_ ?_,obstruction (z := z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [x,y,a,b,z,Fin.ext_iff]
