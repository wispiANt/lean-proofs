module

public import Weighted.Shift

@[expose] public section

open Finset
namespace Weighted
variable {n : ℕ} {H : Family n} {x y : Fin n}

lemma in_supp {T : PointSet n} (hT : T ∈ H) : T ⊆ supp H :=
  fun _ hx => mem_biUnion.mpr ⟨T,hT,hx⟩

lemma hit3 {a b c : Fin n} {T : PointSet n} (h : Cross H H)
    (ht : T ∈ H) (e : {a,b,c} ∈ H) : a ∈ T ∨ b ∈ T ∨ c ∈ T := by
  have d := h _ e _ ht; simp at d; tauto

lemma split3 {T : PointSet n} (ht : #T = 3) (hx : x ∈ T) :
    ∃ a b, x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ T = {x,a,b} := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := card_eq_three.mp ht
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,_,d,e,f,rfl⟩
  · exact ⟨_,_,d.symm,f,e,by ext; simp; tauto⟩
  exact ⟨_,_,e.symm,f.symm,d,by ext; simp; tauto⟩

/-- Avoiding the two leaves forces a disjoint edge in the link.
In particular, a star link would give a cover by the center and a leaf. -/
lemma TripleSystem.matching (h : TripleSystem H) (hx : x ∈ supp H) :
    ∃ a b c d, {x,a,b} ∈ H ∧ {x,c,d} ∈ H ∧
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ a ≠ b ∧ c ≠ d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,xa,xb,ab,rfl⟩ := split3 (h.size _ ht) xt
  obtain ⟨U,hu,au,bu⟩ := h.miss a b
  obtain ⟨c,d,xc,xd,cd,rfl⟩ := split3 (h.size _ hu)
    ((hit3 h.meet hu ht).resolve_right (not_or.mpr ⟨au,bu⟩))
  simp only [mem_insert,mem_singleton] at au bu
  exact ⟨_,_,_,_,ht,hu,xa,xb,xc,xd,ab,cd,by tauto,by tauto,by tauto,by tauto⟩

def Linked (H : Family n) (x y : Fin n) := ∃ T ∈ H, x ∈ T ∧ y ∈ T

lemma TripleSystem.grid (h : TripleSystem H) (hx : x ∈ supp H) (hy : y ∈ supp H)
    (hn : ¬ Linked H x y) :
    ∃ a b c d, {x,a,b} ∈ H ∧ {x,c,d} ∈ H ∧ {y,a,c} ∈ H ∧ {y,b,d} ∈ H ∧
      a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨a,b,c,d,A,B,_,_,_,_,ab,cd,ac,ad,bc,bd⟩ := h.matching hx
  obtain ⟨e,f,g,i,E,G,_,_,_,_,ef,gi,eg,ei,fg,fi⟩ := h.matching hy
  have ax : x ∉ ({y,e,f} : PointSet n) := fun m => hn ⟨_,E,m,by simp⟩
  have bx : x ∉ ({y,g,i} : PointSet n) := fun m => hn ⟨_,G,m,by simp⟩
  have ay : y ∉ ({x,a,b} : PointSet n) := fun m => hn ⟨_,A,by simp,m⟩
  have by' : y ∉ ({x,c,d} : PointSet n) := fun m => hn ⟨_,B,by simp,m⟩
  have t := (hit3 h.meet E A).resolve_left ax
  have u := (hit3 h.meet E B).resolve_left ax
  have v := (hit3 h.meet G A).resolve_left bx
  have w := (hit3 h.meet G B).resolve_left bx
  simp only [mem_insert,mem_singleton] at ay by' t u v w
  have cases : ({y,a,c} ∈ H ∧ {y,b,d} ∈ H) ∨ ({y,a,d} ∈ H ∧ {y,b,c} ∈ H) := by
    have E' : {y,f,e} ∈ H := by rwa [pair_comm f e]
    have G' : {y,i,g} ∈ H := by rwa [pair_comm i g]
    grind
  rcases cases with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨_,_,_,_,A,B,p,q,ab,cd,ac,ad,bc,bd⟩
  rw [pair_comm c d] at B
  exact ⟨_,_,_,_,A,B,p,q,ab,cd.symm,ad,ac,bd,bc⟩

lemma diagonal {z a b c d : Fin n} (h : TripleSystem H)
    (A : {x,a,b} ∈ H) (B : {x,c,d} ∈ H) (C : {y,a,c} ∈ H) (D : {y,b,d} ∈ H)
    (xy : ¬ Linked H x y) (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hz : z ∉ ({x,y,a,b,c,d} : PointSet n)) :
    ∀ T ∈ H, z ∈ T → T = {z,a,d} ∨ T = {z,b,c} := by
  intro T ht zt
  obtain ⟨i,j,_,_,_,rfl⟩ := split3 (h.size _ ht) zt
  have t := hit3 h.meet ht A
  have u := hit3 h.meet ht B
  have v := hit3 h.meet ht C
  have w := hit3 h.meet ht D
  have p : x ∉ ({y,a,c} : PointSet n) := fun m => xy ⟨_,C,m,by simp⟩
  have q : x ∉ ({y,b,d} : PointSet n) := fun m => xy ⟨_,D,m,by simp⟩
  have r : y ∉ ({x,a,b} : PointSet n) := fun m => xy ⟨_,A,by simp,m⟩
  have s : y ∉ ({x,c,d} : PointSet n) := fun m => xy ⟨_,B,by simp,m⟩
  have l : ¬ (x ∈ ({z,i,j} : PointSet n) ∧ y ∈ ({z,i,j} : PointSet n)) :=
    fun m => xy ⟨_,ht,m⟩
  simp only [mem_insert,mem_singleton] at hz t u v w p q r s l
  have := pair_comm i j
  grind (splits := 20) only

lemma two_incident {z : Fin n} {P Q : PointSet n} (h : TripleSystem H)
    (hz : z ∈ supp H) (g : ∀ T ∈ H, z ∈ T → T = P ∨ T = Q) :
    P ∈ H ∧ Q ∈ H ∧ deg H z = 2 := by
  obtain ⟨a,b,c,d,A,B,xa,_,_,_,_,_,ac,ad,_,_⟩ := h.matching hz
  have ne : ({z,a,b} : PointSet n) ≠ {z,c,d} := by
    intro he
    have ha : a ∈ ({z,c,d} : PointSet n) := he ▸ (by simp : a ∈ ({z,a,b} : PointSet n))
    simp [xa.symm,ac,ad] at ha
  have e : H.filter (fun X => z ∈ X) = {P,Q} := by
    ext T
    rw [mem_filter,mem_insert,mem_singleton]
    have p := g _ A (by simp)
    have q := g _ B (by simp)
    have t := g T
    have za : z ∈ ({z,a,b} : PointSet n) := by simp
    have zb : z ∈ ({z,c,d} : PointSet n) := by simp
    grind
  have p := g _ A (by simp)
  have q := g _ B (by simp)
  unfold deg
  rw [e]
  have pq : P ≠ Q := by grind
  exact ⟨by grind,by grind,by simp [pq]⟩

lemma TripleSystem.missing (h : TripleSystem H) (hs : 7 ≤ #(supp H))
    (hx : x ∈ supp H) (hy : y ∈ supp H) (hn : ¬ Linked H x y) :
    #(supp H) = 7 ∧ ∃ Z ⊆ supp H, #Z = 3 ∧ ∀ z ∈ Z, deg H z = 2 := by
  obtain ⟨a,b,c,d,A,B,C,D,ab,cd,ac,ad,bc,bd⟩ := h.grid hx hy hn
  let R : PointSet n := {x,y,a,b,c,d}
  have size : #R ≤ 6 := by
    have := card_insert_le x ({y,a,b,c,d} : PointSet n)
    have := card_insert_le y ({a,b,c,d} : PointSet n)
    have := card_insert_le a ({b,c,d} : PointSet n)
    have := card_le_three (a := b) (b := c) (c := d)
    unfold R
    omega
  obtain ⟨z,hz,zr⟩ := not_subset.mp (show ¬supp H ⊆ R by
    intro m; have := card_le_card m; omega)
  have diag := fun {w : Fin n} (hw : w ∉ R) =>
    diagonal h A B C D hn ab cd ac ad bc bd hw
  obtain ⟨E,F,dz⟩ := two_incident h hz (diag zr)
  have sub : supp H ⊆ insert z R := by
    intro w hw
    by_cases wr : w ∈ R
    · exact mem_insert_of_mem wr
    obtain ⟨G,-⟩ := two_incident h hw (diag wr)
    have t := hit3 h.meet G F
    simp only [R,mem_insert,mem_singleton] at t zr wr ⊢
    grind only
  have p : x ∉ ({y,a,c} : PointSet n) := fun m => hn ⟨_,C,m,by simp⟩
  have q : x ∉ ({y,b,d} : PointSet n) := fun m => hn ⟨_,D,m,by simp⟩
  have r : y ∉ ({x,a,b} : PointSet n) := fun m => hn ⟨_,A,by simp,m⟩
  have s : y ∉ ({x,c,d} : PointSet n) := fun m => hn ⟨_,B,by simp,m⟩
  have un : ∀ u, u ∉ ({z,a,b,c,d} : PointSet n) → ¬Linked H u z := by
    rintro u hu ⟨T,ht,ut,zt⟩
    rcases diag zr _ ht zt with rfl|rfl <;>
      simp only [mem_insert,mem_singleton] at hu ut <;> tauto
  simp only [R,mem_insert,mem_singleton] at p q r s zr
  have ux : x ∉ ({z,a,b,c,d} : PointSet n) := by simp only [mem_insert,mem_singleton]; grind
  have uy : y ∉ ({z,a,b,c,d} : PointSet n) := by simp only [mem_insert,mem_singleton]; grind
  have dx := (two_incident h hx (diagonal h C (show {y,d,b} ∈ H by rwa [pair_comm d b]) E (show {z,c,b} ∈ H by rwa [pair_comm c b])
    (un y uy) ac bd.symm ad ab cd bc.symm (by simp only [mem_insert,mem_singleton]; grind))).2.2
  have dy := (two_incident h hy (diagonal h A (show {x,d,c} ∈ H by rwa [pair_comm d c]) E F
    (un x ux) ab cd.symm ad ac bd bc (by simp only [mem_insert,mem_singleton]; grind))).2.2
  refine ⟨by have := card_le_card sub; have := card_insert_le z R; omega,
    {x,y,z}, by intro i m; simp only [mem_insert,mem_singleton] at m; grind, card_eq_three.mpr ⟨x,y,z,by grind,by grind,by grind,rfl⟩, ?_⟩
  simp [dx,dy,dz]
end Weighted
