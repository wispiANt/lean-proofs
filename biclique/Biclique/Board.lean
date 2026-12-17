module
public import Biclique.Joint
public import Biclique.Exact
public import Biclique.Rows
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B I C : Type} [Fintype B] [Fintype I] [Fintype C]
  {X Y : Family B} {r s n d D k : ℕ}

def Left (X : Family B) (site : I → B) (menu : I → Finset C) (l : C → I) :=
  ∃ x, X x ∧ ∃ p : B → I, (∀ v ∈ x, site (p v) = v) ∧
    ∀ c i, l c = i ↔ site i ∈ x ∧ p (site i) = i ∧ c ∈ menu i

def Right (Y : Family B) (site : I → B) (menu : I → Finset C) (q : C → I) :=
  ∃ y, Y y ∧ Function.Injective q ∧ (∀ c, c ∈ menu (q c)) ∧
    ∀ i, site i ∈ y ↔ ∃ c, q c = i

variable {site : I → B} {menu : I → Finset C}
omit [Fintype I] [Fintype C] in
theorem meet (h : Loom X Y r s n d) {l q : C → I}
    (hl : Left X site menu l) (hq : Right Y site menu q) :
    ∃! c, l c = q c := by
  obtain ⟨x,hx,p,hp,el⟩ := hl
  obtain ⟨y,hy,inj,m,eq⟩ := hq
  obtain ⟨v,⟨vx,vy⟩,u⟩ := h.cross _ _ hx hy
  obtain ⟨c,hc⟩ := (eq (p v)).mp (by rwa [hp v vx])
  refine ⟨c,(el _ _).mpr ⟨by rwa [hc,hp v vx],by rw [hc,hp v vx],m c⟩,?_⟩
  intro j hj
  obtain ⟨jx,pj,_⟩ := (el _ _).mp hj
  have e := u (site (q j)) ⟨jx,(eq _).mpr ⟨j,rfl⟩⟩
  rw [e] at pj
  exact inj (pj.symm.trans hc.symm)

noncomputable def over (site : I → B) (y : Finset B) :=
  univ.filter fun i => site i ∈ y

omit [Fintype B] [Fintype C] in
theorem right_of_match {y : Finset B} (hy : Y y)
    (e : ↥(over site y) ≃ C) (ok : ∀ j, e j ∈ menu j.val) :
    Right Y site menu (fun c => (e.symm c).val) := by
  refine ⟨y,hy,fun _ _ a => e.symm.injective (Subtype.ext a),?_,?_⟩
  · intro c; simpa using ok (e.symm c)
  intro i
  constructor
  · intro hi
    let j : ↥(over site y) := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨e j,by simp [j]⟩
  rintro ⟨c,rfl⟩
  exact (mem_filter.mp (e.symm c).property).2

def Blocks (P : (C → I) → Prop) (S : Finset (I × C)) :=
  ∀ l, P l → ∃ c, (l c,c) ∈ S

theorem boards_to_words
    (h : Loom X Y r s n d) (hc : Fintype.card C = k)
    (someCell : ∃ i, ∃ c, c ∈ menu i)
    (ls : ∀ i, ∀ c ∈ menu i, ∃ l, Left X site menu l ∧ l c = i)
    (rs : ∀ i, ∀ c ∈ menu i, ∃ q, Right Y site menu q ∧ q c = i)
    (hard : ∀ S, Blocks (Left X site menu) S → Blocks (Right Y site menu) S →
      2*k-1 ≤ S.card) : Obstruction k := by
  classical
  obtain ⟨i,c,m⟩ := someCell
  obtain ⟨l,hl,_⟩ := ls i c m
  obtain ⟨q,hq,_⟩ := rs i c m
  refine ⟨{l // Left X site menu l},{q // Right Y site menu q},C,I,
    inferInstance,inferInstance,inferInstance,inferInstance,⟨⟨l,hl⟩⟩,⟨⟨q,hq⟩⟩,
    Subtype.val,Subtype.val,hc,fun a b => meet h a.property b.property,?_,?_,?_⟩
  · intro a j
    obtain ⟨_,_,_,_,ha⟩ := a.property
    obtain ⟨b,hb,e⟩ := rs _ j ((ha j _).mp rfl).2.2
    exact ⟨⟨b,hb⟩,e.symm⟩
  · intro b j
    obtain ⟨_,_,_,hb,_⟩ := b.property
    obtain ⟨a,ha,e⟩ := ls _ j (hb j)
    exact ⟨⟨a,ha⟩,e⟩
  exact fun S a b => hard S (fun l hl => a ⟨l,hl⟩) (fun q hq => b ⟨q,hq⟩)
end Biclique
