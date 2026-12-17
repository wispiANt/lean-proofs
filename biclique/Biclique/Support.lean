module
public import Biclique.Slots
public import Biclique.Layout
public import Biclique.Concrete

@[expose] public section
namespace Biclique.Menu.Quotas
open Finset Permutation
open scoped Classical
variable {B : Type} [Fintype B] {X Y : Family B}
  {C r R s k n d : ℕ} (Q : Quotas X C r R k) (b : B → ℕ)

omit [Fintype B] in
/-- A partition by the selected rows determines a left word. -/
theorem wordOfRows (x : Finset B) (hx : X x) (j : ∀ v, Fin (b v))
    (part : ∀ g : Q.Group, ∃! v, v ∈ x ∧ g ∈ Q.labels b ⟨v,j v⟩) :
    ∃ l, Left X Sigma.fst (Q.menu b) l ∧
      (∀ c, ∃ v ∈ x, l c = ⟨v,j v⟩) ∧
      ∀ v ∈ x, ∀ c ∈ Q.menu b ⟨v,j v⟩, l c = ⟨v,j v⟩ := by
  unfold ExistsUnique at part
  choose owner ho hu using part
  let row := fun v => (⟨v,j v⟩ : Σ v, Fin (b v))
  let l := fun c : Q.Color => row (owner c.1)
  have use (v : B) (hv : v ∈ x) (c : Q.Color) (hc : c ∈ Q.menu b (row v)) : l c = row v := by
    have e := hu c.1 v ⟨hv,(Q.mem_menu _ _ _).mp hc⟩
    exact congrArg row e.symm
  refine ⟨l,⟨x,hx,row,fun _ _ => rfl,?_⟩,fun c => ⟨_,(ho c.1).1,rfl⟩,use⟩
  intro c i
  constructor
  · rintro rfl
    exact ⟨(ho c.1).1,rfl,(Q.mem_menu _ _ _).mpr (ho c.1).2⟩
  · rintro ⟨hv,eq,hc⟩
    exact (use i.1 hv c (by rwa [eq])).trans eq

omit [Fintype B] in
theorem ofRows (x : Finset B) (hx : X x) (j : ∀ v, Fin (b v))
    (part : ∀ g : Q.Group, ∃! v, v ∈ x ∧ g ∈ Q.labels b ⟨v,j v⟩) :
    ∃ l, Left X Sigma.fst (Q.menu b) l ∧ ∀ c, ∃ v ∈ x, l c = ⟨v,j v⟩ := by
  obtain ⟨l,hl,h,_⟩ := Q.wordOfRows b x hx j part
  exact ⟨l,hl,h⟩

omit [Fintype B] in
theorem draw_exists (large : ∀ v, Q.W.card ≤ b v) (v : B)
    (p : Q.Group ≃ Q.Group) (hp : p ∈ Q.W) :
    ∃ j : Fin (b v), Q.draw b ⟨v,j⟩ = p := by
  have bound := (Q.samples b v).lower {p} (singleton_subset_iff.mpr hp)
  rw [card_singleton,one_mul,Fintype.card_fin] at bound
  obtain ⟨j,hj⟩ := card_pos.mp ((Nat.div_pos (large v) (card_pos.mpr Q.W_pos)).trans_le bound)
  let : DecidableEq (Q.Group ≃ Q.Group) := Classical.typeDecidableEq _
  exact ⟨j,mem_singleton.mp (mem_filter.mp hj).2⟩

private theorem slotsWithDecEq {G K : Type} [Fintype G] [dg : DecidableEq G]
    [dk : DecidableEq K] {V : Type} (a : G → K) (x : Finset V) (S : V → Finset G)
    (balance : ∀ t, ∑ v ∈ x, ((S v).filter fun g => a g = t).card =
      (univ.filter fun g => a g = t).card) :
    ∃ p : V → (G ≃ G), (∀ v, p v ∈ typed a a) ∧
      ∀ g, ∃! v, v ∈ x ∧ g ∈ (S v).image (p v) := by
  obtain rfl := Subsingleton.elim dg (Classical.typeDecidableEq G)
  obtain rfl := Subsingleton.elim dk (Classical.typeDecidableEq K)
  exact Permutation.slots a x S balance

theorem partitionSlots (h : Loom X Y r s n d) (x : Finset B) (hx : X x) :
    ∃ p : B → (Q.Group ≃ Q.Group), (∀ v, p v ∈ Q.W) ∧
      ∀ g, ∃! v, v ∈ x ∧ g ∈ (Q.slotsAt v).image (p v) := by
  refine slotsWithDecEq Q.kind x Q.slotsAt ?_
  intro t
  simp_rw [Q.slot_count h.left.support]
  exact (Q.balanced t).total _ hx

/-- Relabel a partition globally so its distinguished board draws the
specified permutation. All remaining draws still preserve types. -/
theorem support (h : Loom X Y r s n d) (large : ∀ v, Q.W.card ≤ b v)
    (i : Σ v, Fin (b v)) (c : Q.Color) (hc : c ∈ Q.menu b i) :
    ∃ l, Left X Sigma.fst (Q.menu b) l ∧ l c = i := by
  obtain ⟨u,j⟩ := i
  obtain ⟨x,hx,hu⟩ := h.left.support u
  obtain ⟨p,hp,part⟩ := Q.partitionSlots h _ hx
  let e := (p u).symm.trans (Q.draw b ⟨u,j⟩)
  have eh (g) : Q.kind (e g) = Q.kind g := by
    unfold e
    rw [Equiv.trans_apply,(Q.mem_W _).mp (Q.valid _ _)]
    simpa using ((Q.mem_W _).mp (hp u) ((p u).symm g)).symm
  have chooseRow (v : B) : ∃ z : Fin (b v),
      Q.draw b ⟨v,z⟩ = (p v).trans e ∧ (v = u → (⟨v,z⟩ : Σ v, Fin (b v)) = ⟨u,j⟩) := by
    by_cases hv : v = u
    · subst v
      exact ⟨j,by ext g; simp [e],fun _ => rfl⟩
    obtain ⟨z,hz⟩ := Q.draw_exists b large v ((p v).trans e) ((Q.mem_W _).mpr
      (fun g => (eh _).trans ((Q.mem_W _).mp (hp v) g)))
    exact ⟨z,hz,fun h => (hv h).elim⟩
  choose z hz eq using chooseRow
  have part' (g : Q.Group) : ∃! v, v ∈ x ∧ g ∈ Q.labels b ⟨v,z v⟩ := by
    have m (v) : g ∈ Q.labels b ⟨v,z v⟩ ↔ e.symm g ∈ (Q.slotsAt v).image (p v) := by
      rw [labels,hz v,mem_image,mem_image]
      simp only [Equiv.trans_apply,Equiv.eq_symm_apply]
    simp_rw [m]
    exact part (e.symm g)
  obtain ⟨l,hl,_,huse⟩ := Q.wordOfRows b x hx z part'
  exact ⟨l,hl,(huse u hu c (by rwa [eq u rfl])).trans (eq u rfl)⟩

end Biclique.Menu.Quotas
