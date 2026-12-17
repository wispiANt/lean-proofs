module
public import Biclique.Concrete
public import Biclique.Weights
@[expose] public section
namespace Biclique.Menu.Quotas
open Finset Permutation
open scoped Classical
noncomputable section
variable {B : Type} [Fintype B] {X : Family B} {C r R s k D : ℕ}
  (Q : Quotas X C r R k) (b : B → ℕ)

def bad (A : Finset (Σ v, Fin (b v))) (v : B) (H : Finset Q.Group) :=
  Q.W.filter fun q : Q.Group ≃ Q.Group => ∀ j : Fin (b v), Q.labels b ⟨v,j⟩ = H.image q → ⟨v,j⟩ ∈ A

omit [Fintype B] in
theorem frequency (A : Finset (Σ v, Fin (b v))) (v : B)
    (p : Q.Group ≃ Q.Group) (hp : p ∈ Q.W) :
    (Q.bad b A v ((Q.slotsAt v).image p)).card * (b v / Q.W.card) ≤
      number Sigma.fst A v := by
  let : DecidableEq (Q.Group ≃ Q.Group) := Classical.typeDecidableEq _
  let Z := Q.bad b A v ((Q.slotsAt v).image p)
  let f := fun q : Q.Group ≃ Q.Group => p.trans q
  have sub : Z.image f ⊆ Q.W := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    apply (Q.mem_W _).mpr
    intro g
    exact ((Q.mem_W q).mp (mem_filter.mp hq).1 _).trans ((Q.mem_W p).mp hp _)
  have low := (Q.samples b v).lower _ sub
  have inj : Function.Injective f := by
    intro a c h
    ext g
    simpa [f] using DFunLike.congr_fun h (p.symm g)
  rw [Fintype.card_fin,card_image_of_injective _ inj] at low
  apply low.trans
  apply card_le_card_of_injOn (fun j => Sigma.mk v j)
  · intro j hj
    obtain ⟨q,hq,e⟩ := mem_image.mp (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨(mem_filter.mp hq).2 j ?_,rfl⟩
    change (Q.slotsAt v).image ((Q.samples b v).draw j) = _
    rw [← e,image_image]
    rfl
  · intro i _ j _ h
    simpa using h

omit [Fintype B] in
theorem sampled (v : B) (many : Q.W.card ≤ b v) (q : Q.Group ≃ Q.Group) (hq : q ∈ Q.W) :
    ∃ j : Fin (b v), Q.draw b ⟨v,j⟩ = q := by
  have p := (Q.samples b v).lower {q} (singleton_subset_iff.mpr hq)
  let : DecidableEq (Q.Group ≃ Q.Group) := Classical.typeDecidableEq _
  rw [Fintype.card_fin,card_singleton,one_mul] at p
  obtain ⟨j,hj⟩ := card_pos.mp ((Nat.div_pos many (card_pos.mpr Q.W_pos)).trans_le p)
  exact ⟨j,mem_singleton.mp (mem_filter.mp hj).2⟩

omit [Fintype B] in
theorem possible (A : Finset (Σ v, Fin (b v))) (v : B)
    (p : Q.Group ≃ Q.Group) (hp : p ∈ Q.W)
    (free : ∃ j : Fin (b v), (⟨v,j⟩ : Σ v, Fin (b v)) ∉ A) :
    (Q.bad b A v ((Q.slotsAt v).image p)).card < Q.W.card := by
  obtain ⟨j,hj⟩ := free
  let u := Q.draw b ⟨v,j⟩
  let q := p.symm.trans u
  have hq : q ∈ Q.W := by
    apply (Q.mem_W q).mpr
    intro g
    change Q.kind (u (p.symm g)) = _
    rw [(Q.mem_W u).mp (Q.valid b _),← (Q.mem_W p).mp hp (p.symm g),p.apply_symm_apply]
  apply card_lt_card
  refine ⟨filter_subset _ _, fun sub => hj ((mem_filter.mp (sub hq)).2 j ?_)⟩
  rw [image_image]
  apply image_congr
  intro g _
  simp [q,u]

omit [Fintype B] in
theorem mapped_slots (support : ∀ v, ∃ x, X x ∧ v ∈ x) (v : B)
    (p : Q.Group ≃ Q.Group) (hp : p ∈ Q.W) (t : Fin 3) :
    (((Q.slotsAt v).image p).filter fun g => Q.kind g = t).card = Q.quota v t := by
  rw [filter_image,card_image_of_injective _ p.injective]
  simp_rw [(Q.mem_W p).mp hp]
  exact Q.slot_count support v t

omit [Fintype B] in
theorem mapped_size (support : ∀ v, ∃ x, X x ∧ v ∈ x) (v : B)
    (p : Q.Group ≃ Q.Group) (hp : p ∈ Q.W) :
    ((Q.slotsAt v).image p).card = C := by
  have a := sum_fiberwise ((Q.slotsAt v).image p) Q.kind (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at a
  rw [← a]
  simp_rw [Q.mapped_slots support v p hp]
  rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
  simpa [quota,add_assoc] using Q.slots v
end
end Biclique.Menu.Quotas
