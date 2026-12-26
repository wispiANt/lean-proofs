module

public import KSHall
public import KSStar
public import KSExposure

@[expose] public section

/-!
Fix candidate labels S,A and the graph outside their rows and columns.
The first sample chooses edges from outside S into A. The second is a
fresh array whose entries in S × Aᶜ are read. The internal rectangle is
allowed any completion, so its probability cost is still separate.
-/
namespace KS
open Finset KSExposure KSAttachment
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (S : Finset L) (A : Finset R) (base : L → R → Prop)

abbrev Slots (S : Finset L) (A : Finset R) := {i : L // i ∉ S} × ↥A

def stage (s : Finset (Slots S A)) (i : L) (j : R) : Prop :=
  base i j ∨ ∃ y ∈ s, y.1.val = i ∧ y.2.val = j

/-- The first sample alone determines the second forbidden rectangle. -/
noncomputable def forbidden (s : Finset (Slots S A)) :=
  S ×ˢ (D (rev (stage S A base s)) \ A)

def completes (m : ℕ) (s : Finset (Slots S A)) (t : Finset (L × R)) :=
  ∃ (E H : L → R → Prop) (k : ℕ),
    Peels E H k ∧ Terminal H ∧ Witness E H S ∧ A = nbr H S ∧
    m ≤ (D (rev E)).card ∧
    (∀ i j, stage S A base s i j ↔ E i j ∧ i ∉ S) ∧
    ∀ i ∈ S, ∀ j, j ∉ A → ((i,j) ∈ t ↔ E i j)

omit [DecidableEq L] in
theorem necessary (m : ℕ) (B : L → L → Prop) (G : Finset (Slots S A))
    (away : ∀ x ∈ G, ∀ i, B x.1.val i → i ∉ S)
    (s : Finset (Slots S A)) (t : Finset (L × R)) (e : completes S A base m s t) :
    survives base (fun x : Slots S A => x.1.val) (fun x => x.2.val) B G s ∧
    S.card * (m - A.card) ≤ (forbidden S A base s).card ∧
    Disjoint (forbidden S A base s) t := by
  obtain ⟨E,H,k,p,h,w,eq,many,first,second⟩ := e
  obtain ⟨U,stable,cover⟩ := stable_witness p h
  have revEq : rev (stage S A base s) = (fun j i => E i j ∧ i ∉ S) := by
    funext j i
    exact propext (first i j)
  refine ⟨⟨E,U,stable,?_,?_,?_⟩,?_,?_⟩
  · intro i j hij
    exact ((first i j).mp (.inl hij)).1
  · intro x hx
    have ha : x.2.val ∈ nbr H S := eq ▸ x.2.property
    obtain ⟨i,_,hi⟩ := mem_nbr.mp ha
    exact ⟨((first _ _).mp (.inr ⟨x,hx,rfl,rfl⟩)).1,cover i _ hi⟩
  · intro x hx i bi j ej
    exact (first i j).mpr ⟨ej,away x hx i bi⟩
  · have sub : D (rev E) ⊆ D (rev (stage S A base s)) := by
      rw [revEq]
      exact D_delete_cols (rev E) (fun i => i ∉ S)
    have big := many.trans (card_le_card sub)
    unfold forbidden
    rw [card_product]
    apply Nat.mul_le_mul_left
    have eqc := card_sdiff_add_card (D (rev (stage S A base s))) A
    have lo := card_le_card (show D (rev (stage S A base s)) ⊆
      D (rev (stage S A base s)) ∪ A from subset_union_left)
    omega
  · apply disjoint_left.mpr
    rintro ⟨i,j⟩ hv ht
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    obtain ⟨free,out⟩ := mem_sdiff.mp hj
    rw [revEq] at free
    exact w.avoid i hi j (eq ▸ out) free ((second i hi j out).mp ht)

/-- Conditional on the outside graph, bound the chance that some completion
of the internal rectangle gives the prescribed Hall witness. -/
theorem witness_probability (m : ℕ) (B : L → L → Prop) (G : Finset (Slots S A))
    (away : ∀ x ∈ G, ∀ i, B x.1.val i → i ∉ S)
    (root : ∀ x ∈ G, B x.1.val x.1.val)
    (cert : ∀ x ∈ G, ∃ t, certified base B t x.1.val)
    (N : Slots S A → Finset (Slots S A))
    (near : ∀ x ∈ G, ∀ y : Slots S A, B x.1.val y.1.val → y ∈ N x)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (small : 4*d*p ≤ 1) :
    (∑ s ∈ (univ : Finset (Slots S A)).powerset,
      weight p s * mass p (completes S A base m s)) ≤
    Real.exp (G.card * (-p + 2*d*p^2) - p * ↑(S.card * (m - A.card))) := by
  have first := exposureBound base (fun x : Slots S A => x.1.val) (fun x => x.2.val)
    B G root cert N near refl sym d deg hp hp' small
  refine twoStage p hp hp' _ (forbidden S A base) _ _ _ first ?_
  intro s t h
  obtain ⟨a,b,c⟩ := necessary S A base m B G away s t h
  exact ⟨a, Nat.cast_le.mpr b,c⟩

#print axioms witness_probability
end KS
