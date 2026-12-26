module

public import KSAssembly

@[expose] public section

/-!
# Packing disjoint edges and cycles in a simple graph

Use both orientations of each edge in the bipartite double cover. A
permutation of a subset moving each point to a neighbour encodes a packing.
The orbits are disjoint, a transposition represents one edge, and every
longer orbit is a simple cycle. A loopless relation rules out fixed points.
-/
namespace KSDouble
open Finset KS
noncomputable section

variable {V : Type} {E H : V → V → Prop} {M : Finset (V × V)}

/-- The covered set admits a permutation along edges. -/
def Packing (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ σ : Equiv.Perm ↥S, ∀ x : ↥S, E x (σ x)

open scoped Classical in
def packingNumber [Fintype V] (E : V → V → Prop) : ℕ :=
  ((univ : Finset (Finset V)).filter (Packing E)).sup Finset.card

theorem Packing.le_nu [Fintype V] {S : Finset V} (h : Packing E S) : S.card ≤ nu E := by
  classical
  obtain ⟨σ,hσ⟩ := h
  let f := fun x : ↥S => (x.val,(σ x).val)
  have inj : Function.Injective f :=
    fun x y eq => Subtype.ext (congrArg Prod.fst eq)
  have hm : Matching E (univ.image f) := by
    constructor
    · intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact hσ x
    · intro e he g hg eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,rfl⟩ := mem_image.mp hg
      exact congrArg f (Subtype.ext eq)
    · intro e he g hg eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,rfl⟩ := mem_image.mp hg
      exact congrArg f (σ.injective (Subtype.ext eq))
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_coe] using hm.le_nu

/-- Every initial vertex has an incoming arc. -/
private def Closed (M : Finset (V × V)) : Prop :=
  ∀ a b, (a,b) ∈ M → ∃ x, (x,a) ∈ M

private theorem pack_closed (sym : ∀ i j, E i j → E j i)
    (hm : Matching E M) (cl : Closed M) : ∃ S, Packing E S ∧ S.card = M.card := by
  classical
  let S := M.image Prod.fst
  have choose_pred (x : ↥S) : ∃ y : ↥S, (y.val,x.val) ∈ M := by
    obtain ⟨⟨a,b⟩,ha,eq⟩ := mem_image.mp x.property
    obtain ⟨z,hz⟩ := cl a b ha
    refine ⟨⟨z,mem_image.mpr ⟨(z,a),hz,rfl⟩⟩,?_⟩
    change a = x.val at eq
    exact eq ▸ hz
  choose f hf using choose_pred
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (congrArg Prod.snd (hm.left _ (hf x) _ (hf y) (congrArg Subtype.val eq)))
  refine ⟨S, ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩,
    card_image_of_injOn (fun e he g hg => hm.left e he g hg)⟩
  intro x
  exact sym _ _ (hm.edge _ (hf x))

/-- An arc out of a vertex without a predecessor starts a path.
Use its first edge in both directions and recurse after dropping at
most the first two arcs. The resulting closed matching has at least as many arcs as the input matching. -/
private theorem close_paths {E : V → V → Prop} {M : Finset (V × V)} (sym : ∀ i j, E i j → E j i)
    (hm : Matching E M) : ∃ N, Matching E N ∧ Closed N ∧ M.card ≤ N.card := by
  classical
  by_cases h : Closed M
  · exact ⟨M,hm,h,le_rfl⟩
  unfold Closed at h
  push Not at h
  obtain ⟨a,b,hab,free⟩ := h
  have ne : a ≠ b := by
    rintro rfl
    exact free _ hab
  let P := M.erase (a,b)
  let Q := P.filter (fun e => e.1 ≠ b)
  have lt : Q.card < M.card := (card_filter_le _ _).trans_lt (card_erase_lt_of_mem hab)
  have loss : M.card ≤ Q.card + 2 := by
    have one : (P.filter fun e => ¬ e.1 ≠ b).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨ep,eq⟩ := mem_filter.mp he
      obtain ⟨fp,fq⟩ := mem_filter.mp hf
      exact hm.left _ (mem_of_mem_erase ep) _ (mem_of_mem_erase fp)
        ((not_not.mp eq).trans (not_not.mp fq).symm)
    have count := card_filter_add_card_filter_not (s := P) (fun e => e.1 ≠ b)
    have hp : P.card + 1 = M.card := card_erase_add_one hab
    unfold Q
    omega
  let F := cut (cut E a b) b a
  have fsym : ∀ i j, F i j → F j i := by
    rintro i j ⟨⟨e,ia,jb⟩,ib,ja⟩
    exact ⟨⟨sym _ _ e,ja,ib⟩,jb,ia⟩
  have sub : Q ⊆ M := fun _ he => mem_of_mem_erase (mem_filter.mp he).1
  have matchQ : Matching F Q := by
    refine ⟨?_,fun e he f hf => hm.left _ (sub he) _ (sub hf),
      fun e he f hf => hm.right _ (sub he) _ (sub hf)⟩
    rintro ⟨x,y⟩ he
    obtain ⟨hp,nb⟩ := mem_filter.mp he
    obtain ⟨neq,em⟩ := mem_erase.mp hp
    refine ⟨⟨hm.edge _ em,fun eq => neq (hm.left _ em _ hab eq),
      fun eq => neq (hm.right _ em _ hab eq)⟩, nb, ?_⟩
    change y ≠ a
    exact fun eq => free x (eq ▸ em)
  obtain ⟨N,hn,cl,bound⟩ := close_paths fsym matchQ
  have eab : E a b := hm.edge _ hab
  have eba : cut E a b b a := ⟨sym _ _ eab,ne.symm,ne⟩
  obtain ⟨h₁,c₁⟩ := extend_pair eba hn
  obtain ⟨h₂,c₂⟩ := extend_pair eab h₁
  refine ⟨_,h₂,?_,by omega⟩
  intro x y hxy
  rcases mem_insert.mp hxy with eq | hxy
  · have xa : x = a := congrArg Prod.fst eq
    exact ⟨b,by simp [xa]⟩
  rcases mem_insert.mp hxy with eq | hxy
  · have xb : x = b := congrArg Prod.fst eq
    exact ⟨a,by simp [xb]⟩
  obtain ⟨z,hz⟩ := cl _ _ hxy
  exact ⟨z,mem_insert_of_mem (mem_insert_of_mem hz)⟩
termination_by M.card

theorem packingNumber_eq_nu [Fintype V] (sym : ∀ i j, E i j → E j i) :
    packingNumber E = nu E := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro S hs
    exact Packing.le_nu (mem_filter.mp hs).2
  obtain ⟨M,hm,eq⟩ := maximum E
  obtain ⟨N,hn,cl,b⟩ := close_paths sym hm
  obtain ⟨S,hs,eqs⟩ := pack_closed sym hn cl
  rw [← eq]
  exact b.trans (eqs ▸ (show S.card ≤ packingNumber E from
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,hs⟩)))

/-- Removing both endpoints of an ordinary edge, retaining their labels. -/
def remove (E : V → V → Prop) (u v i j : V) : Prop :=
  E i j ∧ i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v

/-- One step removes a vertex of degree one and its unique neighbour. -/
inductive Peels : (V → V → Prop) → (V → V → Prop) → ℕ → Prop
  | refl (E : V → V → Prop) : Peels E E 0
  | step {E H : V → V → Prop} {u v : V} {k : ℕ} (e : E u v) (l : ∀ j, E u j → j = v)
      (p : Peels (remove E u v) H k) : Peels E H (k+1)

/-- Every nonisolated vertex has at least two neighbours. -/
def Terminal (H : V → V → Prop) : Prop :=
  ∀ u v, H u v → ∃ w, H u w ∧ w ≠ v

theorem rev_eq (sym : ∀ i j, E i j → E j i) : rev E = E := by
  funext i j
  exact propext ⟨sym _ _,sym _ _⟩

private theorem remove_sym (sym : ∀ i j, E i j → E j i) (u v : V) :
    ∀ i j, remove E u v i j → remove E u v j i := by
  rintro i j ⟨e,iu,iv,ju,jv⟩
  exact ⟨sym _ _ e,ju,jv,iu,iv⟩

private theorem remove_eq (E : V → V → Prop) (u v : V) :
    remove E u v = cut (cut E u v) v u := by
  funext i j
  exact propext ⟨fun ⟨e,a,b,c,d⟩ => ⟨⟨e,a,d⟩,b,c⟩,fun ⟨⟨e,a,d⟩,b,c⟩ => ⟨e,a,b,c,d⟩⟩

private theorem leaf_second (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    {u v : V} (e : E u v) (l : ∀ j, E u j → j = v) : Leaf (cut E u v) v u := by
  have ne : u ≠ v := fun eq => irr v (eq ▸ e)
  exact ⟨⟨sym _ _ e,ne.symm,ne⟩,.inr fun i hi => l _ (sym _ _ hi.1)⟩

variable {k : ℕ}

theorem peels_sym (sym : ∀ i j, E i j → E j i) (p : Peels E H k) :
    ∀ i j, H i j → H j i := by
  induction p with
  | refl => exact sym
  | step _ _ _ ih => exact ih (remove_sym sym _ _)

/-- An ordinary deletion is exactly two successive bipartite deletions. -/
theorem peels_double (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    (p : Peels E H k) : KS.Peels E H (2*k) := by
  induction p with
  | refl => simpa using KS.Peels.refl _
  | @step E H u v k e l _ ih =>
    have r := ih (remove_sym sym _ _) (fun i h => irr i h.1)
    rw [remove_eq] at r
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact .step (u := u) (v := v) ⟨e,.inl l⟩ (.step (leaf_second sym irr e l) r)

theorem terminal_iff (sym : ∀ i j, E i j → E j i) : Terminal E ↔ KS.Terminal E := by
  constructor
  · rintro h u v ⟨e,l | l⟩
    · obtain ⟨w,ew,ne⟩ := h u v e
      exact ne (l _ ew)
    obtain ⟨w,ew,ne⟩ := h v u (sym _ _ e)
    exact ne (l _ (sym _ _ ew))
  · intro h u v e
    by_contra! no
    exact h u v ⟨e,.inl no⟩

theorem terminal_exists [Fintype V] {E : V → V → Prop}
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i) :
    ∃ H k, Peels E H k ∧ Terminal H := by
  by_cases he : Terminal E
  · exact ⟨E,0,.refl _,he⟩
  unfold Terminal at he
  push Not at he
  obtain ⟨u,v,e,l⟩ := he
  have lt : (live (remove E u v)).card < (live E).card := by
    have p := peels_double sym irr (.step e l (.refl _))
    have h := p.room
    omega
  obtain ⟨H,k,p,h⟩ := terminal_exists (remove_sym sym u v) (fun i h => irr i h.1)
  exact ⟨H,k+1,.step e l p,h⟩
termination_by (live E).card

/-- The k ordinary deletions remove 2k labels that do not count as isolates. -/
def Attains {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ (H : Fin n → Fin n → Prop) (k : ℕ), Peels E H k → Terminal H →
    packingNumber E + isolates H (2*k) = n

theorem attains_iff {n : ℕ} {E : Fin n → Fin n → Prop}
    (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i) :
    Attains E ↔ KSAssembly.Exact n E := by
  have eq {H k} (p : Peels E H k) (h : Terminal H) : isolates H (2*k) = iso E := by
    obtain ⟨a,b⟩ := canonical (peels_double sym irr p) ((terminal_iff (peels_sym sym p)).mp h)
    rw [a,b]
    rfl
  unfold KSAssembly.Exact
  rw [rev_eq sym, max_self]
  constructor
  · intro h
    obtain ⟨H,k,p,t⟩ := terminal_exists sym irr
    have a := h H k p t
    rw [packingNumber_eq_nu sym,eq p t] at a
    omega
  intro h H k p t
  have b := bound E rfl
  rw [Fintype.card_fin,rev_eq sym,max_self] at b
  rw [packingNumber_eq_nu sym,eq p t]
  omega

theorem independent_D [Fintype V] (sym : ∀ i j, E i j → E j i) :
    Disjoint (D E) (nbr E (D E)) := by
  classical
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨u,hu,e⟩ := mem_nbr.mp h
  have free := KSRandom.rev_free E v
  rw [rev_eq sym] at free
  exact free.mp hv ⟨u,e,mem_D.mp (D_delete_cols E (fun i => i ≠ v) hu)⟩

/-- The Hall witness can be taken independent in the original graph.
In particular the two sets indexing its rectangular submatrix are disjoint. -/
theorem failure_witness {n : ℕ} {E : Fin n → Fin n → Prop}
    (sym : ∀ i j, E i j → E j i) (bad : ¬ KSAssembly.Exact n E) :
    ∃ S, Witness E (core E) S ∧ S ⊆ D E ∧ Disjoint S (nbr (core E) S) := by
  classical
  have fail := mt (exact_iff E rfl).mpr (show ¬ nu E =
    Fintype.card (Fin n) - max (iso E) (iso (rev E)) by simpa [KSAssembly.Exact] using bad)
  obtain ⟨p,t⟩ := run E
  obtain ⟨S,sub,r⟩ := minimal_rectangle t ((live_bound _).lt_of_ne (fun h => fail (.inl h)))
  have active : S ⊆ live (core E) := fun _ hi => (mem_inter.mp (sub hi)).2
  have sd : S ⊆ D E := fun _ hi =>
    mem_D.mpr (p.lift (active hi) (mem_D.mp (mem_inter.mp (sub hi)).1))
  refine ⟨S,⟨active,r,?_,fun _ hu _ hv => avoid_after_rows p active hu hv⟩,sd,?_⟩
  · intro k
    have dis : Disjoint S (senders E k) := by
      apply disjoint_left.mpr
      intro i hi hw
      obtain ⟨v,ev⟩ := mem_live.mp (active hi)
      exact full_outside p t (mem_filter.mp hw).2 v ev
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro i hi
    rcases mem_union.mp hi with a | b
    · exact sd a
    exact mem_D.mpr (full_exposed (mem_filter.mp b).2)
  · apply disjoint_left.mpr
    intro i hi h
    obtain ⟨u,hu,e⟩ := mem_nbr.mp h
    exact disjoint_left.mp (independent_D sym) (sd hi)
      (mem_nbr.mpr ⟨u,sd hu,terminal_sub p _ _ e⟩)

end
end KSDouble
