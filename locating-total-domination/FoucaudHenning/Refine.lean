module

public import FoucaudHenning.Basic

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The two twin exclusions give a separating third vertex. -/
def Sep := ∀ x y : V, x ≠ y →
  ∃ z, z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z)

theorem sep_of_twin_free (ho : Function.Injective G.neighborSet)
    (hc : Function.Injective (fun x => insert x (G.neighborSet x))) : Sep G := by
  intro x y ne
  by_contra! h
  apply ne
  by_cases a : G.Adj x y
  · apply hc
    ext z
    simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
    by_cases zx : z = x
    · subst z; simp [a.symm]
    by_cases zy : z = y
    · subst z; simp [a]
    simp only [zx,zy,false_or,h z zx zy]
  · apply ho
    ext z
    simp only [SimpleGraph.mem_neighborSet]
    by_cases zx : z = x
    · subst z; simp [show ¬ G.Adj y x from fun b => a b.symm]
    by_cases zy : z = y
    · subst z; simp [a]
    exact h z zx zy

def X (D : Finset V) := (outside D).filter fun x =>
  ∀ y ∉ D, tr G D x = tr G D y → x = y

def reps (D : Finset V) := patterns G D \ (X G D).image (tr G D)

theorem unique_mem {D : Finset V} {x : V} (h : x ∈ X G D) :
    x ∉ D ∧ ∀ y ∉ D, tr G D x = tr G D y → x = y :=
  ⟨mem_out.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem repeated {D : Finset V} {x : V} (hx : x ∉ D) (nx : x ∉ X G D) :
    tr G D x ∈ reps G D := by
  refine mem_sdiff.mpr ⟨(mem_patterns G).mpr ⟨x,hx,rfl⟩, ?_⟩
  intro h
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  exact nx ((unique_mem G hz).2 x hx e ▸ hz)

theorem reps_card (D : Finset V) :
    (reps G D).card + (X G D).card = k G D := by
  have sub : (X G D).image (tr G D) ⊆ patterns G D := image_mono (tr G D) (show X G D ⊆ outside D from filter_subset _ _)
  have inj : Set.InjOn (tr G D) (X G D : Set V) :=
    fun _ h _ g e => (unique_mem G h).2 _ (unique_mem G g).1 e
  have c := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn inj] at c
  exact c

omit [Fintype V] in
theorem adj_eq {x y z : V} {D : Finset V} (e : tr G D x = tr G D y)
    (h : z ∈ D) : G.Adj x z ↔ G.Adj y z := by
  simpa [h] using (show z ∈ tr G D x ↔ z ∈ tr G D y from e ▸ Iff.rfl)

/-- A splitter outside a singleton class cannot destroy an old pattern. -/
theorem split_growth {D : Finset V} {x y z : V} (hx : x ∉ D) (hy : y ∉ D)
    (e : tr G D x = tr G D y) (zx : z ≠ x) (zy : z ≠ y)
    (dist : ¬(G.Adj x z ↔ G.Adj y z)) (nz : z ∉ X G D) :
    k G D < k G (insert z D) := by
  let E := insert z D
  have le : D ⊆ E := subset_insert _ _
  have cov : patterns G D ⊆ (patterns G E).image (fun T => T ∩ D) := by
    intro T h
    obtain ⟨w,hw,rfl⟩ := (mem_patterns G).mp h
    have keep : ∃ u ∉ E, tr G D u = tr G D w := by
      by_cases eq : w = z
      · subst w
        by_contra! bad
        apply nz
        refine mem_filter.mpr ⟨mem_out.mpr hw, ?_⟩
        intro u hu a
        by_contra b
        exact bad u (by simp [E,Ne.symm b,hu]) a.symm
      exact ⟨w,by simp [E,eq,hw],rfl⟩
    obtain ⟨u,hu,a⟩ := keep
    exact mem_image.mpr ⟨tr G E u, (mem_patterns G).mpr ⟨u,hu,rfl⟩,
      (restrict_tr G le u).trans a⟩
  have m (u : V) (h : u ∉ D) (g : z ≠ u) : tr G E u ∈ patterns G E :=
    (mem_patterns G).mpr ⟨u,by simp [E, Ne.symm g,h],rfl⟩
  exact growth (fun T => T ∩ D) cov (m x hx zx) (m y hy zy)
    (fun eq => dist (adj_eq G eq (mem_insert_self _ _)))
    (by rw [restrict_tr G le, restrict_tr G le, e])

theorem refine_classes (sep : Sep G) (S : Finset V) :
    ∃ D : Finset V, S ⊆ D ∧ k G S + (D \ S).card ≤ k G D ∧
      ∀ x ∉ D, ∀ y ∉ D, tr G D x = tr G D y → tr G (X G D) x = tr G (X G D) y → x = y := by
  let ok := fun D : Finset V => S ⊆ D ∧ k G S + D.card ≤ k G D + S.card
  have start : ok S := ⟨Subset.rfl,le_rfl⟩
  obtain ⟨D,hD,mx⟩ := exists_max_image (univ.filter ok) card
    ⟨S,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨sub,n⟩ := (mem_filter.mp hD).2
  have c := card_sdiff_add_card_eq_card sub
  refine ⟨D,sub,by omega,?_⟩
  intro x hx y hy e f
  by_contra ne
  obtain ⟨z,zx,zy,d⟩ := sep x y ne
  have nz : z ∉ D := fun h => d (adj_eq G e h)
  have g := split_growth G hx hy e zx zy d (fun h => d (adj_eq G f h))
  have a := card_insert_of_notMem nz
  have b := mx (insert z D) (mem_filter.mpr
    ⟨mem_univ _,sub.trans (subset_insert _ _),by omega⟩)
  omega

/-- Choose one outside vertex per distinct pattern. -/
theorem first_set {D : Finset V} (td : TD G D) :
    ∃ A : Finset V, LTD G A ∧ A.card + k G D = Fintype.card V := by
  let I := patterns G D
  have sur : ∀ t : ↥I, ∃ x ∉ D, tr G D x = t.val :=
    fun t => (mem_patterns G).mp t.property
  choose f hf he using sur
  let O := I.attach.image f
  have inj : Function.Injective f := by
    intro s t h
    exact Subtype.ext ((he s).symm.trans (by rw [h,he]))
  have size : O.card = k G D := by
    unfold O
    rw [card_image_of_injective _ inj,card_attach]
    rfl
  let A := univ \ O
  have sub : D ⊆ A := by
    intro x h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    obtain ⟨t,_,rfl⟩ := mem_image.mp m
    exact hf t h
  refine ⟨A,⟨td_mono G sub td,?_⟩,?_⟩
  · intro x hx y hy eq
    have o (v : V) (h : v ∉ A) : v ∈ O := by simpa [A] using h
    obtain ⟨s,_,rfl⟩ := mem_image.mp (o x hx)
    obtain ⟨t,_,rfl⟩ := mem_image.mp (o y hy)
    have e := shrink G sub eq
    rw [he,he] at e
    exact congrArg f (Subtype.ext e)
  · rw [← size]
    exact (card_sdiff_add_card_eq_card (subset_univ O)).trans card_univ

end FoucaudHenning
