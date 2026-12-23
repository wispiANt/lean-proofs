module

public import InducedPlanar.Contractible
public import InducedPlanar.Table

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829 Replay

namespace PlanarTuran

/-- Row and column numbers are zero-based. -/
def Represents {V : Type} (G : SimpleGraph V) (n g : Nat) : Prop :=
  ∃ f : Fin n ≃ V, ∀ i j : Fin n,
    G.Adj (f i) (f j) ↔ (row g i.val).testBit j.val = true

private theorem tetra {V : Type} [Finite V] {G : SimpleGraph V} (hc : G.IsVertexConnected 3)
    (hn : Nat.card V = 4) : Represents G 4 tetrahedron := by
  have complete (x y : V) (hne : x ≠ y) : G.Adj x y := by
    let S := ({x,y} : Set V)ᶜ
    have hs : S.ncard = 2 := by rw [Set.ncard_compl, Set.ncard_pair hne, hn]
    have hp : (G.induce Sᶜ).Preconnected := by
      apply (isVertexConnected_iff.mp hc).2
      rw [← (Set.toFinite S).cast_ncard_eq,hs]
      decide
    let a : ↥Sᶜ := ⟨x,by simp [S]⟩
    let b : ↥Sᶜ := ⟨y,by simp [S]⟩
    obtain ⟨z,hz⟩ := (hp a b).nonempty_neighborSet_left (fun h => hne (congrArg Subtype.val h))
    have e : G.Adj x z.val := hz
    have h : z.val = x ∨ z.val = y := by simpa [S] using z.property
    exact (h.resolve_left e.ne.symm) ▸ e
  have bits : ∀ i j : Fin 4, i ≠ j ↔ (row tetrahedron i.val).testBit j.val = true := by
    decide +kernel
  let f : Fin 4 ≃ V := (Finite.equivFinOfCardEq hn).symm
  refine ⟨f,fun i j => Iff.trans ?_ (bits i j)⟩
  exact ⟨fun h he => h.ne (congrArg f he),fun h => complete _ _ (f.injective.ne h)⟩

/-- Soundness required of one successful checker call. The child is an
actual graph and the parent labelling can be arbitrary. Only the tested
orders and the direction from children to listed graphs are needed. -/
def SplitCoverage : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {x y : V} (e : G.Adj x y)
    {n g rims w count targets}, 4 ≤ n → n < 20 → Nat.card V = n+1 →
    G.IsTopologicallyPlanar → G.IsVertexConnected 3 →
    G.IsInducedSubgraphFree (pathGraph 6) → Safe G x y →
    g < 2^(32*n) → Represents (G.map (merge e)) n g →
    check n g rims w count targets = true →
    ∃ child, Listed (n+1) count targets child ∧ Represents G (n+1) child

private def Covers (n size src : Nat) : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V}, Nat.card V = n →
    G.IsTopologicallyPlanar → G.IsVertexConnected 3 →
    G.IsInducedSubgraphFree (pathGraph 6) →
    ∃ g, Listed n size src g ∧ Represents G n g

theorem empty20_of_cascade (bridge : SplitCoverage) (cert : Cascade 4 1 tetrahedron) :
    Empty20 := by
  have start : Covers 4 1 tetrahedron := by
    intro V _ G hn _ hc _
    exact ⟨tetrahedron,⟨0,by decide,by decide +kernel⟩,tetra hc hn⟩
  have advance {n size src} (c : Cascade n size src) (lo : 4 ≤ n)
      (cov : Covers n size src) : Empty20 := by
    induction c with
    | stop =>
      intro V _ G hn hp hc hf
      obtain ⟨_,⟨_,h,_⟩,_⟩ := cov hn hp hc hf
      exact Nat.not_lt_zero _ h
    | @step n src size count targets checked next ih =>
      by_cases high : 20 ≤ n
      · have bound {i s t} (h : Cascade i s t) : i ≤ 20 := by
          induction h <;> omega
        have := bound next
        omega
      apply ih (by omega)
      intro V _ G hn hp hc hf
      obtain ⟨x,y,e,hs⟩ := safe_edge hc
      have card : Nat.card {a : V // a ≠ y} = n := by
        change Nat.card ↥({y}ᶜ : Set V) = _
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hn]
        omega
      obtain ⟨_,⟨i,hi,rfl⟩,hr⟩ := cov card (merge_planar hp e)
        (merge_three e hs hc (by omega)) (fun p => hf ((merge_model e).lift_path (k := 5) p))
      obtain ⟨r,w,h⟩ := checked i (Nat.zero_le _) hi
      exact bridge e lo (by omega) hn hp hc hf hs (by
        unfold entry bit
        rw [Nat.shiftLeft_eq,Nat.one_mul]
        exact Nat.and_lt_two_pow _ (by have := Nat.two_pow_pos (32*n); omega)) hr h
  intro V inst G hn hp hc hf
  exact advance cert le_rfl start hn hp hc hf

theorem exact_of_cascade (bridge : SplitCoverage) (cert : Cascade 4 1 tetrahedron) :
    InducedPathSixPlanarTuranConjecture :=
  exact_of_empty20 (empty20_of_cascade bridge cert)

end PlanarTuran
