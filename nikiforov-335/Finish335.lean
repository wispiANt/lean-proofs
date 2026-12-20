module

public import Spectrum335
public import Construct335

@[expose] public section

noncomputable section
open Classical SimpleGraph Matrix Filter
namespace Trees335
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem ky_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    ky k G = ky k H := by
  have eg : (adj G)ᵀ = adj G := G.isSymm_adjMatrix.eq
  have eh : (adj H)ᵀ = adj H := H.isSymm_adjMatrix.eq
  have iso : reindex e.toEquiv e.toEquiv (adj G) = adj H := e.reindex_adjMatrix ℝ
  unfold ky
  rw [eg, eh, ← sq, ← sq, roots_sq (adj_hermitian G), roots_sq (adj_hermitian H), ← iso, charpoly_reindex]

theorem realize {n : ℕ} (G : SimpleGraph V) (ht : G.IsTree)
    (hn : Nat.card V = n) (k : ℕ) :
    ∃ H : SimpleGraph (Fin n), H.IsTree ∧ ky k H = ky k G := by
  rw [Nat.card_eq_fintype_card] at hn
  let e := Fintype.equivFinOfCardEq hn
  let f := SimpleGraph.Iso.comap e.symm G
  exact ⟨_, f.isTree_iff.mpr ht, ky_iso f k⟩

theorem attained (k n : ℕ) (hn : 0 < n) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Maximum n k (ky k G) := by
  let S := Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.IsTree)
  have h (G : SimpleGraph (Fin n)) : G ∈ S ↔ G.IsTree := by simp [S]
  have ne : S.Nonempty := ⟨_, (h (pathGraph n)).mpr (isTree_pathGraph.mpr hn.ne')⟩
  obtain ⟨G,hg,max⟩ := Finset.exists_max_image S (ky k) ne
  exact ⟨G,(h G).mp hg,⟨G,(h G).mp hg,rfl⟩,fun H ht => max H ((h H).mpr ht)⟩

theorem maximum_unique {n k : ℕ} {u v : ℝ} (hu : Maximum n k u) (hv : Maximum n k v) :
    u = v := by
  obtain ⟨G,hG,rfl⟩ := hu.1
  obtain ⟨H,hH,rfl⟩ := hv.1
  exact le_antisymm (hv.2 G hG) (hu.2 H hH)

/-- Remaining structural task. For even k this says nothing about the ordering
of eligible pairs. That ordering follows separately from their moments. -/
def structureAt (k n : ℕ) : Prop :=
  let m := n - 1
  let h := k / 2
  ∀ G : SimpleGraph (Fin n), G.IsTree → Maximum n k (ky k G) →
    if k % 2 = 0 then ∃ P : Pair h, P.eligible (m % h) ∧ Nonempty (G ≃g P.graph (m/h))
    else Nonempty (G ≃g Odd.graph h m)

theorem odd_finish {s n : ℕ} (hn : 0 < n)
    (ok : Odd.feasible s (n-1))
    (tree : (Odd.graph s (n-1)).IsTree)
    (count : (positives (Odd.graph s (n-1))).length = s+1)
    (rigid : structureAt (2*s+1) n) :
    exactAt (2*s+1) n ∧ equalityAt (2*s+1) n := by
  have parity : (2*s+1)%2 ≠ 0 := by omega
  have half : (2*s+1)/2 = s := by omega
  unfold structureAt at rigid
  unfold exactAt equalityAt
  rw [half] at rigid ⊢
  simp only [parity,ite_false] at rigid ⊢
  have value (G : SimpleGraph (Fin n)) (iso : Nonempty (G ≃g Odd.graph s (n-1))) :
      ky (2*s+1) G = Odd.value s (n-1) := by
    obtain ⟨f⟩ := iso
    exact (ky_iso f _).trans (odd_ky _ _ tree)
  obtain ⟨G,hg,max⟩ := attained (2*s+1) n hn
  have best := max
  rw [value G (rigid G hg max)] at best
  refine ⟨⟨ok,count,best⟩,tree,(Odd.graph_size ok).trans (by omega),?_⟩
  intro H ht
  exact ⟨rigid H ht, fun iso => (value H iso).symm ▸ best⟩

theorem even_finish {h n : ℕ} (hn : 0 < n) (_hh : 0 < h)
    (large : h ≤ (n-1)/h)
    (spec : ∀ P : Pair h, P.eligible ((n-1)%h) →
      ky (2*h) (P.graph ((n-1)/h)) = P.value ((n-1)/h))
    (comparison : ∀ P : Pair h, P.eligible ((n-1)%h) →
      (P.retained ((n-1)%h) ↔ ∀ Q : Pair h, Q.eligible ((n-1)%h) →
        Q.value ((n-1)/h) ≤ P.value ((n-1)/h)))
    (rigid : structureAt (2*h) n) :
    exactAt (2*h) n ∧ equalityAt (2*h) n := by
  let q := (n-1)/h
  let t := (n-1)%h
  have parity : (2*h)%2 = 0 := by omega
  have half : (2*h)/2 = h := by omega
  unfold structureAt at rigid
  unfold exactAt equalityAt
  rw [half] at rigid ⊢
  simp only [parity,ite_true] at rigid ⊢
  have card (P : Pair h) (hp : P.eligible t) : Nat.card (P.Nodes q) = n := by
    rw [P.graph_size hp large]
    have e : t + h*q = n-1 := Nat.mod_add_div _ _
    unfold q t at e
    omega
  have realizePair (P : Pair h) (hp : P.eligible t) :
      ∃ G : SimpleGraph (Fin n), G.IsTree ∧ ky (2*h) G = P.value q := by
    obtain ⟨G,ht,hg⟩ := realize _ (Pair.graph_tree hp.1 q) (card P hp) (2*h)
    exact ⟨G,ht,hg.trans (spec P hp)⟩
  have necessary (G : SimpleGraph (Fin n)) (ht : G.IsTree) (max : Maximum n (2*h) (ky (2*h) G)) :
      ∃ P : Pair h, P.retained t ∧ Nonempty (G ≃g P.graph q) := by
    obtain ⟨P,hp,⟨f⟩⟩ := rigid G ht max
    refine ⟨P,(comparison P hp).mpr ?_,⟨f⟩⟩
    intro Q hq
    obtain ⟨H,hh',eq⟩ := realizePair Q hq
    exact eq.symm.trans_le ((max.2 H hh').trans_eq ((ky_iso f _).trans (spec P hp)))
  obtain ⟨G,hg,max⟩ := attained (2*h) n hn
  obtain ⟨P,hp,⟨e⟩⟩ := necessary G hg max
  have maximumPair (Q : Pair h) (hq : Q.retained t) : Maximum n (2*h) (Q.value q) := by
    have eq := (ky_iso e (2*h)).trans ((spec P hp.1).trans (Pair.retained_value hp hq q))
    exact eq ▸ max
  refine ⟨⟨⟨P,hp⟩,maximumPair⟩,?_,?_⟩
  · intro Q hq
    refine ⟨?_, Pair.graph_tree hq.1.1 q, card Q hq.1, spec Q hq.1⟩
    intro i
    have b := Q.T.degree_lt_card_verts i
    rw [Fintype.card_fin] at b
    omega
  · intro H ht
    refine ⟨necessary H ht, ?_⟩
    rintro ⟨Q,hq,⟨f⟩⟩
    rw [ky_iso f, spec Q hq.1]
    exact maximumPair Q hq
end Trees335
