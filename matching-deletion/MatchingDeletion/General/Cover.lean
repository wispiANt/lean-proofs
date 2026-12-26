module

public import MatchingDeletion.Defs

@[expose] public section
namespace Hypergraph
variable {V : Type*} [Finite V] {H : Hypergraph V}

/-- Sizes of vertex covers, with the same convention as deletionSizes. -/
def coverSizes (H : Hypergraph V) : Set ℕ∞ :=
  {d | ∃ S ⊆ V(H), S.encard = d ∧ ∀ e ∈ E(H), ∃ v ∈ e, v ∈ S}

omit [Finite V] in
lemma cover_bound {T : Set V} (h : ∀ e ∈ E(H), ∃ v ∈ e, v ∈ T) :
    H.matchingNum ≤ T.encard := by
  classical
  apply sSup_le
  rintro _ ⟨M,⟨sub,dis⟩,rfl⟩
  have ex (e : M) := h e.val (sub e.prop)
  choose f hf ht using ex
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have d := dis a.prop b.prop (fun he ↦ ne (Subtype.ext he))
    exact Set.disjoint_left.mp d (hf a) (eq.symm ▸ hf b)
  have le := Set.encard_le_encard (show Set.range f ⊆ T by rintro _ ⟨e,rfl⟩; exact ht e)
  rw [← Set.image_univ,inj.encard_image,Set.encard_univ] at le
  simpa using le

/-- Retain ν-k vertices of any cover. A minimum cover gives τ-ν+k. -/
theorem deletion_from_cover {t m k : ℕ} (ht : ↑t ∈ H.coverSizes)
    (hm : H.matchingNum = ↑m) (hk : k ≤ m) : ↑(t-m+k) ∈ H.deletionSizes k := by
  obtain ⟨S,sub,sz,cov⟩ := ht
  have mt := cover_bound cov
  rw [hm,sz,Nat.cast_le] at mt
  rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at sz
  obtain ⟨T,ts,_,ct⟩ := Set.exists_subset_ncard_eq (s := S) (k := m-k) (by omega)
  refine ⟨S \ T,Set.Subset.trans Set.sdiff_subset sub,?_,?_⟩
  · rw [← (Set.toFinite _).cast_ncard_eq,Set.ncard_sdiff ts,ct,sz]
    congr 1
    omega
  · have h : ∀ e ∈ E(H.deleteVertices (S \ T)), ∃ v ∈ e, v ∈ T := by
      rintro e ⟨he,avoid⟩
      obtain ⟨v,hv,vs⟩ := cov e he
      exact ⟨v,hv,by by_contra hn; exact avoid hv ⟨vs,hn⟩⟩
    refine (add_le_add_left (cover_bound h) (k : ℕ∞)).trans ?_
    rw [← (Set.toFinite T).cast_ncard_eq,ct,← Nat.cast_add,Nat.sub_add_cancel hk,hm]

omit [Finite V] in
lemma full_drop_iff_cover {m : ℕ} (hm : H.matchingNum = ↑m) :
    H.deletionSizes m = H.coverSizes := by
  ext d
  constructor
  · rintro ⟨S,sub,sz,drop⟩
    refine ⟨S,sub,sz,fun e he ↦ ?_⟩
    by_contra! h
    have le : ({e} : Set (Set V)).encard ≤ (H.deleteVertices S).matchingNum := by
      apply le_sSup
      exact ⟨{e},⟨Set.singleton_subset_iff.mpr ⟨he,h⟩,Set.pairwise_singleton _ _⟩,rfl⟩
    rw [Set.encard_singleton] at le
    have bad := (add_le_add_left le (m : ℕ∞)).trans drop
    rw [hm,← Nat.cast_one (R := ℕ∞),← Nat.cast_add,Nat.cast_le] at bad
    omega
  · rintro ⟨S,sub,sz,cov⟩
    refine ⟨S,sub,sz,?_⟩
    have h : ∀ e ∈ E(H.deleteVertices S), ∃ v ∈ e, v ∈ (∅ : Set V) := by
      rintro e ⟨he,avoid⟩
      obtain ⟨v,hv,vs⟩ := cov e he
      exact (avoid hv vs).elim
    simpa [hm] using add_le_add_left (cover_bound h) (m : ℕ∞)

end Hypergraph
