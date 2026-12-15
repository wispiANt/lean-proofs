module

public import Brualdi.Packing
public import Brualdi.Extract

@[expose] public section

namespace BipartiteFeedback

open Finset

/-- Project a simple bipartite cycle onto the rows. Each required step has its
own column, and both corresponding arcs belong to the given cycle support. -/
theorem project_cycle {r c : ℕ} (P N : Fin c → Finset (Fin r))
    (hdis : ∀ x, Disjoint (P x) (N x)) (Z : ↥(cycleFamily P N)) :
    ∃ (req : Finset (Fin r × Fin r)) (f : Fin r × Fin r → Fin c),
      (∃ (k : ℕ) (a : ℕ → Fin r), 0 < k ∧ a k = a 0 ∧
        ∀ t < k, (a t, a (t+1)) ∈ req) ∧
      (∀ a ∈ req, (Sum.inl a.1, Sum.inr (f a)) ∈ Z.val ∧
        (Sum.inr (f a), Sum.inl a.2) ∈ Z.val) ∧ Set.InjOn f (↑req : Set _) := by
  classical
  have hZ := Z.property
  unfold cycleFamily at hZ
  obtain ⟨n, v, hn, hv, hi, harc, hsup⟩ := (mem_filter.mp hZ).2
  -- Restrict before extraction so rotating the cycle retains the arc witnesses.
  let U (x : Fin c) := (P x).filter fun i => (Sum.inl i, Sum.inr x) ∈ Z.val
  let V (x : Fin c) := (N x).filter fun i => (Sum.inr x, Sum.inl i) ∈ Z.val
  have hd : ∀ x, Disjoint (U x) (V x) :=
    fun x => (hdis x).mono (filter_subset _ _) (filter_subset _ _)
  have ha : ∀ t < n, Arc U V (v t) (v (t+1)) := by
    intro t ht
    have hm : (v t, v (t+1)) ∈ Z.val := by
      rw [hsup]
      exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
    have he := harc t ht
    revert hm he
    cases v t <;> cases v (t+1) <;> intro hm he
    · exact he
    · exact mem_filter.mpr ⟨he, hm⟩
    · exact mem_filter.mpr ⟨he, hm⟩
    · exact he
  obtain ⟨k, a, b, _, hk, hai, hbi, hclose, hedges⟩ :=
    extract_cycle U V hd n v hn hv hi ha
  let step (t : ℕ) := (a t, a (t+1))
  let f (p : Fin r × Fin r) := b (Function.invFunOn a (Set.Iio k) p.1)
  have hf (t : ℕ) (ht : t < k) : f (step t) = b t :=
    congrArg b (hai.leftInvOn_invFunOn ht)
  refine ⟨(range k).image step, f, ⟨k, a, by omega, hclose, ?_⟩, ?_, ?_⟩
  · exact fun t ht => mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    rw [hf t (mem_range.mp ht)]
    obtain ⟨h₁, h₂⟩ := hedges t (mem_range.mp ht)
    exact ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
  · intro p hp q hq he
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    rw [hf s (mem_range.mp hs), hf t (mem_range.mp ht)] at he
    exact congrArg step (hbi (mem_range.mp hs) (mem_range.mp ht) he)

end BipartiteFeedback
