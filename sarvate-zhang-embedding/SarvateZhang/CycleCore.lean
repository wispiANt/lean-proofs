module

public import SarvateZhang.EdgeRouting
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

namespace SarvateZhang

variable {n : ℕ} [NeZero n]

/-- The oriented edges left over by one consecutive core. -/
def consecutiveEdges (n : ℕ) [NeZero n] : Multiset (ZMod n × ZMod n) :=
  (consecutiveStarts n 0).val.map (fun x => (x, x+1)) +
  (consecutiveStarts n 1).val.map (fun x => (x, x+2))

theorem consecutiveEdges_mem {x : ZMod n} {d : ℕ}
    (hd : (d = 1 ∧ x.val % 3 = 2) ∨ (d = 2 ∧ x.val % 3 ≠ 0)) :
    (x, x+(d : ZMod n)) ∈ consecutiveEdges n := by
  rw [consecutiveEdges, Multiset.mem_add]
  rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl (Multiset.mem_map.mpr ⟨x, by simpa [consecutiveStarts] using h, by simp⟩)
  · exact Or.inr (Multiset.mem_map.mpr ⟨x, by simpa [consecutiveStarts] using h, by simp⟩)

theorem consecutiveEdges_ne (hn : 5 ≤ n) {e : ZMod n × ZMod n}
    (he : e ∈ consecutiveEdges n) : e.1 ≠ e.2 := by
  rw [consecutiveEdges, Multiset.mem_add] at he
  rcases he with h | h <;> obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
  · exact fun he => zmod_natCast_ne_zero (n := n) (d := 1) (by decide) (by omega)
      (by rw [Nat.cast_one]; linear_combination -he)
  · exact fun he => zmod_natCast_ne_zero (n := n) (d := 2) (by decide) (by omega)
      (by change (2 : ZMod n) = 0; linear_combination -he)

theorem routeEdges_consecutive {W : Type*} [DecidableEq W] (u : W) :
    routeEdges u (consecutiveEdges n) = consecutiveResidual n u := by
  simp only [routeEdges, consecutiveEdges, consecutiveResidual, restrictedCopy,
    Multiset.map_add, Multiset.map_map, Function.comp_def]
  rfl

theorem consecutiveEdges_degree (hn : 5 ≤ n) (hn5 : n % 6 = 5) (x : ZMod n) :
    edgeDegree (consecutiveEdges n) x = if x = 0 then 0 else 2 := by
  have he := routeEdges_mixed () () (consecutiveEdges n) (fun _ => consecutiveEdges_ne hn) x
  rw [routeEdges_consecutive, pairMultiplicity_consecutiveResidual_mixed (by omega) hn5] at he
  by_cases hx : x = 0 <;> simp [hx] at he ⊢ <;> exact he.symm

theorem edgeDegree_map_equiv {V : Type*} [DecidableEq V] (f : V ≃ V)
    (E : Multiset (V × V)) (x : V) :
    edgeDegree (E.map (Prod.map f f)) (f x) = edgeDegree E x := by
  simp only [edgeDegree, Multiset.filter_map, Multiset.card_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, EmbeddingLike.apply_eq_iff_eq]

/-- The second core is obtained by multiplying by three and adding one. -/
def secondCoreEquiv (h : Nat.Coprime 3 n) : Equiv.Perm (ZMod n) :=
  (ZMod.unitOfCoprime 3 h).mulLeft.trans (Equiv.addRight 1)

@[simp] theorem secondCoreEquiv_apply (h : Nat.Coprime 3 n) (x : ZMod n) :
    secondCoreEquiv h x = 3*x+1 := by
  simp [secondCoreEquiv, Units.mulLeft]

theorem cycleCore_coprime (hn5 : n % 6 = 5) : Nat.Coprime 3 n := by
  rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
  omega

def secondCoreEdges (h : Nat.Coprime 3 n) : Multiset (ZMod n × ZMod n) :=
  (consecutiveEdges n).map (Prod.map (secondCoreEquiv h) (secondCoreEquiv h))

theorem secondCoreEdges_degree (h : Nat.Coprime 3 n) (hn : 5 ≤ n) (hn5 : n % 6 = 5) (x : ZMod n) :
    edgeDegree (secondCoreEdges h) x = if x = 1 then 0 else 2 := by
  obtain ⟨y, rfl⟩ := (secondCoreEquiv h).surjective x
  have hy : secondCoreEquiv h y = 1 ↔ y = 0 := by
    rw [← (show secondCoreEquiv h 0 = 1 by simp), (secondCoreEquiv h).apply_eq_iff_eq]
  rw [secondCoreEdges, edgeDegree_map_equiv, consecutiveEdges_degree hn hn5]
  simp only [hy]

end SarvateZhang
