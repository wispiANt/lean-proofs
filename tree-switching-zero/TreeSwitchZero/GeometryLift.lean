module

public import TreeSwitchZero.GeometryScale

@[expose] public section


/-!
# Lifting degree tests through contraction

Precompose a restricted test with the projection. Its image on the
original space is exactly its image on the contracted space. The erased
label contributes zero and the other contributions are unchanged.
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset
noncomputable section

variable {ι K V : Type} [Field K] [DecidableEq ι]

structure Retraction (W : Submodule K (MvPolynomial V K))
    (p : MvPolynomial V K →ₗ[K] MvPolynomial V K) : Prop where
  lin : W ≤ Lin V K
  into : ∀ z ∈ Lin V K, p z ∈ W
  fix : ∀ z ∈ W, p z = z

variable {W : Submodule K (MvPolynomial V K)} {s : Finset ι} {a : ι → MvPolynomial V K}
  {h : ι} {p : MvPolynomial V K →ₗ[K] MvPolynomial V K}
  {r : MvPolynomial V K →ₐ[K] MvPolynomial V K}

structure Cut (W : Submodule K (MvPolynomial V K)) (b : MvPolynomial V K)
    (r : MvPolynomial V K →ₐ[K] MvPolynomial V K) : Prop where
  lin : W ≤ Lin V K
  mem : b ∈ W
  kill : r b = 0
  sub : ∀ z ∈ Lin V K, ∃ c : K, r z = z - c • b

variable {b : MvPolynomial V K}

lemma Cut.closed (hr : Cut W b r) {z : MvPolynomial V K} (hz : z ∈ Lin V K) : r z ∈ Lin V K := by
  obtain ⟨c, he⟩ := hr.sub z hz
  exact he.symm ▸ Submodule.sub_mem _ hz (Submodule.smul_mem _ c (hr.lin hr.mem))

lemma Cut.into (hr : Cut W b r) : W.map r.toLinearMap ≤ W := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, he⟩ := hr.sub z (hr.lin hz)
  change r z ∈ W
  rw [he]
  exact W.sub_mem hz (W.smul_mem c hr.mem)

lemma Cut.idem (hr : Cut W b r) {z : MvPolynomial V K} (hz : z ∈ Lin V K) : r (r z) = r z := by
  obtain ⟨c, he⟩ := hr.sub z hz
  rw [he, map_sub, map_smul, hr.kill, smul_zero, sub_zero, he]

lemma Cut.fix (hr : Cut W b r) {z : MvPolynomial V K} (hz : z ∈ W.map r.toLinearMap) : r z = z := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact hr.idem (hr.lin hx)

lemma Cut.retract (hr : Cut W b r) (hp : Retraction W p) :
    Retraction (W.map r.toLinearMap) (r.toLinearMap.comp p) := by
  constructor
  · exact hr.into.trans hp.lin
  · exact fun z hz => ⟨_, hp.into z hz, rfl⟩
  · intro z hz
    change r (p z) = z
    rw [hp.fix _ (hr.into hz), hr.fix hz]

lemma Cut.total (hr : Cut W b r) (hp : Retraction W p) (z : MvPolynomial V K) :
    scale (r.toLinearMap.comp p) (r z) = (scale p z).map r.toRingHom := by
  apply scale_commute _ _ _ (fun _ h => hr.closed h) _ z
  intro x hx
  obtain ⟨c, he⟩ := hr.sub x hx
  change r (p (r x)) = r (p x)
  rw [he, map_sub, map_smul, hp.fix _ hr.mem, map_sub, map_smul, hr.kill, smul_zero, sub_zero]

lemma Cut.lift (hr : Cut W (a h) r) (hh : h ∈ s) (ha : ∀ i ∈ s, a i ∈ Lin V K)
    (u : Test (MvPolynomial V K)) (hu : u ∈ tests (W.map r.toLinearMap)) :
    ∃ t ∈ tests W, (∀ z, u.scale (r z) = (t.scale z).map r.toRingHom) ∧
      u.rank ≤ t.rank ∧ t.mass s a ≤ u.mass (s.erase h) (r ∘ a) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hu
  refine ⟨test W (f.comp r.toLinearMap),
    ⟨f.comp r.toLinearMap, fun z hz => hr.into (hf (r z) (hr.closed hz)), rfl⟩, ?_, ?_, ?_⟩
  · apply scale_commute r (f.comp r.toLinearMap) f (fun _ hz => hr.closed hz)
    intro z hz
    exact (hr.fix (hf _ (hr.closed hz))).symm
  · change Module.finrank K ((W.map r.toLinearMap).map f) ≤
      Module.finrank K (W.map (f.comp r.toLinearMap))
    rw [Submodule.map_comp]
  · rw [test_mass _ _ _ _ ha, test_mass _ f (s.erase h) (r ∘ a) (fun i hi =>
      hr.closed (ha _ (mem_erase.mp hi).2))]
    apply card_le_card
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hi⟩, hn⟩
    rintro rfl
    exact hn (show f (r (a i)) = 0 by rw [hr.kill, map_zero])

theorem Cut.restrict (hr : Cut W (a h) r) (hh : h ∈ s)
    (ha : ∀ i ∈ s, a i ∈ Lin V K) (hp : Retraction W p)
    {d : ℕ} {x : MvPolynomial V K} (hx : Bounds s a (scale p) d (tests W) x) :
    Bounds (s.erase h) (r ∘ a) (scale (r.toLinearMap.comp p)) d
      (tests (W.map r.toLinearMap)) (r x) :=
  hx.restrict r.toRingHom (hr.total hp) (hr.lift hh ha)

end
end TreeSwitchZero.Substitution
