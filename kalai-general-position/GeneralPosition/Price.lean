module

public import GeneralPosition.Pins

@[expose] public section

open Finset
namespace Cascade.Row
noncomputable section
variable {d : ℕ} {X S A B P : Finset (Point d)} {x : Point d}
    {R : Row X x S} {p : Point d → ℝ}

def Change.Tight (E : R.Change A) (p : Point d → ℝ) :=
  ∑ y ∈ A, E.u y * p y = E.M

def Prices (R : Row X x S) (P : Finset (Point d)) (p : Point d → ℝ) :=
  P ⊆ X \ S ∧ ∀ B ⊆ P, Input x S B →
    ∃ E : R.Change B, E.M ≤ ∑ y ∈ B, E.u y * p y

def residual (R : Row X x S) (p : Point d → ℝ) (i y : Point d) :=
  p y - R.coord i (liftPoint y)

theorem Change.sum_residual (E : R.Change A) (p : Point d → ℝ) (i : Point d) :
    ∑ y ∈ A, E.u y * R.residual p i y = (∑ y ∈ A, E.u y * p y) - R.load A E.u i := by
  simp [residual,Chart.load,map_sum,sum_sub_distrib,mul_sub]

theorem Prices.covered (h : R.Prices P p) {i} (hi : i ∈ S) :
    CoveredPrices (project x S) P (R.residual p i) := by
  intro B hb hc
  obtain ⟨E,hE⟩ := h.2 B hb hc
  exact ⟨E.u,E.pos,E.rel,by rw [E.sum_residual]; exact sub_nonneg.mpr ((E.upper i hi).trans hE)⟩

theorem Change.zero_residual (E : R.Change A) (ht : E.Tight p) {i} (hi : i ∈ E.drop) :
    ∑ y ∈ A, E.u y * R.residual p i y = 0 := by
  rw [E.sum_residual,show (∑ y ∈ A, E.u y * p y) = _ from ht,(mem_filter.mp hi).2,sub_self]

def SupportsPrice (R : Row X x S) (P : Finset (Point d)) (p : Point d → ℝ)
    (i : Point d) (z : Q S →ₗ[ℝ] ℝ) :=
  ∀ y ∈ P, z (project x S y) ≤ R.residual p i y

theorem Prices.form (h : R.Prices P p) {E : R.Change A}
    (ha : A ⊆ P) (ht : E.Tight p) {i} (hi : i ∈ E.drop) :
    ∃ z, R.SupportsPrice P p i z := by
  have hu : UniformRow (project x S) P := fun B hb => R.uniform B (hb.trans h.1)
  exact hu.price_form ha (by rw [R.supp.rank]; exact E.size) E.pos E.rel
    (E.zero_residual ht hi) (h.covered (E.inside hi))

theorem SupportsPrice.eq_on {i} {z : Q S →ₗ[ℝ] ℝ} (hz : R.SupportsPrice P p i z)
    {E : R.Change A} (ha : A ⊆ P) (ht : E.Tight p) (hi : i ∈ E.drop) :
    ∀ y ∈ A, R.corrected i z (liftPoint y) = p y := by
  intro y hy
  rw [R.corrected_apply,price_equality z E.pos E.rel (E.zero_residual ht hi)
    (fun y hy => hz y (ha hy)) y hy,residual,add_sub_cancel]

theorem SupportsPrice.unique {i} {z z' : Q S →ₗ[ℝ] ℝ}
    (hz : R.SupportsPrice P p i z) (hz' : R.SupportsPrice P p i z')
    {E : R.Change A} (ha : A ⊆ P) (ht : E.Tight p) (hi : i ∈ E.drop) : z = z' := by
  have he (y) (hy : y ∈ A) : z (project x S y) = z' (project x S y) := by
    have he := (hz.eq_on ha ht hi y hy).trans (hz'.eq_on ha ht hi y hy).symm
    rw [R.corrected_apply,R.corrected_apply] at he
    exact add_left_cancel he
  apply LinearMap.ext
  intro v
  obtain ⟨w,_,hw⟩ := R.uniform.positive_span E.sub
    ⟨by rw [R.supp.rank]; exact E.size,E.u,E.pos,E.rel⟩ v
  rw [← hw,map_sum,map_sum]
  exact sum_congr rfl fun y hy => by rw [map_smul,map_smul,he y hy]

theorem Prices.unique_pair (h : R.Prices P p)
    {E : R.Change A} {F : R.Change B} (ha : A ⊆ P) (hb : B ⊆ P)
    (ht : E.Tight p) (hu : F.Tight p) {i j}
    (hi : i ∈ E.drop) (hj : j ∈ E.drop) (hne : i ≠ j)
    (hi' : i ∈ F.drop) (hj' : j ∈ F.drop) : A = B := by
  obtain ⟨z,hz⟩ := h.form ha ht hi
  obtain ⟨w,hw⟩ := h.form ha ht hj
  apply R.pins_unique E F (E.inside hi) (E.inside hj) hne (z := z) (z' := w)
  intro y hy
  rcases mem_union.mp hy with hm|hm
  · exact (hz.eq_on ha ht hi y hm).trans (hw.eq_on ha ht hj y hm).symm
  exact (hz.eq_on hb hu hi' y hm).trans (hw.eq_on hb hu hj' y hm).symm

def Pinned (R : Row X x S) (P : Finset (Point d)) (p : Point d → ℝ) (i : Point d) :=
  ∃ A ⊆ P, ∃ E : R.Change A, E.Tight p ∧ i ∈ E.drop

theorem Change.Tight.extend {E : R.Change A} (ht : E.Tight p)
    {q : Point d → ℝ} (he : ∀ y ∈ A, q y = p y) : E.Tight q :=
  (sum_congr rfl (fun y hy => congrArg (E.u y * ·) (he y hy))).trans ht

theorem SupportsPrice.extend {i} {z : Q S →ₗ[ℝ] ℝ}
    (hz : R.SupportsPrice P p i z) (hi : R.Pinned P p i)
    {D : Finset (Point d)} {q : Point d → ℝ} (hd : P ⊆ D)
    (he : ∀ y ∈ P, q y = p y) (hq : R.Prices D q) :
    R.SupportsPrice D q i z := by
  obtain ⟨A,ha,E,ht,hi⟩ := hi
  obtain ⟨w,hw⟩ := hq.form (ha.trans hd) (ht.extend (fun y hy => he y (ha hy))) hi
  have hw' : R.SupportsPrice P p i w := by
    intro y hy
    simpa [residual,he y hy] using hw y (hd hy)
  exact (hz.unique hw' ha ht hi).symm ▸ hw

theorem Prices.separate_pair (h : R.Prices P p)
    {E : R.Change A} {F : R.Change B} {D D' : Finset (Point d)} {q q' : Point d → ℝ}
    (hd : P ⊆ D) (hd' : P ⊆ D') (he : ∀ y ∈ P, q y = p y) (he' : ∀ y ∈ P, q' y = p y)
    (hq : R.Prices D q) (hq' : R.Prices D' q') (ha : A ⊆ D) (hb : B ⊆ D')
    (ht : E.Tight q) (hu : F.Tight q') {i j}
    (hpi : R.Pinned P p i) (hpj : R.Pinned P p j)
    (hi : i ∈ E.drop) (hj : j ∈ E.drop) (hne : i ≠ j)
    (hi' : i ∈ F.drop) (hj' : j ∈ F.drop) : A = B := by
  have hex (i) (hi : R.Pinned P p i) : ∃ z, R.SupportsPrice P p i z := by
    obtain ⟨_,ha,_,ht,hi⟩ := hi
    exact h.form ha ht hi
  obtain ⟨z,hz⟩ := hex i hpi
  obtain ⟨w,hw⟩ := hex j hpj
  apply R.pins_unique E F (E.inside hi) (E.inside hj) hne (z := z) (z' := w)
  intro y hy
  rcases mem_union.mp hy with hm|hm
  · exact ((hz.extend hpi hd he hq).eq_on ha ht hi y hm).trans
      ((hw.extend hpj hd he hq).eq_on ha ht hj y hm).symm
  exact ((hz.extend hpi hd' he' hq').eq_on hb hu hi' y hm).trans
    ((hw.extend hpj hd' he' hq').eq_on hb hu hj' y hm).symm

end
end Cascade.Row
