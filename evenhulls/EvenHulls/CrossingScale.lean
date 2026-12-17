module

public import EvenHulls.Common
public import EvenHulls.CrossingPacking

@[expose] public section
noncomputable section
namespace EvenHulls
open Real MeasureTheory Relation
open scoped Pointwise

namespace Crossing
open Set Measure

local instance : IsAddHaarMeasure (volume : Measure Point) := by
  rw [volume_eq_prod]
  infer_instance

/-- Simultaneous dilation and rotation. -/
def similarity (s t : ℝ) : Point →ₗ[ℝ] Point :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![s*cos t, -s*sin t; s*sin t, s*cos t]

theorem similarity_area (s t : ℝ) (K : Set Point) :
    volume.real (similarity s t '' K) = s^2 * volume.real K := by
  have hd : (similarity s t).det = s^2 := by
    rw [similarity,LinearMap.det_toLin,Matrix.det_fin_two]
    simp
    linarith only [congrArg (fun z => s^2*z) (sin_sq_add_cos_sq t)]
  rw [measureReal_def,Measure.addHaar_image_linearMap,hd,abs_of_nonneg (sq_nonneg s),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg s),measureReal_def]

theorem similarity_sq (s t : ℝ) (z : Point) :
    dot (similarity s t z) (similarity s t z) = s^2 * dot z z := by
  simp [similarity,Matrix.toLin_finTwoProd_apply,dot]
  linarith only [congrArg (fun x => s^2*(z.1^2+z.2^2)*x) (sin_sq_add_cos_sq t)]

theorem similarity_unit (s t x : ℝ) :
    similarity s t (unit x) = s • unit (t+x) := by
  ext <;> simp [similarity,Matrix.toLin_finTwoProd_apply,unit,cos_add,sin_add] <;> ring

theorem similarity_cell (m : ℕ) (s t r a : ℝ) :
    similarity s t '' cell m r 0 a = cell m (r*s) 0 (t+a) := by
  unfold cell
  rw [LinearMap.image_convexHull,image_image]
  unfold vertex
  simp only [zero_add,map_smul,similarity_unit,smul_smul,add_assoc]

theorem area_translate (p : Point) (K : Set Point) :
    volume.real ({p} + K) = volume.real K := by
  rw [singleton_add,image_add_left,measureReal_def,measure_preimage_add,measureReal_def]

end Crossing

theorem normalized_grid (m : ℕ) : grid m (-alpha m) (alpha m) = grid m 0 0 := by
  unfold grid
  congr 1
  funext i
  congr 1
  ring

/-- Rotate the packing so its first side normal has angle zero, and
divide all lengths by twice the apothem. The area ratio is unchanged. -/
theorem normalized_values {m n : ℕ} (hm : 4 ≤ m) {z : ℝ} (hz : z ∈ values m n) :
    ∃ (p : Fin n → Point) (adj : Fin n → Fin n → Prop),
      z = volume.real (convexHull ℝ (Set.range p) + cell m (radius m) 0 (-alpha m)) /
        volume.real (cell m (radius m) 0 (-alpha m)) ∧
      (∀ i j, adj i j → adj j i) ∧
      (∀ i j, ReflTransGen adj i j) ∧
      (∀ i j, i ≠ j → 1 ≤ dot (p i - p j) (p i - p j)) ∧
      (∀ i j, adj i j → dot (p i - p j) (p i - p j) = 1) ∧
      (∀ i j, adj i j → p j - p i ∈ grid m (-alpha m) (alpha m)) := by
  obtain ⟨r,q,t,o,hp,hz⟩ := hz
  let l := 2*r*cos (alpha m)
  let s := l⁻¹
  let a := -alpha m - t o
  let A := Crossing.similarity s a
  let p := A ∘ q
  let adj (i j : Fin n) := i ≠ j ∧ adjacent m r q t i j
  obtain ⟨ha,hb⟩ := alpha_bounds hm
  have hr := hp.1
  have hc := cos_pos_of_mem_Ioo (show alpha m ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,hb⟩)
  have hl : 0 < l := by unfold l; positivity
  have hs : 0 < s := inv_pos.mpr hl
  have hls : l*s = 1 := mul_inv_cancel₀ hl.ne'
  have hsq : s^2 * l^2 = 1 := by rw [mul_comm, ← mul_pow,hls,one_pow]
  have hscale (i j : Fin n) : dot (p i - p j) (p i - p j) =
      s^2 * dot (q i - q j) (q i - q j) := by
    unfold p
    simp only [Function.comp_apply, ← map_sub]
    exact Crossing.similarity_sq s a _
  obtain ⟨hmin,hedge⟩ := packing_distances hm hp
  obtain ⟨_,hhull,hdir⟩ := packing_normalize hm hp o
  have hmin' (i j : Fin n) (hij : i ≠ j) : 1 ≤ dot (p i - p j) (p i - p j) := by
    rw [hscale, ← hsq]
    exact mul_le_mul_of_nonneg_left (hmin i j hij) (sq_nonneg _)
  refine ⟨p,adj,?_,?_,?_,hmin',?_,?_⟩
  · have hcell : A '' cell m r 0 (t o) = cell m (radius m) 0 (-alpha m) := by
      have hrad : r*s = radius m := by unfold s l radius; field_simp
      unfold A
      rw [Crossing.similarity_cell,hrad,show a + t o = -alpha m by unfold a; ring]
    rw [hz,hhull,cell_translate m r (q o),Crossing.area_translate,← hcell]
    unfold p
    rw [Set.range_comp, ← LinearMap.image_convexHull, ← Set.image_add]
    unfold A
    rw [Crossing.similarity_area,Crossing.similarity_area,
      mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]
  · rintro i j ⟨hne,u,hu,v,hv,h⟩
    exact ⟨hne.symm,v,hv,u,hu,h.symm⟩
  · intro i j
    have path : ReflTransGen (adjacent m r q t) i j := hp.2.2 i j
    induction path with
    | refl => exact .refl
    | @tail j k _ hjk ih =>
      by_cases h : j = k
      · exact h ▸ ih
      · exact ih.tail ⟨h,hjk⟩
  · intro i j hij
    apply le_antisymm _ (hmin' i j hij.1)
    rw [hscale, ← hsq]
    exact mul_le_mul_of_nonneg_left (hedge i j hij.2) (sq_nonneg _)
  · intro i j hij
    obtain ⟨_,⟨k,hk,rfl⟩,he⟩ := hdir i j hij.1 hij.2
    refine ⟨k,hk,?_⟩
    simp only [p,Function.comp_apply, ← map_sub,he,add_sub_cancel_left,A,map_smul,
      Crossing.similarity_unit,smul_smul]
    rw [show 2*r*cos (alpha m)*s = 1 from hls,one_smul]
    congr 1
    unfold a
    ring


open Finset

/-- Apply the planar cut and cloning reductions in unit-step coordinates. -/
theorem normalized_clone {m n : ℕ} (hm : 4 ≤ m) {z : ℝ} (hz : z ∈ values m n)
    (B : Point → ℝ)
    (hB : ∀ x, ∃ f : Point →ₗ[ℝ] ℝ, f x = B x ∧ ∀ y, f y ≤ B y) :
    ∃ (p : Fin n → Point) (l : ℕ) (x : ℕ → Fin n) (v : Fin (n-1) → Point)
        (a b : Fin (n-1) → ℕ) (T : Finset (Fin (n-1))) (d : Fin (n-1) → ℕ),
      z = volume.real (convexHull ℝ (Set.range p) + cell m (radius m) 0 (-alpha m)) /
        volume.real (cell m (radius m) 0 (-alpha m)) ∧
      0 < l ∧ x l = x 0 ∧ Fan.Positive (p ∘ x) l ∧
      convexHull ℝ ((p ∘ x) '' Set.Iio l) = convexHull ℝ (Set.range p) ∧
      (∀ e, v e ∈ grid m 0 0) ∧
      (∀ i, a i ≤ b i ∧ b i < l) ∧ (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ n-1 ∧
      (∑ i ∈ range l, B (p (x (i+1)) - p (x i))) + volume.real (convexHull ℝ (Set.range p)) ≤
        gapObjective l B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) ∧
      ((∃ g, ∀ i ∈ T, g = a i ∨ g = b i) ∨
       (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ w ∈ T, w = i ∨ w = j ∨ w = k)) := by
  have hn : 0 < n := by
    obtain ⟨_,_,_,o,_⟩ := hz
    exact Nat.zero_lt_of_lt o.isLt
  obtain ⟨p,adj,hz',hsym,hconn,hmin,hedge,hgrid⟩ := normalized_values hm hz
  obtain ⟨l,x,v,a,b,T,d,hl,hx,hpos,hhull,hv,rest⟩ :=
    crossing_clone hn p adj hsym hconn zero_lt_one hmin
      (fun i j h => (hedge i j h).le) B hB
  refine ⟨p,l,x,v,a,b,T,d,hz',hl,hx,hpos,hhull,?_,rest⟩
  intro e
  obtain ⟨i,j,_,hij,he⟩ := hv e
  rw [he,← normalized_grid]
  exact hgrid i j hij

end EvenHulls
