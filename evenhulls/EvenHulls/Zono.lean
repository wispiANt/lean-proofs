module

public import EvenHulls.Disk

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Finset
open scoped Pointwise

/-- The first half of the boundary has edge directions in strictly increasing order. -/
theorem cell_edge_det {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {i j : ℕ} (hij : i < j) (hj : j < m) :
    0 < det (vertex m r 0 t (i+1) - vertex m r 0 t i)
      (vertex m r 0 t (j+1) - vertex m r 0 t j) := by
  have h (k : ℕ) (hk : k < m) :
      vertex m r 0 t (k+1) - vertex m r 0 t k =
        (2*r*sin (alpha m)) • turn (normal m t k) := by
    simpa only [Nat.mod_eq_of_lt (show k+1 < 2*m by omega)] using
      (side_formula hm r 0 t (show k < 2*m by omega)).2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs := (alpha_trig hm).1
  have hπ : 0 < π/m := by positivity
  have hs' : 0 < sin (((j : ℝ) - i) * (π/m)) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hij)) hπ
    · have hl : (j : ℝ) - i < m :=
        lt_of_le_of_lt (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_lt.mpr hj)
      exact (mul_lt_mul_of_pos_right hl hπ).trans_eq (mul_div_cancel₀ _ hm'.ne')
  rw [h i (by omega),h j hj]
  have he : ((j : ℝ) - i) * (π/m) =
      (t + j * (π/m) + alpha m) - (t + i * (π/m) + alpha m) := by ring
  refine lt_of_lt_of_eq (mul_pos (show 0 < (2*r*sin (alpha m))^2 by positivity) hs') ?_
  rw [he,sin_sub]
  simp only [det,normal,turn,unit,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Once a projection becomes negative, every later edge projects negatively.
The first edge and any later edge span a cone containing all intervening edges. -/
private theorem change_sign {m : ℕ} (e : ℕ → Point)
    (hd : ∀ {i j}, i < j → j < m → 0 < det (e i) (e j))
    (f : StrongDual ℝ Point) (h : 0 ≤ f (e 0)) :
    ∃ k ≤ m, (∀ i < k, 0 ≤ f (e i)) ∧ (∀ i, k ≤ i → i < m → f (e i) ≤ 0) := by
  by_cases hn : ∃ i, i < m ∧ f (e i) < 0
  · let k := Nat.find hn
    obtain ⟨hk,hk'⟩ : k < m ∧ f (e k) < 0 := Nat.find_spec hn
    refine ⟨k,hk.le,fun i hi => le_of_not_gt fun hi' =>
      Nat.find_min hn hi ⟨by omega,hi'⟩,?_⟩
    intro i hki hi
    rcases hki.eq_or_lt with he|hl
    · exact he ▸ hk'.le
    have hk₀ : 0 < k := Nat.pos_of_ne_zero fun h₀ => by rw [h₀] at hk'; exact hk'.not_ge h
    have hrel : det (e 0) (e i) • e k =
        det (e k) (e i) • e 0 + det (e 0) (e k) • e i := by
      ext <;> simp [det] <;> ring
    have hrel' := congrArg f hrel
    simp only [map_smul,map_add,smul_eq_mul] at hrel'
    apply nonpos_of_mul_nonpos_right _ (hd hk₀ hk)
    linarith only [hrel', mul_nonneg (hd hl hi).le h,
      mul_neg_of_pos_of_neg (hd (hk₀.trans hl) hi) hk']
  · exact ⟨m,le_rfl,fun i hi => le_of_not_gt fun h' => hn ⟨i,hi,h'⟩,
      fun _ h₁ h₂ => False.elim (h₂.not_ge h₁)⟩

/-- Split the total variation of the projection at its turning vertex.
The endpoints of the path are antipodal, so their contributions cancel. -/
private theorem attain {m : ℕ} (v : ℕ → Point) (hv : v m = -v 0)
    (hd : ∀ {i j}, i < j → j < m → 0 < det (v (i+1) - v i) (v (j+1) - v j))
    (f : StrongDual ℝ Point) (h : 0 ≤ f (v 1 - v 0)) :
    ∃ k ≤ m, f (v k) = (∑ i ∈ range m, |f (v (i+1) - v i)|) / 2 := by
  obtain ⟨k,hk,h₁,h₂⟩ := change_sign (fun i => v (i+1) - v i) hd f h
  refine ⟨k,hk,?_⟩
  have hp : (∑ i ∈ range k, |f (v (i+1) - v i)|) = f (v k) - f (v 0) := by
    rw [← sum_range_sub (fun i => f (v i)) k]
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (h₁ i (mem_range.mp hi)),map_sub]
  have hq : (∑ i ∈ Ico k m, |f (v (i+1) - v i)|) = -(f (v m) - f (v k)) := by
    rw [← sum_Ico_sub (fun i => f (v i)) hk,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonpos (h₂ i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2),map_sub]
  rw [← sum_range_add_sum_Ico _ hk,hp,hq,hv,map_neg]
  ring

private theorem zono_le {m : ℕ} (v : ℕ → Point) (hv : v m = -v 0)
    (f : StrongDual ℝ Point) {x : Point}
    (hx : x ∈ ({v 0} : Set Point) + ∑ i ∈ range m, segment ℝ 0 (v (i+1) - v i)) :
    f x ≤ (∑ i ∈ range m, |f (v (i+1) - v i)|) / 2 := by
  rcases Set.mem_add.mp hx with ⟨a,ha,b,hb,rfl⟩
  rcases (Set.mem_finsetSum _ _ _).mp hb with ⟨g,hg,rfl⟩
  rw [Set.mem_singleton_iff.mp ha,map_add,map_sum]
  have h : ∀ i ∈ range m, 2 * f (g i) - f (v (i+1) - v i) ≤ |f (v (i+1) - v i)| := by
    intro i hi
    obtain ⟨a,b,ha,hb,hab,he⟩ := hg hi
    rw [← he,smul_zero,zero_add,map_smul,smul_eq_mul]
    rcases le_total 0 (f (v (i+1) - v i)) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (show 0 ≤ 1-b by linarith) h]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos hb h]
  have hs := sum_le_sum h
  rw [sum_sub_distrib,← mul_sum,← map_sum,← map_sum,sum_range_sub,hv,map_sub,map_neg,map_sum] at hs
  linarith only [hs]

/-- Prefix and suffix sums of the edges give the two opposite vertices. -/
private theorem path_mem {m : ℕ} (v : ℕ → Point) (hv : v m = -v 0) {k : ℕ} (hk : k ≤ m) :
    let Z := ({v 0} : Set Point) + ∑ i ∈ range m, segment ℝ 0 (v (i+1) - v i)
    v k ∈ Z ∧ -v k ∈ Z := by
  dsimp only
  rw [← sum_range_add_sum_Ico _ hk]
  have hz (s : Finset ℕ) : (0 : Point) ∈ ∑ i ∈ s, segment ℝ 0 (v (i+1) - v i) :=
    (Set.mem_finsetSum _ _ _).mpr ⟨fun _ => 0,fun _ => left_mem_segment ℝ _ _,sum_const_zero⟩
  have hw (s : Finset ℕ) : (∑ i ∈ s, (v (i+1) - v i)) ∈
      ∑ i ∈ s, segment ℝ 0 (v (i+1) - v i) :=
    (Set.mem_finsetSum _ _ _).mpr ⟨_,fun _ => right_mem_segment ℝ _ _,rfl⟩
  constructor
  · refine Set.mem_add.mpr ⟨_,Set.mem_singleton _,_,Set.add_mem_add (hw _) (hz _),?_⟩
    rw [sum_range_sub,add_zero,add_sub_cancel]
  · refine Set.mem_add.mpr ⟨_,Set.mem_singleton _,_,Set.add_mem_add (hz _) (hw _),?_⟩
    rw [sum_Ico_sub _ hk,hv,zero_add,← add_sub_assoc,add_neg_cancel,zero_sub]

private theorem vertex_opp {m : ℕ} (hm : 4 ≤ m) (r t : ℝ) (i : ℕ) :
    vertex m r 0 t (i+m) = -vertex m r 0 t i := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold vertex
  rw [Nat.cast_add,add_mul,← add_assoc,mul_div_cancel₀ _ hm',unit_pi,smul_neg,zero_add,zero_add]

theorem cell_dual_attains {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (f : StrongDual ℝ Point) :
    ∃ x ∈ cell m r 0 t, f x =
      (∑ i ∈ range m, |f (vertex m r 0 t (i+1) - vertex m r 0 t i)|) / 2 := by
  let v := vertex m r 0 t
  have hv : v m = -v 0 := by simpa [v] using vertex_opp hm r t 0
  have hmem (k : ℕ) (hk : k ≤ m) : v k ∈ cell m r 0 t ∧ -v k ∈ cell m r 0 t := by
    rcases hk.eq_or_lt with h|h
    · subst k
      rw [hv,neg_neg]
      simpa only [v,vertex,zero_add,zero_sub] using
        (diameter (m := m) (i := 0) (by omega) r 0 t).symm
    · simpa only [v,vertex,zero_add,zero_sub] using diameter h r 0 t
  rcases le_total 0 (f (v 1 - v 0)) with h|h
  · obtain ⟨k,hk,he⟩ := attain v hv (cell_edge_det hm hr t) f h
    exact ⟨_,(hmem k hk).1,he⟩
  · obtain ⟨k,hk,he⟩ := attain v hv (cell_edge_det hm hr t) (-f)
      (by rw [neg_apply]; exact neg_nonneg.mpr h)
    refine ⟨_,(hmem k hk).2,?_⟩
    simpa only [v,map_neg,neg_apply,abs_neg] using he

/-- The first half of the edges generate the cell as a translated Minkowski sum. -/
theorem cell_zono {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cell m r 0 t = ({vertex m r 0 t 0} : Set Point) +
      ∑ i ∈ range m, segment ℝ 0 (vertex m r 0 t (i+1) - vertex m r 0 t i) := by
  let v := vertex m r 0 t
  have hv : v m = -v 0 := by simpa [v] using vertex_opp hm r t 0
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      change i < 2*m at hi
      rcases le_or_gt i m with h|h
      · exact (path_mem v hv h).1
      rw [show i = i-m+m by omega,vertex_opp hm]
      exact (path_mem v hv (show i-m ≤ m by omega)).2
    · apply (convex_singleton _).add
      generalize range m = s
      induction s using Finset.induction_on with
      | empty => rw [sum_empty,← Set.singleton_zero]; exact convex_singleton _
      | @insert i s hi ih => rw [sum_insert hi]; exact (convex_segment _ _).add ih
  · intro x hx
    have hk : IsCompact (cell m r 0 t) :=
      ((Set.finite_Iio (2*m)).image _).isCompact_convexHull ℝ
    by_contra hn
    obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point
      (show Convex ℝ (cell m r 0 t) from convex_convexHull ℝ _) hk.isClosed hn
    obtain ⟨y,hy,he⟩ := cell_dual_attains hm hr t f
    exact ((hf y hy).trans hu).not_ge ((zono_le v hv f hx).trans_eq he.symm)

/-- The support in the determinant direction is half the sum of projected lengths. -/
theorem cell_det_support {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (u : Point) :
    IsGreatest (det u '' cell m r 0 t)
      ((∑ i ∈ range m, |det u (vertex m r 0 t (i+1) - vertex m r 0 t i)|) / 2) := by
  let f : StrongDual ℝ Point :=
    u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
  constructor
  · exact cell_dual_attains hm hr t f
  · rintro _ ⟨x,hx,rfl⟩
    rw [cell_zono hm hr] at hx
    exact zono_le (vertex m r 0 t) (by simpa using vertex_opp hm r t 0) f hx

end EvenHulls
