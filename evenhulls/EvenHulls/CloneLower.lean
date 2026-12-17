module

public import EvenHulls.CloneSupport
public import EvenHulls.CutsPath

@[expose] public section
noncomputable section
namespace EvenHulls
open Real MeasureTheory
open scoped Pointwise
variable {m s : ℕ}

def pathEdge (m i : ℕ) : Point :=
  vertex m (radius m) 0 (-alpha m) (i+1) - vertex m (radius m) 0 (-alpha m) i

theorem pathEdge_det (hm : 4 ≤ m) (i : Fin m) (x : Point) :
    |det (pathEdge m i.val) x| = tan (alpha m) * |dot (stepDir i) x| := by
  have h := (side_formula hm (radius m) 0 (-alpha m) (i := i.val) (by omega)).2
  rw [Nat.mod_eq_of_lt (by omega : i.val+1 < 2*m)] at h
  have he : normal m (-alpha m) i.val = stepDir i := by
    unfold normal stepDir; congr 1; ring
  have ht : 2 * radius m * sin (alpha m) = tan (alpha m) := by
    rw [tan_eq_sin_div_cos]; unfold radius; ring
  rw [he, ht] at h
  have hd : det (pathEdge m i.val) x = -(tan (alpha m) * dot (stepDir i) x) := by
    unfold pathEdge
    rw [h]
    simp [det, turn, dot]; ring
  rw [hd, abs_neg, abs_mul, abs_of_pos (clone_tan_pos hm)]

theorem pathWidth_lower (hm : 4 ≤ m) {f : Fin s → Fin m} (hmono : Monotone f) :
    base m * s + dot (pathVertex m) (pathCenter f s) ≤
      ∑ i ∈ Finset.range m, volume.real ((fun x => det (pathEdge m i) x) ''
        convexHull ℝ (Set.range fun j : Fin (s+1) => pathCenter f j)) := by
  have he : (Set.range fun j : Fin (s+1) => pathCenter f j) = pathCenter f '' Set.Iic s := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
  rw [he, ← Fin.sum_univ_eq_sum_range]
  have hb : base m * s ≤ ∑ j, gridSupport m (stepDir (f j)) := by
    simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => gridSupport_base hm (f j)))
  refine (add_le_add hb (gridSupport_vertex hm _)).trans ?_
  unfold gridSupport
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := Fan.path_width_lower hmono (Fan.normal (pathEdge m i.val))
  simp only [Fan.normal_eval,pathEdge_det hm, ← Finset.mul_sum] at h
  exact le_trans (le_of_eq (by ring)) h

theorem path_lower (hm : 4 ≤ m) {c : Fin m → ℕ} {f : Fin s → Fin m} (hmono : Monotone f)
    (hf : ∀ g : Fin m → ℝ, ∑ j, g (f j) = ∑ i, (c i : ℝ) * g i) :
    let K := convexHull ℝ (Set.range fun j : Fin (s+1) => pathCenter f j)
    base m * s + score m c ≤ volume.real K +
      ∑ i ∈ Finset.range m, volume.real ((fun x => det (pathEdge m i) x) '' K) := by
  dsimp only
  rw [pathScore_eq hmono hf, ← add_assoc, add_comm (base m * s), add_assoc]
  exact add_le_add (pathArea_range_lower hmono) (pathWidth_lower hm hmono)

theorem sorted_values (hm : 4 ≤ m) {q : ℝ} (hq : IsGreatest (scores m s) q)
    (ha : volume.real (cell m (radius m) 0 (-alpha m)) = cellArea m)
    (hw : ∀ K : Set Point, IsCompact K → Convex ℝ K → K.Nonempty →
      volume.real (K + cell m (radius m) 0 (-alpha m)) =
      volume.real K + cellArea m +
        ∑ i ∈ Finset.range m, volume.real ((fun x => det (pathEdge m i) x) '' K)) :
    ∃ r ∈ values m (s+1), 1 + (base m * s + q) / cellArea m ≤ r := by
  obtain ⟨c,hc,he⟩ := hq.1
  have hmax : ∀ d, (∑ i, d i) = ∑ i, c i → score m d ≤ score m c := by
    intro d hd
    rw [← he]
    exact hq.2 ⟨d, hd.trans hc, rfl⟩
  obtain ⟨f,hmono,hf,hgap⟩ := sorted_steps c hc hmax
  let p : Fin (s+1) → Point := fun i => pathCenter f i.val
  let K := convexHull ℝ (Set.range p)
  have hk : IsCompact K := (Set.finite_range p).isCompact_convexHull ℝ
  have hn : K.Nonempty := ⟨p 0,subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  have hp : p 0 = 0 := by simp [p]
  refine ⟨_, ⟨radius m,p,fun _ => -alpha m,0,sorted_packing hm hmono hgap,rfl⟩,?_⟩
  dsimp only
  rw [hp,ha,hull_common_phase,hw K hk (convex_convexHull ℝ _) hn,he]
  have hpos := cellArea_pos hm
  rw [← div_self hpos.ne',← add_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [add_comm (volume.real K),add_assoc]
  exact add_le_add (le_refl _) (path_lower hm hmono hf)

end EvenHulls
