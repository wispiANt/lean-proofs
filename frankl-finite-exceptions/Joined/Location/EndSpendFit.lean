module

public import Joined.Location.DeletionDiffuse
public import Joined.Location.DiffuseSmallBall
public import Joined.Location.InsertionApproximation
public import Joined.Location.LocationStageGeometry

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- For a diffuse family, uniform return through either neighboring
mesh of a bounded cap spend approximates the original binary test. -/
theorem location_round_trip_fit {s : Sequence} (hs : s.Base)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (k : ℕ → ℕ)
    (hk : ∀ i, k i ≤ (s.params i).t) :
    Tendsto (fun i => testDistance (s.params i).d
      (deletionTest (s.params i).d (insertionTest (n := (s.params i).n-k i)
        (familyTest (s.family i)))) (familyTest (s.family i))) atTop (𝓝 0) ∧
    Tendsto (fun i => testDistance (s.params i).d
      (insertionTest (deletionTest (L := (s.params i).n+k i) (s.params i).d
        (familyTest (s.family i)))) (familyTest (s.family i))) atTop (𝓝 0) := by
  let n i := (s.params i).n
  let d i := (s.params i).d
  let L i := (s.params i).r*d i
  let l i := n i-k i
  let m i := n i+k i
  let f i := familyTest (s.family i)
  have hnL i : n i ≤ L i := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hn₀ i : (s.params i).N₀ ≤ n i := Nat.sub_le _ _
  have hl₀ i : (s.params i).N₀ ≤ l i := Nat.sub_le_sub_left (hk i) _
  have hln i : l i ≤ n i := Nat.sub_le _ _
  have hnm i : n i ≤ m i := Nat.le_add_right _ _
  have hGeom i := location_stage_width_bound hs i (l i) (hl₀ i) ((hln i).trans (hnL i))
  have hlD i : d i+2 ≤ l i := (hGeom i).2
  have hn₀' i : 0 < n i := (by have h := hlD i; omega : 0 < l i).trans_le (hln i)
  have hη₁ : Tendsto (fun i => ((n i-l i:ℕ):ℝ)/l i) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by positivity) _ hs.2.2
    exact .of_forall fun i => (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le_sub_right (hnL i) (l i)) (Nat.cast_nonneg _)).trans (hGeom i).1
  have hη₂ : Tendsto (fun i => ((m i-n i:ℕ):ℝ)/n i) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by positivity) _ hη₁
    refine .of_forall fun i => ?_
    have hK : k i ≤ n i := (hk i).trans ((Nat.le_add_right _ _).trans (hs.1 i).1.2.2)
    have he : n i-l i = k i := Nat.sub_sub_self hK
    dsimp only [m]
    rw [Nat.add_sub_cancel_left,he]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < l i by have := hlD i; omega))
      (by exact_mod_cast hln i)
  obtain ⟨_,u,hu,hMax,hFit⟩ := hf
  have hUnit : ∀ᶠ i in atTop, (d i:ℝ)/n i*(∑ x,(u i x)^2) = 1 := hu.mono fun _ h => h.2.2
  have hEnergy := tendsto_const_nhds.congr' (hUnit.mono fun _ hi => hi.symm)
  have hBall := diffuse_small_ball u
    (hu.mono fun i hi => ⟨(by have h := (hs.1 i).2.2.2.1; have hr := (hs.1 i).1.1; unfold Parameters.N₀ at h; change 2*d i+(s.params i).r-3<n i-(s.params i).t at h; omega : 2*d i ≤ n i),hi.2.1⟩)
    hEnergy hMax
  let G i := halfspaceScore (downwardMeshScore (l := l i) (hn₀' i) (u i))
  let H i := halfspaceScore (upwardMeshScore (L := m i) (hn₀' i) (u i))
  have hSmall : ∀ᶠ i in atTop, 0 < d i ∧ d i < l i ∧ l i ≤ n i := by
    filter_upwards [(parameter_growth hs).2.eventually_gt_atTop 0] with i hi
    exact ⟨hi,by have := hlD i; omega,hln i⟩
  have hLarge : ∀ᶠ i in atTop, 0 < d i ∧ d i < n i ∧ n i ≤ m i := by
    filter_upwards [hSmall] with i hi
    exact ⟨hi.1,hi.2.1.trans_le hi.2.2,hnm i⟩
  have hPull := diffuse_insertion_limit hn₀' hSmall f u (hu.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
    hEnergy hFit ⟨8,by norm_num,hBall⟩ hη₁
  have hPush := diffuse_deletion_limit hn₀' hLarge f u hu hFit ⟨8,by norm_num,hBall⟩ hη₂
  have hBinary {W : ℕ} (v : Fin W → ℝ) (X : Row W) :
      halfspaceScore v X = 0 ∨ halfspaceScore v X = 1 := by
    unfold halfspaceScore
    split <;> simp
  have hFB i (X : Row (n i)) : f i X = 0 ∨ f i X = 1 := by
    unfold f familyTest
    split <;> simp
  have hNon {W : ℕ} (p q : Test W) (D : ℕ) : 0 ≤ testDistance D p q := by
    unfold testDistance expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  constructor
  · refine squeeze_zero' (.of_forall fun _ => hNon _ _ _) ?_
      (by simpa only [mul_zero] using hPull.const_mul 2)
    exact .of_forall fun i => uniform_round_trip_binary_loss
      (show d i ≤ l i by have := hlD i; omega) (hln i) (f i) (G i) (fun X _ => hFB i X) (fun X _ => hBinary _ X)
  · refine squeeze_zero' (.of_forall fun _ => hNon _ _ _) ?_
      (by simpa only [mul_zero] using hPush.const_mul 2)
    exact .of_forall fun i => uniform_round_trip_deletion_binary_loss
      (show d i ≤ n i by have := hlD i; have := hln i; omega) (hnm i) (f i) (H i)
      (fun X _ => hFB i X) (fun X _ => hBinary _ X)

end Window.Location
