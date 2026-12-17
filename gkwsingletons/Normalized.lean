module
public import Bridge
public import Concentration
public import FiniteCube

@[expose] public section
open Filter Topology Set GKWReflection
open scoped Classical
noncomputable section
namespace Singleton
local notation "W" => CubeWeighted.Z

def edge (d : ℕ) (t : ℝ) := d * H d 1 t / W d t
def square (d : ℕ) (t : ℝ) := (d:ℝ)^2 * H d 2 t / W d t
def cover (d : ℕ) (t : ℝ) := (d.choose 2 : ℝ)*H d 2 t / W d t

theorem profile_eq {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    profile d t = Real.sqrt d * H d 0 t / W d t := by
  have he : marked d t = ∑ _ : GKWPoint 2 d, H d 0 t := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hole_eq t (singleton_cube v)]
    unfold holeZ cubeZ Z
    simp_rw [wt_cube]
    rfl
  have hc : (2:ℝ)^d = 2*gkwN d := by
    unfold gkwN
    conv_lhs => rw [show d = d-1+1 by omega, pow_succ']
  have hn : 0 < gkwN d := by unfold gkwN; positivity
  rw [profile, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [GKWPoint, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hc]
  rw [div_eq_mul_inv (_ * H d 0 t), div_eq_mul_inv (_ * H d 0 t)]
  field_simp

theorem basic {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) (hz : 0 < W d t) :
    profile d t ∈ Icc (0:ℝ) 1 ∧ profile d t ≤ Real.sqrt (edge d t) ∧
    edge d t + t*profile d t / Real.sqrt d + cover d t = 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr := holeZ_singleton_sq_le t (0 : GKWPoint 2 d) (⟨0,hd⟩ : Fin d)
  rw [hole_eq t (singleton_cube _), hole_eq t (edge_cube _ _),
    show holeZ t (∅ : Set (GKWPoint 2 d)) = W d t by
      rw [holeZ, sdiff_empty, cube_total]] at hr
  have h0 := H_nn d 0 ht
  have h1 := H_nn d 1 ht
  have h2 := H_nn d 2 ht
  have hx : 0 ≤ profile d t := by rw [profile_eq hd]; positivity
  have hcov : 0 ≤ cover d t := by unfold cover; positivity
  have hs : profile d t ^ 2 ≤ edge d t := by
    rw [profile_eq hd, edge, div_pow, mul_pow, Real.sq_sqrt hd'.le]
    field_simp
    exact hr
  have eq : edge d t + t*profile d t / Real.sqrt d + cover d t = 1 := by
    rw [profile_eq hd, edge, cover]
    field_simp
    linarith [raw_total (0 : GKWPoint 2 d) t]
  exact ⟨⟨hx,by nlinarith [show 0 ≤ t*profile d t / Real.sqrt d by positivity]⟩,
    Real.le_sqrt_of_sq_le hs,eq⟩

theorem lower {d : ℕ} (hd : 1 ≤ d) {η t : ℝ} (hη : 0 < η) (ht : η ≤ t)
    (hu : t ≤ 1) (hz : 0 < W d t) :
    edge d t ^ 2 / (3/(η*Real.sqrt d)+Real.sqrt (edge d t*square d t)) ≤ profile d t := by
  have ht0 := hη.trans_le ht
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h0 := H_nn d 0 ht0.le
  have h1 := H_nn d 1 ht0.le
  have h2 := H_nn d 2 ht0.le
  let a := (t*H d 0 t+d*H d 1 t)/W d t
  have ha : edge d t ≤ a := by
    unfold edge a
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have ha' : a ≤ 1 := by
    rw [show a = _ from rfl, div_le_iff₀ hz, one_mul]
    exact (le_add_of_nonneg_right (by positivity)).trans_eq (raw_total (0 : GKWPoint 2 d) t).symm
  apply envelope _ _ _ _ _ _ a (by unfold edge; positivity) ha ha'
    (basic hd ht0.le hz).1.1 (by positivity) hη ht hu
  have root : Real.sqrt (edge d t*square d t) =
      (d:ℝ)*Real.sqrt d*Real.sqrt (H d 1 t * H d 2 t)/W d t := by
    rw [← Real.sqrt_sq (show 0 ≤ (d:ℝ)*Real.sqrt d*Real.sqrt (H d 1 t * H d 2 t)/W d t
      by positivity)]
    congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd'.le, Real.sq_sqrt (by positivity)]
    unfold edge square
    ring
  rw [root, profile_eq hd]
  unfold a edge
  have h := raw_lower (0 : GKWPoint 2 d) ht0
  field_simp
  rw [Real.sq_sqrt hd'.le]
  linarith only [h]

theorem cover_conc (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, ∀ t : ℝ,
    0 ≤ t → t ≤ 1 → |cover d t - (1-gkwP)| < ε := by
  filter_upwards [eventually_ge_atTop 2, CubeWeighted.square_concentration (ε/2)
    (by positivity)] with d hd h t ht hu
  let v : GKWPoint 2 d := 0
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hc := square_cube v i j (by simp [i,j])
  have inc := square_incidence t hc
  have hn : 0 < gkwN d := by unfold gkwN; positivity
  have hc' : (2:ℝ)^d = 2*gkwN d := by
    unfold gkwN
    conv_lhs => rw [show d = d-1+1 by omega, pow_succ']
  rw [hc', show cubeZ t (univ \ _) = H d 2 t from hole_eq t hc] at inc
  let sum := ∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
      t ^ gkwCount P 0 * (gkwCount P 2 : ℝ)
  have eq : (d.choose 2 : ℝ) * H d 2 t = 2*sum/gkwN d := by
    apply (eq_div_iff hn.ne').mpr
    unfold sum
    linarith only [inc]
  have hb : |sum / W d t / gkwN d - gkwAlpha| < ε / 2 := h t ht hu
  rw [cover, eq, show 2*sum/gkwN d/W d t = 2*(sum/W d t/gkwN d) by ring]
  unfold gkwAlpha at hb
  rw [abs_lt] at hb ⊢
  constructor <;> linarith

theorem uniform (pos : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, 0 < W d t)
    (η : ℝ) (hη : 0 < η) (_ : η < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |profile d t - Real.sqrt gkwP| < ε := by
  have hp : 0 < gkwP := by
    unfold gkwP
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hy : gkwP^2 = 2*(1-gkwP) := by
    unfold gkwP
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply uniform_squeeze profile edge square gkwP η hp hη
  · intro ε hε
    have hlim : Tendsto (fun d : ℕ => (1:ℝ)/Real.sqrt d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [pos, eventually_ge_atTop 1, cover_conc (ε/2) (by positivity),
      hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
      with d hz hd h he t ht
    have ht0 := hη.le.trans ht.1
    obtain ⟨⟨l,u⟩,_,eq⟩ := basic hd ht0 (hz t ⟨ht0,ht.2⟩)
    have a := abs_lt.mp (h t ht0 ht.2)
    have b : t * profile d t / Real.sqrt d ≤ 1 / Real.sqrt d :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right ht.2 l).trans (by simpa using u)) (Real.sqrt_nonneg _)
    have c : 0 ≤ t * profile d t / Real.sqrt d := by positivity
    change 1 / Real.sqrt d < ε/2 at he
    rw [abs_lt]
    constructor <;> linarith
  · intro ε hε
    have hlim : Tendsto (fun d : ℕ => (2:ℝ)/((d:ℝ)-1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (by
        apply tendsto_atTop.2
        intro b
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+1))] with d hd
        exact le_sub_iff_add_le.mpr hd)
    filter_upwards [pos, eventually_ge_atTop 2, cover_conc (ε/4) (by positivity),
      hlim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
      with d hz hd h he t ht
    have ht0 := hη.le.trans ht.1
    have z := hz t ⟨ht0,ht.2⟩
    obtain ⟨⟨l,_⟩,_,eq⟩ := basic (by omega : 1 ≤ d) ht0 z
    have a := abs_lt.mp (h t ht0 ht.2)
    have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have h1 := H_nn d 1 ht0
    have h2 := H_nn d 2 ht0
    have hcov : cover d t ≤ 1 := by
      have b : 0 ≤ edge d t := by unfold edge; positivity
      linarith [show 0 ≤ t*profile d t/Real.sqrt d by positivity]
    have hn : 0 ≤ cover d t := by unfold cover; positivity
    have formula : square d t = 2*cover d t + 2/((d:ℝ)-1)*cover d t := by
      rw [square, cover, Nat.cast_choose_two]
      have : 0 < (d:ℝ)-1 := by linarith
      field_simp
      ring
    change 2/((d:ℝ)-1) < ε/2 at he
    have b : 0 ≤ 2/((d:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    rw [formula,hy,abs_lt]
    constructor <;> nlinarith
  · filter_upwards [pos, eventually_ge_atTop 1] with d hz hd t ht
    have h0 := hη.le.trans ht.1
    have z := hz t ⟨h0,ht.2⟩
    exact ⟨lower hd hη ht.1 ht.2 z, (basic hd h0 z).2.1⟩

end Singleton
