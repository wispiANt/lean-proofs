module

public import EK.ShadowColex
public import EK.ShadowLayer
public import EK.SizeRatio

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Shadow
variable {k : ℕ}

def rate (k : ℕ) : ℝ := k / ((k:ℝ)-2)
def pivot (k : ℕ) : ℝ := ((k:ℝ)-1)*(k-2)/(4*k*(4*k+1))

theorem rate_ge (hk : 4 ≤ k) : 1 ≤ rate k := by
  have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
  exact (one_le_div (by linarith : 0 < (k:ℝ)-2)).mpr (by linarith)

theorem first_card (hk : 4 ≤ k) :
    ((4*k).choose (3*k+2) : ℝ) = ((k:ℝ)-1)/(4*k+1) * Size.w k (k-1) := by
  have h := Nat.add_one_mul_choose_eq (4*k) (k-2)
  rw [show k-2+1 = k-1 by omega] at h
  have e := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at e
  push_cast at e
  rw [← Nat.choose_symm (by omega : 3*k+2 ≤ 4*k), show 4*k-(3*k+2) = k-2 by omega,
    div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold Size.w
  linear_combination e

theorem second_card (hk : 4 ≤ k) :
    ((4*k-1).choose (3*k+2) : ℝ) = pivot k * Size.w k (k-1) := by
  rw [← Nat.choose_symm (by omega : 3*k+2 ≤ 4*k-1),
    show 4*k-1-(3*k+2) = k-3 by omega, show 4*k-1 = 4*k+1-2 by omega]
  exact Size.lower (by omega)

theorem normalized (hk : 4 ≤ k) {a b d e z : ℝ}
    (ha : a = min z (pivot k * Size.w k (k-1))) (hz : z = a+b)
    (hd : a*(3*k+2) ≤ d*(k-2)) (he : b*(3*k+1) ≤ e*(k-1)) (hb : 0 ≤ b) (he' : 0 ≤ e) :
    min (rate k * (z / Size.w k (k-1))) (z / Size.w k (k-1) + (rate k - 1)*pivot k)
      ≤ (d+e) / Size.w k k := by
  have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by linarith
  have hw : 0 < Size.w k k := Size.pos (by omega)
  have hw' : 0 < Size.w k (k-1) := Size.pos (by omega)
  have h1 : rate k * (a / Size.w k (k-1)) ≤ d / Size.w k k := by
    rw [Size.prev (by omega), rate]
    have h2 : 0 < (k:ℝ)-2 := by linarith
    field_simp
    linarith
  have h2 : b / Size.w k (k-1) ≤ e / Size.w k k := by
    rw [Size.prev (by omega)]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hb]
  rw [add_div]
  refine le_trans ?_ (add_le_add h1 h2)
  rcases le_total z (pivot k * Size.w k (k-1)) with hl|hl
  · rw [min_eq_left hl] at ha
    exact (min_le_left _ _).trans (by rw [ha]; exact le_add_of_nonneg_right (by positivity))
  rw [min_eq_right hl] at ha
  refine (min_le_right _ _).trans ?_
  rw [hz,add_div,ha,mul_div_cancel_right₀ _ hw'.ne']
  linarith

theorem avg_inter (A F : Family k) :
    avg A (ind F) = ((A ∩ F).card : ℝ) / A.card := by
  unfold avg ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]

theorem avg_subset {F : Family k} {j : ℕ} (hs : F ⊆ layer j univ) :
    avg (layer j univ) (ind F) = (F.card : ℝ) / Size.w k j := by
  rw [avg_inter,inter_eq_right.mpr hs]
  simp [layer, Size.w, Point]

theorem expansion (hk : 4 ≤ k) {F : Family k}
    (hc : avg (layer (k-1) univ) (ind F) ≤ ((k:ℝ)-1)/(4*k+1)) :
    Expansion (layer (k-1) univ) (layer k univ) F (rate k) (pivot k) := by
  intro S hs
  have hs' := hs.trans inter_subset_left
  have hcard : S.card ≤ (4*k).choose (3*k+2) := by
    rw [avg_inter] at hc
    have hw : ((layer (k-1) (univ : Finset (Point k))).card : ℝ) = Size.w k (k-1) := by
      simp [layer, Size.w, Point]
    rw [hw,div_le_iff₀ (Size.pos (by omega)), ← first_card hk] at hc
    exact (card_le_card hs).trans (by exact_mod_cast hc)
  obtain ⟨a,b,d,e,h1,h2,h3,h4,h5⟩ := upper_count hk hs' hcard
  rw [avg_subset hs', avg_subset (show upper (layer k univ) S ⊆ layer k univ
    from filter_subset _ _)]
  have ha : (a:ℝ) = min (S.card : ℝ) (pivot k * Size.w k (k-1)) := by
    rw [← second_card hk]
    exact_mod_cast h3
  have hd := congrArg (Nat.cast : ℕ → ℝ) h1
  push_cast at hd
  have he : (a:ℝ)*(3*k+2) ≤ d*((k:ℝ)-2) := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_sub (by omega : 2 ≤ k)]
    exact_mod_cast h4
  have hf : (b:ℝ)*(3*k+1) ≤ e*((k:ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast h5
  exact (normalized hk ha hd he hf (by positivity) (by positivity)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h2) (Size.pos (by omega)).le)

/-- Full transport bound for either value of the correction coefficient G. -/
theorem flow_bound (hk : 4 ≤ k) {F : Family k}
    (hu : ∀ Z ∈ F, ∀ X, Z ⊆ X → X ∈ F)
    {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G)
    (T : Finset (Point k) → ℝ) (ht : ∀ X ∈ layer k univ, 0 ≤ T X)
    (hy : ∀ X ∈ layer k univ, 0 ≤ ind F X * (1 - E * K k univ (ind F) X) + G * T X)
    {m t e c : ℝ}
    (hm : avg (layer k univ) (fun X => ind F X * (1 - E * K k univ (ind F) X)) = m)
    (ht' : avg (layer k univ) T = t)
    (he : avg (layer (k-1) univ) (fun Z => ind F Z * K k univ (ind F) Z) = e)
    (hc : avg (layer (k-1) univ) (ind F) = c) (hcap : c ≤ ((k:ℝ)-1)/(4*k+1)) :
    rate k * pivot k + (if pivot k ≤ c then 1 else rate k)*(c - pivot k) ≤
      m + G*t + rate k * factor k * E * e := by
  refine le_trans ?_ (layer_transport (by omega) hu (rate_ge hk) hE hG
    (expansion hk (hc.le.trans hcap)) T ht hy hm ht' he hc)
  split_ifs with h
  · exact le_min (by nlinarith [rate_ge hk]) (by linarith)
  exact le_min (by linarith) (by nlinarith [rate_ge hk])

end EK.Shadow
