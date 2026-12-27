module

public import Face

@[expose] public section

open Function Finset
noncomputable section
namespace TwoColours

private lemma ray {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (a+t*u = 0 ∨ a+t*u = 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) t, a+s*u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := ha
  rcases lt_or_gt_of_ne hu with h | h
  · refine ⟨-a/u,div_pos_of_neg_of_neg (by linarith) h, Or.inl (by field_simp; ring),?_⟩
    rintro s ⟨hs,ht⟩
    have := (le_div_iff_of_neg h).mp ht
    exact ⟨by linarith, by nlinarith⟩
  · refine ⟨(1-a)/u,div_pos (by linarith) h, Or.inr (by field_simp; ring),?_⟩
    rintro s ⟨hs,ht⟩
    have := (le_div_iff₀ h).mp ht
    exact ⟨by nlinarith, by linarith⟩

private lemma boundary {a b u v : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ a+t*u ∈ Set.Icc (0:ℝ) 1 ∧ b+t*v ∈ Set.Icc (0:ℝ) 1 ∧
      ((a+t*u = 0 ∨ a+t*u = 1) ∨ (b+t*v = 0 ∨ b+t*v = 1)) := by
  by_cases hu : u = 0
  · obtain ⟨t,ht,he,h⟩ := ray hb (hn.resolve_left (not_not.mpr hu))
    exact ⟨t,ht,by simpa [hu] using Set.Ioo_subset_Icc_self ha,h t ⟨ht.le,le_rfl⟩,Or.inr he⟩
  obtain ⟨t,ht,he,h⟩ := ray ha hu
  by_cases hv : v = 0
  · exact ⟨t,ht,h t ⟨ht.le,le_rfl⟩,by simpa [hv] using Set.Ioo_subset_Icc_self hb,Or.inl he⟩
  obtain ⟨s,hs,hf,k⟩ := ray hb hv
  rcases le_total t s with hl | hl
  · exact ⟨t,ht,h t ⟨ht.le,le_rfl⟩,k t ⟨ht.le,hl⟩,Or.inl he⟩
  · exact ⟨s,hs,h s ⟨hs.le,hl⟩,k s ⟨hs.le,le_rfl⟩,Or.inr hf⟩

private lemma direction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d e : ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u*v ≤ 0 ∧ u*a+v*b = 0 ∧ 0 ≤ u*d+v*e := by
  by_cases h : a = 0
  · rcases le_total 0 d with hd | hd
    · exact ⟨1,0, by simp [h,hd]⟩
    · exact ⟨-1,0, by simp [h,hd]⟩
  rcases le_total 0 (b*d-a*e) with hl | hl
  · exact ⟨b,-a,Or.inr (neg_ne_zero.mpr h),by nlinarith,by ring,by linarith⟩
  · exact ⟨-b,a,Or.inr h,by nlinarith,by ring,by linarith⟩

variable {V : Type} [DecidableEq V] {x : V → ℝ} {i j : V}

lemma pair_step {F G : (V → ℝ) → ℝ} {a b c : ℝ} (hij : i ≠ j)
    (hx : valid x) (hi : x i ∈ Set.Ioo (0:ℝ) 1) (hj : x j ∈ Set.Ioo (0:ℝ) 1)
    (hF : Face x i j F a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hG : Upper x i j G 0) :
    ∃ y, valid y ∧ F y ≤ F x ∧ G x ≤ G y ∧ (∀ k, k ≠ i → k ≠ j → y k = x k) ∧
      ((y i = 0 ∨ y i = 1) ∨ (y j = 0 ∨ y j = 1)) := by
  obtain ⟨d,e,f,hg,hf⟩ := hG
  obtain ⟨u,v,hn,hu,hl,hr⟩ := direction ha hb d e
  obtain ⟨t,ht,h1,h2,h3⟩ := boundary hi hj hn
  have h : t*u*(t*v) ≤ 0 := by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hu]
  refine ⟨move x i j (t*u) (t*v),?_,?_,?_,?_,?_⟩
  · intro k
    by_cases hki : k = i
    · simpa [move,hki,hij] using h1
    by_cases hkj : k = j
    · simpa [move,hkj] using h2
    simpa [move,hki,hkj] using hx k
  · rw [hF]
    linarith only [congrArg (t * ·) hl, mul_nonpos_of_nonpos_of_nonneg h hc]
  · rw [hg]
    linarith only [mul_nonneg ht.le hr,mul_nonneg_of_nonpos_of_nonpos h hf]
  · intro k hki hkj
    simp [move,hki,hkj]
  · simpa [move,hij] using h3

variable {r : ℕ} {T : Family V} {w z : Finset V → ℝ} {p K R : ℝ}

lemma cov_nn (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ cov r T w z x p := by
  refine sum_nonneg fun S hS => sum_nonneg fun U hU => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (term_nn hw hx hp.1 S hS)
      (term_nn hz (flip_valid hx) (sub_nonneg.mpr hp.2) U hU)

lemma feasible_blue (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ K)
    (hr : red r T w p x ≤ R) (h : 0 ≤ potential r T w z p K R x) :
    blu r T z p x ≤ 1 := by
  have h1 : 0 < 1 + K*(R-red r T w p x) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk (sub_nonneg.mpr hr))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg hk (cov_nn hw hz hx hp)).trans (sub_nonneg.mp h)) h1)

def frac (x : V → ℝ) (i : V) := x i ∈ Set.Ioo (0:ℝ) 1

/-- Keep red below its initial load R. The potential with coefficient K
includes K = 0 and forces blue feasibility at every subsequent step. -/
theorem reduce_fractional [Fintype V] (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ K)
    (hr : red r T w p x ≤ R) (h : 0 ≤ potential r T w z p K R x) :
    ∃ y, valid y ∧ red r T w p y ≤ R ∧ 0 ≤ potential r T w z p K R y ∧
      (∀ i, ¬ frac x i → y i = x i) ∧ ∀ i j, frac y i → frac y j → i = j := by
  classical
  suffices ∀ U : Finset V, ∀ b : V → ℝ, valid b → red r T w p b ≤ R →
      0 ≤ potential r T w z p K R b → (∀ i, frac b i → i ∈ U) →
      ∃ y, valid y ∧ red r T w p y ≤ R ∧ 0 ≤ potential r T w z p K R y ∧
        (∀ i, ¬ frac b i → y i = b i) ∧ ∀ i j, frac y i → frac y j → i = j from
    this univ x hx hr h (fun i _ => mem_univ i)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro b hb hR hP hU
    by_cases done : ∀ i j, frac b i → frac b j → i = j
    · exact ⟨b,hb,hR,hP,fun _ _ => rfl,done⟩
    push Not at done
    obtain ⟨i,j,hi,hj,hij⟩ := done
    have hG := feasible_blue hw hz hb hp hk hR hP
    have hQ := potential_upper hij hw hz hb hp hk hR hG
    obtain ⟨y,hy,hF,hF',hs,he⟩ := pair_step hij hb hi hj (face_red (r := r) (T := T)
      (w := w) (p := p) hij) (sum_nonneg (inc_nn i hw hb hp.1))
      (sum_nonneg (inc_nn j hw hb hp.1))
      (sum_nonneg fun S hS => diff_nn (hw S hS) hb hp.1) hQ
    have fix (k : V) (hk : ¬ frac b k) : y k = b k :=
      hs k (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    have sub (k : V) (hk : frac y k) : frac b k := by
      by_contra hn
      unfold frac at *
      apply hn; rwa [fix k hn] at hk
    obtain ⟨k,hk,hk'⟩ : ∃ k ∈ U, ¬ frac y k := by
      rcases he with he | he
      · exact ⟨i,hU i hi,by rcases he with h | h <;> simp [frac,h]⟩
      · exact ⟨j,hU j hj,by rcases he with h | h <;> simp [frac,h]⟩
    obtain ⟨o,ho,ho',ho'',hf,hd⟩ := ih (U.erase k) (erase_ssubset hk) y hy
      (hF.trans hR) (hP.trans hF') (fun l hl => mem_erase.mpr
        ⟨by rintro rfl; contradiction,hU l (sub l hl)⟩)
    exact ⟨o,ho,ho',ho'',fun l hl => (hf l (mt (sub l) hl)).trans (fix l hl),hd⟩

end TwoColours
