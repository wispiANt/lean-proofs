module
public import Critical.PairBound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.Cert
variable {r n k t : ℕ} {p : Fin r → ℝ} {s : ℝ}

theorem avg_one (hp : Parameters p) (i : Fin r) (x y : ℝ) :
    ∑ m, (1-p m)*(if i = m then y else x) = p i*x+(1-p i)*y := by
  have e (m) : (1-p m)*(if i=m then y else x) =
      (1-p m)*x + if i=m then (1-p i)*(y-x) else 0 := by
    by_cases h : i=m <;> simp [h]; ring
  simp_rw [e,sum_add_distrib,← sum_mul,hp.critical]
  simp; ring

theorem avg_pair (hp : Parameters p) {i j : Fin r} (e : i ≠ j) (x y b c : ℝ) :
    ∑ m, (1-p m)*((if i=m then y else x)*(if j=m then c else b)) =
    (1-(1-p i)-(1-p j))*(x*b)+(1-p i)*(y*b)+(1-p j)*(x*c) := by
  have w (m) : (1-p m)*((if i=m then y else x)*(if j=m then c else b)) =
      (1-p m)*(x*b) + (if i=m then (1-p i)*(y*b-x*b) else 0) +
      (if j=m then (1-p j)*(x*c-x*b) else 0) := by
    by_cases h : i=m
    · subst m; simp [e.symm]; ring
    by_cases d : j=m <;> simp [h,d]; ring
  simp_rw [w,sum_add_distrib,← sum_mul,hp.critical]
  simp; ring

def joint (s x y : ℝ) := √x*(1-y)^(1/s)

theorem joint_step (hp : Parameters p) (hs : s ∈ Set.Ioo (1:ℝ) 2) {i j : Fin r} (ne : i ≠ j)
    (hg : Good (1-p i) (1-p j) s) {D : Fin r → Family (n+1)} (d : ∀ i, Downward (D i)) :
    ∑ m, (1-p m)*joint s (μ (1-p i) (slice D m i)) (μ (1-p j) (slice D m j)) ≤
      joint s (μ (1-p i) (D i)) (μ (1-p j) (D j)) := by
  let X := fun a => μ (1-p a) (absent (D a))
  let Y := fun a => μ (1-p a) (present (D a))
  have e (a) : μ (1-p a) (D a) = (1-(1-p a))*X a+(1-p a)*Y a := mass_sections _ _
  have g := pair_bound hs (hp.omit i) (hp.omit j) hg
    (show 0 ≤ X i from (mass_mem (hp.omit i) _).1) (show 0 ≤ Y i from (mass_mem (hp.omit i) _).1)
    (show 0 ≤ 1-X j from sub_nonneg.mpr (mass_mem (hp.omit j) _).2)
    (show 1-X j ≤ 1-Y j from sub_le_sub_left (mass_mono (hp.omit j) (d j).nested) _)
  have u (a m) : μ (1-p a) (slice D m a) = if a=m then Y a else X a := by
    by_cases h : a=m <;> simp [slice,h,X,Y]
  simp_rw [joint,u,e]
  rw [show 1-((1-(1-p j))*X j+(1-p j)*Y j) = (1-(1-p j))*(1-X j)+(1-p j)*(1-Y j) by ring]
  refine le_trans (le_of_eq ?_) g
  rw [← avg_pair hp ne]
  refine sum_congr rfl fun m _ => ?_
  by_cases a : i=m <;> by_cases b : j=m <;> simp [a,b]

theorem expand_finite (hp : Parameters p) (hs : s ∈ Set.Ioo (1:ℝ) 2)
    (hg : ∀ i j, i ≠ j → Good (1-p i) (1-p j) s)
    {D : Fin r → Family n} (d : ∀ i, Downward (D i)) (h : Avoid D) (i) :
    μ (1-p i) (D i) ≤ ∑ j ∈ univ.erase i, joint s (μ (1-p i) (D i)) (μ (1-p j) (D j)) := by
  induction n with
  | zero =>
    obtain ⟨m,e⟩ := avoid_zero h p
    have l (j) (_ : j ∈ univ.erase i) :
        0 ≤ joint s (μ (1-p i) (D i)) (μ (1-p j) (D j)) :=
      mul_nonneg (sqrt_nonneg _) (rpow_nonneg (sub_nonneg.mpr (mass_mem (hp.omit j) _).2) _)
    by_cases b : m=i
    · subst m; exact e.le.trans (sum_nonneg l)
    refine le_trans ?_ (single_le_sum l (mem_erase.mpr ⟨b,mem_univ m⟩))
    rw [joint,e,sub_zero,one_rpow,mul_one]
    have v := mass_mem (hp.omit i) (D i)
    exact le_sqrt_of_sq_le (by nlinarith [v.1,v.2])
  | succ n ih =>
    have a := sum_le_sum (s := univ) (fun m _ =>
      mul_le_mul_of_nonneg_left (ih (down_slice d m) (avoid_slice h m)) (hp.omit m).1.le)
    simp_rw [mul_sum] at a
    rw [sum_comm (s := univ) (t := univ.erase i)] at a
    refine le_trans (le_trans ?_ a) (sum_le_sum fun j hj =>
      joint_step hp hs (mem_erase.mp hj).1.symm (hg i j (mem_erase.mp hj).1.symm) d)
    rw [mass_sections,sub_sub_cancel,← avg_one hp]
    exact le_of_eq (sum_congr rfl fun m _ => by by_cases e : i=m <;> simp [slice,e])

theorem expand (hp : Parameters p) (hs : s ∈ Set.Ioo (1:ℝ) 2)
    (hg : ∀ i j, i ≠ j → Good (1-p i) (1-p j) s)
    {P : Data r} (h : Admissible p t P) {A : Fin r → PointSet k}
    (c : k-(univ.biUnion A).card < t) (i : Fin r) :
    ∃ j, j ≠ i ∧ (1/(((r-1 : ℕ):ℝ)^s))*(P k i (A i))^(s/2) ≤ 1-P k j (A j) := by
  have u : 0 < s := by linarith [hs.1]
  obtain ⟨X,a,b⟩ := (limits hp t P).mp h
  let y := fun i => P k i (A i)
  have z (i) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp b k) i) (A i)
  have w : y i ≤ ∑ j ∈ univ.erase i, joint s (y i) (y j) := by
    apply le_of_tendsto_of_tendsto' (z i) (tendsto_finsetSum _ fun j _ =>
      (z i).sqrt.mul (((z j).const_sub 1).rpow_const (Or.inr (one_div_pos.mpr u).le)))
    intro m
    obtain ⟨l,D,d,f,e⟩ := finite_section (a m) c
    simpa only [joint,← e] using expand_finite hp hs hg d f i
  have hr : 0 < r-1 := by have := hp.rows; omega
  obtain ⟨j,m,f⟩ := exists_max_image (univ.erase i) (fun j => 1-y j)
    (card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; exact hr))
  refine ⟨j,(mem_erase.mp m).1,?_⟩
  have l : 0 ≤ y i := h.cube.1 _ _ _
  have d (j) : 0 ≤ 1-y j := sub_nonneg.mpr (h.cube.2 _ _ _)
  have g : √(y i) ≤ ((r-1:ℕ):ℝ)*(1-y j)^(1/s) := by
    rcases l.eq_or_lt with e|e
    · rw [← e,sqrt_zero]; exact mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (d _) _)
    have a' := w.trans (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (rpow_le_rpow (d z) (f z hz) (one_div_pos.mpr u).le) (sqrt_nonneg (y i)))
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul] at a'
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr e)
    linarith only [a',sq_sqrt l]
  have v := rpow_le_rpow (sqrt_nonneg _) g u.le
  rw [sqrt_eq_rpow,← rpow_mul l,show (1:ℝ)/2*s=s/2 by ring,mul_rpow (by positivity)
    (rpow_nonneg (d _) _),← rpow_mul (d _),one_div,inv_mul_cancel₀ u.ne',rpow_one] at v
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact v

theorem section_expansion (hp : Parameters p) (hr : 3 ≤ r) :
    ∃ c γ : ℝ, 0 < c ∧ γ ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ {t k : ℕ} {P : Data r}, Admissible p t P →
        ∀ A : Fin r → PointSet k, k-(univ.biUnion A).card < t → ∀ i,
        (∃ j, j ≠ i ∧ c*(P k i (A i))^γ ≤ 1-P k j (A j)) ∧
        (∏ j ∈ univ.erase i, (P k j (A j))^(1/(1-p i))) ≤ 1-P k i (A i) := by
  obtain ⟨s,h,g⟩ := good_exists hp hr
  have w : 0 < r-1 := by omega
  refine ⟨1/(((r-1:ℕ):ℝ)^s),s/2,by positivity,⟨by linarith [h.1],by linarith [h.2]⟩,?_⟩
  intro t k P d A a i
  exact ⟨expand hp h g d a i,section_reverse hp d a i⟩
end Critical.Cert
