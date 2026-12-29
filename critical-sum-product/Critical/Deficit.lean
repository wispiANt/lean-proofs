module
public import Critical.Last
public import Critical.Integer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open EF Finset
namespace Critical

variable {n : ℕ} {q : ℝ}

def wt (n : ℕ) (q : ℝ) (j : ℕ) := q^j * (1-q)^(n-j)

theorem wt_pos (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n j : ℕ) : 0 < wt n q j :=
  mul_pos (pow_pos hq.1 _) (pow_pos (sub_pos.mpr hq.2) _)

theorem mass_mono (hq : q ∈ Set.Ioo (0 : ℝ) 1) {U V : Family n} (h : U ⊆ V) :
    μ q U ≤ μ q V :=
  sum_le_sum_of_subset_of_nonneg h fun X _ _ => (wt_pos hq n X.card).le

theorem mass_mem (hq : q ∈ Set.Ioo (0 : ℝ) 1) (U : Family n) :
    μ q U ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg (fun X _ => (wt_pos hq n X.card).le),
    (mass_mono hq (subset_univ U)).trans_eq (mass_univ q n)⟩

theorem incidence_last (q : ℝ) (U : Family (n+1)) :
    incidence U (wt (n+1) q) (Fin.last n) = q*μ q (present U) := by
  have e : U.filter (fun X => Fin.last n ∈ X) = (present U).image withLast := by
    ext X
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨ha,hp⟩
      obtain ⟨Y,rfl|rfl⟩ := split_set X
      · exact (last_out Y hp).elim
      exact ⟨Y,mem_present.mpr ha,rfl⟩
    rintro ⟨Y,hy,rfl⟩
    exact ⟨mem_present.mp hy,mem_insert_self _ _⟩
  rw [incidence,e,sum_image withLast_inj.injOn,μ,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [wt,withLast,card_insert_of_notMem (last_out X),liftSet,card_map,
    Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

theorem incidence_ball (hq : q ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (i k : Fin n) :
    incidence (ball univ j) (wt n q) i ≤ incidence (ball univ j) (wt n q) k := by
  by_cases h : i = k
  · rw [h]
  refine incidence_le h (fun X hx hi hk => ?_) (fun a => (wt_pos hq n a).le)
  simp only [mem_ball, inter_univ] at hx ⊢
  rwa [move,card_insert_of_notMem (fun e => hk (mem_erase.mp e).2),card_erase_add_one hi]

def moment (q : ℝ) (U : Family n) := ∑ X ∈ U, (X.card : ℝ)*wt n q X.card

theorem moment_ball (hq : q ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    moment q (ball (univ : PointSet (n+1)) j) =
      ((n+1 : ℕ) : ℝ) * (q*μ q (present (ball (univ : PointSet (n+1)) j))) := by
  rw [moment, ← incidence_sum, ← incidence_last]
  have e (i : Fin (n+1)) := le_antisymm (incidence_ball hq j i (Fin.last n))
    (incidence_ball hq j (Fin.last n) i)
  rw [sum_congr rfl (fun i _ => e i), sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

theorem deficit_formula (q c : ℝ) (U : Family n) :
    c * μ q U - moment q U = ∑ X ∈ U, (c-X.card)*wt n q X.card := by
  unfold μ moment wt
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun X _ => (sub_mul _ _ _).symm

/-- A level cutoff maximizes the signed size deficit. When the cutoff is
strictly between two levels all atoms have a strict preference. -/
theorem deficit_max (hq : q ∈ Set.Ioo (0 : ℝ) 1) (U : Family n) (j : ℕ) {c : ℝ}
    (lo : (j : ℝ) ≤ c) (hi : c ≤ (j : ℝ)+1) :
    c*μ q U - moment q U ≤ c*μ q (ball univ j : Family n) - moment q (ball univ j : Family n) := by
  rw [deficit_formula,deficit_formula]
  let W := ball (univ : PointSet n) j
  let f := fun X : PointSet n => (c-X.card)*wt n q X.card
  calc
    _ ≤ ∑ X ∈ U ∩ W, f X := by
      refine sum_le_sum_of_subset_of_nonpos inter_subset_left (fun X hx hn => ?_)
      have h : j < X.card := by simpa [W] using (show X ∉ W from fun hw => hn (mem_inter.mpr ⟨hx,hw⟩))
      have h' : (j : ℝ)+1 ≤ X.card := by exact_mod_cast h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hi.trans h')) (wt_pos hq n _).le
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro X hx _
      have h : X.card ≤ j := by simpa [W] using hx
      exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr h).trans lo)) (wt_pos hq n _).le

theorem deficit_unique (hq : q ∈ Set.Ioo (0 : ℝ) 1) (U : Family n) (j : ℕ)
    (hm : μ q U = μ q (ball univ j : Family n))
    (he : moment q U ≤ moment q (ball univ j : Family n)) : U = ball univ j := by
  let c := (j : ℝ) + 1/2
  let f := fun X : PointSet n => (c-X.card)*wt n q X.card
  have best (V : Family n) : ∑ X ∈ V, f X ≤ ∑ X ∈ U, f X := by
    have h := deficit_max hq V j (c := c) (by unfold c; linarith) (by unfold c; linarith)
    unfold f
    rw [← deficit_formula, ← deficit_formula, hm]
    exact h.trans (sub_le_sub_left he _)
  ext X
  simp only [mem_ball,inter_univ]
  constructor
  · intro hx
    by_contra! h
    have h' : (j : ℝ)+1 ≤ X.card := by exact_mod_cast h
    have hn : f X < 0 := mul_neg_of_neg_of_pos (by unfold c; linarith) (wt_pos hq n _)
    have e := best (U.erase X)
    linarith [add_sum_erase U f hx]
  intro hx
  by_contra h
  have h' : (X.card : ℝ) ≤ j := by exact_mod_cast hx
  have hp : 0 < f X := mul_pos (by unfold c; linarith) (wt_pos hq n _)
  have e := best (insert X U)
  rw [sum_insert h] at e
  linarith

theorem moment_le (hq : q ∈ Set.Ioo (0 : ℝ) 1) {U : Family (n+1)} (hf : Right U) :
    moment q U ≤ ((n+1 : ℕ) : ℝ)*(q*μ q (present U)) := by
  rw [← incidence_last]
  exact size_le_last hf (fun j => (wt_pos hq _ j).le)

theorem section_ball (hq : q ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : j ≤ n) :
    μ q (present (ball (univ : PointSet (n+1)) j)) = F n q (j-1) := by
  cases j with
  | zero =>
    rw [show present (ball (univ : PointSet (n+1)) 0) = ∅ by
            ext X; simp [withLast,card_insert_of_notMem (last_out X)]]
    simp [μ]
  | succ j =>
    rw [show present (ball (univ : PointSet (n+1)) (j+1)) = ball univ j by
          ext X; simp [withLast,liftSet],mass_ball hq (by omega),Nat.cast_succ,add_sub_cancel_right]

end Critical
