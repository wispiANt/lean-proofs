module
public import Critical.Rank
public import Critical.Deficit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
open EF Finset
noncomputable section
namespace Critical
variable {n : ℕ} {q a : ℝ} {U : Family (n+1)}

/-- Strict ordering of adjacent integer gaps, the part of Lemma 4 used here. -/
def Adjacent (n : ℕ) (q : ℝ) : Prop :=
  ∀ j : ℕ, j < n → ∀ v ∈ Set.Ioo (0 : ℝ) 1, B n q j v < B n q (j+1) v

def line (n : ℕ) (q c x y : ℝ) := c*(1-q)*x - (n+1-c)*q*y

theorem ball_line (hq : q ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : j ≤ n) (c : ℝ) :
    c*μ q (ball univ j : Family (n+1)) - moment q (ball univ j : Family (n+1)) =
      line n q c (F n q j) (F n q (j-1)) := by
  have e : absent (ball univ j : Family (n+1)) = ball univ j := by ext; simp [liftSet]
  rw [moment_ball hq,mass_sections,e,mass_ball hq hj,section_ball hq hj,line]
  push_cast
  ring

theorem section_line (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hf : Right U)
    {j : ℕ} (hj : j ≤ n) {c : ℝ} (lo : (j : ℝ) ≤ c) (hi : c ≤ (j : ℝ)+1) :
    line n q c (μ q (absent U)) (μ q (present U)) ≤
      line n q c (F n q j) (F n q (j-1)) := by
  rw [← ball_line hq hj]
  refine le_trans ?_ (deficit_max hq U j lo hi)
  rw [mass_sections,line]
  have e := moment_le hq hf
  push_cast at e
  linarith

theorem adjacent_line (hq : q ∈ Set.Ioo (0 : ℝ) 1) {j : ℕ} (hj : j < n) :
    line n q (j+1) (F n q (j+1)) (F n q j) =
      line n q (j+1) (F n q j) (F n q (j-1)) := by
  have A := deficit_max hq (ball univ (j+1) : Family (n+1)) j (c := j+1) (by linarith) le_rfl
  have D := deficit_max hq (ball univ j : Family (n+1)) (j+1) (c := j+1)
    (by push_cast; linarith) (by push_cast; linarith)
  have e := le_antisymm A D
  rw [ball_line hq hj, ball_line hq hj.le, Nat.cast_succ, add_sub_cancel_right] at e
  exact e

private theorem frac_line (hq : q ∈ Set.Ioo (0 : ℝ) 1) (adj : Adjacent n q)
    {j : ℕ} (hj : j < n) (ha : a ∈ Set.Ioo (j : ℝ) (j+1)) :
    line n q (j+1) (F n q j) (F n q (j-1)) < line n q (j+1) (F n q a) (F n q (a-1)) := by
  have h₀ := sub_pos.mpr (F_step (n := n) hq (y := j) ⟨by positivity,by exact_mod_cast hj.le⟩)
  have h₁ := sub_pos.mpr (F_step (n := n) hq (y := j+1) ⟨by positivity,by exact_mod_cast hj⟩)
  rw [add_sub_cancel_right] at h₁
  have H := adj j hj (a-j) ⟨by linarith [ha.1],by linarith [ha.2]⟩
  unfold B at H
  rw [add_sub_cancel_right, show (j : ℝ)-1+(a-j) = a-1 by ring,
    show (j : ℝ)+(a-j) = a by ring] at H
  have e := adjacent_line hq hj
  unfold line at e ⊢
  have hp : 0 < ((j : ℝ)+1)*(1-q) := mul_pos (by positivity) (sub_pos.mpr hq.2)
  have g := mul_lt_mul_of_pos_left ((div_lt_div_iff₀ h₀ h₁).mp H) hp
  apply lt_of_mul_lt_mul_right _ h₀.le
  linear_combination g - (F n q (a-1) - F n q (j-1))*e

theorem rank_nonneg {V : Family n} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hd : Downward V) (hne : V.Nonempty) : 0 ≤ rank n q (μ q V) := by
  obtain ⟨X,hx⟩ := hne
  have sub : ball univ 0 ⊆ V := by
    intro Y hy
    have e : Y = ∅ := by simpa using hy
    exact e.symm ▸ hd X hx ∅ (empty_subset _)
  have h := (rank_strict n hq).monotoneOn (mass_mem hq _) (mass_mem hq _) (mass_mono hq sub)
  simpa [rank_ball hq (Nat.zero_le n)] using h

theorem absent_ne (hd : Downward U) (hne : U.Nonempty) : (absent U).Nonempty := by
  obtain ⟨X,hx⟩ := hne
  exact ⟨∅,mem_absent.mpr (hd X hx _ (by simp [liftSet]))⟩

theorem section_compare (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hf : Right U)
    (adj : Adjacent n q) (ha : a ∈ Set.Icc (0 : ℝ) n) (hx : μ q (absent U) = F n q a) :
    F n q (a-1) ≤ μ q (present U) ∧
    (F n q (a-1) = μ q (present U) → ∃ j : ℕ, j ≤ n ∧ U = ball univ j) := by
  let j := ⌊a⌋₊
  have lo : (j : ℝ) ≤ a := Nat.floor_le ha.1
  have hi : a < (j : ℝ)+1 := Nat.lt_floor_add_one a
  have hj : j ≤ n := by exact_mod_cast lo.trans ha.2
  rcases lo.eq_or_lt with e|e
  · rw [← e] at hx ⊢
    have l := section_line hq hf hj (c := j) le_rfl (by linarith)
    rw [hx,line,line] at l
    have p : 0 < ((n : ℝ)+1-j)*q :=
      mul_pos (by linarith [show (j : ℝ) ≤ n by exact_mod_cast hj]) hq.1
    refine ⟨le_of_mul_le_mul_left (by linarith only [l]) p, fun eq => ⟨j,hj,?_⟩⟩
    apply deficit_unique hq
    · rw [mass_sections, hx, ← eq, mass_ball hq (hj.trans (Nat.le_succ _)),
        pascal hq ⟨by positivity,by exact_mod_cast hj⟩]
    rw [moment_ball hq,section_ball hq hj,eq]
    exact moment_le hq hf
  have jn : j < n := by exact_mod_cast e.trans_le ha.2
  have l := (section_line hq hf hj (c := j+1) (by linarith) le_rfl).trans_lt
    (frac_line hq adj jn ⟨e,hi⟩)
  rw [hx,line,line] at l
  have p : 0 < ((n : ℝ)+1-(j+1))*q :=
    mul_pos (by linarith [show (j : ℝ) < n by exact_mod_cast jn]) hq.1
  have lt : F n q (a-1) < μ q (present U) := lt_of_mul_lt_mul_left (by linarith only [l]) p.le
  exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩

/-- Lemma 5 and its rigidity case, assuming the adjacent comparison in Lemma 4. -/
theorem unit_rank (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hf : Right U)
    (hd : Downward U) (hne : U.Nonempty) (adj : Adjacent n q) :
    let d := rank n q (μ q (absent U)) - rank n q (μ q (present U))
    d ∈ Set.Icc (0 : ℝ) 1 ∧ (d = 1 → ∃ j : ℕ, j ≤ n ∧ U = ball univ j) := by
  have hx := mass_mem hq (absent U)
  have hy := mass_mem hq (present U)
  obtain ⟨a,ex⟩ := rank_spec n hq hx
  obtain ⟨b,ey⟩ := rank_spec n hq hy
  have l := rank_nonneg hq hd.absent (absent_ne hd hne)
  obtain ⟨le,rig⟩ := section_compare hq hf adj ⟨l,a.2⟩ ex.symm
  have h₁ := ((F_strict n hq).le_iff_le (show rank n q (μ q (absent U))-1 ∈
    Set.Icc (-1 : ℝ) n by constructor <;> linarith [a.2]) b).mp (le.trans_eq ey.symm)
  have h₀ := (rank_strict n hq).monotoneOn hy hx (mass_mono hq hd.nested)
  dsimp
  refine ⟨⟨sub_nonneg.mpr h₀,by linarith⟩,fun e => rig ?_⟩
  rw [show rank n q (μ q (absent U))-1 = rank n q (μ q (present U)) by linarith,ey]

end Critical
