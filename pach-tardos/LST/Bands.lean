module

public import LST.Ratios

@[expose] public section

namespace LST
noncomputable section
open Finset
variable {n m i j K s : ℕ} {p z x y u v U V' : ℝ}

def blend (θ a b : ℝ) := (1-θ)*a+θ*b
def scale (z θ : ℝ) := blend θ (z^2) 1
def frac (z θ : ℝ) := θ / scale z θ
def level (p : ℝ) (n i : ℕ) (θ : ℝ) := H p n i - (1-θ)*atom p n i

theorem level_succ (p : ℝ) (n i : ℕ) (θ : ℝ) :
    level p n (i+1) θ = H p n i + θ*atom p n (i+1) := by
  rw [level,H_step]; ring

theorem level_zero (p : ℝ) (n : ℕ) (θ : ℝ) :
    level p n 0 θ = θ*p^n := by
  simp [level,H,atom]; ring

@[simp] theorem level_one (p : ℝ) (n i : ℕ) : level p n i 1 = H p n i := by simp [level]

theorem H_zero (p : ℝ) (n : ℕ) : H p n 0 = p^n := by simp [H]
theorem H_full (p : ℝ) (n : ℕ) : H p n n = 1 := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H_step, H_loss p (le_refl n), ih]
    simp [atom,pow_succ]
    ring

theorem H_mono (hp : 0 < p) (hq : p < 1) (hij : i ≤ j) (hj : j ≤ n) :
    H p n i ≤ H p n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [H_step]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (atom_pos hp hq hj).le)

theorem H_strict (hp : 0 < p) (hq : p < 1) (hij : i < j) (hj : j ≤ n) :
    H p n i < H p n j := by
  refine lt_of_lt_of_le ?_ (H_mono hp hq hij hj)
  rw [H_step]
  exact lt_add_of_pos_right _ (atom_pos hp hq (by omega))

theorem level_bounds (hp : 0 < p) (hq : p < 1) (hi : i ≤ n) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ level p n i u ∧ level p n i u ≤ H p n i := by
  constructor
  · cases i with
    | zero => rw [level_zero]; positivity
    | succ i =>
      rw [level_succ]
      have h := H_mono hp hq (Nat.zero_le i) (by omega : i ≤ n)
      rw [H_zero] at h
      exact add_nonneg (le_trans (by positivity) h) (mul_nonneg hu (atom_pos hp hq hi).le)
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu') (atom_pos hp hq hi).le)

theorem level_mono (hp : 0 < p) (hq : p < 1) (hi : i ≤ n) :
    level p n i u ≤ level p n i v ↔ u ≤ v := by
  unfold level
  rw [sub_le_sub_iff_left,mul_le_mul_iff_left₀ (atom_pos hp hq hi),sub_le_sub_iff_left]

theorem level_order (hp : 0 < p) (hq : p < 1) (hij : i < j) (hj : j ≤ n)
    (hv : 0 < v) : H p n i < level p n j v := by
  obtain _|j := j
  · omega
  rw [level_succ]
  exact (H_mono hp hq (by omega : i ≤ j) (by omega : j ≤ n)).trans_lt
    (lt_add_of_pos_right _ (mul_pos hv (atom_pos hp hq hj)))

theorem exists_level (hp : 0 < p) (hq : p < 1) (hx : p^n ≤ x) (hx' : x ≤ 1) :
    ∃ i ≤ n, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ x = level p n i u := by
  suffices ∀ j ≤ n, x ≤ H p n j → ∃ i ≤ j, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ x = level p n i u from
    this n le_rfl (by rwa [H_full])
  intro j
  induction j with
  | zero =>
    intro _ he
    exact ⟨0,le_rfl,1,one_pos,le_rfl,by rw [level_one]; exact le_antisymm he (by rwa [H_zero])⟩
  | succ j ih =>
    intro hj he
    by_cases h : x ≤ H p n j
    · obtain ⟨i,hi,w,hw⟩ := ih (by omega) h
      exact ⟨i,by omega,w,hw⟩
    have hd := atom_pos hp hq hj
    rw [H_step] at he
    refine ⟨j+1,le_rfl, (x-H p n j)/atom p n (j+1),
      div_pos (sub_pos.mpr (not_le.mp h)) hd,(div_le_one hd).mpr (by linarith),?_⟩
    rw [level_succ,div_mul_cancel₀ _ hd.ne']; ring

structure Band (p z : ℝ) (K s : ℕ) (x U : ℝ) (i : ℕ) (u : ℝ) : Prop where
  index : i ≤ K+s
  pos : 0 < u
  le : u ≤ 1
  height : x = level p (K+s) i u
  weight : U*(z^2)^i = (z^2)^s * scale z u

def Weight (p z : ℝ) (K s : ℕ) (x U : ℝ) : Prop :=
  ∃ i u, Band p z K s x U i u

namespace Bias
variable (h : Bias p z K s)
include h

theorem scale_bounds (hu : 0 < u) (hu' : u ≤ 1) : z^2 < scale z u ∧ scale z u ≤ 1 := by
  unfold scale blend
  constructor
  · nlinarith only [mul_pos hu (sub_pos.mpr h.wlt)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h.wlt.le)]

theorem scale_mono : scale z u ≤ scale z v ↔ u ≤ v := by
  unfold scale blend
  constructor
  · intro he; by_contra! hn
    linarith only [he,mul_pos (sub_pos.mpr h.wlt) (sub_pos.mpr hn)]
  · intro he
    linarith only [mul_nonneg (sub_nonneg.mpr h.wlt.le) (sub_nonneg.mpr he)]

theorem weight_exists (hx : p^(K+s) ≤ x) (hx' : x ≤ 1) :
    ∃ U, Weight p z K s x U := by
  obtain ⟨i,hi,u,hu,hu',he⟩ := exists_level h.pos h.unit hx hx'
  exact ⟨_,i,u,hi,hu,hu',he,div_mul_cancel₀ _ (pow_pos (pow_pos h.zpos 2) i).ne'⟩

theorem weight_pos (hx : Weight p z K s x U) : 0 < U := by
  obtain ⟨i,u,he⟩ := hx
  have hs := (sq_nonneg z).trans_lt (h.scale_bounds he.pos he.le).1
  have hz := h.zpos
  exact pos_of_mul_pos_left (he.weight.symm ▸
    (by positivity : 0 < (z^2)^s * scale z u)) (by positivity : 0 ≤ (z^2)^i)

theorem band_order (hx : Band p z K s x U i u) (hy : Band p z K s y V' j v) (hij : i < j) :
    x < y ∧ U < V' := by
  constructor
  · rw [hx.height,hy.height]
    exact (level_bounds h.pos h.unit hx.index hx.pos.le hx.le).2.trans_lt
      (level_order h.pos h.unit hij hy.index hy.pos)
  · have hz := h.zpos
    have hu := h.weight_pos (show Weight p z K s x U from ⟨_,_,hx⟩)
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (z^2)^j)).mp
    rw [hy.weight]
    have hl := pow_le_pow_of_le_one (sq_nonneg z) h.wlt.le hij
    refine (mul_le_mul_of_nonneg_left hl hu.le).trans_lt ?_
    rw [pow_succ,← mul_assoc,hx.weight,mul_assoc]
    exact mul_lt_mul_of_pos_left
      ((mul_le_of_le_one_left (sq_nonneg z) (h.scale_bounds hx.pos hx.le).2).trans_lt
        (h.scale_bounds hy.pos hy.le).1) (by positivity)

theorem weight_order (hx : Weight p z K s x U) (hy : Weight p z K s y V') : U ≤ V' ↔ x ≤ y := by
  obtain ⟨i,u,hx⟩ := hx
  obtain ⟨j,v,hy⟩ := hy
  rcases lt_trichotomy i j with hij|rfl|hij
  · have e := h.band_order hx hy hij
    exact iff_of_true e.2.le e.1.le
  · have hz := h.zpos
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (z^2)^i),hx.weight,hy.weight,
      mul_le_mul_iff_right₀ (by positivity : 0 < (z^2)^s),h.scale_mono,hx.height,hy.height,
      level_mono h.pos h.unit hx.index]
  · have e := h.band_order hy hx hij
    exact iff_of_false e.2.not_ge e.1.not_ge

theorem knot_weight (hi : i ≤ K+s) :
    Weight p z K s (H p (K+s) i) ((z^2)^s/(z^2)^i) := by
  have hz := h.zpos
  exact ⟨i,1,hi,one_pos,le_rfl,by simp, by rw [div_mul_cancel₀ _ (by positivity)]; simp [scale,blend]⟩
end Bias
end
end LST
