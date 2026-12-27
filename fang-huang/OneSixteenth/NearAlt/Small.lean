module
public import OneSixteenth.NearAlt.Slice
public import OneSixteenth.NearAlt.Phi

@[expose] public section


/-! The split `P = P₁ + P₂`: `P₁ = Σ_{i∈Q} 16·1_{G_i}`, `G_i` the points of
`F` in the slice with only sign `i` wrong, and `P₂` the points with at least two wrong signs.
Bound `z·𝓔(P₁) ≤ (4/3)⁴·1.048·z⁴` for `z² ≥ η₁`. -/
namespace FangHuang
namespace NA
open Finset
variable {n : ℕ}

section
variable (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool)

def flipc (i : Fin n) : Fin n → Bool := Function.update c i (!c i)

def Gs (i : Fin n) : Finset (Vertex n) := F.filter fun x => x ∈ cube Q (flipc c i)

def D2 : Finset (Vertex n) := (F \ cube Q c).filter fun x => 2 ≤ nd Q c x

def D1 : Finset (Vertex n) := (F \ cube Q c).filter fun x => nd Q c x = 1

theorem Gs_sub (i : Fin n) : Gs F Q c i ⊆ cube Q (flipc c i) := fun x hx => (mem_filter.mp hx).2

/-- Disagreement set. -/
def dis (x : Vertex n) : Finset (Fin n) := Q.filter fun k => ¬ x k = c k

theorem mem_flip_iff {i : Fin n} (hi : i ∈ Q) (x : Vertex n) :
    x ∈ cube Q (flipc c i) ↔ dis Q c x = {i} := by
  rw [mem_cube]
  constructor
  · intro h; ext k
    simp only [dis, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hk, hne⟩
      by_contra hki
      have := h k hk
      simp [flipc, Function.update_of_ne hki] at this
      exact hne this
    · rintro rfl
      refine ⟨hi, fun he => ?_⟩
      have := h k hi
      simp [flipc] at this
      rw [he] at this; cases c k <;> simp at this
  · intro h k hk
    have hm : k ∈ dis Q c x ↔ k = i := by rw [h, mem_singleton]
    simp only [dis, mem_filter] at hm
    by_cases hki : k = i
    · subst hki
      have := (hm.mpr rfl).2
      simp only [flipc, Function.update_self]
      cases hx : x k <;> cases hc : c k <;> simp_all
    · simp only [flipc, Function.update_of_ne hki]
      by_contra hne
      exact hki (hm.mp ⟨hk, hne⟩)

theorem point_P1 (x : Vertex n) :
    ∑ i ∈ Q, ind 16 (Gs F Q c i) x = ind 16 (D1 F Q c) x := by
  have e : ∀ i ∈ Q, ind 16 (Gs F Q c i) x = if x ∈ F ∧ dis Q c x = {i} then 16 else 0 := by
    intro i hi
    unfold ind Gs
    simp only [mem_filter, mem_flip_iff Q c hi]
  rw [sum_congr rfl e]
  unfold ind D1
  simp only [mem_filter, mem_sdiff]
  by_cases hF : x ∈ F
  · by_cases h1 : (dis Q c x).card = 1
    · obtain ⟨i0, hi0⟩ := card_eq_one.mp h1
      have hi0Q : i0 ∈ Q := (mem_filter.mp (hi0 ▸ mem_singleton_self i0 : i0 ∈ dis Q c x)).1
      have hnd : nd Q c x = 1 := h1
      have hC : x ∉ cube Q c := fun h => by
        rw [← nd_eq_zero] at h; omega
      simp only [hF, true_and, hi0, singleton_inj, hnd, hC, not_false_eq_true, and_self, if_true]
      rw [sum_ite_eq Q i0]; simp [hi0Q]
    · have hnd : ¬ nd Q c x = 1 := h1
      simp only [hnd, and_false, if_false]
      refine sum_eq_zero fun i _ => ?_
      rw [if_neg]; rintro ⟨-, h⟩; exact h1 (by rw [h, card_singleton])
  · simp [hF]

theorem point_P (x : Vertex n) :
    ind 16 (F \ cube Q c) x = ind 16 (D1 F Q c) x + ind 16 (D2 F Q c) x := by
  unfold ind D1 D2
  simp only [mem_filter]
  by_cases h : x ∈ F \ cube Q c
  · have : nd Q c x ≠ 0 := fun h0 => (mem_sdiff.mp h).2 ((nd_eq_zero Q c).mp h0)
    by_cases h1 : nd Q c x = 1
    · simp [h, h1]
    · have : 2 ≤ nd Q c x := by omega
      simp [h, h1, this]
  · simp [h]

theorem ex_D1 : ex (ind 16 (D1 F Q c)) = nearEta F Q c 1 := by
  rw [ex_ind]; rfl

theorem ex_D2 (hQ : Q.card = 4) :
    ex (ind 16 (D2 F Q c)) = nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4 := by
  have h := ex_congr (point_P F Q c)
  rw [ex_add, ex_D1, ex_P F Q c hQ] at h
  linarith

theorem sum_a : ∑ i ∈ Q, ex (ind 16 (Gs F Q c i)) = nearEta F Q c 1 := by
  rw [← ex_sum, ← ex_D1]; exact ex_congr (point_P1 F Q c)

theorem nd_flip {i j : Fin n} (hi : i ∈ Q) (hj : j ∈ Q) :
    nd Q (flipc c i) (flipc c j) = if i = j then 0 else 2 := by
  unfold nd
  split
  · next h => subst h; simp
  · next h =>
    have : (Q.filter fun k => ¬ flipc c j k = flipc c i k) = {i, j} := by
      ext k
      simp only [mem_filter, mem_insert, mem_singleton]
      by_cases hki : k = i
      · subst hki; simp [flipc, Function.update_of_ne h, hi]
      · by_cases hkj : k = j
        · subst hkj; simp [flipc, Function.update_of_ne hki, hj]
        · simp [flipc, Function.update_of_ne hki, Function.update_of_ne hkj, hki, hkj]
    rw [this, card_pair h]

theorem kap_flip (hQ : Q.card = 4) {i j : Fin n} (hi : i ∈ Q) (hj : j ∈ Q) :
    kap Q (flipc c i) (flipc c j) = (4/3)^4 * (if i = j then 1 else 1/4) := by
  rw [kap_eq Q _ _ hQ, nd_flip Q c hi hj]
  split <;> norm_num

/-- The per-pair bound `bil(P₁ᵢ, P₁ⱼ) ≤ κᵢⱼ yᵢ³ yⱼ³`, `yᵢ⁴ = aᵢ`. -/
theorem bil_pair (hQ : Q.card = 4) {i j : Fin n} (hi : i ∈ Q) (hj : j ∈ Q) :
    bil (ind 16 (Gs F Q c i)) (ind 16 (Gs F Q c j)) ≤
      (4/3)^4 * (if i = j then 1 else 1/4) *
        (Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c i)))) ^ 3 *
          Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c j)))) ^ 3) := by
  rw [bil_G Q hQ _ _ _ _ (Gs_sub F Q c i) (Gs_sub F Q c j), kap_flip Q c hQ hi hj]
  have hy (k : Fin n) : ent (mG Q (flipc c k) (Gs F Q c k)) ≤
      256 * Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c k)))) ^ 6 := by
    have h := ent_mG_le Q hQ (flipc c k) (Gs F Q c k) (Gs_sub F Q c k)
    rw [← ex_ind] at h
    set a := ex (ind 16 (Gs F Q c k))
    have ha : 0 ≤ a := ex_nonneg fun x => by unfold ind; split <;> norm_num
    set y := Real.sqrt (Real.sqrt a)
    have hy4 : y ^ 4 = a := by
      simp only [y]
      rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    rw [← hy4] at h
    have : ent (mG Q (flipc c k) (Gs F Q c k)) ^ 2 ≤ (256 * y^6) ^ 2 := by
      refine h.trans (le_of_eq ?_); ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have cs := bil_sq_le (mG Q (flipc c i) (Gs F Q c i)) (mG Q (flipc c j) (Gs F Q c j))
  have e0 := ent_nonneg (mG Q (flipc c i) (Gs F Q c i))
  have e1 := ent_nonneg (mG Q (flipc c j) (Gs F Q c j))
  set yi := Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c i))))
  set yj := Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c j))))
  have hyi : 0 ≤ yi := Real.sqrt_nonneg _
  have hyj : 0 ≤ yj := Real.sqrt_nonneg _
  have hb : bil (mG Q (flipc c i) (Gs F Q c i)) (mG Q (flipc c j) (Gs F Q c j)) ≤ 256 * (yi^3 * yj^3) := by
    have : bil (mG Q (flipc c i) (Gs F Q c i)) (mG Q (flipc c j) (Gs F Q c j)) ^ 2 ≤
        (256 * (yi^3 * yj^3)) ^ 2 := by
      refine cs.trans ?_
      have := mul_le_mul (hy i) (hy j) e1 (by positivity)
      refine this.trans (le_of_eq ?_); ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hk : 0 ≤ (4/3:ℝ)^4 * (if i = j then 1 else 1/4) := by split <;> norm_num
  calc (4/3:ℝ)^4 * (if i = j then 1 else 1/4) / 256 *
        bil (mG Q (flipc c i) (Gs F Q c i)) (mG Q (flipc c j) (Gs F Q c j))
      ≤ (4/3:ℝ)^4 * (if i = j then 1 else 1/4) / 256 * (256 * (yi^3 * yj^3)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- `z·𝓔(P₁) ≤ (4/3)⁴·1.048·z⁴` when `η₁ ≤ z²`. -/
theorem ent_P1 (hQ : Q.card = 4) (z : ℝ) (hz : 0 ≤ z) (hη : nearEta F Q c 1 ≤ z^2) :
    z * ent (ind 16 (D1 F Q c)) ≤ (4/3)^4 * (131/125) * z^4 := by
  have eP1 : ind 16 (D1 F Q c) = fun x => ∑ i ∈ Q, ind 16 (Gs F Q c i) x :=
    funext fun x => (point_P1 F Q c x).symm
  have e : ent (ind 16 (D1 F Q c)) =
      ∑ i ∈ Q, ∑ j ∈ Q, bil (ind 16 (Gs F Q c i)) (ind 16 (Gs F Q c j)) := by
    rw [ent_eq_bil, eP1, bil_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [bil_comm, bil_sum]
    exact sum_congr rfl fun j _ => bil_comm _ _
  set y : Fin n → ℝ := fun k => Real.sqrt (Real.sqrt (ex (ind 16 (Gs F Q c k))))
  have hy0 (k : Fin n) : 0 ≤ y k := Real.sqrt_nonneg _
  have hy4 (k : Fin n) : y k ^ 4 = ex (ind 16 (Gs F Q c k)) := by
    have ha : 0 ≤ ex (ind 16 (Gs F Q c k)) := ex_nonneg fun x => by unfold ind; split <;> norm_num
    simp only [y]
    rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ha]
  have hY : ∑ i ∈ Q, y i ^ 4 ≤ z ^ 2 := by
    simp_rw [hy4]; rw [sum_a]; exact hη
  have hphi := phi_bound Q hQ y hy0 z hz hY
  have hle : ent (ind 16 (D1 F Q c)) ≤
      (4/3)^4 * ∑ i ∈ Q, ∑ j ∈ Q, (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4) := by
    rw [e, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    refine (bil_pair F Q c hQ hi hj).trans (le_of_eq ?_)
    split
    · next h => subst h; ring
    · ring
  calc z * ent (ind 16 (D1 F Q c)) ≤ z * ((4/3)^4 *
        ∑ i ∈ Q, ∑ j ∈ Q, (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4)) :=
        mul_le_mul_of_nonneg_left hle hz
    _ = (4/3)^4 * (z * ∑ i ∈ Q, ∑ j ∈ Q, (if i = j then y i ^ 6 else y i ^ 3 * y j ^ 3 / 4)) := by ring
    _ ≤ (4/3)^4 * (131/125 * z^4) := mul_le_mul_of_nonneg_left hphi (by norm_num)
    _ = _ := by ring

end

end NA
end FangHuang
