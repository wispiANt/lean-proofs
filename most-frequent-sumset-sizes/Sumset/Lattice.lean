module

public import RequestProject.Prelim

@[expose] public section

/-! Integer row reduction. Every bad incidence has a bounded pair of generators
whose evaluation map is onto. We do not need to quotient pairs by change of basis. -/

open Finset
namespace Sumsets.Packing
abbrev Row (k : ℕ) := Fin k → ℤ

variable {k : ℕ}

def radius {ι : Type} [Fintype ι] (u : ι → ℤ) : ℤ :=
  (univ.sup fun i => (u i).natAbs : ℕ)

section
variable {ι : Type} [Fintype ι] (u : ι → ℤ)

lemma rad_nonneg : 0 ≤ radius u := Int.natCast_nonneg _

lemma coord (i : ι) : |u i| ≤ radius u := by
  have h := le_sup (f := fun j => (u j).natAbs) (mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr h

lemma rad_le {r : ℤ} (hr : 0 ≤ r) (h : ∀ i, |u i| ≤ r) : radius u ≤ r := by
  have H : (univ.sup fun i => (u i).natAbs) ≤ r.toNat := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have := h i
    rw [Int.abs_eq_natAbs] at this
    omega
  unfold radius
  omega

lemma pivot (h : 0 < radius u) : ∃ i, |u i| = radius u := by
  by_contra! hc
  have H : radius u ≤ radius u - 1 := by
    apply rad_le _ (by omega)
    intro i
    have := coord u i
    have := hc i
    omega
  omega

lemma rad_pos (h : u ≠ 0) : 0 < radius u := by
  by_contra! hn
  apply h
  funext i
  change u i = 0
  have := abs_le.mp (coord u i)
  omega

end

def minor (u v : Row k) (p : Fin k × Fin k) := u p.1 * v p.2 - u p.2 * v p.1
def area (u v : Row k) := radius (minor u v)

lemma area_swap (u v : Row k) : area v u = area u v := by
  suffices ∀ x y : Row k, area x y ≤ area y x from le_antisymm (this v u) (this u v)
  intro x y
  apply rad_le _ (rad_nonneg _)
  intro p
  rw [show minor x y p = -minor y x p by unfold minor; ring, abs_neg]
  exact coord _ _

lemma area_le (u v : Row k) : area u v ≤ 2 * radius u * radius v := by
  have hu := rad_nonneg u
  have hv := rad_nonneg v
  apply rad_le _ (by positivity)
  rintro ⟨i,j⟩
  change |u i * v j - u j * v i| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have b (i j : Fin k) := mul_le_mul (coord u i) (coord v j) (abs_nonneg _) hu
  linarith [b i j,b j i]

lemma area_left {u v : Row k} (h : 0 < area u v) : 0 < radius u := by
  by_contra! hc
  have H := area_le u v
  rw [show radius u = 0 from le_antisymm hc (rad_nonneg _), mul_zero, zero_mul] at H
  omega

lemma dot_elim (u x y : Row k) (m : ℤ) :
    dot u (x - m • y) = dot u x - m * dot u y := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

lemma dot_delta (u : Row k) (i : Fin k) (a : ℤ) : dot u (Pi.single i a) = u i * a := by
  unfold dot
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

lemma minimize {α : Type} (P : α → Prop) (f : α → ℤ) (h : ∃ x, P x)
    (hn : ∀ x, P x → 0 ≤ f x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have e : ∃ n : ℕ, ∃ x, P x ∧ (f x).toNat = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec e
  refine ⟨x,hx,fun y hy => ?_⟩
  have := Nat.find_min' e (show ∃ z, P z ∧ (f z).toNat = (f y).toNat from ⟨y,hy,rfl⟩)
  have := hn y hy
  omega

lemma bezout (u : Row k) (hu : 0 < radius u) :
    ∃ z, 0 < dot u z ∧ ∀ i, dot u z ∣ u i := by
  obtain ⟨i,hi⟩ := pivot u hu
  have ex : ∃ z, 0 < dot u z := by
    by_cases h : 0 < u i
    · exact ⟨Pi.single i 1, by rw [dot_delta, mul_one]; exact h⟩
    · exact ⟨Pi.single i (-1), by rw [dot_delta, mul_neg_one]; rw [Int.abs_eq_natAbs] at hi; omega⟩
  obtain ⟨z,hz,hmin⟩ := minimize _ (dot u) ex (fun _ h => h.le)
  refine ⟨z,hz,fun j => ?_⟩
  apply Int.dvd_of_emod_eq_zero
  by_contra h
  have hr : 0 < u j % dot u z := lt_of_le_of_ne (Int.emod_nonneg _ hz.ne') (Ne.symm h)
  have e : dot u (Pi.single j 1 - (u j / dot u z) • z) = u j % dot u z := by
    rw [dot_elim, dot_delta, mul_one, Int.emod_def, mul_comm]
  exact (Int.emod_lt_of_pos (u j) hz).not_ge (e ▸ hmin _ (e.symm ▸ hr))

lemma primitive_lift {u : Row k} (hu : 0 < radius u) (hg : univ.gcd u = 1) :
    ∃ z, dot u z = 1 := by
  obtain ⟨z,hz,h⟩ := bezout u hu
  have hd : dot u z ∣ univ.gcd u := dvd_gcd (fun i _ => h i)
  rw [hg] at hd
  exact ⟨z,Int.eq_one_of_dvd_one hz.le hd⟩

lemma center_pos (a b : ℤ) (hb : 0 < b) :
    ∃ n : ℤ, 2 * |a - n*b| ≤ b := by
  have h := Int.emod_nonneg a hb.ne'
  have k := Int.emod_lt_of_pos a hb
  rw [Int.emod_def, mul_comm] at h k
  by_cases h' : 2*(a - a/b*b) ≤ b
  · exact ⟨a/b,by rw [Int.abs_eq_natAbs]; omega⟩
  · refine ⟨a/b+1,?_⟩
    rw [add_mul, one_mul, Int.abs_eq_natAbs]
    omega

lemma center (a b : ℤ) (hb : 0 < |b|) :
    ∃ n : ℤ, 2 * |a - n*b| ≤ |b| := by
  rcases le_or_gt 0 b with h|h
  · rw [abs_of_nonneg h] at *
    exact center_pos a b hb
  · obtain ⟨n,hn⟩ := center_pos a (-b) (by omega)
    exact ⟨-n, by rw [abs_of_neg h, neg_mul]; rwa [mul_neg] at hn⟩

end Sumsets.Packing
