module

public import Sumset.Reduction
public import RequestProject.Counting

@[expose] public section

open Finset
namespace Sumsets.Packing

variable {k : ℕ} {u v : Row k} {q : ℤ}

lemma dot_plus (u x y : Row k) : dot u (x + y) = dot u x + dot u y := by
  simp [dot,mul_add,sum_add_distrib]

lemma dot_bounds {x : Row k} (u : Row k) (hx : radius x ≤ q) :
    |dot u x| ≤ k * q * radius u := by
  unfold dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, q * radius u := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,mul_comm]
      exact mul_le_mul ((coord x i).trans hx) (coord u i) (abs_nonneg _) ((rad_nonneg _).trans hx)
    _ = _ := by simp [mul_assoc]

lemma delta_bound (i : Fin k) (a : ℤ) (j : Fin k) : |(Pi.single i a : Row k) j| ≤ |a| := by
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h,abs_nonneg]

private lemma reduce (z : Row k) {D : ℤ} (hd : 0 < |D|) (hdq : |D| ≤ q) :
    ∃ r t : Row k, radius r ≤ q ∧ ∀ u : Row k, dot u z = dot u r + D * dot u t := by
  let r : Row k := fun i => z i % D
  let t : Row k := fun i => z i / D
  have hn : D ≠ 0 := abs_pos.mp hd
  refine ⟨r,t,rad_le _ (by omega) ?_,?_⟩
  · intro i
    have h := Int.emod_nonneg (z i) hn
    have h' := Int.emod_lt (z i) hn
    dsimp only [r]
    rw [abs_of_nonneg h]
    rw [Int.abs_eq_natAbs] at hdq
    omega
  · intro u
    unfold dot
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change u i * z i = u i * (z i % D) + D * (u i * (z i / D))
    rw [mul_left_comm D, ← mul_add, Int.emod_add_mul_ediv]

private lemma residual {r t z : Row k} {D : ℤ} (hr : radius r ≤ q)
    (e : dot u z = dot u r + D * dot u t) (h : |dot u z| ≤ q * radius u) :
    |D| * |dot u t| ≤ ((k:ℤ)+1) * q * radius u := by
  have he : D * dot u t = dot u z - dot u r := by omega
  rw [← abs_mul, he]
  exact (abs_sub _ _).trans ((add_le_add h (dot_bounds u hr)).trans (by ring_nf; exact le_rfl))

def side (k : ℕ) : ℤ := 10 * (k+1)

lemma lift_one (hu : 0 < radius u) (huq : radius u ≤ q) (hg : univ.gcd u = 1)
    {a : ℤ} (ha : |a| ≤ q * radius u) :
    ∃ y, dot u y = a ∧ radius y ≤ side k * q := by
  obtain ⟨z,hz⟩ := primitive_lift hu hg
  obtain ⟨i,hi⟩ := pivot u hu
  obtain ⟨r,t,hr,e⟩ := reduce (q := q) (0 - (-a) • z) (D := u i) (by rwa [hi]) (by rwa [hi])
  have h := e u
  rw [dot_elim,hz,show dot u 0 = 0 by simp [dot],mul_one,sub_neg_eq_add,zero_add] at h
  have hb := residual (u := u) (z := 0 - (-a) • z) hr (e u)
    (by rw [dot_elim,hz,show dot u 0 = 0 by simp [dot],mul_one,sub_neg_eq_add,zero_add]; exact ha)
  rw [hi,mul_comm _ (radius u)] at hb
  have ht := le_of_mul_le_mul_left hb hu
  refine ⟨r + Pi.single i (dot u t), by rw [dot_plus,dot_delta]; exact h.symm,?_⟩
  have hq : 0 < q := by omega
  unfold side
  apply rad_le _ (by positivity)
  intro j
  rw [Pi.add_apply]
  have h₁ := (coord r j).trans hr
  have h₂ := (delta_bound i _ j).trans ht
  exact (abs_add_le _ _).trans (by linarith [mul_nonneg (Int.natCast_nonneg k) hq.le])

private lemma cram {D a b x y : ℤ} (hu : 0 < radius u) (hv : 0 < radius v)
    (hq : 0 < q) (hD : radius u * radius v ≤ 2 * |D|)
    (ha : |D| * |a| ≤ ((k:ℤ)+1) * q * radius u)
    (hb : |D| * |b| ≤ ((k:ℤ)+1) * q * radius v)
    (hx : |x| ≤ radius u) (hy : |y| ≤ radius v) :
    |a*y - b*x| ≤ 4 * ((k:ℤ)+1) * q := by
  have hp : 0 < |D| := by have := mul_pos hu hv; omega
  apply le_of_mul_le_mul_left _ hp
  have h := mul_le_mul_of_nonneg_left (abs_sub (a*y) (b*x)) hp.le
  rw [abs_mul,abs_mul] at h
  have h₁ := mul_le_mul ha hy (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hb hx (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hD (show 0 ≤ ((k:ℤ)+1) * q by positivity)
  linarith only [h,h₁,h₂,h₃]

lemma lift_two (ho : Onto u v) (hp : 0 < area u v) (hd : area u v ≤ q)
    (hD : radius u * radius v ≤ 2 * area u v)
    {a b : ℤ} (ha : |a| ≤ q * radius u) (hb : |b| ≤ q * radius v) :
    ∃ y, dot u y = a ∧ dot v y = b ∧ radius y ≤ side k * q := by
  obtain ⟨z,hz,hz'⟩ := ho a b
  obtain ⟨⟨i,j⟩,he⟩ := pivot (minor u v) hp
  let D := u i*v j - u j*v i
  change |D| = area u v at he
  obtain ⟨r,t,hr,e⟩ := reduce (q := q) z (D := D) (by rwa [he]) (by rwa [he])
  have hu := area_left hp
  have hv := area_left (show 0 < area v u by rwa [area_swap])
  have hq := hp.trans_le hd
  have bd (l : Fin k) := cram hu hv hq (D := D) (by rwa [he])
    (residual hr (e u) (by rwa [hz])) (residual hr (e v) (by rwa [hz'])) (coord u l) (coord v l)
  let f := fun l => dot u t*v l - dot v t*u l
  refine ⟨r + Pi.single i (f j) + Pi.single j (-f i),?_,?_,?_⟩
  · rw [dot_plus,dot_plus,dot_delta,dot_delta,← hz,e u]
    dsimp [D,f]
    ring
  · rw [dot_plus,dot_plus,dot_delta,dot_delta,← hz',e v]
    dsimp [D,f]
    ring
  · unfold side
    apply rad_le _ (by positivity)
    intro l
    simp only [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have h₁ := (coord r l).trans hr
    have h₂ := (delta_bound i (f j) l).trans (bd j)
    have h₃ := delta_bound j (-f i) l
    rw [abs_neg] at h₃
    have h₄ := h₃.trans (bd i)
    linarith [mul_nonneg (Int.natCast_nonneg k) hq.le]

end Sumsets.Packing
