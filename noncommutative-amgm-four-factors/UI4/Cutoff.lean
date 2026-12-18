module
public import Zhang.Numerals
public import UI4.Scalar
public import Norms.Trace

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
set_option maxHeartbeats 1000000
variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
variable {E R K H X : Mat d 𝕜}

lemma complement_cross (r : Proj R) (sum : E + R = 1)
    (h : 0 ≤ H) (kp : 0 ≤ K) (k : K ≤ 1) (kh : K * H = 0) :
    -tr (E * K * R * H) ≤ tr (R * H) := by
  have p := ((sub_nonneg.mpr k).posSemidef.conjTranspose_mul_mul_same R).nonneg
  rw [r.adj,mul_sub,Matrix.mul_one,sub_mul,r.sq] at p
  have b := tr_prod p h
  rw [sub_mul,tr_sub] at b
  have c : tr ((E + R) * K * R * H) = 0 := by
    have hk : H * K = 0 := by simpa [herm h,herm kp] using congrArg conjTranspose kh
    rw [sum,Matrix.one_mul,cyc,← Matrix.mul_assoc,hk,Matrix.zero_mul]
    simp [tr]
  rw [add_mul,add_mul,add_mul,tr_add] at c
  linarith only [b,c]

/-- Projection proof of the cross-term bound in the trace cutoff.
The mixed terms become tr(R K R H), so K ≤ I suffices. -/
theorem cutoff_cross (e : Proj E) (r : Proj R) (sum : E + R = 1)
    (h : 0 ≤ H) (k : 0 ≤ K) (ku : K ≤ 1) (kh : K * H = 0) (x : X = 1 - K + H) :
    tr (E * X * R * X) ≤ tr (E * K^2) + tr (R * (H^2 + (2:ℝ) • H)) := by
  have er : E * R = 0 := by
    have c := congrArg (E * ·) sum
    rw [mul_add,e.sq,Matrix.mul_one] at c
    exact add_eq_left.mp c
  have re : R * E = 0 := by simpa [e.adj,r.adj] using congrArg conjTranspose er
  have cross := complement_cross r sum h k ku kh
  have sym : tr (E * H * R * K) = tr (E * K * R * H) := by
    have t : tr ((E * H * R * K)ᴴ) = tr (E * H * R * K) := by rw [tr,trace_conjTranspose]; simp [tr]
    rw [← t,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,e.adj,r.adj,herm h,herm k,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,cyc _ E,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have bound {P Q Z : Mat d 𝕜} (p : Proj P) (q : Proj Q) (z : 0 ≤ Z) :
      tr (P * Z * Q * Z) ≤ tr (P * Z^2) := by
    have a := tr_prod p.pos (q.compl.pos.posSemidef.conjTranspose_mul_mul_same Z).nonneg
    rw [herm z,mul_sub,Matrix.mul_one,sub_mul,mul_sub,tr_sub,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.mul_assoc] at a
    rw [sq,← Matrix.mul_assoc]
    exact sub_nonneg.mp a
  have rotH : tr (E * H * R * H) = tr (R * H * E * H) := by
    rw [Matrix.mul_assoc _ R H,cyc,← Matrix.mul_assoc]
  have vanish (Z : Mat d 𝕜) : tr (E * Z * R) = 0 := by
    rw [cyc _ R,← Matrix.mul_assoc,re,Matrix.zero_mul]
    simp [tr]
  rw [x,mul_add E,mul_sub E,Matrix.mul_one,add_mul,sub_mul,er,zero_sub,
    mul_add,mul_sub,Matrix.mul_one,neg_add_eq_sub,sub_mul,sub_mul,tr_add,tr_sub,
    tr_sub,tr_sub,tr_sub,vanish,vanish,rotH,sym,mul_add,mul_smul_comm,tr_add,tr_smul]
  linarith only [cross,bound e r k,bound r e h]

open scoped AMGMNumerals in
def weight (x e : ℝ) :=
  let k := max (1-x) 0
  let h := max (x-1) 0
  e * (20*x^4 + x*(78*k - 46*k^2 + 16*k^3) + 8*k^2) +
  (1-e) * (x*(20*h^3 + 55*h^2 + 60*h) + 8*(h^2+2*h))

theorem weight_bound {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hu : e ≤ 1) :
    weight x e ≤ 20*(e + max (x^4-1) 0) ∧
    (weight x e = 20*(e + max (x^4-1) 0) →
      (x < 1 → e = 0) ∧ (1 < x → e = 1)) := by
  rcases lt_trichotomy x 1 with h|h|h
  · have u := below x hx h
    have g : 0 < 20 - (20*x^4 + x*(78*(1-x)-46*(1-x)^2+16*(1-x)^3)+8*(1-x)^2) :=
      sub_pos.mpr u
    simp only [weight,max_eq_left (sub_nonneg.mpr h.le),max_eq_right (sub_nonpos.mpr h.le),
      max_eq_right (sub_nonpos.mpr (pow_le_one₀ hx h.le (n := 4)))]
    refine ⟨by linarith only [mul_nonneg he g.le], fun z => ⟨fun _ => ?_,fun h1 => (h.not_gt h1).elim⟩⟩
    by_contra ne
    linarith only [z,mul_pos (he.lt_of_ne (Ne.symm ne)) g]
  · subst x; norm_num [weight,mul_comm]
  · have g := sub_pos.mpr (above x h)
    simp only [weight,max_eq_right (sub_nonpos.mpr h.le),max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr (one_le_pow₀ h.le (n := 4)))]
    refine ⟨by linarith only [mul_nonneg (sub_nonneg.mpr hu) g.le],
      fun z => ⟨fun h1 => (h.not_gt h1).elim,fun _ => ?_⟩⟩
    by_contra ne
    linarith only [z,mul_pos (sub_pos.mpr (hu.lt_of_ne ne)) g]

/-- The cutoff can be chosen anywhere between the selected and omitted values.
No gap between the two groups is required. -/
lemma fan_cutoff (f : d → ℝ) {k : ℕ} (hk : k ≤ Fintype.card d) {t : ℝ}
    (hi : ∀ i ∈ tops f hk, t ≤ f i) (lo : ∀ i ∉ tops f hk, f i ≤ t) :
    fan f k = k*t + ∑ i, max (f i - t) 0 := by
  rw [fan_eq _ hk,← sum_subset (subset_univ (tops f hk))
    (fun i _ h => max_eq_right (sub_nonpos.mpr (lo i h)))]
  rw [sum_congr (s₁ := tops f hk) (f := fun i => max (f i - t) 0) rfl
    (fun i h => max_eq_left (sub_nonneg.mpr (hi i h))),sum_sub_distrib,sum_const,size,
    nsmul_eq_mul]
  ring

end
end UI4
