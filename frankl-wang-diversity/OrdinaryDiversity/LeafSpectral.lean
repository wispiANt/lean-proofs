module

public import OrdinaryDiversity.LeafGrowth
public import OrdinaryDiversity.Growth

@[expose] public section

open Finset
namespace FranklWang.Replay
variable {A B w : ℕ → ℝ} {s : Finset ℕ} {E : ℝ}

/-- Weighted Cauchy–Schwarz on the upper levels. Each mixed term
is dominated by the geometric mean of its contributions to two forms. -/
theorem levels_cs (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hE : 0 ≤ E) (h : ∀ i ∈ s, w i ^ 2 ≤ E*A i*B i) :
    ∑ i ∈ s, w i ≤ Real.sqrt (E*(∑ i ∈ s, A i)*(∑ i ∈ s, B i)) := by
  refine (sum_le_sum (fun i hi => Real.le_sqrt_of_sq_le (h i hi))).trans ?_
  have he : ∑ i ∈ s, Real.sqrt (E*A i*B i) =
      ∑ i ∈ s, Real.sqrt (E*A i)*Real.sqrt (B i) :=
    sum_congr rfl fun i hi => Real.sqrt_mul (mul_nonneg hE (hA i hi)) _
  rw [he]
  apply Real.le_sqrt_of_sq_le
  have hj := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (E*A i))
    (fun i => Real.sqrt (B i))
  rwa [sum_congr rfl (g := fun i => E*A i)
    (fun i hi => Real.sq_sqrt (mul_nonneg hE (hA i hi))),
    sum_congr rfl (g := B) (fun i hi => Real.sq_sqrt (hB i hi)),← mul_sum] at hj

variable {a b μ τ q H X F K low : ℝ}

/-- Keep the first level inside the Cauchy–Schwarz sum. Its mixed
term can have either sign. F denotes (1+μR)r/R and K denotes 1+τr. -/
structure LevelData (s : Finset ℕ) (A B w : ℕ → ℝ)
    (a b μ τ q H E F K : ℝ) : Prop where
  source : ∀ i ∈ s, 0 ≤ A i
  target : ∀ i ∈ s, 0 ≤ B i
  norm_f : ∑ i ∈ s, A i ≤ a*(1+(μ-1)*a)
  norm_g : ∑ i ∈ s, B i ≤ b*(1-b)
  first : 1 ∈ s
  correlation : w 1 = a*q*H
  bound : F*(w 1)^2 ≤ A 1*B 1
  tail : ∀ i ∈ s, i ≠ 1 → (w i)^2 ≤ E*A i*B i
  mixed : a = (1-τ)*a*b + K*(w 1) + ∑ i ∈ s.erase 1, w i

theorem LevelData.lower (D : LevelData s A B w a b μ τ q H E F K)
    (hl : 0 < low) (ha : low ≤ a) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (den : 0 < 2*q*(K - Real.sqrt (F*E))) :
    (τ+1-Real.sqrt ((τ-1)^2+(μ-1+1/low)*E))/(2*q*(K-Real.sqrt (F*E))) ≤ H := by
  have pa := hl.trans_le ha
  have pb := (sum_nonneg D.target).trans D.norm_g
  let w' := fun i => if i = 1 then Real.sqrt (F*E)*w 1 else w i
  have ht (i : ℕ) (hi : i ∈ s) : (w' i)^2 ≤ E*A i*B i := by
    unfold w'
    split
    · next g =>
      subst i
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hF hE)]
      linarith only [mul_le_mul_of_nonneg_left D.bound hE]
    next g => exact D.tail i hi g
  have c := levels_cs D.source D.target hE ht
  have id : ∑ i ∈ s, w' i = Real.sqrt (F*E)*w 1 + ∑ i ∈ s.erase 1, w i := by
    rw [← add_sum_erase s w' D.first]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact ite_eq_right (mem_erase.mp hi).1
  rw [id] at c
  have major : ∑ i ∈ s, A i ≤ a^2*(μ-1+1/low) := by
    have v : a ≤ a^2/low := by rw [le_div_iff₀ hl]; nlinarith
    apply D.norm_f.trans
    simp only [div_eq_mul_inv] at v ⊢
    linarith only [v]
  have hC := nonneg_of_mul_nonneg_right ((sum_nonneg D.source).trans major)
    (pow_pos pa 2)
  let Y := Real.sqrt ((μ-1+1/low)*E*b*(1-b))
  have bound : Real.sqrt (E*(∑ i ∈ s, A i)*(∑ i ∈ s, B i)) ≤ a*Y := by
    rw [← Real.sqrt_sq pa.le,← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    apply (mul_le_mul (mul_le_mul_of_nonneg_left major hE) D.norm_g
      (sum_nonneg D.target) (by positivity)).trans
    exact le_of_eq (by ring)
  have key : 1+(τ-1)*b-Y ≤ q*(K-Real.sqrt (F*E))*H := by
    apply le_of_mul_le_mul_left _ pa
    have g := c.trans bound
    have e := D.mixed
    rw [D.correlation] at g e
    linarith only [g,e]
  have hy : Y^2 = (μ-1+1/low)*E*b*(1-b) := Real.sq_sqrt
    (by rw [mul_assoc _ b]; exact mul_nonneg (by positivity) pb)
  have g := growth_minimum (τ := τ) pb (mul_nonneg hC hE) (Real.sqrt_nonneg _) hy.le
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hC hE)))
  rw [div_le_iff₀ den]
  linarith only [g,key]

variable {L J f g c : ℕ → ℝ}

/-- Squared norms on the two slices and mixed inner products after
inclusion averaging, indexed by the nonconstant source levels.
The second target norm sum may omit levels beyond the source rank. -/
structure SliceData (s : Finset ℕ) (f g c L J : ℕ → ℝ)
    (a b μ τ q H : ℝ) : Prop where
  one : 1 ∈ s
  nz : 0 ∉ s
  source : ∀ i ∈ s, 0 ≤ f i
  target : ∀ i ∈ s, 0 ≤ g i
  vol : ∑ i ∈ s, f i = a-a^2
  vol' : ∑ i ∈ s, g i ≤ b-b^2
  disjoint : ∑ i ∈ s, L i * f i = -a^2
  support : ∑ i ∈ s, c i = a-a*b
  cross : ∑ i ∈ s, J i*c i = -(a*b)
  first : c 1 = a*q*H
  cs : ∀ i ∈ s, (c i)^2 ≤ L i / J i * f i * g i

/-- L,J denote the signed disjointness eigenvalues.
The second level drops out of the weighted source and mixed forms. -/
structure Weights (s : Finset ℕ) (L J : ℕ → ℝ) (μ τ E F K : ℝ) : Prop where
  pos : ∀ i ∈ s, 0 ≤ 1-μ*L i
  first : 0 ≤ F
  cost : F * (L 1/J 1) = 1-μ*L 1
  target : K = 1-τ*J 1
  tail : ∀ i ∈ s, i ≠ 1 → (1-τ*J i)^2*(L i/J i) ≤ E*(1-μ*L i)

theorem SliceData.lower (D : SliceData s f g c L J a b μ τ q H)
    (W : Weights s L J μ τ E F K)
    (hl : 0 < low) (ha : low ≤ a) (hE : 0 ≤ E)
    (den : 0 < 2*q*(K - Real.sqrt (F*E))) :
    (τ+1-Real.sqrt ((τ-1)^2+(μ-1+1/low)*E))/(2*q*(K-Real.sqrt (F*E))) ≤ H := by
  let u := fun i => (1-μ*L i)*f i
  let w := fun i => if i = 1 then c 1 else (1-τ*J i)*c i
  refine LevelData.lower (μ := μ) (τ := τ) (b := b) (H := H) (s := s) (A := u) (B := g) (w := w) ?_ hl ha hE W.first den
  have first : w 1 = c 1 := by simp [w]
  constructor
  · exact fun i hi => mul_nonneg (W.pos i hi) (D.source i hi)
  · exact D.target
  · simp only [u, sub_mul, one_mul, mul_assoc,sum_sub_distrib,← mul_sum,D.vol,D.disjoint]
    exact le_of_eq (by ring)
  · exact D.vol'.trans (le_of_eq (by ring))
  · exact D.one
  · exact first.trans D.first
  · rw [first]
    apply (mul_le_mul_of_nonneg_left (D.cs 1 D.one) W.first).trans
    rw [← mul_assoc,← mul_assoc,W.cost]
  · intro i hi hne
    simp only [w,ite_eq_right hne,mul_pow]
    apply (mul_le_mul_of_nonneg_left (D.cs i hi) (sq_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc]
    unfold u
    rw [← mul_assoc E]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (W.tail i hi hne) (D.source i hi)) (D.target i hi)
  have eq : K*w 1 + ∑ i ∈ s.erase 1, w i = ∑ i ∈ s, (1-τ*J i)*c i := by
    rw [← add_sum_erase s (fun i => (1-τ*J i)*c i) D.one,first,W.target]
    congr 1
    exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [add_assoc,eq]
  simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,← mul_sum,D.support,D.cross]
  ring

noncomputable section
def fallRatio (n t j : ℕ) := ((t.descFactorial j) : ℝ)/(n-t).descFactorial j
def signedRatio (n t j : ℕ) := (-1 : ℝ)^j * fallRatio n t j
end

variable {n i k t : ℕ}

theorem fallRatio_pos (hi : i ≤ k) (hk : 2*k ≤ n) :
    0 < fallRatio n k i := by
  apply div_pos <;> apply Nat.cast_pos.mpr <;> apply Nat.descFactorial_pos.mpr <;> omega

theorem fallRatio_step (n k i : ℕ) :
    fallRatio n k (i+1) = ((k-i : ℕ) : ℝ)/(n-k-i : ℕ) * fallRatio n k i := by
  simp only [fallRatio,Nat.descFactorial_succ,Nat.cast_mul,div_mul_div_comm]

theorem fallRatio_anti {j : ℕ} (hi : i ≤ j) (hj : j ≤ k) (hk : 2*k ≤ n) :
    fallRatio n k j ≤ fallRatio n k i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [fallRatio_step]
    exact (mul_le_of_le_one_left (fallRatio_pos (by omega : j ≤ k) hk).le
      ((div_le_one (Nat.cast_pos.mpr (by omega : 0 < n-k-j) : (0:ℝ) < (n-k-j:ℕ))).mpr
        (by exact_mod_cast (show k-j ≤ n-k-j by omega)))).trans (ih (by omega))

theorem crossRatio_anti {j : ℕ} (hi : i ≤ j) (hj : j ≤ k) (hkt : k ≤ t) (ht : 2*t ≤ n) :
    fallRatio n k j / fallRatio n t j ≤ fallRatio n k i / fallRatio n t i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [fallRatio_step,fallRatio_step,div_mul_eq_div_div, mul_div_assoc]
    have g : ((k-j:ℕ) : ℝ)/(n-k-j : ℕ) ≤ ((t-j:ℕ) : ℝ)/(n-t-j : ℕ) :=
      div_le_div₀ (by positivity) (by exact_mod_cast (show k-j ≤ t-j by omega))
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show n-t-j ≤ n-k-j by omega))
    have kp := fallRatio_pos (by omega : j ≤ k) (by omega : 2*k ≤ n)
    have tp := fallRatio_pos (by omega : j ≤ t) ht
    have tp' : (0:ℝ) < ((t-j:ℕ) : ℝ)/(n-t-j : ℕ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    apply le_trans _ (ih (by omega))
    rw [mul_div_right_comm, div_mul_eq_mul_div]
    field_simp
    have h := (div_le_one tp').mpr g
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,← div_mul_eq_div_div] at h
    exact h

end FranklWang.Replay
