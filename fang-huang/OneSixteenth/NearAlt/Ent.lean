module
public import OneSixteenth.NearAlt.Hyper
public import OneSixteenth.NearAlt.Bounds

@[expose] public section


/-! Noise energies `𝓔(φ) = Σ_S 3^{-|S|} φ̂(S)²` of the perturbation: `𝓔(H) ≤ 𝓔(P) + 𝓔(M)`, `𝓔(P)² ≤ 16η³`, `𝓔(M)² ≤ (4/3)⁸η³`. -/
namespace FangHuang
namespace NA
open Finset
variable {n : ℕ}

noncomputable def ent (φ : Vertex n → ℝ) : ℝ := ∑ S, (1/3:ℝ)^S.card * ft φ S ^ 2

noncomputable def bil (φ ψ : Vertex n → ℝ) : ℝ := ∑ S, (1/3:ℝ)^S.card * (ft φ S * ft ψ S)

theorem ent_nonneg (φ : Vertex n → ℝ) : 0 ≤ ent φ := sum_nonneg fun _ _ => by positivity

theorem kernel_eq (x y : Vertex n) :
    ∑ S : Finset (Fin n), (1/3:ℝ)^S.card * (chi S x * chi S y) =
      ∏ i, (1 + 1/3 * (chi {i} x * chi {i} y)) := by
  rw [prod_one_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, chi, chi, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [chi_single, chi_single]

theorem kernel_nonneg (x y : Vertex n) :
    0 ≤ ∑ S : Finset (Fin n), (1/3:ℝ)^S.card * (chi S x * chi S y) := by
  rw [kernel_eq]
  refine prod_nonneg fun i _ => ?_
  rw [chi_single, chi_single]
  cases x i <;> cases y i <;> norm_num

theorem bil_nonneg (φ ψ : Vertex n → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) :
    0 ≤ bil φ ψ := by
  have e : bil φ ψ = (∑ x, ∑ y, φ x * ψ y *
      ∑ S : Finset (Fin n), (1/3:ℝ)^S.card * (chi S x * chi S y)) / (2^n * 2^n) := by
    unfold bil ft ex
    have h (S : Finset (Fin n)) : (1/3:ℝ)^S.card * ((∑ x, φ x * chi S x)/2^n * ((∑ y, ψ y * chi S y)/2^n)) =
        (∑ x, ∑ y, φ x * ψ y * ((1/3:ℝ)^S.card * (chi S x * chi S y))) / (2^n * 2^n) := by
      rw [div_mul_div_comm, sum_mul_sum, mul_div_assoc', mul_sum]
      congr 1; refine sum_congr rfl fun x _ => ?_; rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun S _ => h S, ← sum_div]
    congr 1
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
  rw [e]
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hφ x) (hψ y)) (kernel_nonneg x y)) (by positivity)

theorem ent_sub_le (φ ψ : Vertex n → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) :
    ent (fun x => φ x - ψ x) ≤ ent φ + ent ψ := by
  have h := bil_nonneg φ ψ hφ hψ
  have e : ent (fun x => φ x - ψ x) = ent φ + ent ψ - 2 * bil φ ψ := by
    unfold ent bil
    simp_rw [ft_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by ring
  linarith

/-- `K = 16^{4/3}`, `K³ = 16⁴`. -/
theorem K_cube : ((16:ℝ) ^ (4/3:ℝ)) ^ 3 = 16^4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem abs_ind_rpow (G : Finset (Vertex n)) (x : Vertex n) :
    |ind 16 G x| ^ (4/3:ℝ) = ind ((16:ℝ) ^ (4/3:ℝ)) G x := by
  unfold ind; split
  · norm_num
  · simp

/-- `𝓔(16·1_G)² ≤ 16 a³`, `a = 16|G|/2ⁿ`. -/
theorem ent_ind (G : Finset (Vertex n)) : ent (ind 16 G) ^ 2 ≤ 16 * (16 * G.card / 2^n) ^ 3 := by
  have h := bonami_dual (ind 16 G)
  simp_rw [abs_ind_rpow] at h
  rw [ex_ind, div_pow, mul_pow, K_cube] at h
  refine h.trans (le_of_eq ?_)
  rw [div_pow, mul_pow]; ring

/-! ### The missing part `M`, through the free coordinates -/

section
variable (F : Finset (Vertex n)) (Q : Finset (Fin n)) (c : Fin n → Bool)

def proj (x : Vertex n) : Vertex n := fun i => if i ∈ Q then c i else x i

noncomputable def mfun (x : Vertex n) : ℝ := ind 16 (cube Q c \ F) (proj Q c x)

theorem proj_toggle {i : Fin n} (hi : i ∈ Q) (x : Vertex n) : proj Q c (toggle i x) = proj Q c x := by
  funext j; unfold proj toggle
  by_cases hj : j ∈ Q
  · simp [hj]
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hj, this]

theorem inv_of_proj (g : Vertex n → ℝ) {i : Fin n} (hi : i ∈ Q) :
    LC.TInv i (fun x => g (proj Q c x)) := fun x => by simp only [proj_toggle Q c hi]

theorem ft_projfun_zero (g : Vertex n → ℝ) (T : Finset (Fin n)) (hT : ¬ Disjoint T Q) :
    ft (fun x => g (proj Q c x)) T = 0 := by
  obtain ⟨i, hiT, hiQ⟩ := not_disjoint_iff.mp hT
  exact LC.ft_inv_zero i _ (inv_of_proj Q c g hiQ) hiT

theorem proj_cube {x : Vertex n} (hx : x ∈ cube Q c) : proj Q c x = x := by
  funext i; unfold proj; split
  · next h => exact ((mem_cube Q c).mp hx i h).symm
  · rfl

theorem M_eq (hQ : Q.card = 4) (x : Vertex n) :
    ind 16 (cube Q c \ F) x = (1/16) * ∑ A ∈ Q.powerset, chi A c * chi A x * mfun F Q c x := by
  rw [← sum_mul, ← ind_cube Q hQ]
  unfold mfun
  by_cases hx : x ∈ cube Q c
  · rw [proj_cube Q c hx]; unfold ind; rw [if_pos hx]
    split <;> norm_num
  · unfold ind; rw [if_neg hx, if_neg (fun h => hx (mem_sdiff.mp h).1)]; norm_num

theorem ex_cube_mul (hQ : Q.card = 4) (g : Vertex n → ℝ) :
    ex (fun x => ind 16 (cube Q c) x * g (proj Q c x)) = ex (fun x => g (proj Q c x)) := by
  simp_rw [ind_cube Q hQ, sum_mul]
  rw [ex_sum, sum_eq_single ∅]
  · simp [chi]
  · intro A hA hA0
    simp_rw [mul_assoc]
    rw [ex_mul]
    have : ex (fun x => chi A x * g (proj Q c x)) = ft (fun x => g (proj Q c x)) A := by
      unfold ft; exact ex_congr fun x => by ring
    rw [this, ft_projfun_zero Q c g A, mul_zero]
    rw [not_disjoint_iff]
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hA0
    exact ⟨i, hi, mem_powerset.mp hA hi⟩
  · simp

theorem ft_M (hQ : Q.card = 4) (S : Finset (Fin n)) :
    ft (ind 16 (cube Q c \ F)) S = (1/16) * (chi (S ∩ Q) c * ft (mfun F Q c) (S \ Q)) := by
  have e : ft (ind 16 (cube Q c \ F)) S =
      (1/16) * ∑ A ∈ Q.powerset, chi A c * ft (mfun F Q c) (symmDiff A S) := by
    have hp (x : Vertex n) : ind 16 (cube Q c \ F) x * chi S x =
        ∑ A ∈ Q.powerset, (1/16 * chi A c) * (mfun F Q c x * chi (symmDiff A S) x) := by
      rw [M_eq F Q c hQ, mul_sum, sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [← chi_mul_chi]; ring
    unfold ft
    rw [ex_congr hp, ex_sum, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [ex_mul]; ring
  rw [e, sum_eq_single (S ∩ Q)]
  · congr 3
    ext i; simp [mem_symmDiff]; tauto
  · intro A hA hne
    have : ¬ Disjoint (symmDiff A S) Q := by
      rw [not_disjoint_iff]
      by_contra hc
      push Not at hc
      apply hne
      ext i
      constructor
      · intro hi
        have hiQ := mem_powerset.mp hA hi
        by_contra h
        have := hc i (by simp [mem_symmDiff, hi]; intro hS; exact h (mem_inter.mpr ⟨hS, hiQ⟩))
        exact this hiQ
      · intro hi
        obtain ⟨hS, hQi⟩ := mem_inter.mp hi
        by_contra h
        exact hc i (by simp [mem_symmDiff, hS, h]) hQi
    unfold mfun
    rw [ft_projfun_zero Q c _ _ this, mul_zero]
  · intro h; exact absurd (mem_powerset.mpr inter_subset_right) h

theorem sum_third_pow (hQ : Q.card = 4) :
    ∑ A ∈ Q.powerset, (1/3:ℝ)^A.card = (4/3)^4 := by
  have := prod_one_add (f := fun _ => (1/3:ℝ)) Q
  rw [prod_const, hQ] at this
  simp only [prod_const] at this
  rw [← this]; norm_num

theorem ent_M (hQ : Q.card = 4) :
    ent (ind 16 (cube Q c \ F)) = (4/3)^4 / 256 * ent (mfun F Q c) := by
  unfold ent
  simp_rw [ft_M F Q c hQ]
  have e1 (S : Finset (Fin n)) : (1/3:ℝ)^S.card * ((1/16) * (chi (S ∩ Q) c * ft (mfun F Q c) (S \ Q)))^2 =
      1/256 * ((1/3:ℝ)^S.card * ft (mfun F Q c) (S \ Q) ^ 2) := by
    have := chi_sq (S ∩ Q) c
    rw [mul_pow, mul_pow, this]; ring
  simp_rw [e1]
  rw [← mul_sum, ← sum_fiberwise (s := univ) (g := fun S => S \ Q), mul_sum, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : Disjoint T Q
  · have hfib : (univ.filter fun S : Finset (Fin n) => S \ Q = T) = Q.powerset.image (· ∪ T) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
      constructor
      · intro h; refine ⟨S ∩ Q, inter_subset_right, ?_⟩
        rw [← h]; ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      · rintro ⟨A, hA, rfl⟩
        ext i; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (hA h1) h2
          · exact h1
        · intro h; exact ⟨Or.inr h, fun hq => disjoint_left.mp hT h hq⟩
    rw [hfib, sum_image]
    · have e2 : ∀ A ∈ Q.powerset, (1/3:ℝ)^(A ∪ T).card * ft (mfun F Q c) ((A ∪ T) \ Q) ^ 2 =
          (1/3:ℝ)^A.card * ((1/3:ℝ)^T.card * ft (mfun F Q c) T ^ 2) := by
        intro A hA
        have hA' := mem_powerset.mp hA
        have hd : Disjoint A T := disjoint_of_subset_left hA' hT.symm
        have : (A ∪ T) \ Q = T := by
          ext i; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd (hA' h1) h2
            · exact h1
          · intro h; exact ⟨Or.inr h, fun hq => disjoint_left.mp hT h hq⟩
        rw [this, card_union_of_disjoint hd, pow_add]; ring
      rw [sum_congr rfl e2, ← sum_mul, sum_third_pow Q hQ]; ring
    · intro A hA B hB h
      have hA' := mem_coe.mp hA; have hB' := mem_coe.mp hB
      have hA'' := mem_powerset.mp hA'; have hB'' := mem_powerset.mp hB'
      have : (A ∪ T) ∩ Q = (B ∪ T) ∩ Q := by
        have h' : A ∪ T = B ∪ T := h
        rw [h']
      rw [union_inter_distrib_right, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp hT, union_empty, union_empty] at this
      rwa [inter_eq_left.mpr hA'', inter_eq_left.mpr hB''] at this
  · have h0 : ft (mfun F Q c) T = 0 := ft_projfun_zero Q c _ T hT
    rw [h0]
    have : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => S \ Q = T),
        (1/3:ℝ)^S.card * ft (mfun F Q c) (S \ Q) ^ 2 = 0 := by
      intro S hS; rw [(mem_filter.mp hS).2, h0]; ring
    rw [sum_congr rfl this]; simp

/-- `𝓔(M)² ≤ (4/3)⁸ a³`, `a = 16|C∖F|/2ⁿ`. -/
theorem ent_M_le (hQ : Q.card = 4) :
    ent (ind 16 (cube Q c \ F)) ^ 2 ≤ (4/3)^8 * (16 * (cube Q c \ F).card / 2^n) ^ 3 := by
  have h := bonami_dual (mfun F Q c)
  have hm : (ex fun x => |mfun F Q c x| ^ (4/3:ℝ)) =
      16 * ex (fun x => |ind 16 (cube Q c \ F) x| ^ (4/3:ℝ)) := by
    have := ex_cube_mul Q c hQ (fun y => |ind 16 (cube Q c \ F) y| ^ (4/3:ℝ))
    unfold mfun
    rw [← this, ← ex_mul]
    refine ex_congr fun x => ?_
    by_cases hx : x ∈ cube Q c
    · rw [proj_cube Q c hx]; unfold ind; rw [if_pos hx]
    · unfold ind; rw [if_neg hx, if_neg (fun h => hx (mem_sdiff.mp h).1)]
      simp
  simp_rw [abs_ind_rpow] at hm
  rw [hm, ex_ind] at h
  rw [ent_M F Q c hQ]
  have e : (16 * ((16:ℝ) ^ (4/3:ℝ) * (cube Q c \ F).card / 2^n)) ^ 3 =
      16^4 * (16 * (cube Q c \ F).card / 2^n) ^ 3 := by
    rw [show 16 * ((16:ℝ) ^ (4/3:ℝ) * (cube Q c \ F).card / 2^n) =
      (16:ℝ) ^ (4/3:ℝ) * (16 * (cube Q c \ F).card / 2^n) by ring, mul_pow, K_cube]
  rw [e] at h
  rw [mul_pow]
  have : ((4/3:ℝ)^4/256)^2 = (4/3)^8 / 16^4 := by norm_num
  rw [this]
  have hp : (0:ℝ) ≤ (4/3)^8 / 16^4 := by norm_num
  calc (4/3:ℝ)^8 / 16^4 * ent (mfun F Q c) ^ 2 ≤ (4/3)^8 / 16^4 * (16^4 * (16 * (cube Q c \ F).card / 2^n) ^ 3) :=
        mul_le_mul_of_nonneg_left h hp
    _ = _ := by ring

end

end NA
end FangHuang
