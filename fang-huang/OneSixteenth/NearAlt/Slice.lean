module
public import OneSixteenth.NearAlt.Ent

@[expose] public section


/-! Families inside a codimension-four subcube of any orientation: Walsh coefficients through the
free coordinates, the four-sign kernel of `𝓔` between two such families, and the
Cauchy–Schwarz inequality for the noise form. -/
namespace FangHuang
namespace NA
open Finset
variable {n : ℕ}

section
variable (Q : Finset (Fin n))

/-- `m_G = 16·1_G ∘ proj` for `G` inside `cube Q c`. -/
noncomputable def mG (c : Fin n → Bool) (G : Finset (Vertex n)) (x : Vertex n) : ℝ :=
  ind 16 G (proj Q c x)

theorem G_eq (hQ : Q.card = 4) (c : Fin n → Bool) (G : Finset (Vertex n)) (hG : G ⊆ cube Q c)
    (x : Vertex n) :
    ind 16 G x = (1/16) * ∑ A ∈ Q.powerset, chi A c * chi A x * mG Q c G x := by
  rw [← sum_mul, ← ind_cube Q hQ]
  unfold mG
  by_cases hx : x ∈ cube Q c
  · rw [proj_cube Q c hx]; unfold ind; rw [if_pos hx]
    split <;> norm_num
  · unfold ind; rw [if_neg hx, if_neg (fun h => hx (hG h))]; norm_num

theorem ft_G (hQ : Q.card = 4) (c : Fin n → Bool) (G : Finset (Vertex n)) (hG : G ⊆ cube Q c)
    (S : Finset (Fin n)) :
    ft (ind 16 G) S = (1/16) * (chi (S ∩ Q) c * ft (mG Q c G) (S \ Q)) := by
  have e : ft (ind 16 G) S =
      (1/16) * ∑ A ∈ Q.powerset, chi A c * ft (mG Q c G) (symmDiff A S) := by
    have hp (x : Vertex n) : ind 16 G x * chi S x =
        ∑ A ∈ Q.powerset, (1/16 * chi A c) * (mG Q c G x * chi (symmDiff A S) x) := by
      rw [G_eq Q hQ c G hG, mul_sum, sum_mul]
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
    unfold mG
    rw [ft_projfun_zero Q c _ _ this, mul_zero]
  · intro h; exact absurd (mem_powerset.mpr inter_subset_right) h

/-- Splitting a weighted sum along `Q` and its complement. -/
theorem sum_split (f g : Finset (Fin n) → ℝ) (hg : ∀ T, ¬ Disjoint T Q → g T = 0) :
    ∑ S, (1/3:ℝ)^S.card * (f (S ∩ Q) * g (S \ Q)) =
      (∑ A ∈ Q.powerset, (1/3:ℝ)^A.card * f A) * ∑ T, (1/3:ℝ)^T.card * g T := by
  rw [← sum_fiberwise (s := univ) (g := fun S => S \ Q), mul_sum]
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
    · have e2 : ∀ A ∈ Q.powerset, (1/3:ℝ)^(A ∪ T).card * (f ((A ∪ T) ∩ Q) * g ((A ∪ T) \ Q)) =
          (1/3:ℝ)^A.card * f A * ((1/3:ℝ)^T.card * g T) := by
        intro A hA
        have hA' := mem_powerset.mp hA
        have hd : Disjoint A T := disjoint_of_subset_left hA' hT.symm
        have h1 : (A ∪ T) \ Q = T := by
          ext i; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd (hA' h1) h2
            · exact h1
          · intro h; exact ⟨Or.inr h, fun hq => disjoint_left.mp hT h hq⟩
        have h2 : (A ∪ T) ∩ Q = A := by
          rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hT, union_empty,
            inter_eq_left.mpr hA']
        rw [h1, h2, card_union_of_disjoint hd, pow_add]; ring
      rw [sum_congr rfl e2, ← sum_mul]
    · intro A hA B hB h
      have hA'' := mem_powerset.mp (mem_coe.mp hA); have hB'' := mem_powerset.mp (mem_coe.mp hB)
      have : (A ∪ T) ∩ Q = (B ∪ T) ∩ Q := by
        have h' : A ∪ T = B ∪ T := h
        rw [h']
      rw [union_inter_distrib_right, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp hT, union_empty, union_empty] at this
      rwa [inter_eq_left.mpr hA'', inter_eq_left.mpr hB''] at this
  · rw [hg T hT, mul_zero, mul_zero]
    refine sum_eq_zero fun S hS => ?_
    rw [(mem_filter.mp hS).2, hg T hT]; ring

/-- The four-sign kernel. -/
noncomputable def kap (c c' : Fin n → Bool) : ℝ := ∑ A ∈ Q.powerset, (1/3:ℝ)^A.card * (chi A c * chi A c')

theorem bil_G (hQ : Q.card = 4) (c c' : Fin n → Bool) (G G' : Finset (Vertex n))
    (hG : G ⊆ cube Q c) (hG' : G' ⊆ cube Q c') :
    bil (ind 16 G) (ind 16 G') = kap Q c c' / 256 * bil (mG Q c G) (mG Q c' G') := by
  unfold bil
  simp_rw [ft_G Q hQ c G hG, ft_G Q hQ c' G' hG']
  have e (S : Finset (Fin n)) : (1/3:ℝ)^S.card * ((1/16) * (chi (S ∩ Q) c * ft (mG Q c G) (S \ Q)) *
      ((1/16) * (chi (S ∩ Q) c' * ft (mG Q c' G') (S \ Q)))) =
      1/256 * ((1/3:ℝ)^S.card * ((chi (S ∩ Q) c * chi (S ∩ Q) c') *
        (ft (mG Q c G) (S \ Q) * ft (mG Q c' G') (S \ Q)))) := by ring
  simp_rw [e]
  rw [← mul_sum, sum_split Q (fun A => chi A c * chi A c')
    (fun T => ft (mG Q c G) T * ft (mG Q c' G') T)]
  · unfold kap; ring
  · intro T hT
    unfold mG
    rw [ft_projfun_zero Q c _ T hT, zero_mul]

theorem kap_eq (c c' : Fin n → Bool) (hQ : Q.card = 4) :
    kap Q c c' = (4/3)^(4 - nd Q c c') * (2/3)^(nd Q c c') := by
  unfold kap
  have := gen_sum Q c c' (1/3)
  rw [hQ] at this
  rw [← show (1 + 1/3 : ℝ) = 4/3 by norm_num, ← show (1 - 1/3 : ℝ) = 2/3 by norm_num, ← this]

end

/-- Cauchy–Schwarz for the noise form. -/
theorem bil_sq_le (φ ψ : Vertex n → ℝ) : bil φ ψ ^ 2 ≤ ent φ * ent ψ := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun S : Finset (Fin n) => Real.sqrt ((1/3:ℝ)^S.card) * ft φ S)
    (fun S => Real.sqrt ((1/3:ℝ)^S.card) * ft ψ S)
  have e (S : Finset (Fin n)) : Real.sqrt ((1/3:ℝ)^S.card) * Real.sqrt ((1/3:ℝ)^S.card) = (1/3)^S.card :=
    Real.mul_self_sqrt (by positivity)
  unfold bil ent
  convert h using 2
  · refine sum_congr rfl fun S _ => ?_
    rw [mul_mul_mul_comm, e S]
  · refine sum_congr rfl fun S _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  · refine sum_congr rfl fun S _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem ent_eq_bil (φ : Vertex n → ℝ) : ent φ = bil φ φ := by
  unfold ent bil; exact sum_congr rfl fun S _ => by ring

theorem bil_sum {ι : Type*} (s : Finset ι) (f : ι → Vertex n → ℝ) (ψ : Vertex n → ℝ) :
    bil (fun x => ∑ i ∈ s, f i x) ψ = ∑ i ∈ s, bil (f i) ψ := by
  unfold bil
  have : ∀ S, ft (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, ft (f i) S := by
    intro S; unfold ft; simp_rw [sum_mul]; exact ex_sum s _
  simp_rw [this, sum_mul, mul_sum]
  exact sum_comm

theorem bil_comm (φ ψ : Vertex n → ℝ) : bil φ ψ = bil ψ φ := by
  unfold bil; exact sum_congr rfl fun S _ => by ring

theorem ent_add (φ ψ : Vertex n → ℝ) :
    ent (fun x => φ x + ψ x) = ent φ + 2 * bil φ ψ + ent ψ := by
  unfold ent bil
  simp_rw [ft_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

/-- `𝓔(m_G)² ≤ 16⁴ a³`, `a = 16|G|/2ⁿ`. -/
theorem ent_mG_le (Q : Finset (Fin n)) (hQ : Q.card = 4) (c : Fin n → Bool) (G : Finset (Vertex n))
    (hG : G ⊆ cube Q c) :
    ent (mG Q c G) ^ 2 ≤ 16^4 * (16 * G.card / 2^n) ^ 3 := by
  have h := bonami_dual (mG Q c G)
  have hm : (ex fun x => |mG Q c G x| ^ (4/3:ℝ)) =
      16 * ex (fun x => |ind 16 G x| ^ (4/3:ℝ)) := by
    have := ex_cube_mul Q c hQ (fun y => |ind 16 G y| ^ (4/3:ℝ))
    unfold mG
    rw [← this, ← ex_mul]
    refine ex_congr fun x => ?_
    by_cases hx : x ∈ cube Q c
    · rw [proj_cube Q c hx]; unfold ind; rw [if_pos hx]
    · unfold ind; rw [if_neg hx, if_neg (fun h => hx (hG h))]
      simp
  simp_rw [abs_ind_rpow] at hm
  rw [hm, ex_ind] at h
  refine h.trans (le_of_eq ?_)
  rw [show 16 * ((16:ℝ) ^ (4/3:ℝ) * G.card / 2^n) =
      (16:ℝ) ^ (4/3:ℝ) * (16 * G.card / 2^n) by ring, mul_pow, K_cube]

end NA
end FangHuang
