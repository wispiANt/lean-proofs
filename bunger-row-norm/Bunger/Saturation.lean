module

public import Bunger.Limit

@[expose] public section

open Matrix Finset
noncomputable section
namespace Bunger
variable {I : Type} [Fintype I] [DecidableEq I]

lemma equal_entries (c : I → ℝ) (j : I) (s : Cube I) {m d : ℝ}
    (hm : m = (Fintype.card I : ℝ)-1) (hm2 : 2 ≤ m) (hc : c j = 0)
    (he : energy c = m*d^2) (hs : m * energy c ≤ proj c s ^ 2) :
    ∀ i, i ≠ j → c i ^ 2 = d^2 := by
  have hp := proj_bound c s j hm
  rw [hc] at hp
  have eq : proj c s ^ 2 = m * energy c := by linarith
  have hz : ∑ i ∈ univ.erase j, (m*c i*sign s i - proj c s)^2 = 0 := by
    have hc' : ((univ.erase j).card : ℝ) = m := by
      rw [card_erase_of_mem (mem_univ _),card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨j⟩),
        Nat.cast_one,hm]
    have e (i) : (m*c i*sign s i - proj c s)^2 =
        m^2*c i^2 - 2*m*proj c s*(c i*sign s i) + proj c s^2 := by
      rw [sub_sq,mul_pow,show sign s i ^ 2 = 1 by rw [sq,sign_sq]]
      ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc']
    rw [show (∑ i ∈ univ.erase j, c i ^ 2) = energy c by
          unfold energy; rw [← sum_erase_add univ _ (mem_univ j),hc]; ring,
        show (∑ i ∈ univ.erase j, c i*sign s i) = proj c s by
          unfold proj; rw [← sum_erase_add univ _ (mem_univ j),hc]; ring]
    nlinarith only [congrArg (fun x ↦ m*x) eq]
  intro i hi
  have h := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg (m*c i*sign s i - proj c s))).mp hz i (mem_erase.mpr ⟨hi,mem_univ _⟩))
  rw [← sub_eq_zero.mp h,mul_pow,mul_pow,show sign s i ^ 2 = 1 by rw [sq,sign_sq],
    mul_one,he,← mul_assoc,← sq] at eq
  exact mul_left_cancel₀ (by positivity : m^2 ≠ 0) eq

lemma sat_column {A : Matrix I I ℝ} {m : ℝ} {d : I → ℝ} {q : I → Cube I → ℝ}
    (hm : m = (Fintype.card I : ℝ)-1) (hm2 : 2 ≤ m) (hq : ∀ i s, 0 ≤ q i s)
    (h : ClosedCert A m 1 d q) (j : I) :
    let c := fun i ↦ d i * A i j
    energy c ≤ m*d j^2 ∧ (energy c = m*d j^2 →
      c j = 0 ∧ ∀ i, i ≠ j → c i^2 = d j^2) := by
  let c := fun i ↦ d i * A i j
  obtain ⟨_,hu,hb,he⟩ := h
  obtain ⟨v,hv⟩ := onto hb c
  have hp := pythagoras hb v
  rw [hv] at hp
  have hi := coordinate_le (c-v) j
  rw [Pi.sub_apply] at hi
  have hs := second_bound q hq hu v c j (congrFun hv) hm
  have hl := he j v
  rw [hv] at hl
  simp only [one_mul,show ∀ i, d i * A i j = c i from fun _ ↦ rfl,← sq] at hl
  change 2*m*energy c ≤ _ at hl
  have h0 : 0 < m := by linarith
  have hbnd : (∑ s, q j s * proj v s ^ 2) ≤ m*energy c - energy (c-v) - (2*v j-c j)^2 := by
    nlinarith only [hs,hi,congrArg (fun x ↦ m*x) hp,
      mul_nonneg (sub_nonneg.mpr hm2) (sq_nonneg (v j)),
      mul_nonneg (sub_nonneg.mpr hm2) ((sq_nonneg _).trans hi)]
  have he0 := (sq_nonneg _).trans hi
  constructor
  · apply le_of_mul_le_mul_left _ h0
    nlinarith only [hbnd,hl,he0,sq_nonneg (2*v j-c j)]
  intro e
  change energy c = _ at e
  have hz : energy (c-v) = 0 := by
    nlinarith only [hbnd,hl,he0,sq_nonneg (2*v j-c j),congrArg (fun r ↦ m*r) e]
  have ev : v = c := by
    ext i
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm ((coordinate_le (c-v) i).trans_eq hz) (sq_nonneg _)))).symm
  subst v
  have hc : c j = 0 := by
    nlinarith only [hbnd,hl,he0,congrArg (fun r ↦ m*r) e,sq_nonneg (c j)]
  obtain ⟨s,_,hs'⟩ := exists_max_image univ (fun t ↦ proj c t ^ 2) univ_nonempty
  have hmax := sum_le_sum (s := univ) fun t ht ↦ mul_le_mul_of_nonneg_left (hs' t ht) (hq j t)
  rw [← sum_mul,hu,one_mul] at hmax
  exact ⟨hc,equal_entries c j s hm hm2 hc e (by
    nlinarith only [hl,hmax,congrArg (fun r ↦ m*r) e])⟩

theorem entries (A : Matrix I I ℝ) (hn : 3 ≤ Fintype.card I)
    (h : ∀ i, (Fintype.card I : ℝ)-1 ≤ ∑ j, A i j ^ 2) (hg : ¬ Gain A) :
    (∀ i, A i i = 0) ∧ ∀ i j, i ≠ j → A i j ^ 2 = 1 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let m := (Fintype.card I : ℝ)-1
  have hm : 2 ≤ m := by unfold m; linarith [show (3 : ℝ) ≤ Fintype.card I by exact_mod_cast hn]
  obtain ⟨d,q,hd,hq,hc⟩ := boundary A (show 0 < m by linarith) hg
  have sc := sat_column rfl hm hq hc
  have hr (i) : m*d i^2 ≤ ∑ j, (d i*A i j)^2 := by
    simp only [mul_pow,← mul_sum]
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have he (j) := (sc j).2 (by
    apply (sum_eq_sum_iff_of_le (s := univ) (fun i _ ↦ (sc i).1)).mp _ j (mem_univ _)
    apply le_antisymm (sum_le_sum fun i _ ↦ (sc i).1)
    unfold energy
    rw [sum_comm]
    exact sum_le_sum fun i _ ↦ hr i)
  dsimp only at he
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i ↦ d i ^ 2) univ_nonempty
  have hk0 : d k ≠ 0 := by
    intro h0
    have ed (i) : d i = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by simpa [h0] using hk i (mem_univ i)) (sq_nonneg _))
    have := hc.1
    simp [ed] at this
  have flat (j) : d j^2 = d k^2 := by
    have e (i) : (d k*A k i)^2 ≤ d k^2 := by
      by_cases hi : k = i
      · subst i
        rw [(he k).1,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      rw [(he i).2 k hi]
      exact hk i (mem_univ i)
    by_cases hj : k = j
    · rw [hj]
    rw [← (he j).2 k hj]
    apply (sum_eq_sum_iff_of_le (s := univ.erase k) (fun i _ ↦ e i)).mp _ j
      (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩)
    refine le_antisymm (sum_le_sum fun i _ ↦ e i) ?_
    have rk := hr k
    rw [← sum_erase_add _ _ (mem_univ k),(he k).1] at rk
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (by omega),Nat.cast_one]
    simpa [m] using rk
  have dn (i) : d i ≠ 0 := by
    intro h0
    exact hk0 (sq_eq_zero_iff.mp (by rw [← flat i,h0]; norm_num))
  refine ⟨fun i ↦ (mul_eq_zero.mp (he i).1).resolve_left (dn i),fun i j hij ↦ ?_⟩
  have he' := (he j).2 i hij
  rw [mul_pow,flat i,flat j] at he'
  exact mul_left_cancel₀ (pow_ne_zero 2 hk0) (he'.trans (mul_one _).symm)

end Bunger
