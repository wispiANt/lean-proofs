module

public import FT.DisjBasic
public import FT.BaseScalar

@[expose] public section

/-! Passing from the rectangular spectral bounds to cross-intersection.
We split only the first centered indicator and use Cauchy–Schwarz
against the second one. -/

noncomputable section
open Module Finset
open scoped Classical

namespace FT.Base
variable {α : Type} [Fintype α] {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k l : ℕ}

def center (F : Finset α) := ind F - dens F • (1 : α → ℝ)

theorem ind_avg (F : Finset α) : avg (ind F) = dens F := by
  unfold avg dens ind
  simp

theorem avg_one [Nonempty α] : avg (1 : α → ℝ) = 1 := by
  simp [avg, Fintype.card_ne_zero]

theorem center_avg (F : Finset α) [Nonempty α] : avg (center F) = 0 := by
  rw [← ip_one_right, center, ip_sub_left, ip_smul_left, ip_one_right, ip_one_right,
    ind_avg, avg_one]
  ring

theorem center_norm (F : Finset α) [Nonempty α] :
    ip (center F) (center F) = dens F * (1 - dens F) := by
  have he : ip (ind F) (ind F) = dens F := by
    rw [← ind_avg]
    unfold ip
    congr 1
    ext x
    simp [ind]
  rw [center, ip_sub_left, ip_sub_right, ip_sub_right, he]
  simp only [ip_smul_left, ip_smul_right]
  simp only [ip_one_left, ip_one_right, avg_one, ind_avg]
  ring

omit [Fintype α] in
theorem ind_nonneg (F : Finset α) (x : α) : 0 ≤ ind F x := by
  unfold ind
  split <;> simp

theorem disj_nonneg (F : Finset (Gr K V k)) (B : Gr K V l) :
    0 ≤ disjAvg l (ind F) B :=
  div_nonneg (sum_nonneg fun A _ => ind_nonneg _ A) (Nat.cast_nonneg _)

theorem cross_zero (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val) :
    ip (disjAvg l (ind F)) (ind G) = 0 := by
  unfold ip avg
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro B _
  by_cases hB : B ∈ G
  · apply mul_eq_zero_of_left
    unfold disjAvg
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro A hA
    have h : A ∉ F := fun ha => hc A ha B hB (mem_filter.mp hA).2.symm
    simp [ind, h]
  · simp [ind, hB]

theorem self_nonneg (F : Finset (Gr K V k)) : 0 ≤ ip (disjAvg k (ind F)) (ind F) :=
  div_nonneg (sum_nonneg fun A _ => mul_nonneg (disj_nonneg F A) (ind_nonneg F A))
    (Nat.cast_nonneg _)

theorem zero_self (F : Finset (Gr K V k)) (h : ip (disjAvg k (ind F)) (ind F) = 0) :
    ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val := by
  intro A hA B hB hd
  have hne : B ∈ neighbors k A.val := by simpa [neighbors] using hd
  have hv : 0 < disjAvg k (ind F) A := by
    exact div_pos (sum_pos' (fun x _ => ind_nonneg F x) ⟨B, hne, by simp [ind, hB]⟩)
      (by exact_mod_cast card_pos.mpr ⟨B, hne⟩)
  have : Nonempty (Gr K V k) := ⟨A⟩
  exact h.not_gt (div_pos (sum_pos' (fun x _ => mul_nonneg (disj_nonneg F x) (ind_nonneg F x))
    ⟨A, mem_univ _, by simpa [ind, hA] using hv⟩) (by positivity))

theorem center_disj (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hn : l+k ≤ finrank K V) [Nonempty (Gr K V l)] :
    ip (disjAvg l (center F)) (center G) =
      ip (disjAvg l (ind F)) (ind G) - dens F * dens G := by
  rw [center, center, disjAvg_sub, disjAvg_smul, disjAvg_one hn, ip_sub_left,
    ip_sub_right, ip_sub_right]
  simp only [ip_smul_left, ip_smul_right]
  simp only [ip_one_left, ip_one_right, avg_one, ind_avg,
    avg_disjAvg hn]
  ring

theorem sq_sum {p h : α → ℝ} (he : ip h p = 0) :
    ip (p + h) (p + h) = ip p p + ip h h := by
  rw [ip_add_left, ip_add_right, ip_add_right, ip_comm p h, he]
  ring


theorem dens_le (F : Finset α) [Nonempty α] : dens F ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ) < Fintype.card α)).mpr (by exact_mod_cast card_le_univ F)

theorem dens_pos (F : Finset α) (h : F.Nonempty) : 0 < dens F := by
  have : Nonempty α := ⟨h.choose⟩
  exact div_pos (by exact_mod_cast card_pos.mpr h) (by positivity)

omit [FiniteDimensional K V] in
theorem odds_nonneg (hk : k ≤ finrank K V) : 0 ≤ odds K V k := by
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  apply div_nonneg _ (sub_nonneg.mpr (qnum_mono hq hk))
  simpa using qnum_mono hq (Nat.zero_le k)

theorem cross_odds (F : Finset (Gr K V k)) (G : Finset (Gr K V l))
    (hn : l+k ≤ finrank K V) (hc : ∀ A ∈ F, ∀ B ∈ G, ¬ Disjoint A.val B.val)
    (hs : ip (disjAvg l (center F)) (disjAvg l (center F)) ≤
      odds K V l * odds K V k * ip (center F) (center F)) :
    dens F * dens G ≤ odds K V l * odds K V k * ((1 - dens F) * (1 - dens G)) := by
  have := gr_nonempty (show k ≤ finrank K V by omega)
  have := gr_nonempty (show l ≤ finrank K V by omega)
  have hpos := mul_nonneg
    (mul_nonneg (odds_nonneg (show l ≤ finrank K V by omega))
      (odds_nonneg (show k ≤ finrank K V by omega)))
    (mul_nonneg (sub_nonneg.mpr (dens_le F)) (sub_nonneg.mpr (dens_le G)))
  rcases eq_empty_or_nonempty F with rfl|hf
  · simpa [dens] using hpos
  rcases eq_empty_or_nonempty G with rfl|hg
  · simpa [dens] using hpos
  have h := (ip_cs (disjAvg l (center F)) (center G)).trans
    (mul_le_mul_of_nonneg_right hs (ip_self_nonneg _))
  rw [center_disj F G hn, cross_zero F G hc, center_norm F, center_norm G] at h
  apply le_of_mul_le_mul_left _ (mul_pos (dens_pos F hf) (dens_pos G hg))
  linarith only [h]

end FT.Base
