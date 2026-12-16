module

public import FH.Core

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Nonempty ι]
variable {k : ℕ}

def score (X : Sq n) (U : Matrix n (Fin k) ℂ) := ∑ j, ((Uᴴ * X * U) j j).re

lemma score_diag (d : n → ℝ) (E : Sq n) (U : Matrix n (Fin k) ℂ) :
    score (E * diagonal (fun i => (d i : ℂ)) * Eᴴ) U =
      ∑ j, ∑ i, normSq ((Eᴴ * U) i j) * d i := by
  unfold score
  apply sum_congr rfl
  intro j _
  rw [← ofReal_re (∑ i, normSq ((Eᴴ * U) i j) * d i),← weighted_diag]
  simp [Matrix.mul_assoc]

lemma score_top (d : n → ℝ) {E : Sq n} (he : Iso E) (h : k ≤ Fintype.card n) :
    score (E * diagonal (fun i => (d i : ℂ)) * Eᴴ) (cols E (pick d h)) =
      pref k (desc d) := by
  rw [score,Matrix.mul_assoc,col_action d he,← Matrix.mul_assoc,
    show _ = (1 : Sq (Fin k)) from cols_iso he (pick d h),Matrix.one_mul,
    desc,prefix_eq _ h,tops,sum_map]
  simp

def frame (D : PD n) (h : k ≤ Fintype.card n) := cols D.basis (pick D.ev h)
lemma frame_iso (D : PD n) (h : k ≤ Fintype.card n) : Iso (frame D h) :=
  cols_iso D.iso _

/-- Ky Fan sum for a positive definite matrix. -/
def ky (D : PD n) (k : ℕ) := pref k (desc D.ev)

lemma attain (D : PD n) (h : k ≤ Fintype.card n) : score D.val (frame D h) = ky D k := by
  rw [← D.spectral]
  exact score_top _ D.iso _

lemma variational (D : PD n) (h : k ≤ Fintype.card n)
    {U : Matrix n (Fin k) ℂ} (hu : Iso U) : score D.val U ≤ ky D k := by
  rw [← D.spectral,score_diag,ky,desc,prefix_eq _ h]
  have e : Iso D.basisᴴ := by rw [Iso,conjTranspose_conjTranspose,D.coiso]
  exact (e.mul hu).weights (size _ h) (best _ h)

lemma relaxed (D : PD n) (h : k ≤ Fintype.card n) {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 1) (tot : ∑ i, w i ≤ (k : ℝ)) :
    ∑ i, w i * D.ev i ≤ ky D k := by
  rw [ky,desc,prefix_eq _ h]
  let I := tops D.ev h
  by_cases e : I.Nonempty
  · obtain ⟨i,hi,lo⟩ := exists_min_image I D.ev e
    have q : ∑ j, w j * (D.ev j - D.ev i) ≤ ∑ j ∈ I, (D.ev j - D.ev i) := by
      apply le_trans (b := ∑ j ∈ I, w j * (D.ev j - D.ev i))
      · exact sum_le_sum_of_subset_of_nonpos (subset_univ I) fun j _ hj =>
          mul_nonpos_of_nonneg_of_nonpos (hw j) (sub_nonpos.mpr (best D.ev h i hi j hj))
      · exact sum_le_sum fun j hj => mul_le_of_le_one_left (sub_nonneg.mpr (lo j hj)) (cap j)
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,I,size] at q
    linarith only [q,mul_le_mul_of_nonneg_right tot (D.positive i).le]
  · have z : k = 0 := by simpa [I] using congrArg Finset.card (not_nonempty_iff_eq_empty.mp e)
    rw [z,Nat.cast_zero] at tot
    have f : w = 0 := funext fun i => le_antisymm
      ((single_le_sum (f := w) (fun i _ => hw i) (mem_univ i)).trans tot) (hw i)
    rw [show tops D.ev h = ∅ from not_nonempty_iff_eq_empty.mp e]
    simp [f]

/-- A compression by a contraction also satisfies the variational upper bound. -/
lemma contract_trace {m : Type} [Fintype m] [DecidableEq m] (D : PD n)
    (h : k ≤ Fintype.card n) {R : Matrix n m ℂ} (hr : Iso Rᴴ)
    (e : Fin k ↪ m) :
    ∑ j, ((Rᴴ * D.val * R) (e j) (e j)).re ≤ ky D k := by
  let M := D.basisᴴ * R
  have hm : Iso Mᴴ := by
    unfold M
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    exact hr.mul D.iso
  have f (j : m) : ((Rᴴ * D.val * R) j j).re = ∑ i, normSq (M i j) * D.ev i := by
    rw [← ofReal_re (∑ i, normSq (M i j) * D.ev i),← weighted_diag,← D.spectral]
    simp [M,Matrix.mul_assoc]
  simp_rw [f]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul]
  apply relaxed D h (fun i => sum_nonneg fun _ _ => normSq_nonneg _)
  · intro i
    rw [← sum_map (f := fun j => normSq (M i j))]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => normSq_nonneg _))
    simpa [mass] using hm.mass_eq i |>.le
  · rw [sum_comm]
    have b (j : Fin k) : ∑ i, normSq (M i (e j)) ≤ 1 := by simpa using hm.row (e j)
    exact (sum_le_sum (fun j _ => b j)).trans (by simp)

variable (D : ι → PD n)

lemma blocks_le [DecidableEq ι] (h : k ≤ Fintype.card n) :
    pref k (desc (spectrumList D)) ≤ ky (total D) k := by
  let S := (total D).pow (-(1/2))
  let W := row (fun i => (D i).pow (1/2))
  let E := blockDiagonal fun i => (D i).basis
  let R := S * W * E
  have he : Iso Eᴴ := by
    rw [Iso,conjTranspose_conjTranspose,mul_eq_one_comm]
    exact block_iso fun i => (D i).iso
  have hr : Iso Rᴴ := by
    unfold R
    rw [conjTranspose_mul]
    exact he.mul (coisometry D)
  have q : Sᴴ * (total D).val * S = 1 := by
    unfold S
    rw [PD.herm]
    conv => lhs; lhs; rhs; rw [← (total D).pow_one]
    rw [PD.plus,PD.plus,show -(1/2:ℝ)+1+ -(1/2) = 0 by ring,PD.pow_zero]
  have g : Rᴴ * (total D).val * R = (W * E)ᴴ * (W * E) := by
    unfold R
    rw [Matrix.mul_assoc S W E,conjTranspose_mul S,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc Sᴴ,← Matrix.mul_assoc (Sᴴ * _),q,Matrix.one_mul]
  have diag (j : n × ι) : ((Rᴴ * (total D).val * R) j j).re = spectrumList D j := by
    rw [g]
    unfold W E
    rw [row_block]
    rcases j with ⟨i,l⟩
    change ((((D l).pow (1/2) * (D l).basis)ᴴ * ((D l).pow (1/2) * (D l).basis)) i i).re = _
    rw [conjTranspose_mul,PD.herm,Matrix.mul_assoc,← Matrix.mul_assoc ((D l).pow _),
      PD.plus,add_halves,PD.pow_one,← Matrix.mul_assoc,PD.diag,diagonal_apply_eq,ofReal_re]
    rfl
  rw [desc,prefix_eq _ (h.trans card_le),tops,sum_map]
  simpa only [diag] using contract_trace (total D) h hr (pick (spectrumList D) (h.trans card_le))
end FH
