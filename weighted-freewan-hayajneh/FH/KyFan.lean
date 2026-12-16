module

public import FH.Trace

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Nonempty ι]
variable {k : ℕ}

def PD.raise (A : PD n) (r : ℝ) : PD n := ⟨_,A.pd r⟩

lemma ky_raise (A : PD n) (r : ℝ) (h : k ≤ Fintype.card n) :
    pref k (fun i => desc A.ev i ^ r) ≤ ky (A.raise r) k := by
  have g := variational (A.raise r) h (frame_iso A h)
  apply le_trans (le_of_eq ?_) g
  change _ = score (A.pow r) (cols A.basis (pick A.ev h))
  let d := fun i => A.ev i ^ r
  rw [PD.formula,score,Matrix.mul_assoc,col_action d A.iso,← Matrix.mul_assoc,
    show _ = (1 : Sq (Fin k)) from cols_iso A.iso (pick A.ev h),Matrix.one_mul,
    prefix_map A.ev h (fun x => x ^ r),tops,sum_map]
  simp [d]

variable (D : ι → PD n)
def raisedSum (r : ℝ) := total fun i => (D i).raise r

def overlap (U : Matrix n (Fin k) ℂ) (i : n × ι) :=
  ∑ j, normSq (((D i.2).basisᴴ * U) i.1 j)

omit [Fintype ι] [Nonempty ι] in
lemma overlap_bounds {U : Matrix n (Fin k) ℂ} (hu : Iso U) (i : n × ι) :
    overlap D U i ∈ Set.Icc (0:ℝ) 1 := by
  have e : Iso (D i.2).basisᴴ := by rw [Iso,conjTranspose_conjTranspose,PD.coiso]
  exact ⟨sum_nonneg fun _ _ => normSq_nonneg _,(e.mul hu).row _⟩

lemma decompose (r : ℝ) (U : Matrix n (Fin k) ℂ) :
    score (raisedSum D r).val U = ∑ i, overlap D U i * spectrumList D i ^ r := by
  have e : score (raisedSum D r).val U = ∑ i, score ((D i).pow r) U := by
    simp only [raisedSum,total,PD.raise,score,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.sum_apply,re_sum]
    rw [sum_comm]
  rw [e,Fintype.sum_prod_type,sum_comm (γ := n)]
  apply sum_congr rfl
  intro i _
  rw [PD.formula,score_diag,sum_comm]
  simp [overlap,spectrumList,Finset.sum_mul]

omit [Fintype ι] [Nonempty ι] in
lemma spectrum_pos (i) : 0 < spectrumList D i := (D i.2).positive _

lemma mass_data (U : Matrix n (Fin k) ℂ) (hu : Iso U) (h : k ≤ Fintype.card n) :
    ∃ p : ℕ → ℝ,
      (∀ i < Fintype.card (n × ι), 0 ≤ p i) ∧
      (∀ i < Fintype.card (n × ι), p i ≤ desc (spectrumList D) i) ∧
      pref (Fintype.card (n × ι)) p ≤ ky (total D) k ∧
      ∀ r : ℝ, pref (Fintype.card (n × ι))
        (fun i => desc (spectrumList D) i ^ (r-1) * p i) = score (raisedSum D r).val U := by
  let d := spectrumList D
  let a := fun i => overlap D U i * d i
  refine ⟨seq d a,?_,?_,?_,?_⟩
  · intro i hi
    rw [seq,dif_pos hi]
    exact mul_nonneg (overlap_bounds D hu _).1 (spectrum_pos D _).le
  · intro i hi
    simp only [desc,seq,dif_pos hi]
    exact mul_le_of_le_one_left (spectrum_pos D _).le (overlap_bounds D hu _).2
  · rw [full]
    have q := decompose D 1 U
    simp only [Real.rpow_one,raisedSum,total,PD.raise,PD.pow_one] at q
    exact (le_of_eq q.symm).trans (variational (total D) h hu)
  · intro r
    rw [decompose,← full d (fun i => overlap D U i * spectrumList D i ^ r)]
    apply sum_congr rfl
    intro i hi
    simp only [desc,seq,dif_pos (mem_range.mp hi),a,d]
    rw [mul_left_comm,← Real.rpow_add_one (spectrum_pos D _).ne',sub_add_cancel]

variable [DecidableEq ι]
theorem lift_powers {z : ℕ → ℝ} (h : k ≤ Fintype.card n)
    (hz : ∀ i < k, 0 < z i) (b : ∀ j ≤ k, ky (total D) j ≤ pref j z)
    {r : ℝ} (hr : 1 ≤ r) :
    ky (raisedSum D r) k ≤ pref k (fun i => z i ^ r) := by
  obtain ⟨p,nn,cap,mass,eq⟩ := mass_data D _ (frame_iso (raisedSum D r) h) h
  rw [← attain _ h,← eq r]
  exact powered hr (h.trans card_le) (desc_pos _ (spectrum_pos D)) hz (desc_mono _)
    nn cap (mass.trans (b k le_rfl)) (fun j hj =>
      (blocks_le D (hj.trans h)).trans (b j hj))

variable (A B : ι → PD n) {s t r p : ℝ}

lemma base (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : 1 ≤ r) (hp : 0 < p)
    (h : k ≤ Fintype.card n) :
    ky (total (C A B s t)) k ≤
      pref k (fun i => desc (target A B t (s*r*p)).ev i ^ (1/(r*p))) := by
  let E := target A B t (s*r*p)
  let F := C A B s t
  have sp : 0 < s := by linarith
  have rp : 0 < r := by linarith
  have pos := desc_pos E.ev E.positive
  apply eliminate (one_div_pos.mpr sp) (div_le_one_of_le₀ hs sp.le)
    (fun i hi => desc_pos _ (total F).positive i (hi.trans_le h))
    (fun i hi => desc_pos _ (spectrum_pos F) i ((hi.trans_le h).trans_le card_le))
    (fun i hi => Real.rpow_pos_of_pos (pos i (hi.trans_le h)) _) (fun i j a b =>
      desc_mono _ i j a (b.trans_le h)) (blocks_le F h)
  intro j hj
  have l := core A B s t (s*r*p) (hj.trans h) hs ht (by positivity)
  apply l.trans
  unfold logs pref
  simp only [sum_add_distrib,← Finset.mul_sum]
  apply add_le_add le_rfl
  rw [Finset.mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro i hi
  rw [Real.log_rpow (pos i ((mem_range.mp hi).trans_le (hj.trans h)))]
  exact le_of_eq (by ring)

/-- All Ky Fan inequalities for the powered sums. -/
theorem kyFan (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : 1 ≤ r) (hp : 0 < p)
    (h : k ≤ Fintype.card n) :
    ky (raisedSum (C A B s t) r) k ≤ ky ((target A B t (s*r*p)).raise (1/p)) k := by
  let E := target A B t (s*r*p)
  have pos := desc_pos E.ev E.positive
  apply le_trans _ (ky_raise E _ h)
  refine le_trans (lift_powers (C A B s t) h (z := fun i => desc E.ev i ^ (1/(r*p)))
    (fun i hi => Real.rpow_pos_of_pos (pos i (hi.trans_le h)) _)
    (fun j hj => base A B hs ht hr hp (hj.trans h)) hr) ?_
  apply sum_le_sum
  intro i hi
  have rp : 0 < r := by linarith
  simp only [← Real.rpow_mul (pos i ((mem_range.mp hi).trans_le h)).le,
    show 1/(r*p)*r = 1/p by field_simp,le_refl]
end FH
