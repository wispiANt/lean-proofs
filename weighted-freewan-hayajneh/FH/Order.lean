module

public import FH.Volume

@[expose] public section

noncomputable section
namespace FH
open Finset Matrix
open scoped Matrix
set_option maxHeartbeats 900000
variable {n : Type} [Fintype n] (d : n → ℝ) {k : ℕ}

def order : Fin (Fintype.card n) ≃ n :=
  let e := (Fintype.equivFin n).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

lemma sorted : Antitone (d ∘ order d) := by
  intro i j h
  exact Tuple.monotone_sort (d ∘ (Fintype.equivFin n).symm) (Fin.rev_le_rev.mpr h)

def seq (f : n → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card n then f (order d ⟨i,h⟩) else 0

def desc := seq d d
lemma desc_pos (hd : ∀ i, 0 < d i) : ∀ i < Fintype.card n, 0 < desc d i := by
  intro i hi
  simpa [desc,seq,hi] using hd (order d ⟨i,hi⟩)

lemma desc_mono : ∀ i j, i ≤ j → j < Fintype.card n → desc d j ≤ desc d i := by
  intro i j h hj
  simpa [desc,seq,hj,h.trans_lt hj] using
    sorted d (show (⟨i,h.trans_lt hj⟩ : Fin _) ≤ ⟨j,hj⟩ from h)

def pick (h : k ≤ Fintype.card n) : Fin k ↪ n :=
  (Fin.castLEEmb h).trans (order d).toEmbedding

def tops (h : k ≤ Fintype.card n) := univ.map (pick d h)

@[simp] lemma size (h : k ≤ Fintype.card n) : (tops d h).card = k := by simp [tops]

lemma best (h : k ≤ Fintype.card n) : Top d (tops d h) := by
  intro i hi j hj
  obtain ⟨l,_,rfl⟩ := mem_map.mp hi
  obtain ⟨q,rfl⟩ := (order d).surjective j
  have b : k ≤ q.val := by
    by_contra! e
    exact hj (mem_map.mpr ⟨⟨q.val,e⟩,mem_univ _,rfl⟩)
  exact sorted d (show Fin.castLE h l ≤ q from l.isLt.le.trans b)

lemma prefix_eq (h : k ≤ Fintype.card n) (f : n → ℝ) :
    pref k (seq d f) = ∑ i ∈ tops d h, f i := by
  rw [pref,← Fin.sum_univ_eq_sum_range,tops,sum_map]
  apply sum_congr rfl
  intro i _
  rw [seq,dif_pos (i.isLt.trans_le h)]
  rfl

lemma prefix_map (h : k ≤ Fintype.card n) (f : ℝ → ℝ) :
    pref k (fun i => f (desc d i)) = ∑ i ∈ tops d h, f (d i) := by
  rw [pref,← Fin.sum_univ_eq_sum_range,tops,sum_map]
  apply sum_congr rfl
  intro i _
  simp only [desc,seq,dif_pos (i.isLt.trans_le h)]
  rfl

lemma full (f : n → ℝ) : pref (Fintype.card n) (seq d f) = ∑ i, f i := by
  rw [prefix_eq d le_rfl,eq_univ_of_card _ (size d le_rfl)]

variable [DecidableEq n]
def cols (E : Sq n) (e : Fin k ↪ n) : Matrix n (Fin k) ℂ := E.submatrix id e

lemma cols_iso {E : Sq n} (he : Iso E) (e : Fin k ↪ n) : Iso (cols E e) := by
  unfold Iso cols
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,he,
    submatrix_one _ e.injective]

lemma col_action {E : Sq n} (he : Iso E) (e : Fin k ↪ n) :
    (E * diagonal (fun i => (d i : ℂ)) * Eᴴ) * cols E e =
    cols E e * diagonal (fun i => (d (e i) : ℂ)) := by
  have h : (E * diagonal (fun i => (d i : ℂ)) * Eᴴ) * E =
      E * diagonal (fun i => (d i : ℂ)) := by rw [Matrix.mul_assoc,he,Matrix.mul_one]
  ext i j
  have q := congrArg (fun M : Sq n => M i (e j)) h
  simp only [mul_diagonal] at q
  rw [mul_diagonal]
  exact q

def logs (k : ℕ) := pref k (fun i => Real.log (desc d i))

lemma PD.lower (A : PD n) (h : k ≤ Fintype.card n) {X S : Sq n} {a : ℝ}
    (b : Bound k X a) (s : IsUnit S) (e : X * S = S * A.val) :
    Real.exp (logs A.ev k) ≤ a := by
  let w := pick A.ev h
  let R := cols A.basis w
  have g : A.val * R = R * diagonal (fun i => (A.ev (w i) : ℂ)) := by
    rw [← A.spectral]
    exact col_action _ A.iso w
  have inj : Function.Injective (S * R).mulVec := by
    intro x y he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    exact (cols_iso (show Iso A.basis from A.iso) w).inj (Matrix.mulVec_injective_of_isUnit s he)
  have l := b.eigen (S * R) inj (diagonal (fun i => (A.ev (w i) : ℂ)))
    (by rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,g,Matrix.mul_assoc])
  rw [det_diagonal,norm_prod] at l
  rw [logs,prefix_map _ h,tops,sum_map,Real.exp_sum]
  refine le_trans (le_of_eq (prod_congr rfl ?_)) l
  intro i _
  rw [Real.exp_log (A.positive _),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (A.positive _)]
end FH
