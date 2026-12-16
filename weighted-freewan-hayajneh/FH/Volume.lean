module

public import FH.Product
public import FH.Prefix

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] {k : ℕ}

-- Rectangular version of Bourin's column mass.
def mass (M : Matrix m n ℂ) (j : n) : ℝ := ∑ i, normSq (M i j)
omit [Fintype n] in
lemma gram (M : Matrix m n ℂ) (j) : (Mᴴ * M) j j = (mass M j : ℂ) := by
  simp [mass, mul_apply, normSq_eq_conj_mul_self]

omit [Fintype n] in
lemma Iso.mass_eq [DecidableEq n] {U : Matrix m n ℂ} (h : Iso U) (j) : mass U j = 1 := by
  apply ofReal_injective
  rw [← gram,h,one_apply_eq,ofReal_one]

omit [Fintype p] in
lemma Iso.contract [DecidableEq n] {U : Matrix m n ℂ} (h : Iso U)
    (M : Matrix m p ℂ) (j) : mass (Uᴴ * M) j ≤ mass M j := by
  let T := Uᴴ * M
  have e : mass (M-U*T) j = mass M j - mass T j := by
    apply ofReal_injective
    have a : Mᴴ * (U*T) = Tᴴ*T := by simp [T, Matrix.mul_assoc]
    have b : (U*T)ᴴ*M = Tᴴ*T := by rw [conjTranspose_mul,Matrix.mul_assoc]
    have c : (U*T)ᴴ*(U*T) = Tᴴ*T := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h,Matrix.one_mul]
    rw [ofReal_sub,← gram,← gram,← gram,conjTranspose_sub,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub,a,b,c,sub_self,sub_zero]
    rfl
  exact sub_nonneg.mp (e ▸ (show 0 ≤ mass (M-U*T) j from sum_nonneg fun _ _ => normSq_nonneg _))

lemma Iso.row [DecidableEq n] [DecidableEq m] {U : Matrix m n ℂ} (h : Iso U) (i) :
    ∑ j, normSq (U i j) ≤ 1 := by
  have a : Iso (1 : Sq m) := by simp [Iso]
  have q := h.contract 1 i
  rw [a.mass_eq,Matrix.mul_one] at q
  simpa [mass] using q

lemma Iso.inj [DecidableEq n] {U : Matrix m n ℂ} (h : Iso U) : Function.Injective U.mulVec := by
  intro x y eq
  have q := congrArg Uᴴ.mulVec eq
  rwa [mulVec_mulVec,mulVec_mulVec,h,one_mulVec,one_mulVec] at q

variable [DecidableEq n]

lemma PD.diag (A : PD n) : A.basisᴴ * A.val * A.basis = diagonal (fun i => (A.ev i : ℂ)) := by
  have h := A.pos.1.conjStarAlgAut_star_eigenvectorUnitary
  simp only [Unitary.conjStarAlgAut_star_apply,Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc]
  exact h

lemma PD.det (A : PD n) : ‖A.val.det‖ = Real.exp (∑ i, Real.log (A.ev i)) := by
  rw [A.pos.1.det_eq_prod_eigenvalues, norm_prod,Real.exp_sum]
  apply prod_congr rfl
  intro i _
  change ‖(A.ev i : ℂ)‖ = _
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (A.positive _),Real.exp_log (A.positive _)]

lemma det_iso {U V : Matrix m (Fin k) ℂ} (h : Iso U) (g : Iso V) :
    ‖(Uᴴ * V).det‖ ≤ 1 := by
  let R := Uᴴ * V
  by_cases z : R.det = 0
  · change ‖R.det‖ ≤ 1
    simp [z]
  let G : PD (Fin k) := ⟨_,PosDef.conjTranspose_mul_self R
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr z)))⟩
  have e : ∀ i, G.ev i ≤ 1 := by
    intro i
    have t := h.contract (V * G.basis) i
    rw [(g.mul (show Iso G.basis from G.iso)).mass_eq,← Matrix.mul_assoc] at t
    have eq : mass (R * G.basis) i = G.ev i := by
      apply ofReal_injective
      rw [← gram,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ,
        ← Matrix.mul_assoc,show Rᴴ * R = G.val from rfl,G.diag,diagonal_apply_eq]
    exact eq ▸ t
  have q : ‖G.val.det‖ ≤ 1 := by
    rw [G.det,Real.exp_le_one_iff]
    exact sum_nonpos fun i _ => Real.log_nonpos (G.positive i).le (e i)
  change ‖(Rᴴ * R).det‖ ≤ 1 at q
  rw [det_mul,det_conjTranspose,norm_mul,norm_star] at q
  change ‖R.det‖ ≤ 1
  nlinarith

def Top (d : n → ℝ) (I : Finset n) := ∀ i ∈ I, ∀ j ∉ I, d j ≤ d i

omit [DecidableEq n] in
theorem Top.weight {d w : n → ℝ} {I : Finset n} (h : Top d I)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 1) (tot : ∑ i, w i = (I.card : ℝ)) :
    ∑ i, w i * d i ≤ ∑ i ∈ I, d i := by
  classical
  by_cases e : I.Nonempty
  · obtain ⟨i,hi,lo⟩ := exists_min_image I d e
    have q : ∑ j, w j * (d j - d i) ≤ ∑ j ∈ I, (d j - d i) := by
      apply le_trans (b := ∑ j ∈ I, w j * (d j - d i))
      · exact sum_le_sum_of_subset_of_nonpos (subset_univ I) fun j _ hj =>
          mul_nonpos_of_nonneg_of_nonpos (hw j) (sub_nonpos.mpr (h i hi j hj))
      · exact sum_le_sum fun j hj => mul_le_of_le_one_left (sub_nonneg.mpr (lo j hj)) (cap j)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,tot,sum_const,nsmul_eq_mul] at q
    linarith
  · have := not_nonempty_iff_eq_empty.mp e; subst I
    simp at tot
    have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := w) (fun i _ => hw i)).mp tot
    simp [show w = 0 from funext fun i => z i (mem_univ i)]

lemma Iso.weights {U : Matrix n (Fin k) ℂ} (h : Iso U) {I : Finset n} (c : I.card = k)
    {d : n → ℝ} (t : Top d I) :
    ∑ j, ∑ i, normSq (U i j) * d i ≤ ∑ i ∈ I, d i := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  apply t.weight (fun i => sum_nonneg fun _ _ => normSq_nonneg _) h.row
  rw [sum_comm,c]
  change ∑ j, mass U j = _
  simp [h.mass_eq]

omit [Fintype m] in
lemma weighted_diag (d : n → ℝ) (M : Matrix n m ℂ) (j) :
    (Mᴴ * diagonal (fun i => (d i : ℂ)) * M) j j =
      ((∑ i, normSq (M i j) * d i : ℝ) : ℂ) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_apply,star_def,diagonal_mul,ofReal_mul,normSq_eq_conj_mul_self]
  ring

/-- Log Jensen on the normalized images of a frame. -/
lemma compression {E : Sq n} (he : Iso Eᴴ) (d : n → ℝ) (hd : ∀ i, 0 < d i)
    {U : Matrix n (Fin k) ℂ} (hu : Iso U) {I : Finset n} (c : I.card = k) (t : Top d I)
    (G : PD (Fin k))
    (eq : Uᴴ * (E * diagonal (fun i => (d i : ℂ)) * Eᴴ) * U = G.val) :
    ∑ j, Real.log (G.ev j) ≤ ∑ i ∈ I, Real.log (d i) := by
  let M := Eᴴ * U * G.basis
  have hm : Iso M := (he.mul hu).mul G.iso
  let D := diagonal (fun i => (d i : ℂ))
  have diag : Mᴴ * D * M = diagonal (fun i => (G.ev i : ℂ)) := by
    rw [← G.diag,← eq]
    simp [M,D,Matrix.mul_assoc]
  let B := diagonal fun i => (↑(Real.sqrt (d i)) : ℂ)
  let L := diagonal fun j => (↑(Real.sqrt (G.ev j))⁻¹ : ℂ)
  let F := B * M * L
  have bs : Bᴴ * B = D := by
    have e : Bᴴ = B := by ext i j; by_cases h : i = j <;> simp [B,h,Ne.symm]
    rw [e]
    unfold B D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← ofReal_mul,Real.mul_self_sqrt (hd i).le]
  have hf : Iso F := by
    have e : Lᴴ = L := by ext i j; by_cases h : i = j <;> simp [L,h,Ne.symm]
    unfold Iso F
    rw [conjTranspose_mul,conjTranspose_mul,e,Matrix.mul_assoc,← Matrix.mul_assoc (Mᴴ * Bᴴ),
      Matrix.mul_assoc Mᴴ,← Matrix.mul_assoc Bᴴ,bs,← Matrix.mul_assoc Mᴴ,diag]
    unfold L
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext j
    have nz := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.positive j)).ne'
    have sq : (↑(Real.sqrt (G.ev j)) : ℂ)^2 = G.ev j := by
      rw [← ofReal_pow,Real.sq_sqrt (G.positive j).le]
    simp only [ofReal_inv]
    field_simp
    exact sq.symm
  refine le_trans ?_ (hf.weights c (d := fun i => Real.log (d i))
    (fun i hi j hj => Real.log_le_log (hd j) (t i hi j hj)))
  apply sum_le_sum
  intro j _
  have e (i) : normSq (F i j) * G.ev j = normSq (M i j) * d i := by
    unfold F B L
    rw [Matrix.mul_diagonal,diagonal_mul,map_mul,map_mul,ofReal_inv,Complex.normSq_inv,normSq_ofReal,
      normSq_ofReal,Real.mul_self_sqrt (hd i).le,Real.mul_self_sqrt (G.positive j).le]
    have := (G.positive j).ne'
    field_simp
  have q : ∑ i, normSq (F i j) * Real.log (G.ev j) ≤
      ∑ i, (normSq (F i j) * Real.log (d i) + normSq (M i j) - normSq (F i j)) := by
    apply sum_le_sum
    intro i _
    apply le_of_mul_le_mul_left _ (hd i)
    linarith only [e i, mul_le_mul_of_nonneg_left (tangent (hd i) (G.positive j))
      (normSq_nonneg (F i j))]
  have f : ∑ i, normSq (F i j) = 1 := hf.mass_eq j
  have m : ∑ i, normSq (M i j) = 1 := hm.mass_eq j
  rwa [← sum_mul,sum_sub_distrib,sum_add_distrib,f,m,one_mul,add_sub_cancel_right] at q

theorem volume {X : Matrix n m ℂ} {E : Sq n} (he : Iso Eᴴ)
    (d : n → ℝ) (hd : ∀ i, 0 < d i) {I : Finset n} (c : I.card = k) (t : Top d I)
    (eq : X * Xᴴ = E * diagonal (fun i => (d i : ℂ)) * Eᴴ) :
    Bound k X (Real.exp ((∑ i ∈ I, Real.log (d i))/2)) := by
  rw [← conjTranspose_conjTranspose X]
  apply Bound.adj
  intro V U hv hu
  rw [Matrix.mul_assoc]
  let R := Xᴴ * U
  by_cases z : (Vᴴ * R).det = 0
  · change ‖(Vᴴ * R).det‖ ≤ _
    rw [z,norm_zero]
    exact (Real.exp_pos _).le
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr z))
  have hr : Function.Injective R.mulVec := by
    intro x y e
    apply inj
    rw [← mulVec_mulVec,e,mulVec_mulVec]
  let G : PD (Fin k) := ⟨_,PosDef.conjTranspose_mul_self R hr⟩
  have b := compression he d hd hu c t G (by
    rw [← eq]
    change _ = (Xᴴ * U)ᴴ * (Xᴴ * U)
    simp [Matrix.mul_assoc])
  obtain ⟨F,S,f,_,e⟩ := polar R hr
  have l : G.val = Sᴴ * S := by
    change Rᴴ * R = _
    rw [← e,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,f,Matrix.one_mul]
  have q := Real.exp_le_exp.mpr b
  rw [← G.det,l,det_mul,det_conjTranspose,norm_mul,norm_star] at q
  change ‖(Vᴴ * R).det‖ ≤ _
  rw [← e,← Matrix.mul_assoc,det_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (det_iso hv f)).trans ?_
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq,sq,← Real.exp_add,add_halves]
  exact q

theorem Bound.one : Bound k (1 : Sq n) 1 := by
  intro U V u v
  rw [Matrix.mul_one]
  exact det_iso u v

theorem Iso.bound {X : Sq n} (h : Iso X) : Bound k X 1 := by
  simpa using (Bound.one (n := n) (k := k)).right h
end FH
