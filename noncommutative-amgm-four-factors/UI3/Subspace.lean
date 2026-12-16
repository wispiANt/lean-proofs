module
public import UI3.Common

/-! An explicit spectral characterization of the variational witness. -/
@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1800000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P : Mat d K}

/-- Zero weighted mass is equivalent to annihilating the entire spectral support. -/
lemma support_zero (p : Proj P) (U : unitaryGroup d K) (y : d → ℝ) (nn : ∀ i, 0 ≤ y i) :
    tr (P * spec U y) = 0 ↔
      P * spec U (fun i => if 0 < y i then 1 else 0) = 0 := by
  let f : d → ℝ := fun i => if 0 < y i then 1 else 0
  let R := spec U f
  have r : Proj R := by
    refine ⟨spec_adj ..,?_⟩
    unfold R
    rw [spec_mul]
    congr 1
    funext i
    unfold f
    split <;> simp
  constructor
  · intro z
    rw [tr_test] at z
    have b := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
      (RCLike.nonneg_iff.mp ((p.pos.posSemidef.conjTranspose_mul_mul_same U.val).diag_nonneg
        (i := i))).1 (nn i))).mp z
    change P * R = 0
    apply gram_zero
    rw [conjTranspose_mul,r.adj,p.adj,← Matrix.mul_assoc,Matrix.mul_assoc R P P,p.sq,
      cyc,← Matrix.mul_assoc,r.sq,cyc]
    unfold R
    rw [tr_test]
    apply sum_eq_zero
    intro i _
    unfold f
    split
    · rename_i hi
      rw [(mul_eq_zero.mp (b i (mem_univ i))).resolve_right hi.ne',zero_mul]
    · exact mul_zero _
  · intro e
    have j : R * spec U y = spec U y := by
      unfold R
      rw [spec_mul]
      congr 1
      funext i
      unfold f
      split
      · exact one_mul _
      · rename_i h; simp [le_antisymm (le_of_not_gt h) (nn i)]
    rw [← j,← Matrix.mul_assoc,show P*R = 0 from e,Matrix.zero_mul]
    simp [tr]

lemma threshold (p : Proj P) (U : unitaryGroup d K) (y : d → ℝ) (u : ℝ) :
    tr (P * spec U y) ≤ u * tr P + ∑ i, high u (y i) ∧
    (tr (P * spec U y) = u * tr P + ∑ i, high u (y i) ↔
      P * spec U (fun i => if y i < u then 1 else 0) = 0 ∧
      (1-P) * spec U (fun i => if u < y i then 1 else 0) = 0) := by
  let h := fun i => high u (y i)
  let l := fun i => low u (y i)
  have e : spec U y = u • (1 : Mat d K) - spec U l + spec U h := by
    rw [← spec_const U,← sub_eq_iff_eq_add,spec_sub,spec_sub]
    congr 1
    funext i
    unfold h l high low
    grind
  have a := tr_prod p.pos (spec_pos U (f := l) (fun i => le_max_right ..))
  have b := tr_prod p.compl.pos (spec_pos U (f := h) (fun i => le_max_right ..))
  have c : u * tr P + (∑ i, high u (y i)) - tr (P * spec U y) =
      tr (P * spec U l) + tr ((1-P) * spec U h) := by
    rw [e,mul_add,mul_sub,Matrix.mul_smul,Matrix.mul_one,tr_add,tr_sub,tr_smul,
      sub_mul,Matrix.one_mul,tr_sub,tr_spec]
    unfold h
    ring
  refine ⟨sub_nonneg.mp (c.symm ▸ add_nonneg a b),?_⟩
  rw [eq_comm,← sub_eq_zero,c,add_eq_zero_iff_of_nonneg a b,
    support_zero p U l (fun i => le_max_right ..),
    support_zero p.compl U h (fun i => le_max_right ..)]
  simp [l,h,high,low]

/-- The projection contains all eigendirections above the cutoff and
annihilates those below it. Its action on the tied eigenspace is free. -/
def SpectralCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  let h := (Spos ha).posSemidef.isHermitian
  ∃ (P : Mat d K) (t : ℝ), Proj P ∧ tr P = k ∧ 0 ≤ t ∧
    P * spec h.eigenvectorUnitary (fun i => if h.eigenvalues i < t then 1 else 0) = 0 ∧
    (1-P) * spec h.eigenvectorUnitary (fun i => if t < h.eigenvalues i then 1 else 0) = 0 ∧
    ∀ i, A i * P = avg n • (S A * P)

theorem spectral_iff (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) (kp : 0 < k) :
    TopCommon₃ ha k ↔ SpectralCommon ha k := by
  let h := (Spos ha).posSemidef
  let x := h.isHermitian.eigenvalues
  let y := fun i => x i^3
  let U := h.isHermitian.eigenvectorUnitary
  have e : S A ^ 3 = spec U y := by
    rw [show S A = spec U x from spectral _]
    simp only [y,pow_succ,pow_zero,one_mul,spec_mul]
  have b := spec_fan U (f := y) (fun i => pow_nonneg (h.eigenvalues_nonneg i) 3)
    1 zero_le_one (e.trans (one_smul ℝ _).symm) (cube_pos (Spos ha)) hk
  rw [one_mul] at b
  have aux (P : Mat d K) (p : Proj P) (pt : tr P = k) (t : ℝ) :
      tr (P * S A^3) = t^3 * k + (∑ j, high (t^3) (y j)) ↔
      P * spec U (fun j => if x j < t then 1 else 0) = 0 ∧
      (1-P) * spec U (fun j => if t < x j then 1 else 0) = 0 := by
    have mono : StrictMono (fun a : ℝ => a^3) := Odd.strictMono_pow (by decide)
    have r (a b : ℝ) : a^3 < b^3 ↔ a < b := mono.lt_iff_lt
    rw [e]
    have f (a b : ℝ) : (if a^3 < b^3 then (1:ℝ) else 0) = (if a < b then 1 else 0) := by
      exact if_congr (r a b) rfl rfl
    have j : (fun i => if y i < t^3 then (1:ℝ) else 0) =
        fun i => if x i < t then 1 else 0 := funext fun i => f (x i) t
    have l : (fun i => if t^3 < y i then (1:ℝ) else 0) =
        fun i => if t < x i then 1 else 0 := funext fun i => f t (x i)
    rw [← j,← l,← pt]
    exact (threshold p U y (t^3)).2
  constructor
  · rintro ⟨P,p,pt,z,g⟩
    let I := tops y hk
    have sz : I.card = k := size y hk
    obtain ⟨i,hi,lo⟩ := exists_min_image I y (card_pos.mp (sz.symm ▸ kp))
    have r : ∑ j, high (y i) (y j) = (∑ j ∈ I, y j) - k*y i := by
      unfold high
      rw [← sum_subset (subset_univ I) (fun j _ hj => max_eq_right
        (sub_nonpos.mpr (best y hk i hi j hj)))]
      rw [sum_congr rfl (fun j hj => max_eq_left (sub_nonneg.mpr (lo j hj))),
        sum_sub_distrib,sum_const,sz,nsmul_eq_mul]
    have a := (aux P p pt (x i)).mp (by
      rw [z,b,fan_eq _ hk]
      change (∑ j ∈ I, y j) = y i * k + ∑ j, high (y i) (y j)
      rw [r]; ring)
    exact ⟨P,x i,p,pt,h.eigenvalues_nonneg i,a.1,a.2,g⟩
  · rintro ⟨P,t,p,pt,_,l,r,g⟩
    refine ⟨P,p,pt,le_antisymm (ky_bound (cube_pos (Spos ha)).posSemidef.isHermitian
      hk p.pos p.le pt.le) ?_,g⟩
    obtain ⟨Q,q,qt,w⟩ := positive_attain (cube_pos (Spos ha)) hk
    rw [← w,(aux P p pt t).mpr ⟨l,r⟩,e,← qt]
    exact (threshold q U y (t^3)).1
