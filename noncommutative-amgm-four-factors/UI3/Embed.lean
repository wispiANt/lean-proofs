module
public import UI3.Signed

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1800000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P Q : Mat d K}

def emb : K →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intros; apply Complex.ext <;> simp
  map_mul' := by intros; apply Complex.ext <;> simp [RCLike.mul_re,RCLike.mul_im]

def cm : Mat d K →+* Mat d ℂ := emb.mapMatrix
lemma entry (M : Mat d K) (i j) : cm M i j = emb (M i j) := rfl
lemma cm_inj : Function.Injective (cm : Mat d K → Mat d ℂ) := by
  intro X Y e
  ext i j
  exact emb.injective (show emb (X i j) = emb (Y i j) from congrArg (fun M => M i j) e)
lemma cm_adj (M : Mat d K) : cm Mᴴ = (cm M)ᴴ := by
  ext i j; apply Complex.ext <;> simp [entry,emb]
lemma cm_scale (r : ℝ) (M : Mat d K) : cm (r • M) = r • cm M := by
  ext i j; apply Complex.ext <;> simp [entry,emb,RCLike.smul_re,RCLike.smul_im]
lemma cm_tr (M : Mat d K) : tr (cm M) = tr M := by
  simp [tr,trace,entry,emb]
lemma cm_pos (h : 0 ≤ P) : 0 ≤ cm P := by
  have e : (CFC.sqrt P)ᴴ * CFC.sqrt P = P := by
    rw [herm (CFC.sqrt_nonneg P),CFC.sqrt_mul_sqrt_self _ h]
  rw [← e,map_mul,cm_adj]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

def cmU (U : unitaryGroup d K) : unitaryGroup d ℂ :=
  ⟨cm U.val,by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,← cm_adj,← map_mul,
      show U.val * U.valᴴ = 1 from U.property.2,map_one]⟩
lemma cm_spec (U : unitaryGroup d K) (x : d → ℝ) :
    cm (spec U x) = spec (cmU U) x := by
  have e : cm (diagR x : Mat d K) = diagR x := by
    ext i j
    by_cases h : i = j
    · subst j; apply Complex.ext <;> simp [entry,diagR,emb]
    · simp [entry,diagR,diagonal_apply_ne _ h]
  rw [spec,map_mul,map_mul,cm_adj,e]
  rfl
lemma cm_proj (p : Proj P) : Proj (cm P) :=
  ⟨by rw [← cm_adj,p.adj],by rw [← map_mul,p.sq]⟩

lemma cm_T (A : Fin n → Mat d K) : T₃ (fun i => cm (A i)) = cm (T₃ A) := by
  simp only [T₃,cm_scale,expand,S,map_sum,map_add,map_sub,map_mul]

lemma signed (tb : TraceBound (Fin n × d) n) (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr (P+Q) = k)
    (hk : k ≤ Fintype.card d) (kp : 0 < k) :
    tr ((P-Q)*T₃ A) ≤ ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    (tr ((P-Q)*T₃ A) = ky (cube_pos (Spos ha)).posSemidef.isHermitian k →
      S A*Q = 0 ∧ ∀ i, A i * P = avg n • (S A * P)) := by
  let h := (Spos ha).posSemidef
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have e : S A = spec U x := spectral _
  have f : S A ^ 3 = (1:ℝ) • spec U (fun i => x i^3) := by
    rw [e,one_smul]
    simp only [pow_succ,pow_zero,one_mul,spec_mul]
  have b := spec_fan U (f := fun i => x i^3) (fun i => pow_nonneg (h.eigenvalues_nonneg i) 3)
    1 zero_le_one f (cube_pos (Spos ha)) hk
  have y : S (fun i => cm (A i)) = cm (S A) := by simp [S]
  have a := signedC tb hn (fun i => cm_pos (ha i)) (cm_proj p) (cm_proj q)
    (by rw [← map_mul,o,map_zero]) (by rw [← map_add,cm_tr,et]) hk kp
    (cmU U) x h.eigenvalues_nonneg (by rw [y,e,cm_spec])
  rw [cm_T,← map_sub,← map_mul,cm_tr,y] at a
  rw [b,one_mul]
  refine ⟨a.1,fun eq => ⟨cm_inj ?_, fun i => cm_inj ?_⟩⟩
  · rw [map_mul,(a.2 eq).1,map_zero]
  · rw [map_mul,(a.2 eq).2,cm_scale,map_mul]
