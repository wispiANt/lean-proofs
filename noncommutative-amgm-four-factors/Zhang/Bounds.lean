module

public import Zhang.Numerals
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder
namespace Zhang
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped AMGMNumerals in
def k : ℝ := 4/27
open scoped AMGMNumerals in
def p : ℝ := 43/54
open scoped AMGMNumerals in
def c : ℝ := 1849/11664
def f (t : ℝ) := t^3*(1-t)+k*t
structure Root (r : ℝ) : Prop where
  lo : 4/5 < r
  hi : r < 1
  eq : 4*r^3-3*r^2 = k

theorem root_exists : ∃! r, Root r := by
  let g (t : ℝ) := 4*t^3-3*t^2
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (f := g) (a := 4/5) (b := 1)
    (by norm_num) (by unfold g; fun_prop) (show k ∈ Set.Icc _ _ by constructor <;> norm_num [g,k])
  have l : 4/5 < r := hr.1.lt_of_ne (by intro h; rw [← h] at e; norm_num [g,k] at e)
  refine ⟨r, ⟨l,hr.2.lt_of_ne (by intro h; rw [h] at e; norm_num [g,k] at e),e⟩, ?_⟩
  intro t ht
  have H : (t-r)*(t*(4*t-3)+r*(4*r-3)+4*t*r) = 0 := by
    unfold g at e
    linear_combination ht.eq - e
  have h1 := ht.lo
  have h2 : 0 < 4*t-3 := by linarith
  have h3 : 0 < 4*r-3 := by linarith
  have : 0 < t := by linarith
  have : 0 < r := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (by exact ne_of_gt (by positivity)))

variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
abbrev Mat (n K : Type*) := Matrix n n K
variable {P E Q F M N : Mat n K} {x : n → K} {r : ℝ}

def block (A B C D : Mat n K) := A*(B*C+C*B)*D+D*(B*C+C*B)*A
def word (P E Q F : Mat n K) := P*(Q*Q-F*F)*P-E*(Q*Q-F*F)*E

structure Data (P E Q F : Mat n K) : Prop where
  pp : 0 ≤ P
  qq : 0 ≤ Q
  pe : 0 ≤ P+E
  me : 0 ≤ P-E
  qf : 0 ≤ Q+F
  mf : 0 ≤ Q-F
  slack : 0 ≤ 1-P-Q

/-- A PSD certificate with the implications of vanishing on a test vector. -/
structure Cert (M : Mat n K) (C : (n → K) → Prop) : Prop where
  pos : 0 ≤ M
  kill : ∀ x, M *ᵥ x = 0 → C x

variable {C D : (n → K) → Prop}
lemma cert (h : 0 ≤ M) : Cert M (fun v => M *ᵥ v = 0) := ⟨h, fun _ => id⟩

lemma Cert.keep (h : Cert M C) : Cert M (fun v => M *ᵥ v = 0 ∧ C v) :=
  ⟨h.pos,fun v hv => ⟨hv,h.kill v hv⟩⟩

lemma Cert.add (h : Cert M C) (g : Cert N D) :
    Cert (M+N) (fun v => C v ∧ D v) := by
  refine ⟨add_nonneg h.pos g.pos, fun v hv => ?_⟩
  have e := (add_nonneg h.pos g.pos).posSemidef.dotProduct_mulVec_zero_iff |>.mpr hv
  rw [add_mulVec, dotProduct_add, add_eq_zero_iff_of_nonneg
    (h.pos.posSemidef.dotProduct_mulVec_nonneg v) (g.pos.posSemidef.dotProduct_mulVec_nonneg v),
    h.pos.posSemidef.dotProduct_mulVec_zero_iff, g.pos.posSemidef.dotProduct_mulVec_zero_iff] at e
  exact ⟨h.kill v e.1,g.kill v e.2⟩

lemma Cert.scale (h : Cert M C) {a : ℝ} (ha : 0 < a) : Cert (a • M) C := by
  refine ⟨(h.pos.posSemidef.smul ha.le).nonneg, fun v hv => h.kill v ?_⟩
  rw [smul_mulVec, smul_eq_zero] at hv
  exact hv.resolve_left ha.ne'

lemma Cert.sand (h : Cert M C) (X : Mat n K) :
    Cert (Xᴴ*M*X) (fun v => C (X *ᵥ v)) := by
  refine ⟨(h.pos.posSemidef.conjTranspose_mul_mul_same X).nonneg, fun v hv => h.kill _ ?_⟩
  apply h.pos.posSemidef.dotProduct_mulVec_zero_iff.mp
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hv,
    dotProduct_zero]

lemma Cert.change (h : Cert M C) (e : M = N) (a : ∀ v, C v → D v) : Cert N D :=
  e ▸ (⟨h.pos, fun v hv => a v (h.kill v hv)⟩ : Cert M D)

lemma herm (h : 0 ≤ M) : Mᴴ = M := h.posSemidef.isHermitian
lemma Data.e (d : Data P E Q F) : Eᴴ = E := by
  have h := herm d.pe
  rw [conjTranspose_add,herm d.pp] at h
  exact add_left_cancel h
lemma Data.j (d : Data P E Q F) : Fᴴ = F := by
  have h := herm d.qf
  rw [conjTranspose_add,herm d.qq] at h
  exact add_left_cancel h

lemma square {X : Mat n K} (h : Xᴴ = X) :
    Cert (X*X) (fun v => X *ᵥ v = 0) := by
  simpa only [h,mul_one,one_mulVec] using (cert (show (0 : Mat n K) ≤ 1 from
    PosSemidef.one.nonneg)).sand X

lemma Data.u (d : Data P E Q F) : 0 ≤ 1-Q := by
  have h := add_nonneg d.slack d.pp
  rwa [sub_right_comm (1 : Mat n K) P Q,sub_add_cancel] at h

set_option maxHeartbeats 4000000

lemma Data.fCert (d : Data P E Q F) :
    Cert (Q-F*F) (fun v => Q *ᵥ (F *ᵥ v) = F *ᵥ v) := by
  refine (((cert d.u).sand F).add ((((cert d.qf).sand (1-F)).add
    ((cert d.mf).sand (1+F))).scale (show (0:ℝ)<1/2 by norm_num))).change ?_ ?_
  · simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_one,d.j,
      mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,mul_assoc]
    module
  · intro v h
    exact (sub_eq_zero.mp (by simpa only [sub_mulVec,one_mulVec] using h.1)).symm

def m (Q : Mat n K) := Q-Q*Q

lemma Data.mpos (d : Data P E Q F) : 0 ≤ m Q := by
  have h : Commute Q (1-Q) := by unfold Commute SemiconjBy; rw [mul_sub,sub_mul,one_mul,mul_one]
  simpa [m,mul_sub] using h.mul_nonneg d.qq d.u

lemma Data.deficit (d : Data P E Q F) {L : Mat n K} {q : ℝ}
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hc : Commute M L)
    (eq : M*(1-Q) = L*L*(1-L))
    (diff : L-(2/3:ℝ) • (1 : Mat n K) = Q-q • (1 : Mat n K) ∨
      L-(2/3:ℝ) • (1 : Mat n K) = -(Q-q • (1 : Mat n K))) :
    Cert (k • M-M*P*M) (fun v => (1-P-Q) *ᵥ (M *ᵥ v) = 0 ∧
      Q *ᵥ (M *ᵥ v) = q • (M *ᵥ v)) := by
  let W := L-(2/3:ℝ) • (1 : Mat n K)
  have wh : Wᴴ = W := by simp [W,herm hl]
  have wc : M*W = W*M := by
    simp only [W,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hc.eq]
  refine (((cert d.slack).sand M).add
    ((((cert hm).scale (show (0:ℝ)<1/3 by norm_num)).add
      (cert (hc.mul_nonneg hm hl))).sand W)).change ?_ ?_
  · rw [herm hm, wh]
    have H : W*((1/3:ℝ) • M+M*L)*W = k • M-M*(1-Q)*M := by
      rw [eq]
      have aux : W*((1/3:ℝ) • M+M*L)*W =
          (W*((1/3:ℝ) • (1 : Mat n K)+L)*W)*M := by
        simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,mul_assoc,
          wc,hc.eq]
      rw [aux]
      simp only [W,k,mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
        one_mul,mul_one,mul_assoc]
      module
    rw [H]
    simp only [mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
    module
  · rintro v ⟨a,b,_⟩
    rw [mulVec_mulVec,wc,← mulVec_mulVec] at b
    refine ⟨a,sub_eq_zero.mp ?_⟩
    change W = _ ∨ W = _ at diff
    rcases diff with e|e <;> simpa only [e,neg_mulVec,neg_eq_zero,sub_mulVec,smul_mulVec,
      one_mulVec] using b

structure Coupling (P E Q M : Mat n K) (q : ℝ) (v : n → K) : Prop where
  sl : (1-P-Q) *ᵥ (M *ᵥ (E *ᵥ v)) = 0
  eig : Q *ᵥ (M *ᵥ (E *ᵥ v)) = q • (M *ᵥ (E *ᵥ v))
  plus : (P+E) *ᵥ (k • v - M *ᵥ (E *ᵥ v)) = 0
  minus : (P-E) *ᵥ (k • v + M *ᵥ (E *ᵥ v)) = 0

lemma Data.couple (d : Data P E Q F) {q : ℝ} (hm : 0 ≤ M)
    (h : Cert (k • M-M*P*M) (fun v => (1-P-Q) *ᵥ (M *ᵥ v) = 0 ∧
      Q *ᵥ (M *ᵥ v) = q • (M *ᵥ v))) :
    Cert (k • P-E*M*E) (Coupling P E Q M q) := by
  refine (((h.sand E).add ((((cert d.pe).sand (k • (1 : Mat n K)-M*E)).add
    ((cert d.me).sand (k • (1 : Mat n K)+M*E))).scale (show (0:ℝ)<1/2 by norm_num))).scale
    (show (0:ℝ)<27/4 by norm_num)).change ?_ ?_
  · simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
      star_trivial,conjTranspose_mul,d.e,herm hm,k,mul_sub,sub_mul,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
    module
  · rintro v ⟨⟨a,b⟩,g,l⟩
    simp only [sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec] at g l
    exact ⟨a,b,by simpa only [add_mulVec] using g, by simpa only [sub_mulVec] using l⟩

lemma Data.first (d : Data P E Q F) :
    Cert (k • P-E*(Q*Q)*E) (Coupling P E Q (Q*Q) (2/3)) := by
  have h := (square (herm d.qq)).pos
  exact d.couple h (d.deficit (L := Q) h d.qq (by unfold Commute SemiconjBy; rw [mul_assoc])
    rfl (.inl rfl))

lemma Data.second (d : Data P E Q F) :
    Cert (k • P-E*m Q*E) (Coupling P E Q (m Q) (1/3)) := by
  apply d.couple d.mpos
  apply d.deficit d.mpos d.u
  · unfold Commute SemiconjBy m
    simp only [mul_sub,sub_mul,one_mul,mul_one,mul_assoc]
  · simp only [m,mul_sub,sub_mul,one_mul,mul_one,mul_assoc]
    module
  · right; module

def Z (P Q : Mat n K) := P+(2:ℝ) • (Q*P)

lemma Data.zCert (d : Data P E Q F) :
    Cert ((1/4:ℝ) • (P-P*P)-P*(Q*Q)*P) (fun v =>
      P *ᵥ ((1-Z P Q) *ᵥ v) = 0 ∧ Q *ᵥ (((2:ℝ) • P-Z P Q) *ᵥ v) = 0) := by
  refine (((((cert d.pp).sand (1-Z P Q)).add ((cert d.qq).sand ((2:ℝ) • P-Z P Q))).add
    ((cert d.slack).sand (Z P Q))).scale (show (0:ℝ)<1/4 by norm_num)).change ?_ (fun _ h => h.1)
  simp only [Z,conjTranspose_sub,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    star_trivial,conjTranspose_mul,herm d.pp,herm d.qq,mul_sub,sub_mul,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  module

lemma Data.poly (d : Data P E Q F) (hr : Root r) :
    Cert (f r • (1 : Mat n K) - k • P - P*m Q*P)
      (fun v => P *ᵥ v = r • v ∧ Q *ᵥ (P *ᵥ v) = (1-r) • (P *ᵥ v)) := by
  have a : 0 < 2*r-1 := by linarith [hr.lo]
  have b : 0 < r*(3*r-2) := mul_pos (by linarith [hr.lo]) (by linarith [hr.lo])
  have i := cert (show (0 : Mat n K) ≤ 1 from PosSemidef.one.nonneg)
  let X := P-r • (1 : Mat n K)
  let Y := Q-(1-r) • (1 : Mat n K)
  have hy : Yᴴ = Y := by simp [Y,herm d.qq]
  refine (((((cert d.pp).scale a).add (i.scale b)).sand X).add
    (((square hy).add ((cert d.slack).scale a)).sand P)).change ?_ ?_
  · have e : (4*r^3-3*r^2-k) • X = 0 := by rw [hr.eq,sub_self,zero_smul]
    rw [← add_zero (_ + _),← e]
    simp only [X,Y,m,f,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,star_trivial,
      herm d.pp,mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,
      one_mul,mul_assoc]
    module
  · rintro v ⟨⟨_,h⟩,g,_⟩
    simp only [X,Y,one_mulVec,sub_mulVec,smul_mulVec,sub_eq_zero] at h g
    exact ⟨h,g⟩

theorem Data.lower (d : Data P E Q F) (hr : Root r) :
    Cert (f r • (1 : Mat n K) + word P E Q F) (fun v =>
      (P *ᵥ v = r • v ∧ Q *ᵥ (P *ᵥ v) = (1-r) • (P *ᵥ v)) ∧
      Coupling P E Q (Q*Q) (2/3) v ∧
      Q *ᵥ (F *ᵥ (P *ᵥ v)) = F *ᵥ (P *ᵥ v) ∧
      (Q-F*F) *ᵥ (P *ᵥ v) = 0 ∧ F *ᵥ (E *ᵥ v) = 0) := by
  refine ((d.poly hr).add (d.first.add ((d.fCert.keep.sand P).add
    ((square d.j).sand E)))).change ?_ ?_
  · simp only [word,m,herm d.pp,d.e,mul_sub,sub_mul]
    module
  · exact fun _ ⟨a,b,⟨g,h⟩,j⟩ => ⟨a,b,h,g,j⟩

theorem Data.upper (d : Data P E Q F) :
    Cert (c • (1 : Mat n K) - word P E Q F) (fun v =>
      P *ᵥ v = p • v ∧ Coupling P E Q (m Q) (1/3) v ∧
      (P *ᵥ ((1-Z P Q) *ᵥ v) = 0 ∧ Q *ᵥ (((2:ℝ) • P-Z P Q) *ᵥ v) = 0) ∧
      F *ᵥ (P *ᵥ v) = 0 ∧ (Q-F*F) *ᵥ (E *ᵥ v) = 0 ∧
      Q *ᵥ (F *ᵥ (E *ᵥ v)) = F *ᵥ (E *ᵥ v)) := by
  have s := square (show (P-p • (1 : Mat n K))ᴴ = P-p • (1 : Mat n K) by simp [herm d.pp])
  refine ((s.scale (show (0:ℝ)<1/4 by norm_num)).add (d.second.add (d.zCert.add
    (((square d.j).sand P).add (d.fCert.keep.sand E))))).change ?_ ?_
  · simp only [word,m,herm d.pp,d.e,k,c,p,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
      one_mul,mul_one]
    module
  · exact fun _ h => ⟨by simpa only [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] using h.1,h.2⟩

lemma expansion (A B C D : Mat n K) :
    word (A+D) (A-D) (B+C) (B-C) = (4:ℝ) • block A B C D := by
  simp only [word,block,mul_sub,sub_mul,mul_add,add_mul]
  module

lemma inputs {A B C D : Mat n K} (a : 0 ≤ A) (b : 0 ≤ B) (g : 0 ≤ C) (h : 0 ≤ D)
    (s : A+B+C+D ≤ 1) : Data (A+D) (A-D) (B+C) (B-C) := by
  refine ⟨add_nonneg a h,add_nonneg b g,?_,?_,?_,?_,?_⟩
  · convert add_nonneg a a using 1; abel
  · convert add_nonneg h h using 1; abel
  · convert add_nonneg b b using 1; abel
  · convert add_nonneg g g using 1; abel
  · convert sub_nonneg.mpr s using 1; abel

theorem sharp_bounds {A B C D : Mat n K} (hr : Root r)
    (a : 0 ≤ A) (b : 0 ≤ B) (g : 0 ≤ C) (h : 0 ≤ D) (s : A+B+C+D ≤ 1) :
    -(f r • (1 : Mat n K)) ≤ (4:ℝ) • block A B C D ∧
    (4:ℝ) • block A B C D ≤ c • (1 : Mat n K) := by
  have d := inputs a b g h s
  rw [← expansion,neg_le_iff_add_nonneg,add_comm (word _ _ _ _)]
  exact ⟨(d.lower hr).pos,sub_nonneg.mp d.upper.pos⟩

end
end Zhang
