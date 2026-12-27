module
public import UI3.Recover
public import UI3.Cutoff

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 2200000
variable {n k : ℕ} {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable [RCLike K] {A : Fin n → Mat d K} {P Q : Mat d K}

def T₃ (A : Fin n → Mat d K) := (Cubic.coeff n)⁻¹ • F₃ A

lemma rate₃_pos (hn : 3 ≤ n) : 0 < Cubic.coeff n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (mul_pos (by linarith) (by linarith)) (pow_pos (by linarith) _)

lemma th₃ (ha : ∀ i, 0 ≤ A i) : (T₃ A).IsHermitian := by
  change _ᴴ = _
  rw [T₃,conjTranspose_smul,star_trivial,herm₃ ha]

lemma scaled (hn : 3 ≤ n) (A : Fin n → Mat d K) (P : Mat d K) :
    2*(n:ℝ)^2 * tr (P*F₃ A) =
    2*((n:ℝ)-1)*(n-2) * tr (P*T₃ A) := by
  rw [T₃,Matrix.mul_smul,tr_smul]
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ)-1 ≠ 0 := by linarith
  have b : (n:ℝ)-2 ≠ 0 := by linarith
  unfold Cubic.coeff
  field_simp

def TraceBound (m : Type*) [Fintype m] [DecidableEq m] (n : ℕ) :=
  ∀ {t : ℝ}, 0 ≤ t → ∀ s : Fin n → Slot m ℂ t,
    0 ≤ total (fun a b c => (s a).gap (s b) (s c)) ∧
    (total (fun a b c => (s a).gap (s b) (s c)) = 0 →
      ∀ a b c, distinct a b c → (s a).v = 0 ∧ (s b).X * (s a).u = 0)

lemma signedC (tb : TraceBound (Fin n × d) n) (hn : 3 ≤ n)
    {A : Fin n → Mat d ℂ} (ha : ∀ i, 0 ≤ A i)
    {P Q : Mat d ℂ} (p : Proj P) (q : Proj Q) (o : P*Q = 0)
    (et : tr (P+Q) = k) (hk : k ≤ Fintype.card d) (kp : 0 < k)
    (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) (e : S A = spec U x) :
    tr ((P-Q)*T₃ A) ≤ fan (fun i => x i^3) k ∧
    (tr ((P-Q)*T₃ A) = fan (fun i => x i^3) k →
      S A*Q = 0 ∧ ∀ i, A i * P = avg n • (S A * P)) := by
  obtain ⟨w⟩ := phases (by omega : n ≠ 0)
  obtain ⟨t,c,ht,b⟩ := cutoff_spec U x hx (p.join q o) et hk kp
  choose s sx su sv sb using fun a =>
    build_slot (w.column a A) ((w.diag a ha).trans e) ht c p q o
  have y (a) : (s a).X = w.big a A := sx a
  obtain ⟨nn,z⟩ := tb ht s
  let r := 2*((n:ℝ)-1)*(n-2)
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have rp : 0 < r := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have np : (0:ℝ) < n := by linarith
  have l : total (fun a b c => (s a).gap (s b) (s c)) ≤
      (n:ℝ) * (r * (fan (fun i => x i^3) k - tr ((P-Q)*T₃ A))) := by
    have card (v : ℝ) : (n:ℝ)*v = ∑ _ : Fin n, v := by simp
    rw [total_gap,card]
    refine sum_le_sum fun a _ => ?_
    rw [w.score_sum ha s y su sv,scaled hn, mul_sub r]
    exact sub_le_sub (mul_le_mul_of_nonneg_left ((sb a).trans b) rp.le) le_rfl
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right (nn.trans l) np) rp),fun eq => ?_⟩
  rw [eq,sub_self,mul_zero,mul_zero] at l
  apply w.recover hn ha q p
  intro a j k d
  rw [← sv,← y,← su]
  exact z (le_antisymm l nn) a j k d
