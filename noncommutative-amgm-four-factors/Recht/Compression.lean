module

public import Recht.Basic
public import Recht.Kernel

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

/-- Jensen's inequality for the subunital row, by completing squares. -/
lemma variance (ha : ∀ j, 0 ≤ A j) (hs : S A ≤ 1) (Y : Fin n → Mat m K) :
    (∑ j, A j * Y j)ᴴ * (∑ j, A j * Y j) ≤ ∑ j, (Y j)ᴴ * A j * Y j := by
  let R := ∑ j, A j * Y j
  have h := add_nonneg (sum_nonneg (s := univ) fun j _ =>
    ((cert (ha j)).sand (Y j - R)).pos) (((cert (sub_nonneg.mpr hs)).sand R).pos)
  apply sub_nonneg.mp
  convert h using 1
  have hr : (∑ j, (Y j)ᴴ * A j) = Rᴴ := by
    simp only [R,conjTranspose_sum,conjTranspose_mul,herm (ha _)]
  simp only [conjTranspose_sub,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,
    mul_assoc,← mul_sum,hr,mul_one,S]
  dsimp [R]
  simp only [conjTranspose_sum,conjTranspose_mul,herm (ha _),sum_mul,mul_sum,mul_assoc]
  abel_nf
  rw [sum_comm (f := fun x y => (Y y)ᴴ * (A y * (A x * Y x)))]

abbrev Kernel (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
variable (A) (Y : Fin n → Mat m K)

def compress (w : Kernel n) :=
  ∑ j, ∑ i ∈ rest j, ∑ k, ∑ l ∈ rest k,
    w j i k l • ((Y i)ᴴ * A j * A k * Y l)

def diagBlock (w : Kernel n) :=
  ∑ j, ∑ i ∈ rest j, ∑ l ∈ rest j, w j i j l • ((Y i)ᴴ * A j * Y l)

structure Valid (w : Kernel n) : Prop where
  pos : 0 ≤ compress A Y w
  le : compress A Y w ≤ diagBlock A Y w

variable {A Y}
omit [DecidableEq m] in
lemma Valid.congr {w v : Kernel n} (h : Valid A Y w)
    (he : ∀ j i k l, i ≠ j → l ≠ k → w j i k l = v j i k l) : Valid A Y v := by
  have h1 : compress A Y w = compress A Y v := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi =>
      sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
    rw [he _ _ _ _ (mem_erase.mp hi).1 (mem_erase.mp hl).1]
  have h2 : diagBlock A Y w = diagBlock A Y v := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi =>
      sum_congr rfl fun l hl => ?_
    rw [he _ _ _ _ (mem_erase.mp hi).1 (mem_erase.mp hl).1]
  exact ⟨h1 ▸ h.pos,by rw [← h1,← h2]; exact h.le⟩

omit [DecidableEq m] in
lemma Valid.add {w v : Kernel n} (h : Valid A Y w) (g : Valid A Y v) :
    Valid A Y (fun j i k l => w j i k l + v j i k l) := by
  constructor
  · simpa only [compress,add_smul,sum_add_distrib] using add_nonneg h.pos g.pos
  · simpa only [compress,diagBlock,add_smul,sum_add_distrib] using add_le_add h.le g.le

lemma Valid.scale {w : Kernel n} (h : Valid A Y w) {r : ℝ} (hr : 0 ≤ r) :
    Valid A Y (fun j i k l => r * w j i k l) := by
  constructor
  · simpa only [compress,smul_sum,smul_smul] using scalePos hr h.pos
  · apply sub_nonneg.mp
    simpa only [compress,diagBlock,smul_sub,smul_sum,smul_smul] using
      scalePos hr (sub_nonneg.mpr h.le)

omit [DecidableEq m] in
lemma validSum {ι : Type*} (s : Finset ι) (w : ι → Kernel n) (h : ∀ a, Valid A Y (w a)) :
    Valid A Y (fun j i k l => ∑ a ∈ s, w a j i k l) := by
  classical
  induction s using Finset.induction_on with
  | empty => constructor <;> simp [compress,diagBlock]
  | @insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

/-- A rank-one pair kernel reduces to variance for the weighted row sums. -/
lemma rankOne (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) (Y : Fin n → Mat m K)
    (f : Fin n → Fin n → ℝ) :
    Valid A Y (fun j i k l => f j i * f k l) := by
  let Z := fun j => ∑ i ∈ rest j, f j i • Y i
  let R := ∑ j, A j * Z j
  have he : compress A Y (fun j i k l => f j i * f k l) = Rᴴ * R := by
    simp only [R,Z,compress,conjTranspose_sum,conjTranspose_mul,conjTranspose_smul,
      star_trivial,herm (ha _),sum_mul]
    simp only [mul_sum,sum_mul,smul_mul_assoc,mul_smul_comm,
      smul_sum,smul_smul,mul_assoc,mul_comm (f _ _) (f _ _)]
  have hd : diagBlock A Y (fun j i k l => f j i * f k l) = ∑ j, (Z j)ᴴ * A j * Z j := by
    simp only [Z,diagBlock,conjTranspose_sum,conjTranspose_smul,star_trivial,sum_mul]
    simp only [mul_sum,smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul,mul_assoc,mul_comm (f _ _) (f _ _)]
  constructor
  · rw [he]
    simpa using ((cert (show (0 : Mat m K) ≤ 1 from PosSemidef.one.nonneg)).sand R).pos
  · rw [he,hd]; exact variance ha hs Z

lemma bpos (hn : 5 ≤ n) : 0 < b n := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

lemma validParts (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1)
    (Y : Fin n → Mat m K) : Valid A Y plus ∧ Valid A Y minus := by
  constructor
  · have c := (rankOne ha hs Y (fun _ _ => 1)).scale (remnant_pos hn)
    have r := validSum univ _ fun a => validSum (rest a) _ fun b =>
      rankOne ha hs Y (fun i j => feature i j a b)
    refine (c.add (r.scale (by norm_num : (0:ℝ) ≤ 1/2))).congr ?_
    intro j i k l hi hl
    rw [plus_gram hn hi.symm hl.symm,mul_one,mul_one]
  · have r := validSum univ _ fun a => rankOne ha hs Y (fun i j => u i j a - 2*t n)
    exact (r.scale (bpos hn).le).congr fun j i k l _ _ => (minus_gram hn j i k l).symm

def rowCost (A Y : Fin n → Mat m K) :=
  (∑ j, ∑ i ∈ rest j, (Y i)ᴴ * A j * Y i) +
    (1-4*t n) • ∑ j, (∑ i ∈ rest j, Y i)ᴴ * A j * (∑ i ∈ rest j, Y i)

/-- Both kernels agree on the diagonal blocks. Subtract their compressions
to bound the disjoint products in both orders. -/
lemma sandwich (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1)
    (Y : Fin n → Mat m K) :
    compress A Y sep ≤ b n • rowCost A Y ∧ -compress A Y sep ≤ b n • rowCost A Y := by
  obtain ⟨hp,hm⟩ := validParts hn ha hs Y
  have e : compress A Y plus = compress A Y sep + compress A Y minus := by
    simp only [compress,plus,add_smul,sum_add_distrib]
  have e' : diagBlock A Y plus = diagBlock A Y minus := by simp [diagBlock,plus,sep]
  have r : diagBlock A Y minus = b n • rowCost A Y := by
    unfold diagBlock rowCost
    rw [smul_add,smul_sum,smul_sum,smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_sum,sum_mul]
    simp only [mul_sum,smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hh (l) (hl : l ∈ rest j) := minus_diag (mem_erase.mp hi).1 (mem_erase.mp hl).1
    rw [sum_congr rfl (fun l hl => congrArg
      (fun z : ℝ => z • ((Y i)ᴴ * A j * Y l)) (hh l hl))]
    simp [mul_add,add_smul,sum_add_distrib,d,mul_ite,ite_smul,hi,← smul_smul]
  rw [← r]
  have g := hp.le
  rw [e,e'] at g
  have p := hp.pos
  rw [e] at p
  refine ⟨le_trans (le_add_of_nonneg_right hm.pos) g, le_trans ?_ hm.le⟩
  rw [neg_le_iff_add_nonneg,add_comm]
  exact p
