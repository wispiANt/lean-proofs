module

public import Zhang.Numerals
public import Recht.Compression

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable (A : Fin n → Mat m K)
def T := ∑ i, A i * A i
def U := ∑ i, A i * A i * A i
def V := ∑ i, A i * S A * A i
def F₂ := S A * S A - T A
open scoped AMGMNumerals in
def F₃ := S A * S A * S A - S A * T A - T A * S A - V A + (2:ℝ) • U A
def shift (c : ℝ) (i : Fin n) := A i - c • (1 : Mat m K)

abbrev both (j k : Fin n) := (rest j).erase k

omit [Fintype m] [DecidableEq m] in
lemma erase2 {j k : Fin n} (hk : k ∈ rest j) :
    ∑ i ∈ both j k, A i = S A - A j - A k := by
  rw [both,sum_erase_eq_sub hk,off_sum]; rfl

omit [DecidableEq m] in
lemma sum_two : ∑ j, ∑ k ∈ rest j, A j * A k = F₂ A := by
  simp only [off_sum,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,F₂,S,T]

omit [DecidableEq m] in
lemma sum_three :
    (∑ j, ∑ k ∈ rest j, (S A - A j - A k) * A j * A k) = F₃ A ∧
    (∑ j, ∑ k ∈ rest j, A j * A k * (S A - A j - A k)) = F₃ A := by
  have left : ∑ j, ∑ k, A k * A j * A k = V A := by
    rw [sum_comm]; simp only [V,S,← sum_mul,← mul_sum]
  have right : ∑ j, ∑ k, A j * A k * A j = V A := by
    simp only [V,S,← sum_mul,← mul_sum]
  constructor <;> simp only [off_sum,sub_mul,mul_sub,sum_sub_distrib,left,right] <;>
    simp only [← sum_mul,← mul_sum,F₃,S,T,U] <;> simp only [mul_assoc,← mul_sum,← sum_mul] <;> module

lemma pushIf {M : Type*} [AddCommMonoid M] {p : Prop} [Decidable p]
    (f : Fin n → M) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

lemma ifFour {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    (∑ j, ∑ k, ∑ i, ∑ l,
      if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then f j k i l else 0) =
    ∑ j, ∑ k ∈ rest j, ∑ i ∈ both j k, ∑ l ∈ (both j k).erase i, f j k i l := by
  have e {a : Fin n} {s : Finset (Fin n)} (g : Fin n → M) :
      (∑ i ∈ s.erase a, g i) = ∑ i ∈ s, if i ≠ a then g i else 0 := by
    rw [← sum_filter,filter_ne']
  simp only [both,rest,e,pushIf, sum_const_zero]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> grind

lemma shifted_eq (ha : ∀ j, 0 ≤ A j) (c : ℝ) :
    compress A (shift A c) sep =
    ∑ j, ∑ k ∈ rest j, ∑ i ∈ both j k, ∑ l ∈ (both j k).erase i,
      shift A c i * A j * A k * shift A c l := by
  rw [← ifFour]
  have e (a : Fin n) (g : Fin n → Mat m K) :
      (∑ i ∈ rest a, g i) = ∑ i, if i ≠ a then g i else 0 := by
    rw [← sum_filter,filter_ne']
  simp only [compress,e,pushIf,sum_const_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  have hh : (shift A c i)ᴴ = shift A c i := by simp [shift,herm (ha i)]
  rw [hh]
  unfold sep
  split_ifs <;> first | simp only [one_smul,zero_smul]; done | grind

lemma cardBoth (hn : 5 ≤ n) {j k : Fin n} (hk : k ∈ rest j) :
    ((both j k).card : ℝ) = n-2 := by
  rw [both,card_erase_of_mem hk,rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

lemma localShift (hn : 5 ≤ n) (c : ℝ) {j k : Fin n} (hk : k ∈ rest j) :
    (∑ i ∈ both j k, ∑ l ∈ (both j k).erase i, shift A c i * A j * A k * shift A c l) =
    (∑ i ∈ both j k, ∑ l ∈ (both j k).erase i, A i * A j * A k * A l) -
    (c*((n:ℝ)-3)) • ((S A-A j-A k)*A j*A k + A j*A k*(S A-A j-A k)) +
    (c^2*((n:ℝ)-2)*((n:ℝ)-3)) • (A j*A k) := by
  have er (i : Fin n) (hi : i ∈ both j k) :
      (∑ l ∈ (both j k).erase i, shift A c i * A j * A k * shift A c l) =
      (∑ l ∈ both j k, shift A c i * A j * A k * shift A c l) -
      shift A c i * A j * A k * shift A c i := sum_erase_eq_sub hi
  have er' (i : Fin n) (hi : i ∈ both j k) :
      (∑ l ∈ (both j k).erase i, A i * A j * A k * A l) =
      (∑ l ∈ both j k, A i * A j * A k * A l) - A i * A j * A k * A i := sum_erase_eq_sub hi
  rw [sum_congr rfl er,sum_congr rfl er']
  simp only [shift,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    sum_sub_distrib,← sum_mul,← mul_sum,← smul_sum,sum_const,erase2 A hk,
    ← Nat.cast_smul_eq_nsmul ℝ,cardBoth hn hk]
  module

lemma shift_formula (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (c : ℝ) :
    compress A (shift A c) sep = F₄ A - (2*c*((n:ℝ)-3)) • F₃ A +
      (c^2*((n:ℝ)-2)*((n:ℝ)-3)) • F₂ A := by
  rw [shifted_eq A ha,F₄,ifFour]
  conv_lhs =>
    arg 2; ext j
    rw [sum_congr rfl (fun k hk => localShift A hn c hk)]
  simp only [sum_sub_distrib,sum_add_distrib,← smul_sum,(sum_three A).1,
    (sum_three A).2,sum_two]
  module

lemma cost_single (ha : ∀ i, 0 ≤ A i) (c : ℝ) :
    (∑ j, ∑ i ∈ rest j, (shift A c i)ᴴ * A j * shift A c i) =
    V A - U A - (2*c) • F₂ A + (((n:ℝ)-1)*c^2) • S A := by
  simp only [off_sum,sum_sub_distrib]
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,shift,conjTranspose_sub,conjTranspose_smul,star_trivial,
    herm (ha _),conjTranspose_one,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,sum_sub_distrib,← smul_sum,← sum_mul,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,F₂,V,S,T,U,mul_assoc]
  module

lemma cost_rows (ha : ∀ i, 0 ≤ A i) (c : ℝ) :
    (∑ j, (∑ i ∈ rest j, shift A c i)ᴴ * A j * (∑ i ∈ rest j, shift A c i)) =
    S A*S A*S A - S A*T A - T A*S A + U A -
    (2*(((n:ℝ)-1)*c)) • F₂ A + ((((n:ℝ)-1)*c)^2) • S A := by
  have er (j : Fin n) : (∑ i ∈ rest j, shift A c i) =
      S A - A j - (((n:ℝ)-1)*c) • (1 : Mat m K) := by
    rw [off_sum]
    simp only [shift,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,S]
    module
  simp only [er,conjTranspose_sub,conjTranspose_smul,star_trivial,herm (ha _),sHerm ha,
    conjTranspose_one,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    sum_sub_distrib,← smul_sum,← sum_mul,← mul_sum,F₂,S,T,U]
  simp only [mul_assoc,← mul_sum,← sum_mul,conjTranspose_sum,herm (ha _)]
  module

def R (h : ℝ) := V A - U A +
    (1-4*t n) • (S A*S A*S A - S A*T A - T A*S A + U A) -
    (2*h*(1-2*t n)) • F₂ A + (h^2*(1-t n)) • S A

lemma estimate (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) (h : ℝ) :
    F₄ A ≤ b n • (R A h + (2*h) • F₃ A - h^2 • F₂ A) ∧
    -F₄ A ≤ b n • (R A h - (2*h) • F₃ A + h^2 • F₂ A) := by
  let c := h / ((n:ℝ)-2)
  have he := sandwich hn ha hs (shift A c)
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < n-2 := by linarith
  have e : rowCost A (shift A c) = R A h := by
    rw [rowCost,cost_single A ha,cost_rows A ha]
    unfold R t
    dsimp [c]
    match_scalars <;> field_simp <;> ring
  rw [e,shift_formula A hn ha] at he
  constructor
  · apply sub_nonneg.mp
    convert sub_nonneg.mpr he.1 using 1
    unfold b
    dsimp [c]
    match_scalars <;> field_simp
  · apply sub_nonneg.mp
    convert sub_nonneg.mpr he.2 using 1
    unfold b
    dsimp [c]
    match_scalars <;> field_simp
