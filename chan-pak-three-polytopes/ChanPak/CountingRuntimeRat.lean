module

public import ChanPak.CountingRuntimeInt

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import all PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

@[expose] public section


/-! Rational-valued computations with unreduced signed binary fractions. -/
open Computability PaperLib.Computability
namespace ChanPak.Counting.Runtime
local notation "PT" => ComputableInPolyTime
local notation "ZI" => encodeSignedBinaryInt

def QR {α Γ : Type} (ea : α → List Γ) (f : α → ℚ) : Prop :=
  ∃ a b : α → ℤ, PT ea ZI a ∧ PT ea ZI b ∧
    (∀ x, b x ≠ 0) ∧ ∀ x, f x = (a x : ℚ) / b x

namespace QR
variable {α Γ β Δ : Type} {ea : α → List Γ} {eb : β → List Δ}
variable {f g : α → ℚ}

theorem comp {h : β → α} (hf : QR ea f) (hh : PT eb ea h) : QR eb (fun x => f (h x)) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  exact ⟨_,_,hh.comp ha,hh.comp hb,fun x => hb0 _,fun x => he _⟩

theorem congr (hf : QR ea f) (h : ∀ x, f x = g x) : QR ea g := funext h ▸ hf

theorem mul (hf : QR ea f) (hg : QR ea g) : QR ea (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  obtain ⟨c,d,hc,hd,hd0,hg⟩ := hg
  exact ⟨_,_,(ha.prodMk hc).comp computableInPolyTime_mul_int,
    (hb.prodMk hd).comp computableInPolyTime_mul_int, fun x => mul_ne_zero (hb0 x) (hd0 x),
    fun x => by simp [he, hg, div_mul_div_comm]⟩

theorem add (hf : QR ea f) (hg : QR ea g) : QR ea (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  obtain ⟨c,d,hc,hd,hd0,hg⟩ := hg
  have had := (ha.prodMk hd).comp computableInPolyTime_mul_int
  have hcb := (hc.prodMk hb).comp computableInPolyTime_mul_int
  refine ⟨_,_,(had.prodMk hcb).comp computableInPolyTime_add_int,
    (hb.prodMk hd).comp computableInPolyTime_mul_int, fun x => mul_ne_zero (hb0 x) (hd0 x), ?_⟩
  intro x
  simp only [Function.comp_apply, Int.cast_add, Int.cast_mul, he, hg]
  rw [div_add_div _ _ (by exact_mod_cast hb0 x) (by exact_mod_cast hd0 x)]
  ring

theorem neg (hf : QR ea f) : QR ea (fun x => -(f x)) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  exact ⟨_,_,ha.comp computableInPolyTime_neg_int,hb,hb0,
    fun x => by simp [he,neg_div]⟩

theorem sub (hf : QR ea f) (hg : QR ea g) : QR ea (fun x => f x - g x) := (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem branch {p : α → Bool} (hp : PT ea encodeBool p) (hf : QR ea f) (hg : QR ea g) :
    QR ea (fun x => if p x then f x else g x) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  obtain ⟨c,d,hc,hd,hd0,hg⟩ := hg
  refine ⟨_,_,hp.ite ha hc,hp.ite hb hd,fun x => by split; apply hb0; apply hd0, ?_⟩
  intro x
  split <;> simp_all

theorem prod [Finite Γ] {n : α → ℕ} {r : α × ℕ → ℚ}
    (hn : PT ea unaryUnit n) (hr : QR (encodeProdList ea unaryUnit) r) :
    QR ea (fun x => ∏ i ∈ Finset.range (n x), r (x,i)) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hr
  refine ⟨_,_,intProd hn ha,intProd hn hb,fun x =>
    Finset.prod_ne_zero_iff.mpr fun i _ => hb0 (x,i), ?_⟩
  intro x
  simp [he, Finset.prod_div_distrib]

theorem sum [Finite Γ] {n : α → ℕ} {r : α × ℕ → ℚ}
    (hn : PT ea unaryUnit n) (hr : QR (encodeProdList ea unaryUnit) r) :
    QR ea (fun x => ∑ i ∈ Finset.range (n x), r (x,i)) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hr
  let D (x : α) := ∏ i ∈ Finset.range (n x), b (x,i)
  have hD : PT ea ZI D := intProd hn hb
  have hD0 (x) : D x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb0 (x,i)
  have hq := (((computableInPolyTime_fst ea unaryUnit).comp hD).prodMk hb).comp
    computableInPolyTime_ediv_int
  refine ⟨_,_,intSum hn ((ha.prodMk hq).comp computableInPolyTime_mul_int), hD, hD0, ?_⟩
  intro x
  simp only [Function.comp_apply, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : b (x,i) ∣ D x := Finset.dvd_prod_of_mem (fun j => b (x,j)) hi
  rw [he, Int.cast_mul, div_eq_div_iff (by exact_mod_cast hb0 (x,i)) (by exact_mod_cast hD0 x),
    mul_assoc, ← Int.cast_mul (D x / b (x,i)) (b (x,i)), Int.ediv_mul_cancel hd]

theorem natResult {F : α → ℕ} (hf : QR ea f) (h : ∀ x, f x = (F x : ℚ)) :
    PT ea encodeBinaryNat F := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  refine (((ha.prodMk hb).comp computableInPolyTime_ediv_int).comp
    computableInPolyTime_toNat_int).of_eq fun x => ?_
  have he' := (div_eq_iff (show (b x : ℚ) ≠ 0 by exact_mod_cast hb0 x)).mp
    ((he x).symm.trans (h x))
  have hz : a x = F x * b x := by exact_mod_cast he'
  simp [hz, Int.mul_ediv_cancel _ (hb0 x)]

variable [Finite Γ]

theorem const (q : ℚ) : QR ea (fun _ => q) :=
  ⟨_,_,computableInPolyTime_const ea ZI q.num,computableInPolyTime_const ea ZI (q.den : ℤ),
    fun _ => by exact_mod_cast q.den_ne_zero, fun _ => by simpa using q.num_div_den.symm⟩

theorem binary {n : α → ℕ} (hn : PT ea encodeBinaryNat n) :
    QR ea (fun x => (n x : ℚ)) :=
  ⟨_,_,hn.comp computableInPolyTime_natCast_int,computableInPolyTime_const ea ZI 1,
    fun _ => one_ne_zero,fun _ => by simp⟩

theorem unary {n : α → ℕ} (hn : PT ea unaryUnit n) : QR ea (fun x => (n x : ℚ)) :=
  binary (hn.comp computableInPolyTime_unary_to_binary)

theorem inv (hf : QR ea f) : QR ea (fun x => (f x)⁻¹) := by
  obtain ⟨a,b,ha,hb,hb0,he⟩ := hf
  have hc := (ha.prodMk (computableInPolyTime_const ea ZI 0)).comp computableInPolyTime_eq_int
  refine ⟨_,_,hc.ite (computableInPolyTime_const ea ZI 0) hb,
    hc.ite (computableInPolyTime_const ea ZI 1) ha, ?_, ?_⟩
  · intro x
    by_cases h : a x = 0 <;> simp [h]
  · intro x
    by_cases h : a x = 0 <;> simp [h,he,inv_div]

theorem div (hf : QR ea f) (hg : QR ea g) : QR ea (fun x => f x / g x) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm
end QR
end ChanPak.Counting.Runtime
