module

public import ChanPak.ComparatorWord
public import ChanPak.WordRuntime
public import ChanPak.Logic
public import ChanPak.CountingRuntimeRat

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! Two polynomially bounded words certify a ratio. The guessed words are checked
against the marked poset by a ratio-pair comparison, and against the candidate
numerator and denominator by exact rational arithmetic. -/
open Computability PaperLib.Computability ChanPak.Counting.Runtime
namespace ChanPak

def EasyPair := ∀ {α Γ : Type} [Finite Γ] {ea : α → List Γ} {H J K L : α → Marked},
  FastMarked ea H → FastMarked ea J → FastMarked ea K → FastMarked ea L →
  PH ea (fun x => ratio (J x) / ratio (H x) = ratio (L x) / ratio (K x))

private theorem word_certificate (P : Marked) :
    ∃ u v : List Bool, u.length ≤ witnessBound (size P) ∧
      v.length ≤ witnessBound (size P) ∧ ratio (word v) / ratio (word u) = ratio P := by
  have h : 0 < deleted P := Order.linearExtensionCount_pos (Rest P)
  obtain ⟨h₁,h₂⟩ := count_bounds P
  obtain ⟨b,hb,hb',hc⟩ := commonDenominator h h₁ h₂
  obtain ⟨u,hu,ru⟩ := realize_word _ b hb hb'
  obtain ⟨v,hv,rv⟩ := realize_word _ b hb (hb'.trans h₁)
  have hbnd : quotientSum (count P) b + quotientSum (deleted P) b ≤ witnessBound (size P) :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left (count_bits P) _) _))
  refine ⟨u,v,by omega,by omega,?_⟩
  rw [ru,rv,div_div_div_cancel_right₀ (show (b : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)),ratio]

variable {α Γ : Type} {ea : α → List Γ} [Finite Γ]

theorem PH.word_exists {B : α → ℕ} {R : α → List Bool → Prop}
    (hb : ComputableInPolyTime ea unaryUnit B)
    (h : PH (encodeProdList ea id) (fun x : α × List Bool => R x.1 x.2)) :
    PH ea (fun x => ∃ l : List Bool, l.length ≤ B x ∧ R x l) := by
  have hl : PH (encodeProdList ea id) (fun x : α × List Bool => x.2.length ≤ B x.1) :=
    PH.test (polyTime_le ((computableInPolyTime_snd ea id).comp
      (computableInPolyTime_length (id : List Bool → List Bool)))
      ((computableInPolyTime_fst ea id).comp hb)) (by simp)
  exact PH.guess (enc := id) (dec := id) (computableInPolyTime_id id) (fun _ => rfl) hb
    (R := fun x l => l.length ≤ B x ∧ R x l) (hl.and h)
    (fun _ l h => ⟨l,h⟩) (fun _ ⟨l,h⟩ => ⟨l,h.1,h⟩)

private theorem witness_time {P : α → Marked} (hp : FastMarked ea P) :
    ComputableInPolyTime ea unaryUnit (fun x => witnessBound (size (P x))) := by
  have one := computableInPolyTime_const ea unaryUnit 1
  have two := computableInPolyTime_const ea unaryUnit 2
  have sq := polyTime_add one (polyTime_mul hp.size hp.size)
  exact (polyTime_mul (polyTime_mul two (polyTime_add hp.size one))
    (polyTime_mul sq sq)).of_eq fun x => by simp [witnessBound,pow_two]

private theorem qr_word {u : α → List Bool} (hu : ComputableInPolyTime ea id u) :
    QR ea (fun x => ratio (word (u x))) := by
  obtain ⟨a,b,ha,hb,h⟩ := wordTime
  exact ((QR.binary (hu.comp ha)).div (QR.binary (hu.comp hb))).congr
    fun x => (h (u x)).2.2.symm

private theorem qr_eq {f g : α → ℚ} (hf : QR ea f) (hg : QR ea g) :
    PH ea (fun x => f x = g x) := by
  obtain ⟨a,b,ha,_,hb,he⟩ := hf.sub hg
  refine PH.test ((ha.prodMk (computableInPolyTime_const ea encodeSignedBinaryInt 0)).comp
    computableInPolyTime_eq_int) fun x => ?_
  change ∀ t, f t - g t = (a t : ℚ) / b t at he
  rw [← sub_eq_zero, he x]
  simp [div_eq_zero_iff,hb]

private theorem check_words (h : EasyPair) {P : α → Marked} (hp : FastMarked ea P)
    {A B : α → ℕ} (ha : ComputableInPolyTime ea encodeBinaryNat A)
    (hb : ComputableInPolyTime ea encodeBinaryNat B)
    {u v : α → List Bool} (hu : ComputableInPolyTime ea id u)
    (hv : ComputableInPolyTime ea id v) :
    PH ea (fun x => ratio (word (v x)) / ratio (word (u x)) = ratio (P x) ∧
      ratio (word (v x)) / ratio (word (u x)) = (A x : ℚ) / B x) := by
  have ht := h (fast_word.comp hu) (fast_word.comp hv)
    (fast_word.comp (computableInPolyTime_const ea id [])) hp
  have hs : PH ea (fun x => ratio (word (v x)) / ratio (word (u x)) = ratio (P x)) :=
    ht.iff fun x => by simp [word,unitMark_ratio]
  exact hs.and (qr_eq ((qr_word hv).div (qr_word hu)) ((QR.binary ha).div (QR.binary hb)))

theorem easyPair_ratio (h : EasyPair) {P : α → Marked} (hp : FastMarked ea P)
    {A B : α → ℕ} (ha : ComputableInPolyTime ea encodeBinaryNat A)
    (hb : ComputableInPolyTime ea encodeBinaryNat B) :
    PH ea (fun x => ratio (P x) = (A x : ℚ) / (B x : ℚ)) := by
  let D := encodeProdList ea (id : List Bool → List Bool)
  have hf := computableInPolyTime_fst D (id : List Bool → List Bool)
  have hx := hf.comp (computableInPolyTime_fst ea id)
  have hu := hf.comp (computableInPolyTime_snd ea id)
  have hv := computableInPolyTime_snd D (id : List Bool → List Bool)
  let R (x : α) (u v : List Bool) :=
    ratio (word v) / ratio (word u) = ratio (P x) ∧
    ratio (word v) / ratio (word u) = (A x : ℚ) / B x
  have H := PH.word_exists (R := fun x : α × List Bool => R x.1 x.2)
    ((computableInPolyTime_fst ea id).comp (witness_time hp))
    (check_words h (hp.comp hx) (hx.comp ha) (hx.comp hb) hu hv)
  refine (PH.word_exists (R := fun x u => ∃ v : List Bool,
    v.length ≤ witnessBound (size (P x)) ∧ R x u v) (witness_time hp) H).iff ?_
  intro x
  constructor
  · rintro ⟨u,_,v,_,h₁,h₂⟩
    exact h₁.symm.trans h₂
  · intro he
    obtain ⟨u,v,hu,hv,hh⟩ := word_certificate (P x)
    exact ⟨u,hu,v,hv,hh,hh.trans he⟩

end ChanPak
