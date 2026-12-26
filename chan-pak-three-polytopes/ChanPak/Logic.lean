module

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

public import PaperLib.Computability.CountingComplexity.Stockmeyer
public import PaperLib.Computability.Complexity.PolynomialTime.Clocked
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.Combinators

import all PaperLib.Computability.CountingComplexity.Stockmeyer
import all PaperLib.Computability.Complexity.KarpReduction.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section

open Computability PaperLib.Computability
open scoped Classical
namespace ChanPak
variable {α Γ β Δ : Type} {ea : α → List Γ} {eb : β → List Δ} {p q : α → Prop}
def PH (ea : α → List Γ) (p : α → Prop) := ∃ k, InSigmaPAlt ea k {x | p x}

theorem PH.test {f : α → Bool} (h : ComputableInPolyTime ea encodeBool f)
    (e : ∀ x, p x ↔ f x = true) : PH ea p := ⟨0,f,e,h⟩
theorem PH.iff (h : PH ea p) (e : ∀ x, p x ↔ q x) : PH ea q := (funext fun x => propext (e x) : p = q) ▸ h
theorem PH.pull {f : β → α} (h : PH ea p) (hf : ComputableInPolyTime eb ea f) :
    PH eb (fun x => p (f x)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.of_manyOneReducible ⟨f,hf,fun _ => Iff.rfl⟩⟩
variable [Finite Γ]
theorem PH.neg (h : PH ea p) : PH ea (fun x => ¬ p x) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,0,{x | ¬ p x.1}, ?_, ?_⟩
  · have hh := h.of_manyOneReducible (L₁ := {x : α × List Bool | p x.1})
      ⟨Prod.fst,computableInPolyTime_fst ea id,fun _ => Iff.rfl⟩
    convert hh using 1
    ext
    simp
  · intro x
    simp
omit [Finite Γ] in
theorem PH.and (h : PH ea p) (g : PH ea q) : PH ea (fun x => p x ∧ q x) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  exact ⟨_, (h.mono (le_max_left k l)).and (g.mono (le_max_right k l))⟩
theorem PH.extend {k : ℕ} {e : β → List Γ} {i : β → α}
    (hi : Function.Injective i) (he : ∀ x, ea (i x) = e x)
    {S : Set β} (h : InSigmaPAlt e k S) :
    ∃ T : Set α, InSigmaPAlt ea k T ∧ ∀ x, i x ∈ T ↔ x ∈ S := by
  induction k generalizing α β Γ with
  | zero =>
    obtain ⟨f,hf,tf⟩ := h
    let j : Set.range i → β := fun x => x.property.choose
    have hj (x : Set.range i) : i (j x) = x.val := x.property.choose_spec
    have tj : ComputableInPolyTime (ea ∘ Subtype.val) e j :=
      .reencode (computableInPolyTime_id id) (fun x => (he _).symm.trans (congrArg ea (hj x)))
    obtain ⟨g,tg,hg⟩ := (tj.comp tf).exists_total_bool_of_subtype
    refine ⟨{x | g x = true},⟨g,fun x => Iff.rfl,tg⟩,fun x => ?_⟩
    change g (i x) = true ↔ _
    rw [hg _ (Set.mem_range_self x),Function.comp_apply,hi (hj ⟨i x,Set.mem_range_self x⟩),hf]
  | succ k ih =>
    obtain ⟨q,U,hU,hS⟩ := h
    obtain ⟨V,hV,h⟩ := ih (ea := encodeProdList ea id)
      (i := Prod.map i (id : List Bool → List Bool)) (by rintro ⟨a,b⟩ ⟨c,d⟩; simp [Prod.map,hi.eq_iff])
      (fun x => by simp [encodeProdList,he]) hU
    refine ⟨{x | ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x,w) ∈ Vᶜ},
      ⟨q,Vᶜ,by simpa,fun _ => Iff.rfl⟩,fun x => ?_⟩
    rw [hS]
    simp [he,show ∀ w, (i x,w) ∈ V ↔ (x,w) ∉ U from fun w => h (x,w)]

theorem PH.guard (h : PH ea p) (g : PH (ea ∘ Subtype.val (p := p)) (fun x => q x.val)) :
    PH ea (fun x => p x ∧ q x) := by
  obtain ⟨k,g⟩ := g
  obtain ⟨T,t,ht⟩ := PH.extend (ea := ea) (i := Subtype.val) Subtype.val_injective (fun _ => rfl) g
  have b : PH ea (fun x => x ∈ T) := ⟨k,t⟩
  exact (h.and b).iff fun x => and_congr_right fun hx => ht ⟨x,hx⟩

theorem PH.guess {enc : β → List Bool} {dec : List Bool → β}
    (td : ComputableInPolyTime id enc dec) (hd : ∀ w, dec (enc w) = w)
    {B : α → ℕ} (tb : ComputableInPolyTime ea unaryUnit B)
    {R : α → β → Prop} (g : PH (encodeProdList ea enc) (fun x => R x.1 x.2))
    (sound : ∀ x w, R x w → p x)
    (complete : ∀ x, p x → ∃ w, (enc w).length ≤ B x ∧ R x w) : PH ea p := by
  obtain ⟨Q,hQ⟩ := tb.exists_output_length_poly
  have u := g.pull ((computableInPolyTime_fst ea id).prodMk ((computableInPolyTime_snd ea id).comp td))
  obtain ⟨k,h⟩ := u.neg
  refine ⟨k+1,inSigmaPAlt_iff_le.mpr ⟨Q,{x | R x.1 (dec x.2)},h,fun x => ?_⟩⟩
  constructor
  · intro hx
    obtain ⟨w,hw,r⟩ := complete x hx
    exact ⟨enc w,hw.trans (by simpa [unaryUnit] using hQ x),by simpa [hd] using r⟩
  · rintro ⟨w,_,r⟩
    exact sound x _ r

theorem PH.all {B : α → ℕ} (tb : ComputableInPolyTime ea unaryUnit B)
    {R : α → ℕ → Prop}
    (h : PH (encodeProdList ea unaryUnit ∘ Subtype.val (p := fun x : α × ℕ => x.2 < B x.1))
      (fun x => R x.val.1 x.val.2)) : PH ea (fun x => ∀ i < B x, R x i) := by
  have l : PH (encodeProdList ea unaryUnit) (fun x => x.2 < B x.1) :=
    PH.test (polyTime_lt (computableInPolyTime_snd _ _) ((computableInPolyTime_fst _ _).comp tb))
      (by simp)
  have g := (l.guard (q := fun x => ¬R x.1 x.2) h.neg).neg
  obtain ⟨Q,hQ⟩ := tb.exists_output_length_poly
  obtain ⟨k,hk⟩ := g
  refine ⟨k+1,InSigmaPAlt.forall_lt (B := Q) (hk.mono (Nat.le_succ _)) (fun x => ?_)⟩
  have hx : B x ≤ Q.eval (ea x).length := by simpa [unaryUnit] using hQ x
  simp only [Set.mem_ofPred_eq, not_and, not_not]
  exact ⟨fun H i _ => H i, fun H i hi => H i (hi.trans_le hx) hi⟩
end ChanPak
