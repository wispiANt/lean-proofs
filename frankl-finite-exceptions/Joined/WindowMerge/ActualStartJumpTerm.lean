module

public import Joined.WindowMerge.ActualStartStep
public import Joined.WindowMerge.ActualStartSurvival
public import Joined.WindowMerge.StartProductJump

@[expose] public section

open Set MeasureTheory Classical

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

def startATestInSlot {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → Fin 3) → ℝ)
    (z : Fin n → StartOneTriple) (s : ℝ) (a : Fin 3) : ℝ :=
  F (i.insertNth a (fun j => startOneTripleA (z j) s))

def startBTestInSlot {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → Fin 3) → ℝ)
    (z : Fin n → StartOneTriple) (t s : ℝ) (a : Fin 3) : ℝ :=
  F (i.insertNth a (fun j => startOneTripleBStrict s (z j) t))

/-- The distinguished jump, written with the two pre-mark child
tests, equals the actual increment of the B path multiplied by
the after-mark value of the A test. -/
theorem actual_start_jump_term {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → StartOneTriple)
    (A B : (Fin (n+1) → Fin 3) → ℝ) (W : ℝ → ℝ) (b u t : ℝ) :
    let z := fun j => x (i.succAbove j)
    let s := mergeRelativeMarkTime t (x i)
    startJumpObservable
      (fun e => (Ioc b u).indicator (fun r => W r*startATestInSlot i A z r (e 1)*
        (startBTestInSlot i B z t r (e 0)-startBTestInSlot i B z t r (e 1))))
      (fun e => (Ioc (b+t) (u+t)).indicator (fun r => W (r-t)*startATestInSlot i A z (r-t) (e 0)*
        (startBTestInSlot i B z t (r-t) (e 2)-startBTestInSlot i B z t (r-t) (e 1)))) (x i) =
    if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u then
      W s*A (fun j => startOneTripleA (x j) s)*
        (B (Function.update (fun j => startOneTripleBStrict s (x j) t) i (mergeAfterBLetter (x i))) -
          B (fun j => startOneTripleBStrict s (x j) t)) else 0 := by
  intro z s
  let e := (x i).1
  let r := (x i).2.2
  have he : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hA (a : Fin 3) :
      startATestInSlot i A z s a = A (Function.update (fun j => startOneTripleA (x j) s) i a) := by
    rw [startATestInSlot,show (fun j => startOneTripleA (z j) s) =
      i.removeNth (fun j => startOneTripleA (x j) s) from rfl,Fin.insertNth_removeNth]
  have hB (a : Fin 3) :
      startBTestInSlot i B z t s a = B (Function.update (fun j => startOneTripleBStrict s (x j) t) i a) := by
    rw [startBTestInSlot,show (fun j => startOneTripleBStrict s (z j) t) =
      i.removeNth (fun j => startOneTripleBStrict s (x j) t) from rfl,Fin.insertNth_removeNth]
  have hupdate (f : Fin (n+1) → Fin 3) (a : Fin 3) (h : f i = a) :
      Function.update f i a = f := by rw [← h,Function.update_eq_self]
  rcases he (x i).2.1 with h | h | h
  · simp [startJumpObservable,tripleSecond,tripleThird,h]
  · have hs : s = r := by simp [s,r,mergeRelativeMarkTime,tripleThird,h]
    have ha : startOneTripleA (x i) s = e 1 := by
      simp [startOneTripleA,hs,r,e,tripleSecond,h]
    have hb : startOneTripleBStrict s (x i) t = e 1 := by
      simp [startOneTripleBStrict,hs,r,e,tripleSecond,tripleThird,h]
    have hnew : mergeAfterBLetter (x i) = e 0 := by simp [mergeAfterBLetter,e,tripleFirst,tripleSecond,tripleThird,h]
    have hbase : (x i).2.2 = s := hs.symm
    have hua := hupdate (fun j => startOneTripleA (x j) s) (e 1) ha
    have hub := hupdate (fun j => startOneTripleBStrict s (x j) t) (e 1) hb
    simp only [e] at hua hub hnew
    simp only [startJumpObservable,show tripleSecond = (1:Fin 3) by decide,h,ite_true,
      hbase,indicator_apply,hA,hB,hua,hub,hnew]
    have hne : ¬(1:Fin 3) = 0 := by decide
    simp only [Ne, hne, not_false_eq_true, true_and]
  · have hs : s = r-t := by simp [s,r,mergeRelativeMarkTime,tripleThird,h]
    have ha : startOneTripleA (x i) s = e 0 := by
      simp [startOneTripleA,e,tripleFirst,tripleSecond,h]
    have hb : startOneTripleBStrict s (x i) t = e 1 := by
      have hr : s+t = r := by rw [hs]; ring
      simp [startOneTripleBStrict,hr,r,e,tripleSecond,tripleThird,h]
    have hnew : mergeAfterBLetter (x i) = e 2 := by simp [mergeAfterBLetter,e,tripleFirst,tripleSecond,tripleThird,h]
    have hrel : (x i).2.2-t = s := hs.symm
    have hclip : (x i).2.2 ∈ Ioc (b+t) (u+t) ↔ s ∈ Ioc b u := by
      simp only [mem_Ioc,← hrel,lt_sub_iff_add_lt,sub_le_iff_le_add]
    have hua := hupdate (fun j => startOneTripleA (x j) s) (e 0) ha
    have hub := hupdate (fun j => startOneTripleBStrict s (x j) t) (e 1) hb
    simp only [e] at hua hub hnew
    simp only [startJumpObservable,show tripleSecond = (1:Fin 3) by decide,
      show tripleThird = (2:Fin 3) by decide,h,show (2:Fin 3) ≠ 1 by decide,
      ite_false,ite_true,hrel,indicator_apply,hclip,hA,hB,hua,hub,hnew,
      show (2:Fin 3) ≠ 0 by decide,true_and]
    have hne : ¬(2:Fin 3) = 0 := by decide
    simp only [Ne,hne,not_false_eq_true,true_and]

open scoped Classical in
/-- The after-mark factor in the jump observable is precisely
strict survival of the clipped A cutoff. Endpoint marks have
zero probability under the product law. -/
theorem actual_start_jump_cutoff_term_ae {n : ℕ} (i : Fin (n+1))
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W : ℝ → ℝ) (b u t : ℝ) [DecidablePred A]
    (hA : ∀ᵐ (x : Fin (n+1) → StartOneTriple) ∂Measure.pi (fun j => startOneTripleMeasure (v j) κ L R),
      Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) :
    ∀ᵐ (x : Fin (n+1) → StartOneTriple) ∂Measure.pi (fun j => startOneTripleMeasure (v j) κ L R),
      let z := fun j => x (i.succAbove j)
      let s : ℝ := mergeRelativeMarkTime t (x i)
      let C : ℝ := parentClipCutoff (fun r => A (fun j => startOneTripleAStrict (x j) r)) b u
      let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
      startJumpObservable
        (fun e => (Ioc b u).indicator (fun r => W r*startATestInSlot i F z r (e 1)*
          (startBTestInSlot i B z t r (e 0)-startBTestInSlot i B z t r (e 1))))
        (fun e => (Ioc (b+t) (u+t)).indicator (fun r => W (r-t)*startATestInSlot i F z (r-t) (e 0)*
          (startBTestInSlot i B z t (r-t) (e 2)-startBTestInSlot i B z t (r-t) (e 1)))) (x i) =
      if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C then
        W s*(B (Function.update (fun j => startOneTripleBStrict s (x j) t) i (mergeAfterBLetter (x i))) -
          B (fun j => startOneTripleBStrict s (x j) t)) else 0 := by
  let offset (j : Fin 3) := if j = tripleThird then t else 0
  have hu := shifted_product_mark_avoidance v κ L R i offset (fun _ => u) measurable_const
  filter_upwards [hA,hu] with x hx hu'
  intro z s C F
  change ¬((x i).2.1 ≠ 0 ∧ (x i).2.2-offset (x i).2.1 = u) at hu'
  have hs : s = (x i).2.2-offset (x i).2.1 := by
    by_cases h : (x i).2.1 = tripleThird <;> simp [s,mergeRelativeMarkTime,offset,h]
  rw [← hs] at hu'
  rw [actual_start_jump_term i x F B W b u t]
  by_cases he : (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u
  · have hu'' : s < u := lt_of_le_of_ne he.2.2 (fun h => hu' ⟨he.1,h⟩)
    have h := actual_A_post_mark_survival x A b u s ⟨he.2.1.le,hu''⟩ hx
    change s < C ↔ A (fun j => startOneTripleA (x j) s) at h
    rw [if_pos he]
    change W s * F (fun j => startOneTripleA (x j) s) * _ = _
    by_cases hc : s < C
    · have hh : (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C := ⟨he.1,he.2,hc⟩
      have hF : F (fun j => startOneTripleA (x j) s) = 1 := if_pos (h.mp hc)
      rw [hF,mul_one,if_pos hh]
    · have hh : ¬((x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C) := fun h => hc h.2.2
      have hF : F (fun j => startOneTripleA (x j) s) = 0 := if_neg (fun hA => hc (h.mpr hA))
      rw [hF,mul_zero,zero_mul,if_neg hh]
  · have hh : ¬((x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C) := fun h => he ⟨h.1,h.2.1⟩
    rw [if_neg he,if_neg hh]

end
end WindowMerge
