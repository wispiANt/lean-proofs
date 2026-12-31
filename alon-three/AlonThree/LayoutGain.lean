module

public import AlonThree.Presentation
public import AlonThree.Amplify

@[expose] public section

/-! # Fixing the permutations after conditioning on physical losses -/
namespace AlonThree.Descent
open scoped Classical
open Finset Real

variable {S C K X V I Ω Λ : Type} [Fintype S] [Fintype C] [Fintype X]
    [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Fintype I]
    {s L t cost D h : ℕ} {x y : ℝ}

/-- At most h units use spoiled lists in any schedule. Of the 2h
unsuccessful units forced by failure, at least h therefore have a
witness in the finite menu of an unspoiled unit. -/
theorem layout_gain
    (A : (S → C → Ω) → Placement.Layout S C K X (Fin D))
    (child : Frame X (Fin D) V) (spl : X → I)
    (E : Λ → Finset (K × X)) (lost : Λ → Finset (C × Fin D))
    (q : Λ → ℝ) (hq : ∀ l, 0 ≤ q l) (tq : ∑ l, q l = 1)
    (p : Ω → ℝ) (hp : ∀ w, 0 < p w) (tp : ∑ w, p w = 1)
    (spoiled : Finset Λ) (discard : Λ → S → Finset C)
    (fails : (S → C → Ω) → Finset Λ)
    (bad : Λ → S → C → (Fin 3 → Finset I) → Finset Ω)
    (locality : ∀ w l σ c f, ¬ child.Success s L t
      (presented (A w) spl (E l) σ c f) (selectedLoss (A w) (lost l) σ c) →
      w σ c ∈ bad l σ c f)
    (hs : ∑ l ∈ spoiled, q l ≤ exp (-(2*x)))
    (few : ∀ l ∉ spoiled, ∀ σ, (discard l σ).card ≤ h)
    (hb : ∀ l ∉ spoiled, ∀ σ c, c ∉ discard l σ → ∀ j ∈ menu I cost,
      ∑ w ∈ bad l σ c j, p w ≤ 2 * exp (-y))
    (force : ∀ w l, l ∈ fails w → ∀ σ,
      2*h ≤ (failing (A w) child spl cost s L t (E l) (lost l) σ).card)
    (hmenu : 2 * (3 * (Fintype.card I : ℝ) + 1) ≤ y)
    (hc : (Fintype.card C : ℝ) ≤ exp (y / 6))
    (ha : 2*x ≤ Fintype.card S * (h : ℝ) * y / 3) (hx : 1 ≤ x) :
    ∃ w, ∑ l ∈ fails w, q l ≤ exp (-x) := by
  let M := fun l σ c => if c ∈ discard l σ then ∅ else menu I cost
  refine Amplify.gain q hq tq (fun _ _ => p) (fun _ _ => hp) (fun _ _ => tp)
    spoiled fails M bad hs ?_ ?_ ?_ hmenu hc ha hx
  · intro l _ σ c
    unfold M
    split
    · simp
    · exact menu_size I cost
  · intro l hl σ c j hj
    by_cases d : c ∈ discard l σ
    · simp [M,d] at hj
    exact hb l hl σ c d j (by simpa [M,d] using hj)
  · intro w l hl fail σ
    let F := failing (A w) child spl cost s L t (E l) (lost l) σ
    have many : 2*h ≤ F.card := force w l fail σ
    have small := few l hl σ
    have lower : h ≤ (F \ discard l σ).card := by
      have : F.card ≤ (F \ discard l σ).card + (discard l σ).card := card_le_card_sdiff_add_card
      omega
    refine lower.trans (card_le_card ?_)
    intro c hc'
    obtain ⟨failed,clean⟩ := mem_sdiff.mp hc'
    obtain ⟨f,hf,notOk⟩ := (mem_filter.mp failed).2
    exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
      ⟨f,by simpa [M,clean] using hf,locality w l σ c f notOk⟩⟩

end AlonThree.Descent
