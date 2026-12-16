module

public import EK.Closure
public import EK.Reverse
public import EK.One
public import EK.TwoEdges

@[expose] public section


open Finset
namespace EK

/-- The extremizers are labelled by their marked points. -/
inductive Extremal : {k : ℕ} → Family k → Prop
  | two {k : ℕ} (M : Finset (Point k)) (hm : M.card = 2) : Extremal (marked k M)
  | three (T : Finset (Point 1)) (ht : T.card = 3) : Extremal (exceptional T)

/-- Sharp maximum and complete classification, allowing the empty set. -/
def Sharp (k : ℕ) : Prop :=
  (∃ F : Family k, NoFour F ∧ F.card = target k) ∧
  (∀ F : Family k, NoFour F → F.card ≤ target k) ∧
  (∀ F : Family k, NoFour F ∧ F.card = target k ↔ Extremal F)

theorem Extremal.attains {k : ℕ} {F : Family k} (h : Extremal F) :
    NoFour F ∧ F.card = target k := by
  cases h with
  | two M hm => exact ⟨marked_noFour hm, marked_card hm⟩
  | three T ht => exact ⟨exceptional_noFour ht, (exceptional_card ht).trans target_one.symm⟩

theorem sharp_one : Sharp 1 := by
  refine ⟨exists_marked 1 le_rfl, fun _ => one_bound, fun F => ⟨?_, Extremal.attains⟩⟩
  rintro ⟨hf,he⟩
  rcases one_equality hf he with ⟨M,hm,rfl⟩|⟨T,ht,rfl⟩
  · exact .two M hm
  · exact .three T ht

def ShiftedBound (k : ℕ) : Prop :=
  ∀ F : Family k, NoFour F → ∅ ∉ F → (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) →
    Shifted F → target k ≤ F.card → ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M

theorem sharp_of_shifted {k : ℕ} (hk : 2 ≤ k) (step : ShiftedBound k) : Sharp k := by
  have hk' : 1 ≤ k := by omega
  have base : ∀ F : Family k, NoFour F → ∅ ∉ F → target k ≤ F.card →
      ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M := by
    intro F hf he hb
    have hs := subset_upward F
    obtain ⟨M,hm,e⟩ := reduce_shifted hk step (upward F) (hf.upward_closed he)
      (empty_notMem_upward he) (fun _ ha _ hab => upward_mono ha hab)
      (hb.trans (card_le_card hs))
    rw [e] at hs
    exact ⟨M, hm, eq_of_subset_of_card_le hs ((marked_card hm).le.trans hb)⟩
  have main : ∀ F : Family k, NoFour F → target k ≤ F.card → Extremal F := by
    intro F hf hb
    by_cases he : ∅ ∈ F
    · obtain ⟨G,hg,h0,hc,x,hx⟩ := replace_empty hk' hf he
      obtain ⟨M,_,rfl⟩ := base G hg h0 (hb.trans hc.ge)
      have hi := (mem_filter.mp hx).2
      have ht := card_le_card (show ({x} : Finset (Point k)) ∩ M ⊆ {x} from inter_subset_left)
      rw [card_singleton] at hi ht
      omega
    obtain ⟨M,hm,rfl⟩ := base F hf he hb
    exact .two M hm
  refine ⟨exists_marked k hk', ?_, fun F => ⟨fun ⟨hf,he⟩ => main F hf he.ge, Extremal.attains⟩⟩
  intro F hf
  by_contra! h
  exact h.ne (main F hf h.le).attains.2.symm

theorem sharp_two : Sharp 2 := by
  apply sharp_of_shifted le_rfl
  intro F h he _ hs hb
  exact ⟨{0,1}, by decide, Two.shifted hs h he hb⟩

end EK
