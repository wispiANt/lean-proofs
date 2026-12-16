module

public import EK.Basic

@[expose] public section


open Finset
namespace EK

variable {k : ℕ} {F G : Family k}

theorem NoFour.of_witness (h : NoFour F)
    (f : Finset (Point k) → Finset (Point k))
    (hf : ∀ A ∈ G, f A ∈ F) (hs : ∀ A ∈ G, f A ⊆ A)
    (hi : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B → f A ≠ f B) : NoFour G := by
  intro A a B b C c D d ab ac ad bc bd cd u v w x y z
  exact h _ (hf A a) _ (hf B b) _ (hf C c) _ (hf D d)
    (hi A a B b ab u) (hi A a C c ac v) (hi A a D d ad w)
    (hi B b C c bc x) (hi B b D d bd y) (hi C c D d cd z)
    (u.mono (hs A a) (hs B b)) (v.mono (hs A a) (hs C c))
    (w.mono (hs A a) (hs D d)) (x.mono (hs B b) (hs C c))
    (y.mono (hs B b) (hs D d)) (z.mono (hs C c) (hs D d))

def upward (F : Family k) : Family k :=
  univ.powerset.filter fun S => ∃ A ∈ F, A ⊆ S

@[simp] theorem mem_upward {S : Finset (Point k)} :
    S ∈ upward F ↔ ∃ A ∈ F, A ⊆ S := by simp [upward]

theorem subset_upward (F : Family k) : F ⊆ upward F :=
  fun S h => mem_upward.mpr ⟨S, h, Subset.rfl⟩

theorem upward_mono {A B : Finset (Point k)} (h : A ∈ upward F) (hab : A ⊆ B) :
    B ∈ upward F := by
  obtain ⟨C, hc, hs⟩ := mem_upward.mp h
  exact mem_upward.mpr ⟨C, hc, hs.trans hab⟩

theorem empty_notMem_upward (he : ∅ ∉ F) : ∅ ∉ upward F := by
  simpa using he

theorem NoFour.upward_closed (h : NoFour F) (he : ∅ ∉ F) : NoFour (upward F) := by
  classical
  have hw : ∀ S : Finset (Point k), ∃ A, S ∈ upward F → A ∈ F ∧ A ⊆ S := by
    intro S
    by_cases hs : S ∈ upward F
    · obtain ⟨A, ha, hsa⟩ := mem_upward.mp hs
      exact ⟨A, fun _ => ⟨ha, hsa⟩⟩
    exact ⟨∅, fun t => (hs t).elim⟩
  choose f hf using hw
  apply h.of_witness f (fun A a => (hf A a).1) (fun A a => (hf A a).2)
  intro A a B b _ hd heq
  have d := hd.mono (hf A a).2 (hf B b).2
  rw [← heq, disjoint_self] at d
  change f A = ∅ at d
  exact he (d ▸ (hf A a).1)

theorem missing_singleton (hk : 1 ≤ k) (h : NoFour F) :
    ∃ x : Point k, {x} ∉ F := by
  by_contra! ha
  let a : Point k := ⟨0, by omega⟩
  let b : Point k := ⟨1, by omega⟩
  let c : Point k := ⟨2, by omega⟩
  let d : Point k := ⟨3, by omega⟩
  apply h _ (ha a) _ (ha b) _ (ha c) _ (ha d) <;> simp [a,b,c,d]

theorem replace_empty (hk : 1 ≤ k) (h : NoFour F) (he : ∅ ∈ F) :
    ∃ G : Family k, NoFour G ∧ ∅ ∉ G ∧ G.card = F.card ∧
      ∃ x : Point k, {x} ∈ G := by
  obtain ⟨x, hx⟩ := missing_singleton hk h
  let G := insert {x} (F.erase ∅)
  refine ⟨G, ?_, by simp [G], ?_, x, mem_insert_self _ _⟩
  · apply h.of_witness (fun S => if S = {x} then ∅ else S)
    · intro A a
      simp only [G, mem_insert, mem_erase] at a
      split <;> grind
    · intro A _
      split <;> simp
    · intro A a B b
      simp only [G, mem_insert, mem_erase] at a b
      split_ifs <;> grind
  · have hf := card_pos.mpr (show F.Nonempty from ⟨∅,he⟩)
    rw [show G = insert {x} (F.erase ∅) from rfl, card_insert_of_notMem (by simp [hx]),
      card_erase_of_mem he]
    omega

end EK
