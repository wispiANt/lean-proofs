module

public import TreeSwitchZero.BatchData

@[expose] public section


/-! Transfer from actual graphs to the screened shape census. -/
namespace TreeSwitchZero.Enumeration
open Classification TreePilot CensusCheck Matrix Finset
open scoped Classical

def OrderCheck (n : ℕ) : Prop :=
  ∀ t ∈ shapes n, selected n t = true → Passes n (model t) →
    Classified representatives (model t)

theorem through14 {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 14) : OrderCheck n := by
  intro t ht h _
  rcases le_or_gt n 4 with h4 | h4
  · exact small_cases representatives lo h4 t ht
  have hs : Screened n := by
    by_cases e : n ∈ [5,6,7,9,11]
    · exact screen_small e
    simp at e
    have : n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact screen8
    · exact screen10
    · exact screen12
    · exact screen13
    · exact screen14
  exact hs t ht h

def UpperCheck (start : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n ≤ 22 → n ≠ 21 → OrderCheck n

private theorem paired18 (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hb : 18 + 1 < 2 * (blocks (G.adjMatrix ℝ)).card)
    (t : Shape) (ep : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly) :
    (4591 : ℤ) ∣ (score (503 : ℤ) t).1 := by
  let B := blocks (G.adjMatrix ℝ)
  have present : small 6 ∈ B := by
    by_contra no
    have no' : small 7 ∉ B := fun h => no (paired G t ep 7 h)
    have low : available B ≤ 24 := by
      have budget : (∑ i : Fin 10, if i = 6 ∨ i = 7 then 0 else credit i) = 24 := by
        decide +kernel
      rw [← budget, available]
      refine sum_le_sum fun i _ => ?_
      by_cases h : i = 6 ∨ i = 7
      · rcases h with rfl|rfl <;> simp [no, no']
      · rw [ite_eq_right h]
        split <;> simp
    have high := refined G
    have edges := ht.card_edgeFinset
    rw [Fintype.card_fin] at edges
    unfold B at low
    omega
  have hd := score_product G t ep {6} (by simpa using present) 503
  exact dvd_trans (by decide +kernel) hd

def TailCase (n : ℕ) : Prop :=
  ∀ t ∈ shapes n, selected n t = true → Passes n (model t) →
    (n = 18 → (4591 : ℤ) ∣ (score (503 : ℤ) t).1) → Classified representatives (model t)

theorem covers_of_tail (hc : ∀ n : ℕ, 15 ≤ n → n ≤ 22 → n ≠ 21 → TailCase n) :
    Covers representatives := by
  apply covers_of_bounded
  intro n hn G _ ht lo hb
  have high : Fintype.card (Fin n) + 1 < 2 * (blocks (G.adjMatrix ℝ)).card := by simpa using hb
  have bound := block_bound G low_energy
  have edges := ht.card_edgeFinset
  rw [Fintype.card_fin] at edges
  have skip : n ≠ 21 := by omega
  obtain ⟨t,mem,u,h⟩ := generated ht
  rw [Fintype.card_fin] at mem
  have ho : TailCase n := by
    rcases le_or_gt n 14 with l | l
    · exact fun t hm hs hp _ => through14 lo l t hm hs hp
    · exact hc n l hn skip
  obtain ⟨p⟩ := place h
  let f := Equiv.ofBijective p.f ⟨p.inj, fun v => (p.cover v).mp (mem_univ _)⟩
  have eq : G.adjMatrix ℝ = Matrix.reindex f f (matrix (model t)) := by
    ext i j
    obtain ⟨i,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := f.surjective j
    have edges : G.Adj (f i) (f j) ↔ (model t).edge i j := p.edges i j
    simp [SimpleGraph.adjMatrix_apply, reindex_apply, matrix, edges]
  have ep : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly := by
    rw [eq, charpoly_reindex]
  refine transport h (ho t mem ?_ ?_ ?_) hb
  · simp only [selected, passesCheap, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨allowed_sound G ht hb t ep, fit_sound G ht hb t ep _⟩
  · intro j hj
    have hd := (block_spec G (forced G ht high j (by simpa using hj))).2
    rwa [ep] at hd

  · rintro rfl
    exact paired18 G ht hb t ep

theorem covers_of_upper (hc : UpperCheck 15) : Covers representatives :=
  covers_of_tail fun n l h e t hm hs hp _ => hc n l h e t hm hs hp

end TreeSwitchZero.Enumeration
