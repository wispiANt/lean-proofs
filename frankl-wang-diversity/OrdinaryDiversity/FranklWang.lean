module

public import OrdinaryDiversity.FKComplete
public import OrdinaryDiversity.Projection
public import OrdinaryDiversity.CorrAssembly
public import OrdinaryDiversity.PolyRealRate

@[expose] public section

/-! Frankl and Wang, "On the C-diversity of intersecting hypergraphs",
arXiv:2308.14028, Conjecture 5.2, including n = 4k and the equality cases.
The large-rank argument uses Zhang's spectral method with a strengthened
shadow bound and a polynomial induction. -/

open Finset
namespace FranklWang

theorem bound_and_structure {n k : ℕ} {F : Family n}
    (hk : 2 ≤ k) (hn : 4*k ≤ n) (hu : uniform F k) (hf : intersecting F) :
    conclusion F k := by
  by_cases h : k ≤ 3
  · exact franklWang_small hk hn hu hf h
  exact franklWang_of_estimates hk hn hu hf (fun t _ _ => commonPoint n t)
    (fun _ _ hi _ _ hl ht => projection hi (by omega) ht)
    (fun _ _ hi _ => Slice.correlation_bound hi)

/-- Ordinary diversity, the size minus the maximum degree. -/
def diversity {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) : ℕ :=
  #F - univ.sup (fun i => #(F.filter (fun A => i ∈ A)))

theorem diversity_min {n : ℕ} (F : Family n) (hn : 0 < n) :
    (∀ i, diversity F ≤ #(avoiding F i)) ∧ ∃ i, diversity F = #(avoiding F i) := by
  have h (i : Fin n) : #F - #(F.filter (fun A => i ∈ A)) = #(avoiding F i) := by
    have h' : #(F.filter (fun A => i ∈ A)) + #(avoiding F i) = #F :=
      card_filter_add_card_filter_not (fun A => i ∈ A)
    omega
  unfold diversity
  constructor
  · intro i
    rw [← h i]
    exact Nat.sub_le_sub_left (le_sup (mem_univ i)) _
  obtain ⟨i,_,e⟩ := univ.exists_mem_eq_sup ⟨⟨0,hn⟩,mem_univ _⟩
    (fun i : Fin n => #(F.filter (fun A => i ∈ A)))
  exact ⟨i,by rw [e,h]⟩

theorem diversity_and_equality {n k : ℕ} (F : Finset (Finset (Fin n)))
    (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hu : ∀ A ∈ F, #A = k)
    (hf : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A, x ∈ B) :
    diversity F ≤ (n-3).choose (k-2) ∧
      (diversity F = (n-3).choose (k-2) ↔
        ∃ T : Finset (Fin n), #T = 3 ∧
          (∀ A ∈ F, 2 ≤ #(A ∩ T)) ∧
          (∀ A : Finset (Fin n), #A = k → #(A ∩ T) = 2 → A ∈ F)) := by
  obtain ⟨⟨i,h⟩,he⟩ := bound_and_structure hk hn hu hf
  obtain ⟨hm,j,hj⟩ := diversity_min F (by omega)
  have ub := (hm i).trans h
  refine ⟨ub,Iff.trans ?_ he⟩
  change diversity F = bound n k ↔ exactDiversity F k
  exact ⟨fun e => ⟨fun x => e.ge.trans (hm x),j,hj.symm.trans e⟩,
    fun g => le_antisymm ub (hj.symm ▸ g.1 j)⟩

end FranklWang
