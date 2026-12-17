module

public import Inducibility.Model

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ}

theorem pairs_map {m : ℕ} (x : Fin m → α) (f : Fin n ↪ Fin m) :
    (M.pairs (x ∘ f)).map (mapEmbedding f).toEmbedding =
      ((univ.map f).powersetCard 2).filter fun e => ∀ i ∈ e, ∀ j ∈ e, M.rel (x i) (x j) := by
  rw [powersetCard_map, filter_map]
  congr 1
  apply filter_congr
  intro e _
  simp [Function.comp, mapEmbedding]

theorem pairs_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (M.pairs (x ∘ σ)).card = (M.pairs x).card := by
  have h := congrArg Finset.card (M.pairs_map x σ.toEmbedding)
  rw [card_map, map_univ_equiv] at h
  exact h

theorem pairs_cons (v : α) (x : Fin n → α) :
    (M.pairs (Fin.cons v x : Fin (n+1) → α)).card =
      (M.pairs x).card + (M.hits v x).card := by
  let y : Fin (n+1) → α := Fin.cons v x
  have h := M.pairs_map y (Fin.succEmb n)
  have hxy : y ∘ (Fin.succEmb n) = x := by ext; simp [y]
  rw [hxy] at h
  have hold : ((M.pairs y).filter fun e => 0 ∉ e) =
      (M.pairs x).map (mapEmbedding (Fin.succEmb n)).toEmbedding := by
    rw [h]
    ext e
    have he : e ⊆ univ.map (Fin.succEmb n) ↔ 0 ∉ e := by
      constructor
      · intro a b
        simpa using a b
      · intro a i hi
        cases i using Fin.cases with
        | zero => contradiction
        | succ i => exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    simp only [pairs, mem_filter, mem_powersetCard, he, subset_univ, true_and]
    tauto
  have hnew : ((M.pairs y).filter fun e => 0 ∈ e).card = (M.hits v x).card := by
    symm
    apply card_bij (fun i _ => ({0, i.succ} : Finset (Fin (n+1))))
    · intro i hi
      have hi' := (mem_filter.mp hi).2
      simp [pairs, mem_powersetCard, y, M.refl, hi', M.symm hi']
      exact card_pair (Ne.symm (Fin.succ_ne_zero i))
    · intro i _ j _ hij
      have := show i.succ ∈ ({0,j.succ} : Finset (Fin (n+1))) from hij ▸
        (show i.succ ∈ ({0,i.succ} : Finset (Fin (n+1))) by simp)
      simpa using this
    · intro e he
      obtain ⟨hp,hz⟩ := mem_filter.mp he
      obtain ⟨hc,hr⟩ := mem_filter.mp hp
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hc).2
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · cases b using Fin.cases with
        | zero => contradiction
        | succ i =>
          exact ⟨i,mem_filter.mpr ⟨mem_univ _, by simpa [y] using hr 0 (by simp) i.succ (by simp)⟩,rfl⟩
      · cases a using Fin.cases with
        | zero => contradiction
        | succ i =>
          exact ⟨i,mem_filter.mpr ⟨mem_univ _, by simpa [y] using hr 0 (by simp) i.succ (by simp)⟩,
            Finset.pair_comm _ _⟩
  have ht := card_filter_add_card_filter_not (s := M.pairs y) (fun e => 0 ∈ e)
  rw [hnew, hold, card_map, add_comm] at ht
  exact ht.symm

end Inducibility.Model
