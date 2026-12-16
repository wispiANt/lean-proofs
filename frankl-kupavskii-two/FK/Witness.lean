module

public import FK.WitnessBall
public import FK.WitnessDistance

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k : ℕ} {a b : Fin n} {F : Finset (Finset (Fin n))}

theorem witness_update (hk : 2 ≤ k) (hn : n = 3*k+1) (hab : a ≠ b)
    (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F) (hd : (dPart F a b).Nonempty)
    (hf : hmSize n k < F.card) {d : ℕ} (hp : 1 ≤ d) (hd' : d ≤ k)
    (htrig : (n-2).choose (d-1) < (dPart F a b).card) :
    (2*k-1).choose (k-1) ≤ (dPart F a b).card + 2*(2*k-1-d).choose (k-1) := by
  have h : Witness.Data F k a b := ⟨hk,hn,hab,hu,ht,hd,hf⟩
  have sub : dPart F a b ⊆ ({a,b} : Finset (Fin n))ᶜ.powersetCard k := by
    intro X hx
    obtain ⟨xf,m⟩ := mem_dPart.mp hx
    exact mem_powersetCard.mpr ⟨subset_pair_compl.mpr m,hu X xf⟩
  obtain ⟨_,hx,_,hy,dist⟩ := witness_distance sub hp hd' (by
    rw [card_compl,card_pair hab,Fintype.card_fin]; exact htrig)
  exact h.two hx hy dist

end FK
