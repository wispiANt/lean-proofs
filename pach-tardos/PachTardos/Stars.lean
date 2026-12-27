module

public import PachTardos.Measure

@[expose] public section

namespace PT
open Finset
variable {n : ℕ} {p : Prob n} {A B : Family n} {i : Fin n}

lemma Winner.compare (h : Winner p 1 A B) (hp : capped p) (hi : top p i) :
    mass p A ≤ LST.μ (p i) A := by
  rw [← uniform]
  exact monotone_mass (interior hp) (fun _ => (interior hp i).2) hi
    (h.increasing hp (by have := i.isLt; omega))

lemma star_cross (i : Fin n) : cross 1 (cut {i} 0) (cut {i} 0) :=
  cut_cross (by simp)

lemma Winner.star (h : Winner p 1 A B) (hp : capped p) (hi : top p i) (hlt : p i < 1/2) :
    ∃ j, top p j ∧ A = cut {j} 0 ∧ B = A := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have h1 := h.compare hp hi
  have h2 := h.symm.compare hp hi
  have h3 := mul_le_mul h1 h2 (h.symm.positive hp hn).le ((h.positive hp hn).le.trans h1)
  have h4 := h.maximal _ _ (star_cross i)
  rw [star_mass,← sq] at h4
  obtain ⟨hu,he⟩ := LST.star_product (hp.2 i).1 hlt h.feasible
  obtain ⟨I,hI,hA,hB⟩ := he.mp (le_antisymm hu (h4.trans h3))
  obtain ⟨j,rfl⟩ := card_eq_one.mp hI
  have hh : LST.block 1 0 {j} = cut {j} 0 := by
    ext X
    by_cases hx : j ∈ X <;> simp [LST.block,hx]
  rw [hh] at hA hB
  refine ⟨j,fun k => (hi k).trans ?_,hA,hB.trans hA.symm⟩
  rw [hA,hB,star_mass] at h4
  nlinarith [(hp.2 j).1]

theorem star_bound (hp : capped p) (hi : top p i) (hlt : p i < 1/2) (hc : cross 1 A B) :
    mass p A * mass p B ≤ p i ^ 2 ∧
    (mass p A * mass p B = p i ^ 2 → ∃ j, top p j ∧ A = cut {j} 0 ∧ B = A) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨X,Y,h⟩ := winner_exists p hn
  obtain ⟨j,hj,hx,hy⟩ := h.star hp hi hlt
  have he : mass p X * mass p Y = p i ^ 2 := by
    rw [hy,hx,star_mass,le_antisymm (hi j) (hj i),sq]
  refine ⟨(h.maximal _ _ hc).trans he.le,fun hv => ?_⟩
  have hw : Winner p 1 A B := ⟨hc,fun C D hd => (h.maximal _ _ hd).trans (he.trans hv.symm).le⟩
  exact hw.star hp hi hlt
end PT
