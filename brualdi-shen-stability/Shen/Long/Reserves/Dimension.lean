module

public import Shen.Long.Reserves.Simplex
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {k n : ℕ} {A : Board (2*k) n}

def upper (m : ℕ) := univ.filter fun p : Fin m × Fin m => p.1 < p.2

theorem upper_bound (m : ℕ) : (upper m).card * 2 ≤ m*m := by
  let f (p : ↥(upper m) × Bool) := if p.2 then p.1.val else p.1.val.swap
  have hi : Function.Injective f := by
    rintro ⟨⟨⟨i,j⟩,hij⟩,a⟩ ⟨⟨⟨u,v⟩,huv⟩,b⟩
    have h : i < j := (mem_filter.mp hij).2
    have h' : u < v := (mem_filter.mp huv).2
    cases a <;> cases b <;> simp [f] <;> intros <;> omega
  simpa using Fintype.card_le_of_injective f hi

abbrev Constraints (G : Groups A) :=
  ↥(upper (2*k)) ⊕ (↥(crossings A G.x G.y G.ref) × Bool)

theorem dimension (hA : Balanced A) (hk : 2 ≤ k) (G : Groups A) :
    Fintype.card (Constraints G) < (2*k)^2 := by
  have h (x : Fin (2*k)) : ((side A x G.ref).erase x).card =
      (side A x G.ref).card - 1 := by
    rw [card_erase_of_mem (by simp [side])]
  unfold Constraints
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe, crossings,card_product,h,h]
  have hu := upper_bound (2*k)
  rw [side_card hA,side_card hA]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2+a-1 = 1+a by omega]
  ring_nf at hu ⊢
  omega

end BrualdiShen.Long.Reserves
