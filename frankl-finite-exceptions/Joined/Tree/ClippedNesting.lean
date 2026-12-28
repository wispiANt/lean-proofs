module

public import Joined.Tree.ClippedBottom

@[expose] public section

open Finset Window

namespace WindowTree

/-- Within an incomplete group, the actual clipped partition test
is nested all the way down to its bottom. -/
theorem clipped_chainBlock_nesting {m N n b K g M L : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hD : Shifted D) (hMK : M ≤ K) (s u : ℕ) :
    let lo := -(b : ℤ)*M
    let hi := (b : ℤ)*L
    let pass z := clippedPartition D (univ.map σ) b (K+g) (K-M) (K+L)
      (chainBlock σ τ s u (b*K) (b*g) z)
    (∀ z ∈ Icc lo hi, 0 ≤ ((b*K : ℕ) : ℤ)+z ∧ (s : ℤ)+(b*K : ℕ)+z ≤ m ∧
      0 ≤ ((b*g : ℕ) : ℤ)-z ∧ (u : ℤ)+(b*g : ℕ)-z ≤ N) →
    ∀ z t, lo ≤ z → z ≤ t → t ≤ hi → pass t → pass z := by
  intro lo hi pass hsize
  refine nested_from_steps lo hi pass ?_
  intro z hzl hzh htest
  have hprev := hsize (z-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hcur := hsize z (mem_Icc.mpr ⟨hzl.le,hzh⟩)
  obtain ⟨x,hx,y,hy,hx',hy',he⟩ := chainBlock_adjacent_exchange σ τ hd s u (b*K) (b*g) z
    hprev.1 hcur.2.1 hcur.2.2.1 hprev.2.2.2
  have hroom : b*(K-M) < ((chainBlock σ τ s u (b*K) (b*g) z) ∩ univ.map σ).card := by
    rw [chainBlock_inside_card σ τ hd s u z (by omega)]
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg hcur.1]
    dsimp [lo] at hzl
    push_cast [Int.ofNat_sub hMK]
    nlinarith only [hzl]
  change clippedPartition D (univ.map σ) b (K+g) (K-M) (K+L)
    (chainBlock σ τ s u (b*K) (b*g) (z-1))
  rw [he]
  exact clippedPartition_shift_in_pool hD htest hx' hy' (hsep _ hx _ hy)
    (fun _ => hx) (fun j hj _ => hsep j (mem_inter.mp hj).2 y hy) (fun _ _ => hroom)

end WindowTree
