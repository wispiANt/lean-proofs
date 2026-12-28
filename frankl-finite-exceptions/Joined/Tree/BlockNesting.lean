module

public import Joined.Tree.GreedyCutoffs

@[expose] public section

open Finset Window

namespace WindowTree

/-- Increasing a block's length by one inserts its next position. -/
theorem orderInterval_insert {m n : ℕ} (σ : Fin m ↪ Fin n) (a k : ℕ) (hk : a+k < m) :
    let x := σ ⟨a+k,hk⟩
    x ∉ orderInterval σ a k ∧ orderInterval σ a (k+1) = insert x (orderInterval σ a k) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := mem_map.mp hx
    have hs := (mem_filter.mp hi).2.2
    have hpos : i = ⟨a+k,hk⟩ := σ.injective he
    rw [hpos] at hs
    change a+k < a+k at hs
    omega
  · change orderInterval σ a (k+1) = insert (σ ⟨a+k,hk⟩) (orderInterval σ a k)
    rw [orderInterval,orderInterval,← map_insert]
    apply congrArg (map σ)
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega

/-- Consecutive valid ranks of a contiguous block differ by precisely
one exchange from its inside order to its outside order. -/
theorem chainBlock_adjacent_exchange {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (s u K g : ℕ) (z : ℤ)
    (hI₀ : 0 ≤ (K : ℤ)+(z-1)) (hI₁ : (s : ℤ)+K+z ≤ m)
    (hO₀ : 0 ≤ (g : ℤ)-z) (hO₁ : (u : ℤ)+g-(z-1) ≤ N) :
    ∃ x ∈ univ.map σ, ∃ y ∈ univ.map τ,
      x ∈ chainBlock σ τ s u K g z ∧ y ∉ chainBlock σ τ s u K g z ∧
        chainBlock σ τ s u K g (z-1) = rightShift (chainBlock σ τ s u K g z) x y := by
  let a := ((K : ℤ)+(z-1)).toNat
  let b := ((g : ℤ)-z).toNat
  have hsa : s+a < m := by dsimp [a]; omega
  have hub : u+b < N := by dsimp [b]; omega
  let x := σ ⟨s+a,hsa⟩
  let y := τ ⟨u+b,hub⟩
  have hx : x ∈ univ.map σ := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have hy : y ∈ univ.map τ := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have hx' : x ∉ orderInterval τ u b := fun h => disjoint_left.mp hd hx
    (map_subset_map.mpr (subset_univ _) h)
  have hy' : y ∉ orderInterval σ s a := fun h => disjoint_left.mp hd
    (map_subset_map.mpr (subset_univ _) h) hy
  have hxy : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  obtain ⟨hxa,hexa⟩ := orderInterval_insert σ s a hsa
  obtain ⟨hyb,heyb⟩ := orderInterval_insert τ u b hub
  have ha : ((K : ℤ)+z).toNat = a+1 := by dsimp [a]; omega
  have hb : ((g : ℤ)-(z-1)).toNat = b+1 := by dsimp [b]; omega
  refine ⟨x,hx,y,hy,?_⟩
  change x ∈ orderInterval σ s ((K : ℤ)+z).toNat ∪ orderInterval τ u b ∧
    y ∉ orderInterval σ s ((K : ℤ)+z).toNat ∪ orderInterval τ u b ∧
      orderInterval σ s a ∪ orderInterval τ u ((g : ℤ)-(z-1)).toNat =
        rightShift (orderInterval σ s ((K : ℤ)+z).toNat ∪ orderInterval τ u b) x y
  rw [ha,hb,hexa,heyb]
  change x ∈ insert x (orderInterval σ s a) ∪ orderInterval τ u b ∧
    y ∉ insert x (orderInterval σ s a) ∪ orderInterval τ u b ∧ _
  refine ⟨mem_union_left _ (mem_insert_self ..), ?_,?_⟩
  · have hyb' : y ∉ orderInterval τ u b := hyb
    simp [hxy.symm,hy',hyb']
  · ext i
    simp only [rightShift,mem_insert,mem_erase,mem_union]
    grind

/-- The repair test on the actual second block is nested as a
consequence of shiftedness, including when the block starts after an
offset chosen by the first cutoff. -/
theorem completed_chainBlock_nesting {m N n rows d upper budget : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hD : Shifted D) (s u K g : ℕ) (lo hi : ℤ)
    (hsize : ∀ z ∈ Ioc lo hi, 0 ≤ (K : ℤ)+z ∧ (s : ℤ)+K+z ≤ m ∧
      0 ≤ (g : ℤ)-z ∧ (u : ℤ)+g-z ≤ N) :
    let pass z := upperRankRepair D (univ.map σ) rows d upper budget (chainBlock σ τ s u K g z)
    ∀ z t, lo < z → z ≤ t → t ≤ hi → pass t → pass z := by
  intro pass z t hz hzt hthi
  have hstep (i : ℤ) (hli : lo < i) (hih : i ≤ hi)
      (hpass : i = lo ∨ pass i) : i-1 = lo ∨ pass (i-1) := by
    by_cases h : i-1 = lo
    · exact Or.inl h
    · have hi₀ := hsize (i-1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have hi₁ := hsize i (mem_Ioc.mpr ⟨hli,hih⟩)
      obtain ⟨x,hx,y,hy,hx',hy',h⟩ := chainBlock_adjacent_exchange σ τ hd s u K g i
        hi₀.1 hi₁.2.1 hi₁.2.2.1 hi₀.2.2.2
      apply Or.inr
      change upperRankRepair D (univ.map σ) rows d upper budget (chainBlock σ τ s u K g (i-1))
      rw [h]
      exact upperRankRepair_shift hD hx' hy' (hsep x hx y hy) (fun _ => hx)
        (hpass.resolve_left (by omega))
  have h := nested_from_steps lo hi (fun z => z = lo ∨ pass z) hstep z t hz.le hzt hthi
  exact fun ht => (h (Or.inr ht)).resolve_left (by omega)

/-- A prefix is the zero-start contiguous block. -/
theorem chainBlock_zero {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g : ℕ) (z : ℤ) : chainBlock σ τ 0 0 K g z = chainPool σ τ K g z := by
  simp [chainBlock,chainPool,orderInterval,orderPrefix]

end WindowTree
