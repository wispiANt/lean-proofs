module

public import Joined.Tree.CompletedMerge
public import Joined.Tree.GreedyCutoffs
public import Joined.Tree.GreedyOrders
public import Joined.Tree.GroupSizes

@[expose] public section

open Finset Window

namespace WindowTree

/-- The actual capped greedy experiment above the first completed groups
meets the hypothesis needed for the exceptional-pool repair. -/
theorem realized_completed_merge_at_start {m N n a b d K g L M J q : ℕ}
    {D : Family n} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hσ : univ.map σ = I) (hτ : Disjoint (univ.map τ) I)
    (ha : 0 < a) (hb : 0 < b) (hclip : 20*L ≤ M) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(a : ℤ)*M ≤ cap₁) (hcap₂ : -(b : ℤ)*M ≤ cap₂) :
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let test₁ := upperRankRepair D I a d (K+L) (J*a/q)
    let test₂ := upperRankRepair D I b d (K+L) (J*b/q)
    let parent := upperRankRepair D I (a+b) d (K+L) (J*(a+b)/q)
    let c := greedyRankCutoffs σ τ (a*K) (a*g) (b*K) (b*g)
      lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    (∀ z ∈ Icc lo₁ hi₁, 0 ≤ ((a*K : ℕ) : ℤ)+z ∧ 0 ≤ ((a*g : ℕ) : ℤ)-z) →
    (∀ z ∈ Icc lo₂ hi₂, 0 ≤ ((b*K : ℕ) : ℤ)+z ∧ 0 ≤ ((b*g : ℕ) : ℤ)-z) →
    (∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ (a*K) (a*g) t) → test₁ (chainPool σ τ (a*K) (a*g) z)) →
    (∀ z t, lo₂ < z → z ≤ t → t ≤ hi₂ →
      test₂ (chainBlock σ τ (((a*K : ℕ) : ℤ)+c.1).toNat (((a*g : ℕ) : ℤ)-c.1).toNat (b*K) (b*g) t) →
        test₂ (chainBlock σ τ (((a*K : ℕ) : ℤ)+c.1).toNat (((a*g : ℕ) : ℤ)-c.1).toNat (b*K) (b*g) z)) →
    c.1+c.2 ∈ Icc (-((a+b : ℕ) : ℤ)*M) (((a+b : ℕ) : ℤ)*L) ∧
      (parent (chainPool σ τ ((a+b)*K) ((a+b)*g) (c.1+c.2)) ∨
        c.1+c.2 ≤ -((a+b : ℕ) : ℤ)*L) := by
  intro lo₁ hi₁ lo₂ hi₂ test₁ test₂ parent c hsize₁ hsize₂ hn₁ hn₂
  have hd : Disjoint (univ.map σ) (univ.map τ) := hσ ▸ hτ.symm
  have hL : (0 : ℤ) ≤ L := by positivity
  have hM : (20 : ℤ)*L ≤ M := by exact_mod_cast hclip
  have hlow₁ : lo₁+hi₂ ≤ -((a+b : ℕ) : ℤ)*L := by
    dsimp [lo₁,hi₂]
    exact artificial_merge_offset (by exact_mod_cast ha) hL hM (by exact_mod_cast hba)
  have hlow₂ : hi₁+lo₂ ≤ -((a+b : ℕ) : ℤ)*L := by
    dsimp [hi₁,lo₂]
    rw [add_comm ((a : ℤ)*L), add_comm (a : ℤ) b]
    exact artificial_merge_offset (by exact_mod_cast hb) hL hM (by exact_mod_cast hab)
  have hparent (P Q : Row n) (hPQ : Disjoint P Q) (hP : test₁ P) (hQ : test₂ Q) :
      parent (P ∪ Q) := by
    obtain ⟨targets,repairs,hU,hdis,hrows,hR,hbudget⟩ := upperRankRepair_merge hPQ hP hQ
    refine ⟨targets,repairs,hU,hdis,hrows,hR,hbudget.trans ?_⟩
    rw [Nat.mul_add]
    exact Nat.div_add_div_le_add_div
  have hh₁ : lo₁ ≤ hi₁ := le_trans (show lo₁ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ hi₁ from mul_nonneg (by positivity) (by positivity))
  have hh₂ : lo₂ ≤ hi₂ := le_trans (show lo₂ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
      (show 0 ≤ hi₂ from mul_nonneg (by positivity) (by positivity))
  have h := greedyRankCutoffs_certificate_at_start σ τ hd (a*K) (a*g) (b*K) (b*g)
    lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ (-((a+b : ℕ) : ℤ)*L) test₁ test₂ parent
    hh₁ hcap₁ hh₂ hcap₂ hsize₁ hsize₂ hn₁ hparent hlow₁ hlow₂ hn₂
  change c.1+c.2 ∈ Icc (lo₁+lo₂) (hi₁+hi₂) ∧ _ at h
  rw [show lo₁+lo₂ = -((a+b : ℕ) : ℤ)*M by dsimp [lo₁,lo₂]; ring,
    show hi₁+hi₂ = ((a+b : ℕ) : ℤ)*L by dsimp [hi₁,hi₂]; ring,
    ← Nat.add_mul, ← Nat.add_mul] at h
  exact h


/-- The actual capped greedy experiment above the first completed groups
meets the hypothesis needed for the exceptional-pool repair. -/
theorem realized_completed_merge {m N n a b d K g L M J q : ℕ}
    {D : Family n} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hσ : univ.map σ = I) (hτ : Disjoint (univ.map τ) I)
    (ha : 0 < a) (hb : 0 < b) (hclip : 20*L ≤ M) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(a : ℤ)*M ≤ cap₁) (hcap₂ : -(b : ℤ)*M ≤ cap₂) :
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let test₁ := upperRankRepair D I a d (K+L) (J*a/q)
    let test₂ := upperRankRepair D I b d (K+L) (J*b/q)
    let parent := upperRankRepair D I (a+b) d (K+L) (J*(a+b)/q)
    let c := greedyRankCutoffs σ τ (a*K) (a*g) (b*K) (b*g)
      lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    (∀ z ∈ Icc lo₁ hi₁, 0 ≤ ((a*K : ℕ) : ℤ)+z ∧ 0 ≤ ((a*g : ℕ) : ℤ)-z) →
    (∀ z ∈ Icc lo₂ hi₂, 0 ≤ ((b*K : ℕ) : ℤ)+z ∧ 0 ≤ ((b*g : ℕ) : ℤ)-z) →
    (∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ (a*K) (a*g) t) → test₁ (chainPool σ τ (a*K) (a*g) z)) →
    (∀ s u z t, lo₂ < z → z ≤ t → t ≤ hi₂ →
      test₂ (chainBlock σ τ s u (b*K) (b*g) t) → test₂ (chainBlock σ τ s u (b*K) (b*g) z)) →
    c.1+c.2 ∈ Icc (-((a+b : ℕ) : ℤ)*M) (((a+b : ℕ) : ℤ)*L) ∧
      (parent (chainPool σ τ ((a+b)*K) ((a+b)*g) (c.1+c.2)) ∨
        c.1+c.2 ≤ -((a+b : ℕ) : ℤ)*L) := by
  intro lo₁ hi₁ lo₂ hi₂ test₁ test₂ parent c hsize₁ hsize₂ hn₁ hn₂
  exact realized_completed_merge_at_start σ τ I hσ hτ ha hb hclip hab hba cap₁ cap₂
    hcap₁ hcap₂ hsize₁ hsize₂ hn₁ (hn₂ _ _)

end WindowTree
