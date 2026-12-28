module

public import Joined.Tree.GreedyOrders

@[expose] public section

open Finset Window

namespace WindowTree

/-- Contiguous inside and outside blocks after two specified numbers
of previously used labels. -/
def chainBlock {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (s t K g : ℕ) (z : ℤ) : Row n :=
  orderInterval σ s ((K : ℤ)+z).toNat ∪ orderInterval τ t ((g : ℤ)-z).toNat

/-- The first cutoff is read from the beginning of both orders. The
second is read from the first unused positions determined by that
cutoff. Each cutoff is capped at its own independently chosen rank. -/
noncomputable def greedyRankCutoffs {m N n : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K₁ g₁ K₂ g₂ : ℕ) (lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ : ℤ)
    (test₁ test₂ : Row n → Prop) : ℤ × ℤ :=
  let z₁ := min (lastPassing lo₁ hi₁ (fun z => test₁ (chainPool σ τ K₁ g₁ z))) cap₁
  let s := ((K₁ : ℤ)+z₁).toNat
  let t := ((g₁ : ℤ)-z₁).toNat
  let z₂ := min (lastPassing lo₂ hi₂ (fun z => test₂ (chainBlock σ τ s t K₂ g₂ z))) cap₂
  (z₁,z₂)

/-- Each capped cutoff certifies its chain test above the artificial
bottom. This uses the nesting of the underlying rank tests. -/
theorem capped_chain_success (lo hi cap : ℤ) (hlo : lo ≤ hi) (hcap : lo ≤ cap)
    (test : ℤ → Prop)
    (hn : ∀ z t, lo < z → z ≤ t → t ≤ hi → test t → test z) :
    let z := min (lastPassing lo hi test) cap
    z ∈ Icc lo hi ∧ (z = lo ∨ test z) := by
  intro z
  have ht := lastPassing_bounds hlo test
  have hz : z ∈ Icc lo hi := mem_Icc.mpr ⟨le_min ht.1 hcap,(min_le_left ..).trans ht.2⟩
  refine ⟨hz,?_⟩
  by_cases h : z = lo
  · exact Or.inl h
  · have hz' : z ∈ Ioc lo hi := mem_Ioc.mpr
      ⟨lt_of_le_of_ne (mem_Icc.mp hz).1 (Ne.symm h),(mem_Icc.mp hz).2⟩
    exact Or.inr ((lastPassing_survival test hz' hn).mp (min_le_left ..))

/-- The actual two child blocks at valid ranks have disjoint labels and
join to the pool for the summed rank. -/
theorem chainBlock_join {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (K₁ g₁ K₂ g₂ : ℕ) (z₁ z₂ : ℤ)
    (hi₁ : 0 ≤ (K₁ : ℤ)+z₁) (ho₁ : 0 ≤ (g₁ : ℤ)-z₁)
    (hi₂ : 0 ≤ (K₂ : ℤ)+z₂) (ho₂ : 0 ≤ (g₂ : ℤ)-z₂) :
    let P := chainPool σ τ K₁ g₁ z₁
    let Q := chainBlock σ τ ((K₁ : ℤ)+z₁).toNat ((g₁ : ℤ)-z₁).toNat K₂ g₂ z₂
    Disjoint P Q ∧ P ∪ Q = chainPool σ τ (K₁+K₂) (g₁+g₂) (z₁+z₂) := by
  intro P Q
  have h := greedy_blocks_join σ τ hd ((K₁ : ℤ)+z₁).toNat ((g₁ : ℤ)-z₁).toNat
    ((K₂ : ℤ)+z₂).toNat ((g₂ : ℤ)-z₂).toNat
  refine ⟨h.1, h.2.trans ?_⟩
  unfold chainPool
  congr 2 <;> push_cast <;> omega

/-- The realized capped greedy rank sum gives a certified parent test
or lies below the repair rank. The hypotheses expose the exact nesting
conditions and the deterministic rule for an artificial bottom. -/
theorem greedyRankCutoffs_certificate_at_start {m N n : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (K₁ g₁ K₂ g₂ : ℕ) (lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ mid : ℤ)
    (test₁ test₂ parent : Row n → Prop)
    (hlo₁ : lo₁ ≤ hi₁) (hcap₁ : lo₁ ≤ cap₁) (hlo₂ : lo₂ ≤ hi₂) (hcap₂ : lo₂ ≤ cap₂)
    (hsize₁ : ∀ z ∈ Icc lo₁ hi₁, 0 ≤ (K₁ : ℤ)+z ∧ 0 ≤ (g₁ : ℤ)-z)
    (hsize₂ : ∀ z ∈ Icc lo₂ hi₂, 0 ≤ (K₂ : ℤ)+z ∧ 0 ≤ (g₂ : ℤ)-z)
    (hn₁ : ∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ K₁ g₁ t) → test₁ (chainPool σ τ K₁ g₁ z))
    (hparent : ∀ P Q, Disjoint P Q → test₁ P → test₂ Q → parent (P ∪ Q))
    (hbottom₁ : lo₁+hi₂ ≤ mid) (hbottom₂ : hi₁+lo₂ ≤ mid) :
    let c := greedyRankCutoffs σ τ K₁ g₁ K₂ g₂ lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    (∀ z t, lo₂ < z → z ≤ t → t ≤ hi₂ →
      test₂ (chainBlock σ τ ((K₁ : ℤ)+c.1).toNat ((g₁ : ℤ)-c.1).toNat K₂ g₂ t) →
        test₂ (chainBlock σ τ ((K₁ : ℤ)+c.1).toNat ((g₁ : ℤ)-c.1).toNat K₂ g₂ z)) →
    c.1+c.2 ∈ Icc (lo₁+lo₂) (hi₁+hi₂) ∧
      (parent (chainPool σ τ (K₁+K₂) (g₁+g₂) (c.1+c.2)) ∨ c.1+c.2 ≤ mid) := by
  intro c hn₂
  let z := c.1
  let w := c.2
  let s := ((K₁ : ℤ)+z).toNat
  let t := ((g₁ : ℤ)-z).toNat
  obtain ⟨hz, hzpass⟩ := capped_chain_success lo₁ hi₁ cap₁ hlo₁ hcap₁
    (fun u => test₁ (chainPool σ τ K₁ g₁ u)) hn₁
  change z ∈ Icc lo₁ hi₁ at hz
  change z = lo₁ ∨ test₁ (chainPool σ τ K₁ g₁ z) at hzpass
  obtain ⟨hw, hwpass⟩ := capped_chain_success lo₂ hi₂ cap₂ hlo₂ hcap₂
    (fun u => test₂ (chainBlock σ τ s t K₂ g₂ u)) hn₂
  change w ∈ Icc lo₂ hi₂ at hw
  change w = lo₂ ∨ test₂ (chainBlock σ τ s t K₂ g₂ w) at hwpass
  have hzb := mem_Icc.mp hz
  have hwb := mem_Icc.mp hw
  change z+w ∈ Icc (lo₁+lo₂) (hi₁+hi₂) ∧
    (parent (chainPool σ τ (K₁+K₂) (g₁+g₂) (z+w)) ∨ z+w ≤ mid)
  refine ⟨mem_Icc.mpr ⟨add_le_add hzb.1 hwb.1,add_le_add hzb.2 hwb.2⟩,?_⟩
  rcases hzpass with he | hzpass
  · right; omega
  rcases hwpass with he | hwpass
  · right; omega
  obtain ⟨hj,he⟩ := chainBlock_join σ τ hd K₁ g₁ K₂ g₂ z w
    (hsize₁ z hz).1 (hsize₁ z hz).2 (hsize₂ w hw).1 (hsize₂ w hw).2
  exact Or.inl (he ▸ hparent _ _ hj hzpass hwpass)


/-- The realized capped greedy rank sum gives a certified parent test
or lies below the repair rank. The hypotheses expose the exact nesting
conditions and the deterministic rule for an artificial bottom. -/
theorem greedyRankCutoffs_certificate {m N n : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (K₁ g₁ K₂ g₂ : ℕ) (lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ mid : ℤ)
    (test₁ test₂ parent : Row n → Prop)
    (hlo₁ : lo₁ ≤ hi₁) (hcap₁ : lo₁ ≤ cap₁) (hlo₂ : lo₂ ≤ hi₂) (hcap₂ : lo₂ ≤ cap₂)
    (hsize₁ : ∀ z ∈ Icc lo₁ hi₁, 0 ≤ (K₁ : ℤ)+z ∧ 0 ≤ (g₁ : ℤ)-z)
    (hsize₂ : ∀ z ∈ Icc lo₂ hi₂, 0 ≤ (K₂ : ℤ)+z ∧ 0 ≤ (g₂ : ℤ)-z)
    (hn₁ : ∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ K₁ g₁ t) → test₁ (chainPool σ τ K₁ g₁ z))
    (hn₂ : ∀ a b z t, lo₂ < z → z ≤ t → t ≤ hi₂ →
      test₂ (chainBlock σ τ a b K₂ g₂ t) → test₂ (chainBlock σ τ a b K₂ g₂ z))
    (hparent : ∀ P Q, Disjoint P Q → test₁ P → test₂ Q → parent (P ∪ Q))
    (hbottom₁ : lo₁+hi₂ ≤ mid) (hbottom₂ : hi₁+lo₂ ≤ mid) :
    let c := greedyRankCutoffs σ τ K₁ g₁ K₂ g₂ lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    c.1+c.2 ∈ Icc (lo₁+lo₂) (hi₁+hi₂) ∧
      (parent (chainPool σ τ (K₁+K₂) (g₁+g₂) (c.1+c.2)) ∨ c.1+c.2 ≤ mid) := by
  intro c
  exact greedyRankCutoffs_certificate_at_start σ τ hd K₁ g₁ K₂ g₂
    lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ mid test₁ test₂ parent
    hlo₁ hcap₁ hlo₂ hcap₂ hsize₁ hsize₂ hn₁ hparent hbottom₁ hbottom₂ (hn₂ _ _)

end WindowTree
