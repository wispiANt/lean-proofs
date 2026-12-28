module

public import Joined.Tree.RootCutoffs

@[expose] public section

open Finset Window

namespace WindowTree

/-- Deleted inside labels are charged as uncovered labels at the root.
Their removal reduces the available inside gap by the same amount. -/
theorem root_repair_contradiction_deleted {a : Parameters} {D : Family a.n}
    {m N K z ai bi ao bo deleted : ℕ} (hD : Admissible a D)
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ \ ((univ.map σ) ∪ (univ.map τ))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*K) (hcut : ai+bi = a.r*K+z)
    (hz : z+deleted ≤ a.t) (ho : N ≤ ao+bo)
    (pre post : Fin a.r → Row a.n) (hpost : ∀ i, post i ∈ D)
    (hcover : (orderPrefix σ ai ∪ orderSuffix σ bi) ∪
      (orderPrefix τ ao ∪ orderSuffix τ bo) ⊆ univ.biUnion pre)
    (hrepair : (∑ i, (pre i \ post i).card) < z) : False := by
  let pool := (orderPrefix σ ai ∪ orderSuffix σ bi) ∪
    (orderPrefix τ ao ∪ orderSuffix τ bo)
  let W := (univ.map σ) ∪ (univ.map τ)
  let lost := univ.biUnion fun i => pre i \ post i
  let uncovered : Row a.n := univ.filter fun x => ∀ i, x ∉ post i
  have hgap : (W \ pool).card ≤ m-(ai+bi) :=
    rootParts_missing_from_union σ τ (by omega) ho
  have hu₀ : (univ \ pool).card ≤ deleted+(W \ pool).card := by
    have hsubset : univ \ pool ⊆ (univ \ W) ∪ (W \ pool) := by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_sdiff.mp hx
      by_cases h : x ∈ W
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hp⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have h := (card_le_card hsubset).trans (card_union_le _ _)
    rwa [hparts] at h
  have hs : uncovered ⊆ (univ \ pool) ∪ lost := by
    intro x hx
    by_cases hp : x ∈ pool
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hcover hp)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,(mem_filter.mp hx).2 i⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hp⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hl : lost.card ≤ ∑ i, (pre i \ post i).card := card_biUnion_le
  have ha : a.t ≤ uncovered.card := hD.2 post hpost
  omega

/-- Completed-group certificates use a common budget at the root
even when the initial inside labels have been removed. -/
theorem completed_root_contradiction_deleted {a : Parameters} {D : Family a.n}
    (hD : Admissible a D) {m N K z a₁ a₂ b₁ b₂ r₁ r₂ upper budget₁ budget₂ deleted : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ \ ((univ.map σ) ∪ (univ.map τ))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*K) (hcut : a₁+a₂ = a.r*K+z)
    (hz : z+deleted ≤ a.t) (ho : N ≤ b₁+b₂) (hr : r₁+r₂ = a.r)
    (hb : budget₁+budget₂ < z)
    (h₁ : upperRankRepair D (univ.map σ) r₁ a.d upper budget₁
      (orderPrefix σ a₁ ∪ orderPrefix τ b₁))
    (h₂ : upperRankRepair D (univ.map σ) r₂ a.d upper budget₂
      (orderSuffix σ a₂ ∪ orderSuffix τ b₂)) : False := by
  obtain ⟨r,t,n,d⟩ := a
  change r₁+r₂ = r at hr
  subst r
  obtain ⟨X,Y,hX,_,_,hY,hB₁⟩ := h₁
  obtain ⟨Z,W,hZ,_,_,hW,hB₂⟩ := h₂
  let pre : Fin (r₁+r₂) → Row n := Fin.addCases X Z
  let post : Fin (r₁+r₂) → Row n := Fin.addCases Y W
  refine root_repair_contradiction_deleted hD σ τ hparts hwidth hcut hz ho pre post ?_ ?_ ?_
  · intro i
    exact Fin.addCases (fun j => by simpa [post] using hY j)
      (fun j => by simpa [post] using hW j) i
  · intro x hx
    have h : x ∈ univ.biUnion X ∨ x ∈ univ.biUnion Z := by
      rw [hX,hZ]
      grind
    rcases h with h | h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Fin.castAdd r₂ i,mem_univ _,by simpa [pre] using hi⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Fin.natAdd r₁ i,mem_univ _,by simpa [pre] using hi⟩
  · rw [Fin.sum_univ_add]
    exact (by simpa [pre,post] using add_le_add hB₁ hB₂ :
      (∑ i : Fin r₁, (pre (Fin.castAdd r₂ i) \ post (Fin.castAdd r₂ i)).card) +
        (∑ i : Fin r₂, (pre (Fin.natAdd r₁ i) \ post (Fin.natAdd r₁ i)).card) ≤
          budget₁+budget₂).trans_lt hb


/-- Opposite root orders with nested completed-group tests. Any sum at
least the threshold can be lowered to that threshold using real
certificates on both sides, and therefore contradicts admissibility. -/
theorem completed_root_cutoffs_deleted {a : Parameters} {D : Family a.n} (hD : Admissible a D)
    {m N K g z₀ r₁ r₂ upper budget₁ budget₂ deleted : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ \ ((univ.map σ) ∪ (univ.map τ))).card = deleted)
    (hwidth : m+deleted = a.t + a.r * K) (hg : N + z₀ ≤ a.r * g)
    (hz₀ : 0 < z₀) (hzt : z₀+deleted ≤ a.t) (hr : r₁ + r₂ = a.r)
    (hbudget : budget₁ + budget₂ < z₀)
    (lo₁ lo₂ x y : ℤ) (hlox : lo₁ ≤ x) (hloy : lo₂ ≤ y)
    (hlo : lo₁ + lo₂ + 2 ≤ z₀)
    (hbottom₁ : x = lo₁ → x + y ≤ 0) (hbottom₂ : y = lo₂ → x + y ≤ 0)
    (h₁ : ∀ s : ℤ, lo₁ < s → s ≤ x →
      0 ≤ (r₁ : ℤ)*K+s ∧ 0 ≤ (r₁ : ℤ)*g-s ∧
      upperRankRepair D (univ.map σ) r₁ a.d upper budget₁
        (orderPrefix σ ((r₁ : ℤ)*K+s).toNat ∪ orderPrefix τ ((r₁ : ℤ)*g-s).toNat))
    (h₂ : ∀ t : ℤ, lo₂ < t → t ≤ y →
      0 ≤ (r₂ : ℤ)*K+t ∧ 0 ≤ (r₂ : ℤ)*g-t ∧
      upperRankRepair D (univ.map σ) r₂ a.d upper budget₂
        (orderSuffix σ ((r₂ : ℤ)*K+t).toNat ∪ orderSuffix τ ((r₂ : ℤ)*g-t).toNat)) :
    x + y < z₀ := by
  by_contra! hbad
  have hx : lo₁ + 1 ≤ x := by
    by_contra! h
    have hx' : x = lo₁ := by omega
    have := hbottom₁ hx'
    omega
  have hy : lo₂ + 1 ≤ y := by
    by_contra! h
    have hy' : y = lo₂ := by omega
    have := hbottom₂ hy'
    omega
  obtain ⟨s, t, hs₁, hs₂, ht₁, ht₂, hst⟩ := lower_root_cutoffs hx hy (by omega) hbad
  obtain ⟨hsI, hsO, hs⟩ := h₁ s (by omega) hs₂
  obtain ⟨htI, htO, ht⟩ := h₂ t (by omega) ht₂
  have hcut : (((r₁ : ℤ)*K+s).toNat + ((r₂ : ℤ)*K+t).toNat) = a.r * K + z₀ := by
    have hsum : ((r₁ : ℤ)*K+s) + ((r₂ : ℤ)*K+t) = (a.r : ℤ) * K + z₀ := by
      have hr' : (r₁ : ℤ) + r₂ = a.r := by exact_mod_cast hr
      linear_combination K * hr' + hst
    have hh : ((((r₁ : ℤ)*K+s).toNat : ℕ) : ℤ) +
        ((((r₂ : ℤ)*K+t).toNat : ℕ) : ℤ) = (a.r : ℤ)*K + z₀ := by
      rwa [Int.toNat_of_nonneg hsI, Int.toNat_of_nonneg htI]
    exact_mod_cast hh
  have ho : N ≤ ((r₁ : ℤ)*g-s).toNat + ((r₂ : ℤ)*g-t).toNat := by
    have hsum : (N : ℤ) ≤ ((r₁ : ℤ)*g-s) + ((r₂ : ℤ)*g-t) := by
      have hr' : (r₁ : ℤ) + r₂ = a.r := by exact_mod_cast hr
      have hg' : (N : ℤ) + z₀ ≤ (a.r : ℤ) * g := by exact_mod_cast hg
      nlinarith [congrArg (fun w : ℤ => w * g) hr']
    have hh : (N : ℤ) ≤ ((((r₁ : ℤ)*g-s).toNat : ℕ) : ℤ) +
        ((((r₂ : ℤ)*g-t).toNat : ℕ) : ℤ) := by
      rwa [Int.toNat_of_nonneg hsO, Int.toNat_of_nonneg htO]
    exact_mod_cast hh
  exact completed_root_contradiction_deleted hD σ τ hparts hwidth hcut hzt ho hr hbudget hs ht

end WindowTree
