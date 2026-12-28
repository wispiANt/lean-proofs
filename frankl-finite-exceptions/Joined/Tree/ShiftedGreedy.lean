module

public import Joined.Tree.RealizedMerge
public import Joined.Tree.TreeOrderRoom

@[expose] public section

open Finset Window

namespace WindowTree

/-- Non-root capped greedy cutoffs for a shifted family certify an
actual completed merger or trigger its bad-pool repair. Nesting and
all position constraints are consequences of the available order lengths. -/
theorem shifted_completed_greedy {m N n r a b d K g L M J q : ℕ}
    {D : Family n} (hD : Shifted D) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (ha : 0 < a) (hb : 0 < b) (hclip : 20*L ≤ M) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(a : ℤ)*M ≤ cap₁) (hcap₂ : -(b : ℤ)*M ≤ cap₂) :
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let test₁ := upperRankRepair D (univ.map σ) a d (K+L) (J*a/q)
    let test₂ := upperRankRepair D (univ.map σ) b d (K+L) (J*b/q)
    let parent := upperRankRepair D (univ.map σ) (a+b) d (K+L) (J*(a+b)/q)
    let c := greedyRankCutoffs σ τ (a*K) (a*g) (b*K) (b*g)
      lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    c.1+c.2 ∈ Icc (-((a+b : ℕ) : ℤ)*M) (((a+b : ℕ) : ℤ)*L) ∧
      (parent (chainPool σ τ ((a+b)*K) ((a+b)*g) (c.1+c.2)) ∨
        c.1+c.2 ≤ -((a+b : ℕ) : ℤ)*L) := by
  intro lo₁ hi₁ lo₂ hi₂ test₁ test₂ parent c
  have hh₁ : lo₁ ≤ hi₁ := le_trans
    (show lo₁ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ hi₁ from mul_nonneg (by positivity) (by positivity))
  have hh₂ : lo₂ ≤ hi₂ := le_trans
    (show lo₂ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ hi₂ from mul_nonneg (by positivity) (by positivity))
  have ha₀ : hi₁ ∈ Icc lo₁ hi₁ := mem_Icc.mpr ⟨hh₁,le_rfl⟩
  have hb₀ : hi₂ ∈ Icc lo₂ hi₂ := mem_Icc.mpr ⟨hh₂,le_rfl⟩
  have hroom := greedy_room_of_group_size r a b K g L M m N
    hrows (by omega) hMK hMg hI hO
  have hc : c.1 ∈ Icc lo₁ hi₁ := by
    have h := lastPassing_bounds hh₁ (fun z => test₁ (chainPool σ τ (a*K) (a*g) z))
    exact mem_Icc.mpr ⟨le_min h.1 hcap₁,(min_le_left ..).trans h.2⟩
  have hnest₁ : ∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ (a*K) (a*g) t) → test₁ (chainPool σ τ (a*K) (a*g) z) := by
    simp_rw [← chainBlock_zero σ τ]
    refine completed_chainBlock_nesting σ τ hd hsep hD 0 0 (a*K) (a*g) lo₁ hi₁ ?_
    intro z hz
    let hz' := mem_Ioc.mp hz
    obtain ⟨hzi,hzo,hwi,hwo,hi,ho⟩ := hroom z hi₂ (mem_Icc.mpr ⟨hz'.1.le,hz'.2⟩) hb₀
    have hzI := Int.toNat_of_nonneg hzi
    have hzO := Int.toNat_of_nonneg hzo
    exact ⟨hzi,by omega,hzo,by omega⟩
  have hs₁ (z : ℤ) (hz : z ∈ Icc lo₁ hi₁) :
      0 ≤ ((a*K : ℕ) : ℤ)+z ∧ 0 ≤ ((a*g : ℕ) : ℤ)-z :=
    ⟨(hroom z hi₂ hz hb₀).1,(hroom z hi₂ hz hb₀).2.1⟩
  have hs₂ (w : ℤ) (hw : w ∈ Icc lo₂ hi₂) :
      0 ≤ ((b*K : ℕ) : ℤ)+w ∧ 0 ≤ ((b*g : ℕ) : ℤ)-w :=
    ⟨(hroom hi₁ w ha₀ hw).2.2.1,(hroom hi₁ w ha₀ hw).2.2.2.1⟩
  have hnest₂ := completed_chainBlock_nesting (rows := b) (d := d) (upper := K+L)
    (budget := J*b/q) σ τ hd hsep hD (((a*K : ℕ) : ℤ)+c.1).toNat
    (((a*g : ℕ) : ℤ)-c.1).toNat (b*K) (b*g) lo₂ hi₂ (fun w hw => by
      obtain ⟨_,_,hwi,hwo,hi,ho⟩ := hroom c.1 w hc
        (mem_Icc.mpr ⟨(mem_Ioc.mp hw).1.le,(mem_Ioc.mp hw).2⟩)
      exact ⟨hwi,hi,hwo,ho⟩)
  exact realized_completed_merge_at_start σ τ _ rfl hd.symm ha hb hclip hab hba
    cap₁ cap₂ hcap₁ hcap₂ hs₁ hs₂ hnest₁ hnest₂

end WindowTree
