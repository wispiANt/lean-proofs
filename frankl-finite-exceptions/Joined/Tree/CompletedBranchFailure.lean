module

public import Joined.Tree.CompletedFailureLaw
public import Joined.Tree.CompletedTreeEstimate

@[expose] public section

open Finset Window WindowMerge

namespace WindowTree
open WindowMerge

attribute [local instance] Classical.propDecidable

/-- On every readable non-root size, the prefix sizes at the repair
rank fit the orders. The masked root or unreadable charge is zero. -/
theorem completed_branch_failure_bounds (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n r : ℕ} (A : CompletedOrderData m N n),
        A.J = J → A.q = q → A.L ≤ A.M → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
        r*A.K ≤ m → 4*(r*A.g) ≤ 5*N →
        k₀ ≤ A.K-A.L → k₀ ≤ A.g+A.L →
        Shifted A.family → Disjoint (univ.map A.inside) (univ.map A.outside) →
        StrictMono A.inside → StrictMono A.outside →
        let δ := density (productSlice m N (A.K-A.L) (A.g+A.L))
          (· ∉ acceptedProductSlice A.inside A.outside A.family (A.K-A.L) (A.g+A.L))
        ∀ b : ℕ,
          completedBranchFailure A r b ≤
            16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 ∧
          (δ ≤ δ₀ → completedBranchFailure A r b ≤ δ^(κ*b)) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,hbad⟩ := completed_order_failure_bounds J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,?_⟩
  intro m N n r A hJA hqA hLM hMK hMg hI hO hk hg hD hd hσ hτ δ b
  unfold completedBranchFailure
  split_ifs with hb
  · let z := A.mid b
    have hA : A.lo b ≤ z ∧ z ≤ A.hi b := by
      have hL : (A.L : ℤ) ≤ A.M := by exact_mod_cast hLM
      have h₁ := mul_le_mul_of_nonneg_left hL (Int.natCast_nonneg b)
      have h₂ := mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg A.L)
      dsimp [z,CompletedOrderData.lo,CompletedOrderData.hi,CompletedOrderData.mid]
      constructor <;> nlinarith only [h₁,h₂]
    have h := completed_prefix_sizes A hb.2 hLM hMK hMg hI hO z (mem_Icc.mpr hA)
    have hLK : A.L ≤ A.K := by omega
    have hbi : b*(A.K-A.L) ≤ m := by
      have h' := h.2.1
      apply Int.ofNat_le.mp
      push_cast [Int.ofNat_sub hLK]
      dsimp [z,CompletedOrderData.mid] at h'
      linarith only [h']
    have hbo : b*(A.g+A.L) ≤ N := by
      have h' := h.2.2.2
      apply Int.ofNat_le.mp
      push_cast
      dsimp [z,CompletedOrderData.mid] at h'
      linarith only [h']
    have hb₂ : 2 ≤ b := by rw [hqA] at hb; omega
    have hi₂ : (A.K-A.L)+(A.K-A.L) ≤ m :=
      (by simpa only [two_mul] using Nat.mul_le_mul_right (A.K-A.L) hb₂ : _ ≤ _).trans hbi
    have ho₂ : (A.g+A.L)+(A.g+A.L) ≤ N :=
      (by simpa only [two_mul] using Nat.mul_le_mul_right (A.g+A.L) hb₂ : _ ≤ _).trans hbo
    exact hbad A b hJA hqA hLK hk hg hi₂ ho₂ (hqA ▸ hb.1) hbi hbo hD hd hσ hτ
  · have hδ' : 0 ≤ δ := by dsimp [δ,density]; positivity
    exact ⟨by positivity,fun _ => Real.rpow_nonneg hδ' _⟩

end WindowTree

namespace WindowTree

/-- The actual geometric branch charges have exactly the finite sum
from §25.2, with no charge for a bad pool at the unread root. -/
theorem actual_grouped_branch_charge {m N n r B : ℕ} (A : CompletedOrderData m N n)
    (hq : 20 ≤ A.q) (hr : A.q*A.q ≤ r) (hJ : 2 ≤ A.J)
    (E C c κ δ : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hsmall : δ^(κ/2) ≤ 1/2) (hB : 2 ≤ (κ/2)*B)
    (hfail : ∀ b,
      completedBranchFailure A r b ≤ 16*(δ/(b : ℝ)^(A.J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 ∧
      (B ≤ b → completedBranchFailure A r b ≤ δ^(κ*b))) :
    let t := groupedIntervalShape A.q (r%A.q) 0 (r/A.q) (r/A.q)
    maximumBranchCharge (fun u => E*(u.rows : ℝ)^(-83/200 : ℝ)+2*A.M*completedBranchFailure A r u.rows) t ≤
      E*(A.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
        2*A.M*(80*(δ/(A.q : ℝ)^(A.J-1))+((C*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c 1)) := by
  intro t
  have hq' : 0 < A.q := by omega
  have hcnt : 0 < r/A.q := hq'.trans_le ((Nat.le_div_iff_mul_le hq').mpr hr)
  have hg : GroupBranchGrowth A.q t :=
    groupedIntervalShape_growth A.q (r%A.q) 0 (r/A.q) (r/A.q) (by omega) hcnt
  refine completed_branch_charge_bound t A.J A.q B hq' hJ
    (fun u => completedBranchFailure A r u.rows)
    (fun u => E*(u.rows : ℝ)^(-83/200 : ℝ)) A.M E C c κ δ
    (by positivity) hE hC hκ hδ hδ₁ hsmall hB ?_ (fun _ => le_rfl)
    (fun u => (hfail u.rows).1) (fun u => (hfail u.rows).2)
  intro path hp i hi
  have h := grouped_branch_geometric A.q t hg path hp i (mem_range.mp hi)
  refine ⟨h,?_⟩
  have hq₄ : (4 : ℝ) ≤ A.q := by exact_mod_cast (show 4 ≤ A.q by omega)
  have hbase := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/4 by norm_num) i
  rw [show (1 : ℝ)+1/4 = 5/4 by norm_num] at hbase
  have ht := mul_le_mul hq₄ hbase (by positivity : 0 ≤ (1 : ℝ)+(i : ℝ)*(1/4))
    (by positivity : 0 ≤ (A.q : ℝ))
  exact_mod_cast (show (i : ℝ) ≤ (path.getD i (.leaf 0)).rows by linarith only [h,ht])

end WindowTree
