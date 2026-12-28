module

public import Joined.HiddenFieldCoordinates
public import Joined.HiddenFieldDegreeDrift
public import Joined.HiddenFieldSpectralMargin

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

private theorem hidden_avoiding_mean_eq {n d : ℕ} (X : Row n) (f : Row n → ℝ) :
    (𝔼 Y ∈ hiddenPartRows .avoids d X, f Y) =
      Last.disMean (univ : Row n) d f X := by
  have h : hiddenPartRows .avoids d X = Xᶜ.powersetCard d := by
    ext Y
    simp only [hiddenPartRows,mem_filter,slice,mem_powersetCard,subset_univ,true_and]
    have H : Disjoint X Y ↔ Y ⊆ Xᶜ := by
      rw [disjoint_left]
      exact ⟨fun h x hx => mem_compl.mpr (fun hx' => h hx' hx),
        fun h x hx hy => mem_compl.mp (h hy) hx⟩
    rw [H,and_comm]
  rw [h,Last.disMean_eq,dis_apply]
  rfl

private theorem level_of_res_mem' {n k j : ℕ} {g : Row n → ℝ}
    (hg : res (univ : Row n) k g ∈ Last.Lev.L (univ : Row n) k j) :
    Last.Level (univ : Row n) k j g := by
  obtain ⟨⟨w,hw⟩,ho⟩ := mem_level hg
  refine ⟨⟨w,fun X hX => (ext_res g hX).symm.trans (hw X hX)⟩,?_⟩
  intro J hJ hJi
  exact (sum_congr rfl (fun X hX => (ext_res g (mem_filter.mp hX).1).symm)).trans
    (ho J hJ hJi)

/-- Avoiding fields preserve each hidden degree. Their exact
one-step deletion multiplier is therefore the same as for a containing
field at that observed size. -/
theorem avoiding_field_degree_drift_norm {n k l j : ℕ}
    (hk : 0 < k) (hn : k < n) (hkl : k+l ≤ n)
    (g : Row n → ℝ) (hg : Last.Level (univ : Row n) l j g) :
    let F X := 𝔼 Y ∈ hiddenPartRows .avoids l X, g Y
    Last.Lev.ms (univ : Row n) k (fun X =>
      𝔼 x ∈ X, ((𝔼 y ∈ (X.erase x)ᶜ, F (insert y (X.erase x)))-F X)) =
      ((j : ℝ)*(n-j+1)/((k : ℝ)*(n-k+1)))^2 *
      (Last.fall n k l j*Last.fall n l k j)*Last.Lev.ms (univ : Row n) l g := by
  intro F
  have hkl' : k+l ≤ (univ : Row n).card := by simpa using hkl
  have hG : F = Last.disMean (univ : Row n) l g := funext fun X => hidden_avoiding_mean_eq X g
  have hF : Last.Level (univ : Row n) k j F := by
    apply level_of_res_mem'
    rw [hG,Last.disMean_eq,← D_res]
    exact WindowSlices.disjoint_preserves_degree hkl' (level_mem hg)
  have hNorm : Last.Lev.ms (univ : Row n) k F =
       (Last.fall n k l j*Last.fall n l k j)*Last.Lev.ms (univ : Row n) l g := by
    rw [hG]
    simpa only [card_univ,Fintype.card_fin] using WindowSlices.disjoint_multiplier hkl' hg
  rw [Last.Lev.ms_apply]
  have hd (X : Row n) (hX : X ∈ (univ : Row n).powersetCard k) :=
    field_deletion_degree_drift hk hn F hF X hX
  rw [expect_congr rfl (fun X hX => congrArg (fun x : ℝ => x^2) (hd X hX))]
  simp only [neg_mul,mul_pow,neg_sq,← mul_expect]
  rw [← Last.Lev.ms_apply,hNorm]
  ring

end WindowRanks
