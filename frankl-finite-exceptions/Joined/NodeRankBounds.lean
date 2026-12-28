module

public import Joined.NodeRankEnvelope
public import Joined.NodeSamplingVariance
public import Joined.NodeStripInput

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_rank_bounds (q J : ℕ) (hq : 20 ≤ q) (hJ : 0 < J) :
    ∃ (κ C₁ c₁ : ℝ) (k₀ : ℕ), 0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧
    ∀ {m N n k l b : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C T : ℝ) (D : Family n)
    (hscore : NodeScore I c) (hD : Shifted D)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hb : q ≤ b)
    (hk : 0 < k) (hl : 0 < l) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (lo hi u v t : ℝ) (ht : 0 < t)
    (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : 0 ≤ u)
    (hmin : u+t ≤ δ*P/(5*q)) (hmax : 2*δ*P ≤ v-t) (i : ℤ)
    (hk₀ : k₀ ≤ k) (hl₀ : k₀ ≤ l)
    (hcent : ∑ x, c (σ x) = 0) (hcent' : ∑ x, c (τ x) = 0)
    (hoff : (k:ℝ) = K + (i:ℝ)) (hP : 0 < P)
    (hlow : h₀-5*P ≤ lo) (hhigh : hi ≤ h₀+5*P)
    (hsmall : h₀-P/8 ≤ u+t) (hlarge : v-t ≤ h₀+P/8)
    (s w U A B R S θ D₀ : ℝ) (hsi : |s*(i:ℝ)| * (2*C) ≤ 1) (hs' : 0 ≤ s)
    (hw : w*C ≤ 1) (hw' : 0 ≤ w) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hc₁ : 2*θ ≤ c₁) (hgap : 4*(B+1) ≤ s*θ*P^2)
    (hD₀ : 0 ≤ D₀) (hD₁ : A/P*Real.exp (100*(B+1)+1) ≤ D₀^(1+θ))
    (hR : (k:ℝ)/m*(∑ x, c (σ x)^2) + (l:ℝ)/N*(∑ x, c (τ x)^2) ≤ R)
    (hQ : (b:ℝ)*R ≤ T/4) (hsR : s*R ≤ 1/4) (hS : 0 < S) (habs : B/P^2+1/S^2 ≤ s*b/4),
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    let d := density (productSlice m N k l) (· ∈ H)
    let p := 𝔼 Y ∈ productSlice m N (b*k) (b*l),
      nodePoolIndicator I c K g L M q J h₀ δ ε P D b i (embedParts σ τ Y)
    let a := ((b*k-k:ℕ):ℝ)/(m-(k:ℝ))
    let f := ((b*l-l:ℕ):ℝ)/(N-(l:ℝ))
    let Z := 2*Real.exp (w^2*R-w*U)
    let tail := Real.exp (-T/(2*C^2))
    (|(i:ℝ)| ≤ P*Real.sqrt (Real.log P) → d ≤ A/P*Real.exp (B*(i/P)^2)) →
    (2*T/((b:ℝ)*t^2) ≤ κ → D₀^(κ/2) ≤ 1/2 → p ≤ D₀^(κ*b/2) + tail) ∧
    ((b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4 → D₀ ≤ 1/(4*b) → |f-a| * U ≤ P →
      p ≤ ((8*(b:ℝ)^2+16*b*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ) +
        16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1)))*Real.exp (-|(i:ℝ)|/P) +
        2*b*(A/P*Real.exp 1)*Real.exp (-|(i:ℝ)|/S) + (2*b*Z+tail)) := by
  obtain ⟨κ,C₁,c₁,k₁,hκ,hC₁,hc₁',h⟩ := node_uniform_estimates q J (by omega) hJ
  obtain ⟨k₂,ho⟩ := node_outer_estimate
  refine ⟨κ,C₁,c₁,max k₁ k₂,hκ,hC₁,hc₁',?_⟩
  intro m N n k l b σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hsize hkl hb hk hl hm hn lo hi₀ u v t ht hlo hhi hu hmin hmax i hk₀ hl₀ hcent hcent'
    hoff hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs H d p a f Z tail hstrip
  have hkm : k < m := by nlinarith
  have hln : l < N := by nlinarith
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let V := a*(∑ x, c (σ x)^2) + f*(∑ x, c (τ x)^2)
  obtain ⟨hV,hQ₀,hlR⟩ := node_sampling_variance hkm hln hm hn (by omega) _ _ R
    (by positivity) (by positivity) hR
  have hV' : s*V ≤ b/4 := by
    exact (mul_le_mul_of_nonneg_left hV hs').trans (by linarith [mul_le_mul_of_nonneg_left hsR hb'.le])
  have hi' : |s*i| * C ≤ 1 := by linarith [mul_nonneg (abs_nonneg (s*i)) hC.le]
  obtain ⟨hd,hd',hd₁,hd₂⟩ := node_strip_input σ τ I hin hout c K h₀ lo hi₀ P A B C s D i
    hkm.le hln.le hoff hcent hcent' hc hP hA hB hi' hs' hlow hhigh
    ((mul_le_mul_of_nonneg_left hR hs').trans hsR) hstrip
  have hmax' := (node_strip_errors d i P A B s θ c₁ D₀ hd hd' hP (by linarith) (by linarith)
    hθ hθ' hc₁ hgap hd₁ hd₂ hD₀ hD₁).1
  obtain ⟨big,small⟩ := h σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hsize hkl hb hk hl hm hn (hQ₀.trans hQ) lo hi₀ u v t ht hlo hhi hu hmin hmax i
  constructor
  · intro hcost hmaxD
    exact (big hcost ((Real.rpow_le_rpow hd hmax' (by positivity : 0 ≤ κ/2)).trans hmaxD)).trans
      (add_le_add (Real.rpow_le_rpow hd hmax' (by positivity)) le_rfl)
  intro hcost hmaxD hf
  refine node_rank_envelope d p i P S A B s θ c₁ D₀ b C₁ s V tail Z J hd hd' hP
    (by linarith) (by linarith) hθ hθ' hc₁ hgap hd₁ hd₂ hD₀ hD₁ hb' hC₁.le
    (by unfold Z;positivity) hS hs' hV' habs ?_ ?_
  · exact fun _ hdD => small (by omega) (by omega) hcost (hdD.trans hmaxD)
  intro hi
  have hu' : -ε*P ≤ u := by linarith
  have hh := ho σ τ I hin hout c K g L M h₀ δ ε P C T D hC hc hsize hkl hb hq hk hl
    hm hn (hQ₀.trans hQ) lo hi₀ u v t ht hlo hhi hu' hmin hmax i (by omega) (by omega)
    hcost hcent hcent' hoff hi hP.le hlow hhigh hsmall hlarge s w U hsi hs' hw hw' hf
  refine hh.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by positivity))) le_rfl)
  unfold Z
  gcongr

end Window.Pairs
