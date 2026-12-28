module

public import Joined.NodeBottomTail
public import Joined.NodeLargeRankSum
public import Joined.NodeOffsetControl
public import Joined.NodeOffsetSizes
public import Joined.NodeSmallRankSum

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cost_estimate (q J : ℕ) (hq : 20 ≤ q) (hJ : 0 < J) :
    ∃ (κ C₁ c₁ : ℝ) (k₀ : ℕ), 0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧
    ∀ {m N n b : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C T : ℝ) (D : Family n)
    (hscore : NodeScore I c) (hD : Shifted D)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hb : q ≤ b) (hk : L < K) (hl : L < g) (hm : b*(K+L) ≤ m) (hn : b*(g+L) ≤ N)
    (lo hi u v t : ℝ) (ht : 0 < t)
    (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : 0 ≤ u)
    (hmin : u+t ≤ δ*P/(5*q)) (hmax : 2*δ*P ≤ v-t)
    (hk₀ : k₀ ≤ K-L) (hl₀ : k₀ ≤ g-L)
    (hcent : ∑ x, c (σ x) = 0) (hcent' : ∑ x, c (τ x) = 0)
    (hP : 0 < P)
    (hlow : h₀-5*P ≤ lo) (hhigh : hi ≤ h₀+5*P)
    (hsmall : h₀-P/8 ≤ u+t) (hlarge : v-t ≤ h₀+P/8)
    (s w U A B R S θ D₀ : ℝ) (hsi : s*L * (2*C) ≤ 1) (hs' : 0 ≤ s)
    (hw : w*C ≤ 1) (hw' : 0 ≤ w) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hc₁ : 2*θ ≤ c₁) (hgap : 4*(B+1) ≤ s*θ*P^2)
    (hD₀ : 0 ≤ D₀) (hD₁ : A/P*Real.exp (100*(B+1)+1) ≤ D₀^(1+θ))
    (hR : ((K+L:ℕ):ℝ)/m*(∑ x, c (σ x)^2) + ((g+L:ℕ):ℝ)/N*(∑ x, c (τ x)^2) ≤ R)
    (hQ : (b:ℝ)*R ≤ T/4) (hsR : s*R ≤ 1/4) (hS : 0 < S) (habs : B/P^2+1/S^2 ≤ s*b/4)
    (hstrip : ∀ i ∈ Ioc (-(L:ℤ)) L, |(i:ℝ)| ≤ P*Real.sqrt (Real.log P) →
      let k := ((K:ℤ)+i).toNat;
      let l := ((g:ℤ)-i).toNat;
      density (productSlice m N k l) (· ∈ nodeStrip σ τ I c K k l h₀ lo hi D) ≤
        A/P*Real.exp (B*(i/P)^2))
    (X Y cost : ℝ) (hXY : 0 ≤ X+Y),
    let p (i : ℤ) := 𝔼 Z ∈ productSlice m N (b*((K:ℤ)+i).toNat) (b*((g:ℤ)-i).toNat),
      nodePoolIndicator I c K g L M q J h₀ δ ε P D b i (embedParts σ τ Z)
    let z := 𝔼 Z ∈ productSlice m N (b*(K-L)) (b*(g+L)),
      if q ≤ b ∧ (∑ x ∈ embedParts σ τ Z, c x) < -(b:ℝ)*L/2 then (1:ℝ) else 0
    let Z := 2*Real.exp (w^2*R-w*U)
    let tail := Real.exp (-T/(2*C^2))
    let bot := 4*M*Real.sqrt (Real.exp (-(s*L)*b*L/4))*Real.exp ((X+Y)/2)
    (∃ f : ℤ → ℝ, cost ≤ 4*M*Real.sqrt z*Real.exp ((X+Y)/2) + ∑ i ∈ Ioc (-(L:ℤ)) L, f i ∧
      ∀ i ∈ Ioc (-(L:ℤ)) L, 0 ≤ p i ∧ p i ≤ 1 ∧
        f i ≤ p i+Real.sqrt (p i)*Real.sqrt (Real.exp (X+Y)-1) ∧
        f i ≤ 2*Real.sqrt (p i)*Real.exp ((X+Y)/2)) →
    (2*T/((b:ℝ)*t^2) ≤ κ → D₀^(κ/2) ≤ 1/2 →
      ∀ W G y : ℝ, 0 ≤ W → 0 ≤ G → 0 ≤ y → D₀^(κ/2) ≤ W^2 → tail ≤ (W^2)^b →
      Real.exp ((X+Y)/2) ≤ G^b → W*G ≤ y/2 → 8*L*y^b ≤ 1/P^4 →
      cost ≤ bot+1/P^4/(2:ℝ)^b) ∧
    ((b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4 → D₀ ≤ 1/(4*b) →
      (∀ i ∈ Ioc (-(L:ℤ)) L, let k := ((K:ℤ)+i).toNat;
                              let l := ((g:ℤ)-i).toNat;
                              |((b*l-l:ℕ):ℝ)/(N-(l:ℝ))-((b*k-k:ℕ):ℝ)/(m-(k:ℝ))| * U ≤ P) →
      cost ≤ bot + (2*(((8*(b:ℝ)^2+16*b*C₁)*(A/P*Real.exp (100*(B+1)+1)*D₀^θ) +
        16*(b:ℝ)^2/(b:ℝ)^(J+1)*(A/P*Real.exp (B+1)))*(2*P+1) +
        2*b*(A/P*Real.exp 1)*(2*S+1)) + 2*L*(2*(2*b*Z+tail)+(Real.exp (X+Y)-1)))) := by
  obtain ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',h⟩ := node_rank_bounds q J hq hJ
  refine ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',?_⟩
  intro m N n b σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hb hk hl hm hn lo hi u v t ht hlo hhi hu hmin hmax hk₀ hl₀ hcent hcent'
    hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs hstrip X Y cost hXY p z Z tail bot hcost
  obtain ⟨f,hf,hprob⟩ := hcost
  have hb' : 0 < b := by omega
  have hbot : z ≤ Real.exp (-(s*L)*b*L/4) := by
    have h := (node_offset_control (b := b) (0:ℤ) (mem_Icc.mpr ⟨by omega,by omega⟩)
      (show K-L ≤ K+L by omega) (le_rfl : g+L ≤ g+L) _ _ C s R
      (by positivity) (by positivity) hR hC.le hs' hsi hb').2.2
    exact node_bottom_tail σ τ I hin hout
      ((Nat.mul_le_mul_left b (show K-L ≤ K+L by omega)).trans hm) hn c C (s*L) L q b
      hcent hcent' hc (by linarith [show 0 ≤ s*L*C by positivity]) (by positivity)
      ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s*L)).trans
        (by linarith [mul_le_mul_of_nonneg_left hsR (by positivity : 0 ≤ (b:ℝ)*L)]))
  have hf' : cost ≤ bot + ∑ i ∈ Ioc (-(L:ℤ)) L, f i := by
    unfold bot
    refine hf.trans (add_le_add ?_ le_rfl)
    gcongr
  let hrank := fun (i : ℤ) (hi' : i ∈ Ioc (-(L:ℤ)) L) => by
    have hmem := mem_Icc.mpr ⟨(mem_Ioc.mp hi').1.le,(mem_Ioc.mp hi').2⟩
    obtain ⟨hsize,hk',hk'',hl',hl'',hoff,_⟩ := node_offset_sizes i hmem hk.le hl.le hm hn
      (Nat.zero_le _)
    obtain ⟨hr,hiC,_⟩ := node_offset_control i hmem hk'' hl'' _ _ C s R
      (by positivity) (by positivity) hR hC.le hs' hsi hb'
    exact h σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
      hsize hk'' hb (by omega) (by omega) ((Nat.mul_le_mul_left b hk'').trans hm)
      ((Nat.mul_le_mul_left b hl'').trans hn) lo hi u v t ht hlo hhi hu hmin hmax i
      (hk₀.trans hk') (hl₀.trans hl') hcent hcent' hoff hP hlow hhigh hsmall hlarge
      s w U A B R S θ D₀ hiC hs' hw hw' hA hB hθ hθ' hc₁ hgap hD₀ hD₁ hr hQ hsR hS habs
      (hstrip i hi')
  constructor
  · intro h₁ h₂ W G y hw₀ hg hy hd he hG hgy hly
    refine hf'.trans (add_le_add le_rfl (node_large_rank_sum L b κ D₀ W G y P hκ.le hw₀ hg
      hy hd hgy hly p f (fun _ => D₀) ?_ ?_))
    · exact fun i hi => ⟨hD₀,le_rfl,((hrank i hi).1 h₁ h₂).trans (add_le_add le_rfl he)⟩
    · exact fun i hi => (hprob i hi).2.2.2.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  · intro h₁ h₂ h₃
    refine hf'.trans (add_le_add le_rfl (node_small_rank_sum L P S _ _ _ _ hP hS
      (by positivity) (by positivity) (sub_nonneg.mpr (Real.one_le_exp hXY)) p f ?_ ?_))
    · exact fun i hi => ⟨(hprob i hi).1,(hrank i hi).2 h₁ h₂ (h₃ i hi)⟩
    · exact fun i hi => (hprob i hi).2.2.1

end Window.Pairs
