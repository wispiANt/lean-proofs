module

public import Joined.NodeCostEstimate
public import Joined.NodeDesignCost

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_average_cost (q J : ℕ) (hq : 20 ≤ q) (hJ : 0 < J) :
    ∃ (κ C₁ c₁ : ℝ) (k₀ : ℕ), 0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧
    ∀ {m N n a e : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (holes marks : Row m) (reps tags : Row N) (ha : holesᶜ.card = a) (he : repsᶜ.card = e)
    (hmarks : marks ⊆ holes) (htags : tags ⊆ reps) (weight : Fin m → ℝ) (value : Fin N → ℝ)
    (hweight : ∀ x, 0 < weight x) (hvalue : ∀ x, 0 < value x),
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • marks, weight x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • tags, value y
    ∃ (φ : Equiv.Perm (Fin m) → Fin a ↪ Fin n) (ψ : Equiv.Perm (Fin N) → Fin e ↪ Fin n),
      (∀ π ρ, StrictMono (φ π) ∧ StrictMono (ψ ρ) ∧
        univ.map (φ π) = (π • holesᶜ).map σ ∧ univ.map (ψ ρ) = (ρ • repsᶜ).map τ ∧
        ∀ Q ⊆ reps, Disjoint (univ.map (ψ ρ)) ((ρ • Q).map τ)) ∧
    ∀ (Q : Row N) (hQ' : Q ⊆ reps) (b j z : ℕ) (hj : tags.card = j+z) (hz : (tags ∩ Q).card = z)
    (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C T : ℝ) (D : Family n)
    (hscore : NodeScore I c) (hD : Shifted D)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hb : q ≤ b) (hk : L < K) (hl : L < g) (hm : b*(K+L) ≤ a) (hn : b*(g+L) ≤ e) (hrep : Q.card ≤ b*(g-L))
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
    (X Y : ℝ) (hXY : 0 ≤ X+Y)
    (hx : ∀ k, b*(K-L) ≤ k → k ≤ b*(K+L) → NodeTiltBound k marks.card 0 weight X)
    (hy : ∀ l, b*(g-L) ≤ l → l ≤ b*(g+L) → NodeTiltBound l j z value Y),
    let cost := ∑ x, nodeDesignMass F G x *
      nodeCost (φ x.1) (ψ x.2) I ((x.2 • Q).map τ) c K g L M q J h₀ δ ε P D b
    let Z := 2*Real.exp (w^2*R-w*U)
    let tail := Real.exp (-T/(2*C^2))
    let bot := 4*M*Real.sqrt (Real.exp (-(s*L)*b*L/4))*Real.exp ((X+Y)/2)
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
  obtain ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',h⟩ := node_cost_estimate q J hq hJ
  refine ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',?_⟩
  intro m N n a e σ τ holes marks reps tags ha he hmarks htags weight value hweight hvalue F G
  obtain ⟨φ,ψ,hord,hd⟩ := node_design_cost σ τ holes marks reps tags ha he hmarks htags
    weight value hweight hvalue
  refine ⟨φ,ψ,hord,?_⟩
  intro Q hQ' b j z hj hz I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hb hk hl hm hn hrep lo hi u v t ht hlo hhi hu hmin hmax hk₀ hl₀ hcent hcent'
    hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs hstrip X Y hXY hx hy cost
  have ham : a ≤ m := by rw [← ha];simpa using card_le_univ holesᶜ
  have hen : e ≤ N := by rw [← he];simpa using card_le_univ repsᶜ
  exact h σ τ I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hb hk hl (hm.trans ham) (hn.trans hen) lo hi u v t ht hlo hhi hu hmin hmax hk₀ hl₀
    hcent hcent' hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs hstrip X Y cost hXY
    (hd Q hQ' K g L b j z hk.le hl.le hm hn hrep hj hz X Y hx hy I c M q J h₀ δ ε P D)

end Window.Pairs
