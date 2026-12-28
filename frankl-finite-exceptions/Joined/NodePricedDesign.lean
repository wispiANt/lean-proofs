module

public import Joined.NodeAverageCost
public import Joined.NodeBottomPrice
public import Joined.NodeLargePrice
public import Joined.NodePriceEnvelope

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_priced_design (q J : ℕ) (hq : 20 ≤ q) (hJ : 0 < J) :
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
    (hy : ∀ l, b*(g-L) ≤ l → l ≤ b*(g+L) → NodeTiltBound l j z value Y)
    (d : ℕ) (Z₀ Y₀ X₀ : ℝ) (hZ₀ : 0 ≤ Z₀) (hY₀ : 0 ≤ Y₀)
    (hM : 1 ≤ M) (hP₀ : 8 ≤ P) (hS₀ : 1 ≤ S)
    (hbot : 8*(Real.log (4*M*P^4)+2) ≤ s*L^2) (hXY' : X+Y ≤ b)
    (hLP : L ≤ P^2) (hX₀ : 4 ≤ X₀) (hd : P ≤ X₀^d)
    (hbig : 7*d ≤ b → 2*T/((b:ℝ)*t^2) ≤ κ ∧ D₀^(κ/2) ≤ (1/X₀^2)^2 ∧
      Real.exp (-T/(2*C^2)) ≤ ((1/X₀^2)^2)^b ∧ Real.exp ((X+Y)/2) ≤ (2:ℝ)^b)
    (hsm : b < 7*d → (b:ℝ)*(2*T/((b:ℝ)*t^2)) ≤ 1/4 ∧ D₀ ≤ 1/(4*b) ∧
      Real.exp (-T/(2*C^2)) ≤ Z₀ ∧ Real.exp (X+Y)-1 ≤ Y₀ ∧
      ∀ i ∈ Ioc (-(L:ℤ)) L, let k := ((K:ℤ)+i).toNat;
        let l := ((g:ℤ)-i).toNat;
        |((b*l-l:ℕ):ℝ)/(N-(l:ℝ))-((b*k-k:ℕ):ℝ)/(m-(k:ℝ))| * U ≤ P),
    let cost := ∑ x, nodeDesignMass F G x *
      nodeCost (φ x.1) (ψ x.2) I ((x.2 • Q).map τ) c K g L M q J h₀ δ ε P D b
    let Z := 2*Real.exp (w^2*R-w*U)
    let r := ((7*d:ℕ):ℝ)
    let E := 6*(8*r^2+16*r*C₁)*(A*Real.exp (100*(B+1)+1)*D₀^θ) +
      12*r*A*Real.exp 1*(S/P) + 2*L*(2*(2*r*Z+Z₀)+Y₀)
    cost ≤ 96*A*Real.exp (B+1)/(b:ℝ)^(J-1) + (16/P^4+r^3*E)*((q:ℝ)/b)^3 := by
  obtain ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',h⟩ := node_average_cost q J hq hJ
  refine ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁',?_⟩
  intro m N n a e σ τ holes marks reps tags ha he hmarks htags weight value hweight hvalue F G
  obtain ⟨φ,ψ,hord,price⟩ := h σ τ holes marks reps tags ha he hmarks htags
    weight value hweight hvalue
  refine ⟨φ,ψ,hord,?_⟩
  intro Q hQ' b j z hj hz I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hb hk hl hm hn hrep lo hi u v t ht hlo hhi hu hmin hmax hk₀ hl₀ hcent hcent'
    hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs hstrip X Y hXY hx hy
    d Z₀ Y₀ X₀ hZ₀ hY₀ hM hP₀ hS₀ hbot hXY' hLP hX₀ hd hbig hsm cost Z r E
  obtain ⟨h₁,h₂⟩ := price Q hQ' b j z hj hz I hin hout hσ hτ c K g L M h₀ δ ε P C T D hscore hD hC hc hs
    hb hk hl hm hn hrep lo hi u v t ht hlo hhi hu hmin hmax hk₀ hl₀ hcent hcent'
    hP hlow hhigh hsmall hlarge s w U A B R S θ D₀ hsi hs' hw hw' hA hB hθ hθ' hc₁
    hgap hD₀ hD₁ hR hQ hsR hS habs hstrip X Y hXY hx hy
  have hp : 1 ≤ P := by linarith
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have ht' := node_bottom_price b (by omega) M P s L (X+Y) hm' hp hXY' hbot
  refine node_price_envelope q b J (7*d) (by omega) (by omega) hJ P S A B C₁ D₀ θ L Z Z₀
    (Real.exp (X+Y)-1) Y₀ cost _ hp hS₀ (by linarith) hC₁.le hD₀ (by positivity)
    (by unfold Z;positivity) hZ₀ hY₀ ht' ?_ ?_
  · intro hge
    obtain ⟨hp',hu',hv',ht''⟩ := hbig hge
    exact node_large_price b d hge P L X₀ _ _ _ _ _ hP₀ (by positivity) hLP hX₀ hd
      hu' hv' ht'' (h₁ hp')
  · intro hlt
    obtain ⟨hp',hu',hv',ht'',hgap'⟩ := hsm hlt
    refine ⟨ht'',(h₂ hp' hu' hgap').trans ?_⟩
    unfold Z
    gcongr

end Window.Pairs
