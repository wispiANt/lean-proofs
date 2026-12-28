module

public import Joined.NodePriceCalibration
public import Joined.NodePriceDrift
public import Joined.NodePricePowers
public import Joined.NodePriceStrip
public import Joined.NodePriceTail
public import Joined.NodePriceTilt
public import Joined.NodePricedDesign

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

open scoped Pointwise in
theorem node_price_numeric (q J : ℕ) (hq : 128 ≤ q) (hJ : 0 < J) :
    ∃ (κ C₁ θ : ℝ) (k₀ d : ℕ), 0 < κ ∧ 0 < C₁ ∧ 0 < θ ∧ 1 ≤ d ∧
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
    (c : Fin n → ℝ) (K g L M : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hscore : NodeScore I c) (hD : Shifted D)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (hb : q ≤ b) (hk : L < K) (hl : L < g) (hm : b*(K+L) ≤ a) (hn : b*(g+L) ≤ e) (hrep : Q.card ≤ b*(g-L))
    (hk₀ : k₀ ≤ K-L) (hl₀ : k₀ ≤ g-L)
    (hcent : ∑ x, c (σ x) = 0) (hcent' : ∑ x, c (τ x) = 0)
    (r : ℕ) (hr : 8 ≤ r) (him : r*K ≤ 2*m) (hom : r*g ≤ 2*N)
    (W W₂ A B S ν : ℝ) (hW : 0 ≤ W) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hw : |(m:ℝ)-r*K| ≤ r*W) (hv : |(N:ℝ)-r*g| ≤ r*W₂)
    (hP : 8 ≤ P) (hS : 1 ≤ S) (hCS : C ≤ S)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/20) (hh : |h₀| ≤ P/64) (hj' : 2*C*J ≤ δ*P/(20*q))
    (hM : 1 ≤ M) (hLP : L ≤ P^2) (hsi : L*(2*C) ≤ 16*S^2)
    (hbot : 128*(Real.log (4*M*P^4)+2)*S^2 ≤ (L:ℝ)^2)
    (hlog : 2*d ≤ Real.log P) (hD : A*Real.exp (100*(B+1)+1) ≤ Real.exp (Real.log P/4))
    (hgap : 64*(B+1)*S^2 ≤ θ*P^2) (hbs : B*S^2 ≤ P^2)
    (hR : ((K+L:ℕ):ℝ)/m*(∑ x, c (σ x)^2) + ((g+L:ℕ):ℝ)/N*(∑ x, c (τ x)^2) ≤ 4*S^2)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1) (hν₀ : ((7*d:ℕ):ℝ)*ν ≤ 1/2)
    (X Y : ℝ) (hXY : 0 ≤ X+Y) (htilt : X+Y ≤ b*ν)
    (hx : ∀ k, b*(K-L) ≤ k → k ≤ b*(K+L) → NodeTiltBound k marks.card 0 weight X)
    (hy : ∀ l, b*(g-L) ≤ l → l ≤ b*(g+L) → NodeTiltBound l j z value Y),
    let t := δ*P/(20*q)
    let V := 16*S^2+8*C^2*Real.log P
    let U := S*(4+4*Real.log P)
    let H := ((7*d:ℕ):ℝ)
    2*V ≤ κ*t^2 → 8*H*V ≤ t^2 → 4*H ≤ Real.exp (Real.log P/2) →
    4*H*(W+L)*U ≤ P*K → 4*H*(W₂+L)*U ≤ P*g →
    (∀ i ∈ Ioc (-(L:ℤ)) L, |(i:ℝ)| ≤ P*Real.sqrt (Real.log P) →
      let k := ((K:ℤ)+i).toNat;
      let l := ((g:ℤ)-i).toNat;
      density (productSlice m N k l) (· ∈ nodeStrip σ τ I c K k l h₀ t (4*P) D) ≤
        A/P*Real.exp (B*(i/P)^2)) →
    let E := 6*(8*H^2+16*H*C₁)*(A*Real.exp (100*(B+1)+1)*Real.exp (-(Real.log P)/2)^θ) +
      12*H*A*Real.exp 1*(S/P) + 2*L*(2*(2*H*(2/P^4)+1/P^4)+2*H*ν)
    (∑ x, nodeDesignMass F G x *
      nodeCost (φ x.1) (ψ x.2) I ((x.2 • Q).map τ) c K g L M q J h₀ δ ε P D b) ≤
      96*A*Real.exp (B+1)/(b:ℝ)^(J-1) + (16/P^4+H^3*E)*((q:ℝ)/b)^3 := by
  obtain ⟨κ,C₁,c₁,k₀,hκ,hC₁,hc₁,h⟩ := node_priced_design q J (by omega) hJ
  obtain ⟨n,hn⟩ := exists_nat_ge (16/κ)
  let d := n+1
  have hd : 1 ≤ d := by unfold d;omega
  have hdk : 16 ≤ (d:ℝ)*κ := by
    rw [← div_le_iff₀ hκ]
    exact hn.trans (by unfold d;push_cast;linarith)
  let θ := min (1/8) (c₁/2)
  have hθ : 0 < θ := by unfold θ;positivity
  have hθ' : θ ≤ 1/8 := min_le_left _ _
  refine ⟨κ,C₁,θ,k₀,d,hκ,hC₁,hθ,hd,?_⟩
  intro m N n a e σ τ holes marks reps tags ha he hmarks htags weight value hweight hvalue F G
  obtain ⟨φ,ψ,hord,price⟩ := h σ τ holes marks reps tags ha he hmarks htags
    weight value hweight hvalue
  refine ⟨φ,ψ,hord,?_⟩
  intro Q hQ' b j z hj hz I hin hout hσ hτ c K g L M h₀ δ ε P C D hscore hD' hC hc hs
    hb hk hl hm hn hrep hk₀ hl₀ hcent hcent' r hr him hom W W₂ A B S ν hW hA hB hw hv hP hS hCS
    hδ hδ' hh hj' hM hLP hsi hbot hlog hD hgap hbs hR hν hν' hν₀ X Y hXY htilt hx hy
    t V U H hu hv' hH hi ho hstrip E
  have hp : 0 < P := by linarith
  have hs' : 0 < S := by linarith
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨ht,hlo,hhi,hmn,hmin,hmax,hlow,hhigh,hsmall,hlarge⟩ :=
    node_price_strip P δ q C J h₀ hp hδ hq' hh hδ' hj'
  obtain ⟨hX,hd',hu',hD₁⟩ := node_price_powers P κ θ A B d hd hdk hP hlog (by linarith) hD
  obtain ⟨hQ,hsR,habs,hZ,hT,hκ',hsm⟩ :=
    node_price_calibration b d S P C B κ t (by omega) hP hS hC hbs ht hu hv'
  obtain ⟨hbig,hsmall'⟩ := node_price_tail b d C P (b*V) (by omega) hd hC (by linarith) hT
  obtain ⟨ht₁,ht₂,ht₃⟩ := node_price_tilt b (7*d) (X+Y) ν hXY hν htilt hν' hν₀
  have h₁ : 1/(16*S^2)*L*(2*C) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 4*(B+1) ≤ 1/(16*S^2)*θ*P^2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have h₃ : 8*(Real.log (4*M*P^4)+2) ≤ 1/(16*S^2)*L^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have h₄ : 1/S*C ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ hs'];linarith
  have h₅ : 2*θ ≤ c₁ := by linarith [show θ ≤ c₁/2 from min_le_right _ _]
  have hU : 0 ≤ U := by
    have := Real.log_nonneg (show 1 ≤ P by linarith)
    unfold U;positivity
  have result := price Q hQ' b j z hj hz I hin hout hσ hτ c K g L M h₀ δ ε P C (b*V) D
    hscore hD' hC hc hs hb hk hl hm hn hrep _ _ _ _ _ ht hlo hhi hmn hmin hmax hk₀ hl₀
    hcent hcent' hp hlow hhigh hsmall hlarge (1/(16*S^2)) (1/S) U A B (4*S^2) S θ
    (Real.exp (-(Real.log P)/2)) h₁ (by positivity) h₄ (by positivity) hA hB hθ hθ' h₅
    h₂ (by positivity) hD₁ hR hQ hsR hs' habs hstrip X Y hXY hx hy d (1/P^4) (2*H*ν)
    (Real.exp (Real.log P/d)) (by positivity) (by unfold H; positivity) hM hP hS h₃ ht₁
    hLP hX hd'.le (fun _ => ⟨hκ',hu',hbig,ht₂⟩) (by
      intro hlt
      have hle : (b:ℝ) ≤ H := by unfold H;exact_mod_cast hlt.le
      refine ⟨hsm hlt,?_,hsmall',ht₃ hlt.le,?_⟩
      · rw [neg_div,Real.exp_neg,← one_div]
        have hb0 : 0 < b := by omega
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [hle,hH])
      · exact node_price_drift m N K g b r L (7*d) W W₂ P U hr (by omega) (by omega)
          (by omega) hk.le hl.le him hom hw hv hU hW hlt.le hi ho)
  dsimp only at result
  unfold U at result
  rw [hZ] at result
  exact result

end Window.Pairs
