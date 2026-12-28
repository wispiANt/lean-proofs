module

public import Joined.NodeDesignGrowth
public import Joined.NodeErrorLimit
public import Joined.NodePartChoice
public import Joined.NodePriceEventual
public import Joined.NodeRelativeDrift
public import Joined.NodeRelativeGeometry
public import Joined.NodeResidualGrowth
public import Joined.NodeWeightedTree

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 12000000

open Filter Topology in
open scoped Pointwise in
theorem node_final_window {ι : Type*} (f : Filter ι) (p₀ s₀ size budget : ι → ℝ) (rows : ι → ℕ)
    (q J : ℕ) (A₀ D₀ Y C β δ ε d T₀ : ℝ) (hq : 128 ≤ q) (hJ : 4 ≤ J) (heven : q%2 = 0)
    (hA : 1 ≤ A₀) (hD : 1 ≤ D₀) (hY : 2 ≤ Y) (hC : 0 < C) (hβ : 0 < β) (hb : β ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/20) (he : 0 < ε) (hed : ε ≤ δ/(100*q)) (hT₀ : 1 ≤ T₀)
    (hp : Tendsto p₀ f atTop) (hr : Tendsto rows f atTop)
    (hs : Tendsto (fun i => s₀ i/p₀ i) f (𝓝 0))
    (hdata : ∀ᶠ i in f, p₀ i^(99/100:ℝ) ≤ s₀ i ∧ 1 ≤ size i ∧ size i ≤ p₀ i^(1/100:ℝ) ∧
      1 ≤ budget i ∧ budget i ≤ p₀ i^(1/100:ℝ)) :
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ i in f,
    let P := p₀ i
    let S := s₀ i
    let r := rows i
    let D := size i
    let B₀ := budget i
    let L := ⌊P^(11/10:ℝ)⌋₊
    let H := 10*q*L
    let z := J*r/q+1
    ∀ {m N n s t k l K g : ℕ}
    (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (_ : univ.map φ = I) (_ : univ.map ψ = Iᶜ) (_ : StrictMono φ) (_ : StrictMono ψ)
    (A M : Row m) (label : Fin s ↪ Fin N) (T : Row N) (_ : M ⊆ A) (_ : T ⊆ univ.map label)
    (_ : T = (univ.filter fun j : Fin s => j.val < T.card).map label)
    (_ : A.card+z = t) (_ : m = r*K+t) (_ : N+s+z = r*g)
    (_ : Aᶜ.card = k) (_ : (univ.map label)ᶜ.card = l)
    (_ : (K:ℝ) = P^2) (_ : P^2 ≤ Y*g) (_ : (t:ℝ) ≤ r*D) (_ : ((s:ℝ)+z)*P^2 ≤ r*g*D)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (c : Fin n → ℝ) (h₀ : ℝ) (B : Family n),
    NodeScore I c → Shifted B →
    (∀ U : Fin r → Row n, (∀ i, U i ∈ B) → t ≤ (univ.filter fun x => ∀ i, x ∉ U i).card) →
    (∑ i, c i = 0) → (∑ i ∈ I, c i = 0) → (∀ x, |c x| ≤ C) → |h₀| ≤ C → (∑ x, c x^2) ≤ r*S^2 →
    NodeWeights r K M.card S β w (fun x => c (φ x)) →
    NodeWeights r g T.card S β v (fun x => c (ψ x)) →
    let A₁ := A₀*q^2/δ^2*B₀
    let threshold := δ*P/(20*q)
    (∀ i ∈ Ioc (-(L:ℤ)) L, |(i:ℝ)| ≤ P*Real.sqrt (Real.log P) →
      let k := ((K:ℤ)+i).toNat;
      let l := ((g:ℤ)-i).toNat;
      density (productSlice m N k l) (· ∈ nodeStrip φ ψ I c K k l h₀ threshold (4*P) B) ≤
        A₁/P*Real.exp (D₀*(i/P)^2)) →
    ∀ (H₁ : ℝ) (A' : Row m) (B' : Row N), A'.card = K → B'.card = g →
    (∀ Z : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) → ℤ,
      (∀ x, Z x ∈ Icc (-(H:ℤ)) L ∧ ∀ i ∈ Ioc (-(H:ℤ)) L,
        i ≤ Z x ↔ embedParts φ ψ (trialRead A' B' true m N x i) ∈ modifiedRows I c K h₀ δ ε P B) →
      (𝔼 x, ((Z x).natAbs:ℝ)^16) ≤ H₁*S^16 ∧ (𝔼 x, ((Z x).natAbs:ℝ)^32) ≤ H₁*S^32) →
    let W₁ := 4*Y*D*g/P^2
    NodeLeafScales k l r K g L H P S W₁ (4*D) (2*Y) d ∧
    let root : RowVertex := (range r,r/q)
    ∃ internal leaves left right, NodeLayout q (r%2) root internal leaves left right ∧
      (∀ f : ℕ → ℝ, (∑ j ∈ leaves, ∑ x ∈ j.1, f x) = ∑ x ∈ range r, f x) ∧
    ∃ (σ : Equiv.Perm (Fin m) → Fin k ↪ Fin n) (τ : Equiv.Perm (Fin N) → Fin l ↪ Fin n),
      (∀ π, StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ) ∧
      (∀ ρ, StrictMono (τ ρ) ∧ univ.map (τ ρ) = (ρ • (univ.map label)ᶜ).map ψ) ∧
    let F (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M, w x
    let G (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T, v y
    let Q := nodeRecipients label (left root).1 (right root).1
    let Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
    let R (i : RowVertex) (x : Ω) := (x.2 • Q i.1).map ψ
    let O (x : Ω) := nodeOrder (σ x.1) (τ x.2) I c K g L H q J h₀ δ ε P B
    let avg (f : Ω → ℝ) := ∑ x, nodeDesignMass F G x*f x
    let slots (V : Finset ℕ) (x : Ω) := (x.2 • Q V).map ψ
    let z₁ (i : ℕ) := (Q {i}).card
    (∀ x, 0 ≤ nodeDesignMass F G x) ∧ (∑ x, nodeDesignMass F G x) = 1 ∧
    (∀ i ∈ leaves,
      NodeLeafPools (fun x : Ω => σ x.1) (fun x => τ x.2) I slots i.1 z₁ g r W₁ ∧
      NodeLeafBias (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 c K g L H h₀ ε P (2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*C)))) ∧
      NodeLeafMoments (nodeDesignMass F G) (fun x => σ x.1) (fun x => τ x.2)
        slots i.1 z₁ K g L H (modifiedRows I c K h₀ δ ε P B) (2*H₁+1) S) ∧
    ∀ goal : RowVertex → ℝ,
    (∀ i ∈ leaves, let t : ℝ := if i.1.card = 3 then 16 else 3
      let W := if i.1.card = 3 then P else S
      ∃ p : Ω → AdjacentRankCap,
        goal i ≤ avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => (z:ℝ))) ∧
        avg (fun x => nodeEval (O x) (R i x) i.1.card (p x) (fun z => |(z:ℝ)|^t)) ≤ T₀*W^t) →
    (∑ i ∈ leaves, goal i)/r ≤ (J:ℝ)/q +
      480*A₀*Real.exp (D₀+1)*B₀/(δ^2*(q:ℝ)^(J-3)) + ξ*B₀ := by
  let h : ℝ := 201/100
  have hh : 2 < h := by unfold h;norm_num
  have hu : h < 256/127 := by unfold h;norm_num
  obtain ⟨η,κ,C₂,θ,k₀,d₀,hη,hκ,h₂,hθ,hd₀,tree⟩ := node_weighted_tree q J hq hJ h hh hu
  obtain ⟨R,hR,choice⟩ := node_part_choice C β hC.le hβ hb
  let R₀ : ℝ := ((7*d₀:ℕ):ℝ)
  let W := 8*(Real.exp (2*C))^2/β*(1+2)*2 + 2*(2:ℝ)^2*(Real.exp (2*C))^2
  let Z := R*((2*Y)^2+1)
  let a := A₀*q^2/δ^2
  have hZ : 0 ≤ Z := by unfold Z;positivity
  have ha : 1 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    exact le_trans (by nlinarith only [hδ,hδ'] : 1*δ^2 ≤ 1)
      (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hq'))
  have hq₀ : 0 < q := by omega
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hR₀ : 0 ≤ R₀ := by unfold R₀;positivity
  have hY' : 0 < Y := by linarith
  have hmin := hdata.mono fun _ hi => hi.1
  have hpr := node_price_eventual f p₀ s₀ q J C D₀ θ κ R₀ d₀ δ (1/Y) hq'
    (by positivity) hC hκ hθ hR₀ hδ hp hs hmin
  have hres := node_residual_growth f p₀ hp q Y C δ ε η k₀ hq' hY hC hδ hδ' he hed hη
  have hdes := node_design_growth f p₀ hp q Y R R₀ δ a W hq' hY hR hδ
    (zero_le_one.trans ha) (by unfold W; positivity)
  have hdata' : ∀ᶠ i in f, 1 ≤ budget i ∧ 1 ≤ s₀ i := by
    filter_upwards [hdata,hpr] with i hi hprice
    exact ⟨hi.2.2.2.1,hprice.2.1⟩
  intro ξ hξ
  have herr := node_error_limit f p₀ s₀ budget rows q J A₀ Z D₀ θ R₀ δ h T₀ C₂ hq₀ hJ
    (zero_le_one.trans hA) hZ hθ hR₀ hδ hh hu hT₀ h₂.le hp hr hs hdata' ξ hξ
  filter_upwards [hdata,hpr,hres,hdes,herr,hr.eventually (eventually_ge_atTop (q*q)),
    hr.eventually (eventually_ge_atTop 16),hp.eventually (eventually_ge_atTop (↑(J+1:ℕ):ℝ)),
    hs.eventually (gt_mem_nhds zero_lt_one),node_variance_growth f p₀ s₀ (32*d) 1 one_pos hp hs]
    with i hdata₀ hprice hres₀ hdesign hlimit hqr hr₁ hJ₀ hS' hv
  intro P S r D B₀ L H z m N n s t k l K g φ ψ I hφ hψ hφ' hψ' A M label T hM hT hprefix
    ht hm hn hk hl hK hg hsize hrep w v c h₀ B hc hB hadm hzero hi hcoef hh₀ hss hw hval
    A₁ threshold hstrip H₁ A' B' ha' hb' hmom W₁
  obtain ⟨hs₀,hD₁,hD₂,hB₀,hB₁⟩ := hdata₀
  have hH : (H:ℝ) = 10*q*(L:ℝ) := by simp [H]
  dsimp only at hprice hres₀
  rw [← hH] at hprice hres₀
  obtain ⟨hP,hS,hCS,hCP,hCJ,hH₀,hL,hsi,hbot,hlog,hamp,hgap,hbs,hV,hV',hR',hdrift⟩ := hprice
  obtain ⟨hY₀,hK₀,hδP,hlarge,hbound,hε,hsmall,hclip,hHM,hη',hbase⟩ := hres₀
  have hp' : 0 < P := by exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) hP
  have hp₁ : 1 ≤ P := by exact le_trans (by norm_num : (1:ℝ) ≤ 8) hP
  have hSP : S ≤ P := ((div_lt_one hp').mp hS').le
  have hL₀ : (L:ℝ) ≤ P^(11/10:ℝ) := Nat.floor_le (by positivity)
  have hPL : P ≤ P^(11/10:ℝ) := Real.self_le_rpow_of_one_le hp₁ (by norm_num)
  have hLJ : J+1 ≤ L := Nat.le_floor (hJ₀.trans hPL)
  have hM₀ : 3*L ≤ H := Nat.mul_le_mul_right _ (by omega : 3 ≤ 10*q)
  have hH' : 0 < H := by omega
  have hqr' : q ≤ r/q := (Nat.le_div_iff_mul_le hq₀).mpr hqr
  have hr' : 0 < r := by exact lt_of_lt_of_le (by decide : 0 < 16) hr₁
  have hzL : z ≤ r*L := by
    have hh := Nat.mul_le_mul_left r hLJ
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r J] at hh
    exact le_trans (Nat.add_le_add (Nat.div_le_self _ _) hr') hh
  let α := 2*Y*D/P^2
  let X := Z*P^(-(196/100):ℝ)
  have hX : X = R*(((2*Y)^2+1)*P^(-(196/100):ℝ)) := by unfold X Z;ring
  have hnum := hdesign D B₀ S L hD₁ hD₂ hB₁ hs₀ hSP (by positivity) hL₀
  dsimp only at hnum
  rw [← hX,← hH] at hnum
  obtain ⟨hsm,hW₀,hA₁,hroot,hx,hX₀,hν,hν₀,hcount⟩ := hnum
  have haK : k = r*K+z := by
    have hk' := hk
    rw [card_compl,Fintype.card_fin] at hk'
    rw [← hk',congrArg (fun b : ℕ => b-A.card) hm]
    simp only [← ht, Nat.add_comm A.card, ← Nat.add_assoc, Nat.add_sub_cancel]
  have hbl : l+s = N := by
    have hl' := hl
    have hsN := card_le_univ (univ.map label)
    simp only [card_compl,Fintype.card_fin,card_map,card_univ] at hl' hsN
    omega
  have hvar : 32*d*S^2 ≤ P^2 := by simpa only [one_mul] using hv.1
  obtain ⟨hm₁,hn₁,hO,hMK,hMg,hm',hn',hholes,hreps,hslot,hai,hao,hα',hscale⟩ :=
    node_relative_geometry hr₁ P S D Y d hY₀ hD₁ hY hg hK hsize hrep hsm hW₀ hm hn haK hbl
      (by omega) hM₀ hHM hS hSP hvar
  have hky : P^2 ≤ Y*K := by
    rw [hK]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hY])
  obtain ⟨hk96,hkbase⟩ := hbase K hky
  obtain ⟨hg96,hgbase⟩ := hbase g hg
  have hk₀ : k₀+L ≤ K := by exact_mod_cast hkbase
  have hg₀ : k₀+L ≤ g := by exact_mod_cast hgbase
  have hk₁ : 8000 ≤ K := by exact_mod_cast (hK₀.trans hK.ge)
  have hc₂ : ∑ i ∈ Iᶜ,c i = 0 := by
    have ht' := sum_add_sum_compl I c
    rwa [hi,zero_add,hzero] at ht'
  have hα : 0 ≤ α := by unfold α;positivity
  have hAt : (A.card:ℝ) ≤ t := Nat.cast_le.mpr (ht ▸ Nat.le_add_right _ _ : A.card ≤ t)
  obtain ⟨hw',hx',htx⟩ := choice hr' (by exact_mod_cast hk96) hMK hm₁ α S hα hS hα'
    ((add_le_add hAt le_rfl).trans hai) (card_le_card hM) w c φ I hφ hw hcoef hi hss X hx
  obtain ⟨hv',hy',hty⟩ := choice hr' (by exact_mod_cast hg96) hMg hn₁ α S hα hS hα'
    hao (by simpa using card_le_card hT) v c ψ Iᶜ hψ hval hcoef hc₂ hss X hx
  have ha₁ : 1 ≤ A₁ := one_le_mul_of_one_le_of_one_le ha hB₀
  have hW : 0 ≤ 4*D := by positivity
  have hdiv : 1/Y*P^2 = P^2/Y := by ring
  have hdi := hdrift (4*D) K hW (hW₀.trans hPL)
    (hdiv.le.trans ((div_le_iff₀ hY').mpr (by rw [mul_comm];exact hky)))
  have hu' : 0 ≤ S*(4+4*Real.log P) := by
    have := Real.log_nonneg hp₁
    positivity
  have hdo := node_relative_drift R₀ D Y P g L _ hR₀ hu' (by positivity) hp' hg
    (hdrift (4*D) (P^2/Y) hW (hW₀.trans hPL) hdiv.le) hY'
  have hsmall' : ε*P+h₀ ≤ δ*P/10 := by linarith only [hsmall,(abs_le.mp hh₀).2]
  have hclip' : δ*P-h₀ ≤ (L:ℝ)/2 := by linarith only [hclip,(abs_le.mp hh₀).1]
  refine ⟨hscale,?_⟩
  intro root
  obtain ⟨internal,leaves,left,right,htree,hsum,σ,τ,hσ,hτ,hpos,hunit,hpool,htotal⟩ :=
    tree heven hqr' φ ψ I hφ hψ A M label T hM hT w v hw' hv' c K g L H h₀ δ ε P B hc hB
      hadm hzero ht (Nat.lt_succ_self _) hP he.le hδ hsmall' haK (by omega : l+z+2*s = r*g)
      hO W₁ (hAt.trans hholes) hreps hslot hzL hL β C 12 S α hβ hC (by norm_num) hS hα
      hx' hy' hδP hlarge rfl hed (by omega) (by omega) hcoef hbound hH' hk₁ hclip'
      (by rw [hK]; exact hη') (by omega) hk hl hφ' hψ' hi hss hε hCS hprefix
      X X (add_nonneg hX₀ hX₀) hν hcount hν₀ htx hty (by omega) (by omega)
      (4*D) W₁ A₀ B₀ D₀ hW (zero_le_one.trans hA) hB₀ hD hm' hn' hδ' (hh₀.trans hCP)
      hCJ hsi hbot hlog hgap hbs ha₁ (hamp A₁ hA₁) hV hV' hR' hdi hdo hstrip H₁ A' B' ha' hb' hmom
  refine ⟨internal,leaves,left,right,htree,hsum,σ,τ,hσ,hτ,hpos,hunit,hpool,?_⟩
  intro goal hleaf
  have hfin := htotal T₀ goal hT₀ hroot hleaf
  dsimp only at hfin
  rw [hK] at hfin
  exact hfin.trans hlimit

end Window.Pairs
