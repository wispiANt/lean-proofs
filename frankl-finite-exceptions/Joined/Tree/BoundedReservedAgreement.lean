module

public import Joined.Tree.ReservedAgreementRate

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Pointwise Topology

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The probability that two conditional orders of a shared central
frame give different sums when their reserve slots are read. -/
noncomputable def reservedDisagreementProbability {m N n : ℕ}
    (A : CompletedOrderData m N n) : ℝ :=
  let I := orderInterval (Function.Embedding.refl (Fin m)) 0 (2*A.K)
  let O := orderInterval (Function.Embedding.refl (Fin N)) 0 (2*A.g)
  let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • I = U)
  let R (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • O = V)
  𝔼 U ∈ slice m (2*A.K), 𝔼 V ∈ slice N (2*A.g), 𝔼 p ∈ S U ×ˢ R V, 𝔼 q ∈ S U ×ˢ R V,
    if reservedCutoffSum A p ≠ reservedCutoffSum A q then (1 : ℝ) else 0

set_option maxHeartbeats 1100000 in
theorem bounded_cutoff_agreement_of_first
    (P : ∀ {m N n : ℕ}, CompletedOrderData m N n → ℝ)
    (hrate : ∀ {m N n : ℕ} (A : CompletedOrderData m N n),
      StrictMono A.inside → StrictMono A.outside →
      Disjoint (univ.map A.inside) (univ.map A.outside) →
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) →
      Shifted A.family → 1 ≤ A.M → A.L ≤ A.M → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
      2 ≤ m → 2 ≤ N → 2*A.K+4*A.M ≤ m → 2*A.g+4*A.M ≤ N →
      (1/2 : ℝ)*m ≤ (m : ℝ)-(A.K+A.M : ℕ) →
      (1/2 : ℝ)*N ≤ (N : ℝ)-(A.g+A.M : ℕ) →
      P A ≤ 1900*(A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g)+4*A.pairGain)
    (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁) (hfirst : BoundedFirstClipEstimate c₁ δ₀) :
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∀ (room : ℕ → ℕ → ℕ → Prop), (∀ q L, ∀ᶠ i in atTop, room i q L) →
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧ (∀ i, Even (q i)) ∧
          (∀ᶠ i in atTop, room i (q i) (L i)) ∧
          ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε ∧
              P A ≤ ε := by
  have hslow := bounded_pair_slow_clip_of_first c₁ δ₀ hfirst
  intro s K h v w B hB hw room hroom
  have hKr : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.2.2.2.2.1.1
  have hgr : Tendsto (fun i => ((v i).g : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hKr.eventually_ge_atTop (b/c₁),h.2.2.2.2.1.2.1] with i hi hi'
    exact ((div_le_iff₀ hc₁).mp hi).trans (by simpa only [mul_comm] using hi')
  have hP : Tendsto (fun i => 1/Real.sqrt (K i)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hKr)
  have hQ : Tendsto (fun i => 1/Real.sqrt (v i).g) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hgr)
  have hH := (short_width_scales h.1 h.2.2.1 hc₁ h.2.2.2.2.1 rank_ratios).1
  let η i := (v i).H+1/Real.sqrt (K i)+1/Real.sqrt (v i).g
  have hη : Tendsto η atTop (𝓝 0) := by simpa only [η,add_zero] using (hH.add hP).add hQ
  obtain ⟨q,L,hq,hL,hqe,hηM,hroom',hgain⟩ := hslow s K h B hB hw room hroom η hη 3
  let M i := 4*q i*L i
  have hwin := eventual_pure_tree_rank_window c₁ δ₀ 1 hc₁ zero_lt_one s K h 1 0 one_pos
  have hroom := eventual_clipped_rank_window c₁ δ₀ hc₁ s K h
  refine ⟨q,L,hq,hL,hqe,hroom',?_⟩
  intro ε hε
  have hupper := hηM.eventually (gt_mem_nhds (show 0 < min (1/2 : ℝ) (ε/3800) by positivity))
  filter_upwards [hupper,hgain (ε/8) (by positivity),hq.eventually_ge_atTop 1,
    hL.eventually_ge_atTop 2,hwin,hroom] with i hsmall hgain hqi hLi hwin hroom
  intro hm A
  have hM : 1 ≤ M i := by
    have hx := Nat.mul_le_mul hqi hLi
    dsimp only [M]
    rw [mul_assoc]
    omega
  have hLM : L i ≤ M i := by
    dsimp only [M]
    simpa using Nat.mul_le_mul_right (L i) (show 1 ≤ 4*q i by omega)
  have hMle : (M i : ℝ) ≤ (M i : ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ M i by exact_mod_cast hM) (by decide : 1 ≤ 3)
  have hHC : 0 < (v i).H := hroom.2.2.1
  have hHi : ((2*M i : ℕ) : ℝ) ≤ 1/(v i).H := by
    apply (le_div_iff₀ hHC).mpr
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hMle hHC.le
    have h₂ : (v i).H ≤ η i := by
      dsimp only [η]
      have ha : 0 ≤ 1/Real.sqrt (K i) := by positivity
      have hb : 0 ≤ 1/Real.sqrt (v i).g := by positivity
      linarith only [ha,hb]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (M i : ℝ)^3 by positivity)
    have h₄ := hsmall.trans_le (min_le_left _ _)
    change η i*(M i : ℝ)^3 < 1/2 at h₄
    nlinarith only [h₁,h₃,h₄]
  have h16 : 16 ≤ 2*M i := by
    have hx : 1*2 ≤ q i*L i := Nat.mul_le_mul hqi hLi
    dsimp only [M]
    rw [mul_assoc 4]
    omega
  have hquot : 4*((2*M i)/8) = M i := by
    have he : 2*M i = 8*(q i*L i) := by dsimp only [M]; ring
    rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    dsimp only [M]
    ring
  have hwdata := hwin (2*M i) hHi (by simpa using h16)
  dsimp only [one_mul] at hwdata
  obtain ⟨_,_,hK,hg,hN,_,_,_,_,_⟩ := hwdata
  rw [show 8*1 = 8 by decide,hquot] at hK hg
  change 8*M i ≤ (v i).g at hg
  change 4*((s.params i).r*(v i).g) ≤ 5*(v i).N at hN
  have hr : 100 ≤ (s.params i).r := hroom.1.r_large
  have hir : 8*K i ≤ (v i).m := by
    have hx := Nat.mul_le_mul_right (K i) (show 8 ≤ (s.params i).r by omega)
    exact hx.trans (by
      change (s.params i).r*K i ≤ (s.params i).t+(s.params i).r*K i
      omega)
  have hor : 8*(v i).g ≤ (v i).N := by
    have hx := Nat.mul_le_mul_right (v i).g (show 10 ≤ (s.params i).r by omega)
    omega
  have hin : 2*K i+4*M i ≤ (v i).m := by omega
  have hon : 2*(v i).g+4*M i ≤ (v i).N := by omega
  have hδi : (1/2 : ℝ)*(v i).m ≤ ((v i).m : ℝ)-(K i+M i : ℕ) := by
    have hx : 2*(K i+M i) ≤ (v i).m := by omega
    have hx' : (2 : ℝ)*((K i : ℝ)+M i) ≤ (v i).m := by exact_mod_cast hx
    push_cast
    linarith only [hx']
  have hδo : (1/2 : ℝ)*(v i).N ≤ ((v i).N : ℝ)-((v i).g+M i : ℕ) := by
    have hx : 2*((v i).g+M i) ≤ (v i).N := by omega
    have hx' : (2 : ℝ)*(((v i).g : ℝ)+M i) ≤ (v i).N := by exact_mod_cast hx
    push_cast
    linarith only [hx']
  obtain ⟨_,_,hσ,hτ,hd,hsep,_⟩ := pure_tree_label_parts (v i) hm
  have hs : Shifted (s.family i) := (h.1.1 i).2.2.2.2.1
  have hrA := hrate A hσ hτ hd hsep hs hM hLM hK hg
    (by change 2 ≤ (v i).m; omega) (by change 2 ≤ (v i).N; omega) hin hon hδi hδo
  have h₁ : 1/Real.sqrt (K i)+1/Real.sqrt (v i).g ≤ η i := by
    dsimp only [η]
    linarith only [hHC]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (M i : ℝ)^3 by positivity)
  have h₃ := hsmall.trans_le (min_le_right _ _)
  change η i*(M i : ℝ)^3 < ε/3800 at h₃
  have h₄ : P A ≤
      1900*(M i : ℝ)^3*(1/Real.sqrt (K i)+1/Real.sqrt (v i).g)+4*A.pairGain := hrA
  obtain ⟨hmean,hpair⟩ := hgain hm
  exact ⟨by linarith only [hmean,hε],by linarith only [hpair,hε],
    by nlinarith only [h₂,h₃,h₄,hpair]⟩


/-- Private agreement on the slow schedule with an extra room constraint. -/
theorem bounded_cutoff_agreement_of_rate_with_room
    (P : ∀ {m N n : ℕ}, CompletedOrderData m N n → ℝ)
    (hrate : ∀ {m N n : ℕ} (A : CompletedOrderData m N n),
      StrictMono A.inside → StrictMono A.outside →
      Disjoint (univ.map A.inside) (univ.map A.outside) →
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) →
      Shifted A.family → 1 ≤ A.M → A.L ≤ A.M → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
      2 ≤ m → 2 ≤ N → 2*A.K+4*A.M ≤ m → 2*A.g+4*A.M ≤ N →
      (1/2 : ℝ)*m ≤ (m : ℝ)-(A.K+A.M : ℕ) →
      (1/2 : ℝ)*N ≤ (N : ℝ)-(A.g+A.M : ℕ) →
      P A ≤ 1900*(A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g)+4*A.pairGain)
    (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∀ (room : ℕ → ℕ → ℕ → Prop), (∀ q L, ∀ᶠ i in atTop, room i q L) →
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧ (∀ i, Even (q i)) ∧
          (∀ᶠ i in atTop, room i (q i) (L i)) ∧
          ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε ∧
              P A ≤ ε := by
  obtain ⟨δ₀,hδ,_,_,hfirst⟩ := bounded_deleted_first_clip_joint c₁ hc₁
  exact ⟨δ₀,hδ,bounded_cutoff_agreement_of_first P hrate c₁ δ₀ hc₁ hfirst⟩

/-- The bounded private agreement schedule without an extra room constraint. -/
theorem bounded_cutoff_agreement_of_rate
    (P : ∀ {m N n : ℕ}, CompletedOrderData m N n → ℝ)
    (hrate : ∀ {m N n : ℕ} (A : CompletedOrderData m N n),
      StrictMono A.inside → StrictMono A.outside →
      Disjoint (univ.map A.inside) (univ.map A.outside) →
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) →
      Shifted A.family → 1 ≤ A.M → A.L ≤ A.M → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
      2 ≤ m → 2 ≤ N → 2*A.K+4*A.M ≤ m → 2*A.g+4*A.M ≤ N →
      (1/2 : ℝ)*m ≤ (m : ℝ)-(A.K+A.M : ℕ) →
      (1/2 : ℝ)*N ≤ (N : ℝ)-(A.g+A.M : ℕ) →
      P A ≤ 1900*(A.M : ℝ)^3*(1/Real.sqrt A.K+1/Real.sqrt A.g)+4*A.pairGain)
    (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧ (∀ i, Even (q i)) ∧
          ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε ∧
              P A ≤ ε := by
  obtain ⟨δ₀,hδ,h⟩ := bounded_cutoff_agreement_of_rate_with_room P hrate c₁ hc₁
  refine ⟨δ₀,hδ,?_⟩
  intro s K hs v w B hB hw
  obtain ⟨q,L,hq,hL,hqe,_,ht⟩ :=
    h s K hs B hB hw (fun _ _ _ => True) (fun _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨q,L,hq,hL,hqe,ht⟩

end WindowTree
