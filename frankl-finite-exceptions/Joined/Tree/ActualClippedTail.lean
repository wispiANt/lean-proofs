module

public import Joined.Tree.ClippedRankRecurrence

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Uniform rejection tails on a finite rank window, from the actual
clipped means and positive tails. The population ratio fixes the
constant by which the normalized weight slope exceeds `v.H`. -/
theorem actual_clipped_rank_tail (q J p : ℕ) (hq : 0 < q) (hp : 3 ≤ p)
    (A γ C η : ℝ) (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hclose : (4*γ)*(16*q : ℝ)^p ≤ 1/4) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (a : Parameters) (K : ℕ) (D : Family a.n)
      (_hD : Admissible a D) (_hshift : Shifted D) (_hsize : (block a K).card ≤ D.card)
      (R : ℕ) (s : ℝ) (_hs : 1 ≤ s),
      let v := Split.pure a K
      let C₀ : ℝ := 2*(1+6/η+32/η^2)
      ∀ (hm : v.m ≤ a.n) (_hK : v.K ≤ a.d), 1 ≤ v.K → 0 ≤ v.ell →
      η*v.K ≤ (v.m : ℝ)-v.K → η*v.K ≤ v.g → η*v.K ≤ (v.N : ℝ)-v.g →
      (R : ℝ)+1 ≤ η*v.K/2 → 4*(C₀*v.H)*(R : ℝ) ≤ 1/4 →
      (∀ L : ℕ, 0 < L → v.upper D L ≤ C*v.W 0*s*(s/L)^p) →
      (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 1/v.H → v.p D j ≤ C*(s/j)^p) →
      (∀ k : ℕ, 1 ≤ k → k ≤ R → s ≤ (k : ℝ) → 16*q ≤ k →
        let L := k/(8*q)
        (𝔼 π, ((clippedOrderData v hm D L (4*q*L) J q).clippedCutoff 1 π : ℝ)) ≤
          A*(1+v.H*s^2)+γ*(k : ℝ)*v.reject D L) →
      ∀ k : ℕ, 1 ≤ k → k ≤ R → v.reject D k ≤ C'*((s/k)^p+(1+v.H*s^2)/k) := by
  let C₀ : ℝ := 2*(1+6/η+32/η^2)
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 6/η+32/η^2 := by positivity
    linarith
  obtain ⟨C',hC',hind⟩ := rejection_tail_induction_uniform q p hq hp
    (4*(A+4*(1+C)+C)) (4*γ) 4 (by positivity) (by positivity) (by norm_num) hclose
  refine ⟨C'*C₀, by nlinarith only [hC',hC₀,mul_nonneg (show 0 ≤ C'-1 by linarith) (show 0 ≤ C₀-1 by linarith)],?_⟩
  intro a K D hD hshift hsize R s hs v _ hm hK hK₁ hℓ hI hG hO hroom hwidth hupper hpos htree
  have hH : 0 < v.H := add_pos_of_nonneg_of_pos hℓ
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hK₁)))
  let H := C₀*v.H
  have hH' : 0 ≤ H := mul_nonneg (by linarith only [hC₀]) hH.le
  have hHv : v.H ≤ H := by dsimp [H]; exact le_mul_of_one_le_left hH.le hC₀
  have hn (i : ℕ) : 0 ≤ v.reject D i := by unfold Split.reject; positivity
  have hu (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ R) : v.reject D i ≤ 1 := by
    unfold Split.reject
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
  have hrec (k : ℕ) (hk : 1 ≤ k) (hkR : k ≤ R) (hks : s ≤ (k : ℝ)) (hkq : 16*q ≤ k) :
      let L := k/(8*q)
      let M := 4*q*L
      (k : ℝ)*v.reject D k ≤ 4*(A+4*(1+C)+C)*(1+H*s^2+s*(s/L)^p) +
        4*γ*(k : ℝ)*v.reject D L + 4*H*(∑ i ∈ range M, ((i+1 : ℕ) : ℝ)*v.reject D (i+1)) := by
    intro L M
    have hL : 0 < L := Nat.div_pos (by omega) (by omega)
    have hML : L ≤ M := by
      dsimp only [M]
      simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega)
    have hM : 2*M ≤ k := by
      have h := Nat.div_mul_le_self k (8*q)
      dsimp [M,L]
      nlinarith only [h]
    have hKr : (k : ℝ) ≤ R := by exact_mod_cast hkR
    have hs' : (k : ℝ)+1 ≤ η*v.K/2 := by linarith only [hKr,hroom]
    have hshort : H*(k : ℝ) ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_left hKr hH'
      change 4*H*(R : ℝ) ≤ 1/4 at hwidth
      linarith only [h,hwidth]
    have hj (j : ℕ) (hj : j ≤ L) : (j : ℝ) ≤ 1/v.H := by
      apply (le_div_iff₀ hH).mpr
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
      have h₁ := mul_le_mul_of_nonneg_left hjk hH.le
      have h₂ := mul_le_mul_of_nonneg_right hHv (show (0 : ℝ) ≤ k by positivity)
      nlinarith only [h₁,h₂,hshort]
    have htree' := (htree k hk hkR hks hkq).trans
      (show A*(1+v.H*s^2)+γ*(k : ℝ)*v.reject D L ≤ A*(1+H*s^2)+γ*(k : ℝ)*v.reject D L by gcongr)
    have h := clipped_tree_rank_recurrence a K D hD hshift hsize q k L J p hL hML hM s A γ C η
      hs hA hC hη hη₁ hp hm hK hK₁ hℓ hI hG hO hs' hshort (hupper L hL)
      (fun j h₁ h₂ => hpos j h₁ (hj j h₂)) htree'
    have hsum : (∑ i ∈ range M, (i : ℝ)*v.reject D i) ≤
        ∑ i ∈ range M, ((i+1 : ℕ) : ℝ)*v.reject D (i+1) := by
      have he : (∑ i ∈ range (M+1), (i : ℝ)*v.reject D i) =
          ∑ i ∈ range M, ((i+1 : ℕ) : ℝ)*v.reject D (i+1) := by rw [sum_range_succ']; simp
      rw [← he,sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hn M))
    exact h.trans (by gcongr)
  intro k hk hkR
  have h := hind R s H (v.reject D) hs hH' hwidth hu hrec k hk hkR
  refine h.trans ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : 1+H*s^2 ≤ C₀*(1+v.H*s^2) := by dsimp [H]; nlinarith only [hC₀]
  have h₁ := div_le_div_of_nonneg_right hf hk'.le
  have h₂ := le_mul_of_one_le_left (show 0 ≤ (s/k)^p by positivity) hC₀
  calc
    _ ≤ C'*(C₀*(s/k)^p+(C₀*(1+v.H*s^2))/k) := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by linarith)
    _ = _ := by ring

end WindowTree

open Filter
open scoped Topology

namespace WindowTree

/-- Every rank in the rejection induction fits the four population
sizes eventually in the paper's tail setting, including the endpoints
of the integer window. -/
theorem eventual_clipped_rank_window (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (h : TailSetting s K c₁ δ₀) :
    let η := min 1 c₁
    let C₀ : ℝ := 2*(1+6/η+32/η^2)
    let v i := Split.pure (s.params i) (K i)
    ∀ᶠ i in atTop,
      RankWindowNumbers (v i) η ∧ 0 < (v i).ell ∧ 0 < (v i).H ∧
      ∀ R : ℕ, (R : ℝ) ≤ 1/(16*C₀*(v i).H) →
        (R : ℝ)+1 ≤ η*(v i).K/2 ∧ 4*(C₀*(v i).H)*(R : ℝ) ≤ 1/4 := by
  intro η C₀ v
  have hη : 0 < η := lt_min zero_lt_one hc₁
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 6/η+32/η^2 := by positivity
    linarith
  have hA := h.2.2.2.2.1
  have hbase := h.1
  have hwidth := h.2.2.1
  have hzero : LittleO (fun _ : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro ε hε
    exact Eventually.of_forall fun i => by simp [mul_nonneg hε.le]
  have hpop := rank_window_numbers c₁ hc₁ s K (fun _ => 0) (boundary_of_tail_setting s K h) hzero
  have hScale := (short_width_scales hbase hwidth hc₁ hA rank_ratios).2
  have hP : Tendsto (fun i => (v i).P) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hA.1)
  filter_upwards [hpop, hScale, hP.eventually_ge_atTop (max 1 (4/η))] with i hpop ⟨hH,_,hℓ⟩ hbig
  have hp : RankWindowNumbers (v i) η := by
    simpa only [shiftedSplit,Nat.add_zero,v,η,Split.pure] using hpop
  refine ⟨hp,hℓ,hH,?_⟩
  intro R hR
  let P := (v i).P
  let H := (v i).H
  have hP₁ : 1 ≤ P := (le_max_left _ _).trans hbig
  have hηP : 4 ≤ η*P := by linarith only [(div_le_iff₀ hη).mp ((le_max_right _ _).trans hbig)]
  have hs : P^2 = ((v i).K : ℝ) := Real.sq_sqrt (by positivity)
  have hHP : 1 ≤ H*P := by
    change 1 ≤ ((v i).ell+1/P)*P
    rw [add_mul,one_div_mul_cancel (by linarith : P ≠ 0)]
    exact le_add_of_nonneg_left (mul_nonneg hℓ.le (by linarith))
  have hC : 0 < 16*C₀*H := by positivity
  have hprod := (le_div_iff₀ hC).mp hR
  have hshort : H*(R : ℝ) ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_right (show 1 ≤ 16*C₀ by linarith only [hC₀])
      (show 0 ≤ H*(R : ℝ) by positivity)
    nlinarith only [hprod,ht]
  have hRP : (R : ℝ) ≤ P := le_of_mul_le_mul_left (hshort.trans hHP) hH
  have hmass := mul_le_mul_of_nonneg_right hηP (show 0 ≤ P by linarith)
  rw [mul_assoc,← pow_two,hs] at hmass
  exact ⟨by linarith only [hmass,hRP,hP₁],by linarith only [hprod]⟩

end WindowTree
