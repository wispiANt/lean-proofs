module

public import Joined.Tree.ActualClippedTail
public import Joined.Tree.TreeMeanCoefficients
public import Joined.Tree.TreeRankWindow
public import Joined.Tree.TreeTailFeedback

@[expose] public section

open Filter Finset Window WindowRanks
open scoped Topology BigOperators

namespace WindowTree

theorem pure_tree_gain_nonneg {a : Parameters} (A : CompletedOrderData m N a.n) :
    0 ≤ A.pairGain := by
  unfold CompletedOrderData.pairGain
  refine sum_nonneg fun z _ => expect_nonneg fun U _ => expect_nonneg fun V _ => ?_
  let H := frozenPairProbability A.inside A.outside A.K A.g A.M A.L
    (clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)) z U V
  change 0 ≤ H*(1-H)
  have h₀ : 0 ≤ H := by unfold H frozenPairProbability; exact expect_nonneg (fun _ _ => by split <;> norm_num)
  have h₁ : H ≤ 1 := by
    unfold H frozenPairProbability
    exact (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
      (Fintype.expect_const _)
  exact mul_nonneg h₀ (sub_nonneg.mpr h₁)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
/-- The unmarked tree implies the uniform clipped mean estimate used
by the finite rejection induction, with a fixed rescaling of the
initial short width. -/
theorem pure_tree_tail_mean (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (h22 : Stmt_22_4 c₁ δ₀) :
    ∀ p : ℕ, 3 ≤ p →
    ∃ q J : ℕ, ∃ A B γ : ℝ, 0 < q ∧ 0 ≤ A ∧ 1 ≤ B ∧ 0 ≤ γ ∧
      4*γ*(16*q : ℝ)^p ≤ 1/4 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
        let v i := Split.pure (s.params i) (K i)
        let w := ShortWidth s δ₀ K
        ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 1/(v i).H → B*w i ≤ k → 16*q ≤ k →
            let L := k/(8*q)
            let M := 4*q*L
            (𝔼 π, ((clippedOrderData (v i) hm (s.family i) L M J q).clippedCutoff 1 π : ℝ)) ≤
              A+γ*(k : ℝ)*(v i).reject (s.family i) L := by
  intro p hp
  let J := 3*p+20
  let q := 1001*J+16
  let h : ℝ := 513/256
  have hJ : 8 ≤ J := by dsimp only [J]; omega
  have hq : 1000*J < q := by dsimp only [q]; omega
  have hq₀ : 0 < q := by omega
  have hq₁ : 16 ≤ q := by dsimp only [q]; omega
  obtain ⟨C₀,c₀,κ,δtree,ε,k₀,T,hC₀,hc₀,hκ,hδtree,hε,htree⟩ :=
    pure_tree_mean_density J q hJ hq h (by norm_num [h]) (by norm_num [h])
  obtain ⟨C,E,hC,hE,hcoeff⟩ := tree_mean_coefficients q J T h (by norm_num [h]) C₀ c₀ hC₀.le
  obtain ⟨C₂,hC₂,hreject⟩ := h22.1
  let γ := 160/(q : ℝ)^(J-1 : ℕ)
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let d := min δtree ((γ/(1+E))^(1/c : ℝ))
  have hd : 0 < d := lt_min hδtree (Real.rpow_pos_of_pos (show 0 < γ/(1+E) by positivity) _)
  let B := max 1 (max (16*q*C₂/d) (1/d))
  let A := C+2+γ
  have hB : 1 ≤ B := le_max_left _ _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hfeedback : 4*γ*(16*q : ℝ)^p ≤ 1/4 := by
    dsimp only [γ,J]
    have he : (3*p+20 : ℕ)-1 = 3*p+19 := by omega
    rw [he]
    exact tree_tail_feedback_absorbs p q hq₁
  refine ⟨q,J,A,B,γ,hq₀,hA,hB,hγ.le,hfeedback,?_⟩
  intro s K hset v w
  filter_upwards [hreject s K hset,eventual_pure_tree_rank_window c₁ δ₀ ε hc₁ hε s K hset q k₀ hq₀,
    hset.2.2.1] with i ⟨_,hneg⟩ hwindow ⟨hK,hm⟩
  intro hm' k hk hkH hkB hkq L M
  let a := s.params i
  let D := s.family i
  let v' := v i
  let A' := clippedOrderData v' hm' D L M J q
  obtain ⟨hr,hL,hMK,hMg,hO,hlarge,hk₀,hg₀,hRatio,hSquare⟩ := hwindow k hkH hkq
  have ha := hset.1.1 i
  have hk₀' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hkL : L ≤ k := Nat.div_le_self ..
  have hL' : (L : ℝ) ≤ 1/v'.H := (by exact_mod_cast hkL : (L : ℝ) ≤ k).trans hkH
  have hneg' : v'.reject D L ≤ C₂*w i/L := hneg L hL hL'
  have hw : 1 ≤ w i := shortWidth_pos s hδ₀.1.le K i
  have hratio : (k : ℝ) ≤ (16*(q : ℝ))*L := by
    have h := Nat.div_add_mod k (8*q)
    have hm := Nat.mod_lt k (Nat.mul_pos (by decide : 0 < 8) hq₀)
    change 8*q*L+k%(8*q) = k at h
    have hqL : 8*q ≤ 8*q*L := by
      simpa only [mul_one] using Nat.mul_le_mul_left (8*q) (show 1 ≤ L from hL)
    have hk' : k ≤ 16*q*L := calc
      _ = 8*q*L+k%(8*q) := h.symm
      _ ≤ 8*q*L+8*q*L := Nat.add_le_add_left (hm.le.trans hqL) _
      _ = _ := by ring
    exact_mod_cast hk'
  have hδR : v'.reject D L ≤ d := by
    have hB' : 16*(q : ℝ)*C₂/d ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hs := mul_le_mul_of_nonneg_right hB' (show 0 ≤ w i by linarith)
    have h' := (hs.trans hkB).trans hratio
    have hden : 0 < 16*(q : ℝ) := by positivity
    have he : (16*(q : ℝ)*C₂/d)*w i = (16*(q : ℝ))*(C₂*w i/d) := by ring
    rw [he] at h'
    exact hneg'.trans ((div_le_iff₀ hL₀).mpr (by
      have h := (div_le_iff₀ hd).mp ((mul_le_mul_iff_right₀ hden).mp h')
      linarith only [h]))
  have hkD : 1/(k : ℝ) ≤ d := by
    have hB' : 1/d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have h := (hB'.trans (le_mul_of_one_le_right (by linarith : 0 ≤ B) hw)).trans hkB
    exact (div_le_iff₀ hk₀').mpr (by
      have ht := (div_le_iff₀ hd).mp h
      linarith only [ht])
  let δ := max (v'.reject D L) (1/(k : ℝ))
  have hδ : 0 < δ := (one_div_pos.mpr hk₀').trans_le (le_max_right _ _)
  have hδd : δ ≤ d := max_le hδR hkD
  have hdsmall : δ ≤ δtree := hδd.trans (min_le_left _ _)
  have hδterm : E*δ^c ≤ γ := by
    have hδ' := hδd.trans (min_le_right δtree ((γ/(1+E))^(1/c : ℝ)))
    have h := Real.rpow_le_rpow hδ.le hδ' hc.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ γ/(1+E)),one_div_mul_cancel hc.ne',Real.rpow_one] at h
    calc
      _ ≤ E*(γ/(1+E)) := mul_le_mul_of_nonneg_left h hE
      _ ≤ (1+E)*(γ/(1+E)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = γ := by field_simp <;> ring
  have ht := htree a (K i) L D ha.2.2.2.2.2.1 ha.2.2.2.2.1 hm' hK ha.2.1 ha.2.2.1 hr
    hL hMK hMg hO hlarge hk₀ hg₀ hRatio δ hδ hdsmall (le_max_left _ _)
  have hL' : (L : ℝ) ≤ M := by
    exact_mod_cast (by dsimp only [M]; simpa only [one_mul] using
      Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega))
  have hcoef := hcoeff M L (K i) δ (by positivity) hL' (by positivity) hδ.le
  have heval : (𝔼 π, (A'.clippedCutoff 1 π : ℝ))+A'.pairGain/3 ≤
      C*((M : ℝ)^2/(K i : ℝ))+J/q+1/(a.r : ℝ)+(M : ℝ)*
        (160*(δ/(q : ℝ)^(J-1 : ℕ))+E*δ^(1+c)) := by
    have h := ht.trans (add_le_add le_rfl hcoef)
    change _ ≤ _ at h
    dsimp only [A',clippedOrderData] at h ⊢
    linarith only [h]
  have hq₀' : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hJ₀' : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hpow : (q : ℝ)^((J : ℝ)-1) = (q : ℝ)^(J-1 : ℕ) := by
    rw [← Real.rpow_natCast,Nat.cast_sub (show 1 ≤ J by omega),Nat.cast_one]
  have hM₂ : 2*(M : ℝ) ≤ k := by
    have hz : 2*M ≤ k := by
      dsimp only [M,L]
      rw [← mul_assoc,show 2*(4*q)=8*q by ring,mul_comm]
      exact Nat.div_mul_le_self k (8*q)
    exact_mod_cast hz
  have hr₀ : 0 < a.r := (Nat.mul_pos hq₀ hq₀).trans_le hr
  have hJq : J ≤ q := (Nat.le_mul_of_pos_left J (by decide : 0 < 1000)).trans hq.le
  have hmean := tree_tail_feedback (𝔼 π, (A'.clippedCutoff 1 π : ℝ)) A'.pairGain J q a.r M (K i) k
    δ C E c hc (pure_tree_gain_nonneg A') hq₀' (by exact_mod_cast hr₀)
    (by exact_mod_cast (show 0 < K i by omega)) (by exact_mod_cast hJq)
    (by exact_mod_cast (show 1 ≤ a.r from hr₀)) (by positivity) hM₂ hδ.le hC hSquare
    (by rw [hpow]; exact hδterm) (by rw [hpow]; exact heval)
  rw [hpow] at hmean
  have hδsum : δ ≤ v'.reject D L+1/(k : ℝ) := max_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by unfold Split.reject; positivity))
  refine hmean.trans ?_
  change C+2+γ*k*δ ≤ A+γ*k*v'.reject D L
  calc
    _ ≤ C+2+γ*k*(v'.reject D L+1/(k : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hδsum (by positivity))
    _ = _ := by dsimp only [A]; field_simp <;> ring

end WindowTree
