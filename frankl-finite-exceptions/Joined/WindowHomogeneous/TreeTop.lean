module

public import Joined.WindowHomogeneous.StateChild

@[expose] public section

/-! **18.9: the mean per row is at most `o(1)ξ`**, for the gains that the nodes provide. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

theorem treeConst_nonneg : 0 ≤ treeConst := by unfold treeConst; positivity

/-- A sequence with values in a finite set is constant on a subsequence. -/
theorem constant_value {q₀ : ℕ} {Q : ℕ → ℕ → Prop}
    (h : ∀ᶠ k in atTop, ∃ q, q₀ ≤ q ∧ q < 2*q₀ ∧ Q k q) :
    ∃ q, q₀ ≤ q ∧ q < 2*q₀ ∧ ∃ᶠ k in atTop, Q k q := by
  by_contra! hn
  have h₁ : ∀ᶠ k in atTop, ∀ q ∈ Finset.Ico q₀ (2*q₀), ¬Q k q := by
    refine (Filter.eventually_all_finset _).mpr fun q hq => ?_
    rw [Finset.mem_Ico] at hq
    exact hn q hq.1 hq.2
  obtain ⟨k,⟨q,a,b,c⟩,h₂⟩ := (h.and h₁).exists
  exact h₂ q (Finset.mem_Ico.mpr ⟨a,b⟩) c

theorem good_sub {s : HomogeneousSequence} {φ : ℕ → ℕ} {k : ℕ} (h : Good s (φ k)) :
    Good (sub s φ) k := ⟨h.shifted,h.scores,h.two_le,h.d_pos⟩

/-- A subsequence with constant `q` on which the conditions of the tree hold at every index. -/
theorem tame_subsequence {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {q₀ : ℕ}
    (hq₀ : 0 < q₀) (B : ℕ) : ∃ q, q₀ ≤ q ∧ q < 2*q₀ ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tame (sub s ψ) 120 B ∧ ∀ k, ∃ j, q = (sub s ψ).r k/2^(j+1) := by
  have hdep : ∀ᶠ k in atTop, ∃ q, q₀ ≤ q ∧ q < 2*q₀ ∧ ∃ j, q = s.r k/2^(j+1) := by
    filter_upwards [hs.1.eventually_ge_atTop (2*q₀)] with k hk
    obtain ⟨h,h₁,h₂⟩ := exists_depth (r := s.r k) hq₀ (by omega)
    cases h with
    | zero => simp at h₂; omega
    | succ j => exact ⟨_,h₁,h₂,j,rfl⟩
  obtain ⟨q,hq,hq',hfreq⟩ := constant_value hdep
  obtain ⟨ψ,hψ,h⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (eventually_tame hs (by norm_num : (1:ℝ) ≤ 120) B))
  exact ⟨q,hq,hq',ψ,hψ,
    ⟨fun k => good_sub (h k).2.1,fun k => (h k).2.2.1,fun k => (h k).2.2.2.1,
      fun k => (h k).2.2.2.2.1,fun k => (h k).2.2.2.2.2.1,fun k => (h k).2.2.2.2.2.2.1,
      fun k => (h k).2.2.2.2.2.2.2.1,fun k => (h k).2.2.2.2.2.2.2.2.1,
      fun k => (h k).2.2.2.2.2.2.2.2.2⟩,fun k => (h k).1⟩

/-- The mean at the sizes in `[A,2A)`, for a tree with constant `q`. -/
theorem size_means {s : HomogeneousSequence} {ε R η δ C₀ : ℝ} {A q : ℕ}
    (T : Tree s ε R η δ C₀ (2*A) q) (hqA : q ≤ A) {f : ℕ → ℕ → ℝ}
    (hf : ∀ n, 2 ≤ n → n ≤ 2*A → Admissible q n → NodeGain s ε R η δ C₀ q n (f n))
    {ℓ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hlow : ∀ ω : ℝ, 0 < ω → ∀ᶠ i in atTop, -ω ≤ ℓ i)
    (hsum : ∀ n, q ≤ n → n ≤ 2*A → Admissible q n → ∀ᶠ k in atTop,
      n*ℓ k-K*s.xi k ≤ total (fun m => f m k) (leafCutoff s η δ k) n) (n : ℕ) :
    ∃ L : ℕ → ℝ, A ≤ n → n < 2*A → Admissible q n → ∀ᶠ k in atTop,
      -1 ≤ L k ∧ (ℓ k-(K+1)/A*s.xi k)*n ≤ L k ∧
        ∃ U, TreeChild s k C₀ ε R (33/16) q n U (L k) ∧ U ≤ treeConst*n := by
  have hq := T.q_large
  have hv := T.valid
  have hA : (0:ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  by_cases hn : A ≤ n ∧ n < 2*A ∧ Admissible q n
  swap
  · exact ⟨0,fun h₁ h₂ h₃ => absurd ⟨h₁,h₂,h₃⟩ hn⟩
  obtain ⟨h₁,h₂,h₃⟩ := hn
  obtain ⟨c,S⟩ := tree_states T hf n h₃ h₂.le
  refine ⟨fun k => (c k).mean (s.d k) n (n*clip s R k),fun _ _ _ => ?_⟩
  have hx₀ : 0 < 1/(2*(K+1)) := by positivity
  filter_upwards [state_child T (by omega) h₂.le S,S.mean 1 one_pos,
    hsum n (by omega) h₂.le h₃,hlow (1/(4*A)) (by positivity),
    (xi_tendsto hv).eventually (ge_mem_nhds hx₀),eventually_good hv] with k k₁ k₂ k₃ k₄ k₅ k₆
  have hx := xi_pos k₆
  have hnA : (A:ℝ) ≤ n := by exact_mod_cast h₁
  have hn2 : (n:ℝ) ≤ 2*A := by exact_mod_cast h₂.le
  have k₈ : (n:ℝ)*ℓ k-(K+1)*s.xi k ≤ (c k).mean (s.d k) n (n*clip s R k) := by linarith
  refine ⟨?_,?_,k₁⟩
  · have k₉ : (K+1)*s.xi k ≤ 1/2 := by
      calc _ ≤ (K+1)*(1/(2*(K+1))) := by gcongr
        _ = _ := by field_simp
    have k₁₀ : -(1/2) ≤ (n:ℝ)*ℓ k := by
      have h₅ : (n:ℝ)*(-(1/(4*A))) ≤ n*ℓ k := by gcongr
      have h₆ : (n:ℝ)*(1/(4*A)) ≤ 2*A*(1/(4*A)) := by gcongr
      have h₇ : 2*(A:ℝ)*(1/(4*A)) = 1/2 := by field_simp; norm_num
      linarith
    linarith
  · have k₉ : (K+1)*s.xi k ≤ (K+1)/A*s.xi k*n := by
      calc (K+1)*s.xi k = (K+1)/A*s.xi k*A := by field_simp
        _ ≤ _ := by gcongr
    linarith

/-- The choice of `A`. -/
theorem choose_size (c₀ K : ℝ) {κ : ℝ} (hκ : 0 < κ) (A₀ : ℕ) : ∃ A : ℕ, A₀ ≤ A ∧ 1 ≤ A ∧
    c₀*(A:ℝ)^(-2/5:ℝ) ≤ κ/4 ∧ (K+1)/A ≤ κ/4 := by
  have e₁ : ∀ᶠ A : ℕ in atTop, c₀*(A:ℝ)^(-2/5:ℝ) ≤ κ/4 := by
    have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/5 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul c₀
    rw [mul_zero] at this
    filter_upwards [this.eventually (ge_mem_nhds (show 0 < κ/4 by linarith))] with A hA
    have e : (-2/5:ℝ) = -(2/5) := by norm_num
    rw [e]; exact hA
  have e₂ : ∀ᶠ A : ℕ in atTop, (K+1)/A ≤ κ/4 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (show 0 < κ/4 by linarith))
  obtain ⟨A,h⟩ := (e₁.and (e₂.and ((eventually_ge_atTop A₀).and (eventually_ge_atTop 1)))).exists
  exact ⟨A,h.2.2.1,h.2.2.2,h.1,h.2.1⟩

/-- **The tree** (18.9). `ℓ` is a lower bound for the mean per row that the gains of the nodes
give at every size, up to `Kξ`. Then `ℓ ≤ o(ξ)`. -/
theorem tree_top {ε : ℝ} (hε : 0 < ε) : ∃ C₁ Q : ℝ, 9 ≤ C₁ ∧ 8 ≤ Q ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ q₀ : ℕ, Q ≤ q₀ → 8 ≤ ε*q₀ →
    ∀ s : HomogeneousSequence, s.Valid ε → ∀ (ℓ : ℕ → ℝ) (K : ℝ), 0 ≤ K →
    (∀ ω : ℝ, 0 < ω → ∀ᶠ i in atTop, -ω ≤ ℓ i) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ q B : ℕ, q₀ ≤ q → q < 2*q₀ →
      Tree (sub s φ) ε 120 (cut δ q₀) δ C₁ B q → ∃ f : ℕ → ℕ → ℝ,
        (∀ n, 2 ≤ n → n ≤ B → Admissible q n →
          NodeGain (sub s φ) ε 120 (cut δ q₀) δ C₁ q n (f n)) ∧
        ∀ n, q ≤ n → n ≤ B → Admissible q n → ∀ᶠ k in atTop,
          n*ℓ (φ k)-K*(sub s φ).xi k ≤
            total (fun m => f m k) (leafCutoff (sub s φ) (cut δ q₀) δ k) n) →
    ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, ℓ i ≤ κ*s.xi i := by
  obtain ⟨C₂,Q₂,hC₂,hQ₂,hbad⟩ := bad_loss hε
  obtain ⟨A₀,C₃,hC₃,hA₀,hrow⟩ := row_sum hε
  refine ⟨max C₂ C₃,Q₂,hC₂.trans (le_max_left _ _),hQ₂,?_⟩
  intro δ hδ hδ₁ q₀ hq₀ hεq₀ s hs ℓ K hK hlow H κ hκ
  have hq₈ : 8 ≤ q₀ := by exact_mod_cast hQ₂.trans hq₀
  obtain ⟨A,hA₀',hA1,hA₁,hA₂⟩ := choose_size (20*capConst (33/16)*spreadConst treeConst) K hκ
    (max A₀ (2*q₀))
  have hA₃ : A₀ ≤ A := (le_max_left _ _).trans hA₀'
  have hA₄ : 2*q₀ ≤ A := (le_max_right _ _).trans hA₀'
  refine of_subsequence fun φ hφ => ?_
  obtain ⟨q,hq,hq',ψ,hψ,t,hj⟩ := tame_subsequence (sub_valid hs hφ.tendsto_atTop)
    (by omega : 0 < q₀) (2*A)
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  change Tame (sub s (φ ∘ ψ)) 120 (2*A) at t
  change ∀ k, ∃ j, q = (sub s (φ ∘ ψ)).r k/2^(j+1) at hj
  have hv : (sub s (φ ∘ ψ)).Valid ε := sub_valid hs hχ.tendsto_atTop
  have hqR : (q₀:ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q₀ := by exact_mod_cast (by omega : 1 ≤ q₀)
  have hεq : 8 ≤ ε*q := hεq₀.trans (by gcongr)
  have T : Tree (sub s (φ ∘ ψ)) ε 120 (cut δ q₀) δ (max C₂ C₃) (2*A) q :=
    { valid := hv
      tame := t
      R_large := by norm_num
      q_large := by omega
      B_large := by omega
      C_large := hC₂.trans (le_max_left _ _)
      η_pos := cut_pos hδ (by omega)
      η_le := cut_le hδ (by omega)
      δ_le := hδ₁
      first := by
        have h₂ : (q:ℝ)+1 ≤ 2*q₀ := by exact_mod_cast (by omega : q+1 ≤ 2*q₀)
        have h₃ := cut_pos hδ (by omega : 0 < q₀)
        calc ((q:ℝ)+1)*cut δ q₀ ≤ 2*q₀*cut δ q₀ := by gcongr
          _ = δ/5 := by unfold cut; field_simp; ring
          _ ≤ δ/2 := by linarith
      loss := fun n hn hnB => hbad (le_max_left _ _) (by norm_num) hδ hδ₁ (hq₀.trans hqR) hεq
        hv t n hn hnB }
  obtain ⟨f,hf,hsum⟩ := H (φ ∘ ψ) hχ q (2*A) hq hq' T
  have hlow' : ∀ ω : ℝ, 0 < ω → ∀ᶠ k in atTop, -ω ≤ (fun k => ℓ ((φ ∘ ψ) k)) k :=
    fun ω hω => hχ.tendsto_atTop.eventually (hlow ω hω)
  have hc := size_means T (by omega) hf (ℓ := fun k => ℓ ((φ ∘ ψ) k)) hK hlow' hsum
  have he : (φ ∘ ψ) = φ ∘ ψ := rfl
  suffices h : ∃ k, ℓ ((φ ∘ ψ) k) ≤ κ*(sub s (φ ∘ ψ)).xi k by
    obtain ⟨k,hk⟩ := h
    exact ⟨ψ k,hk⟩
  clear he hsum H
  generalize sub s (φ ∘ ψ) = s₂ at *
  generalize φ ∘ ψ = χ at *
  choose L hL using hc
  have hall : ∀ᶠ k in atTop, ∀ n ∈ Finset.range (2*A), A ≤ n → Admissible q n →
      -1 ≤ L n k ∧ (ℓ (χ k)-(K+1)/A*s₂.xi k)*n ≤ L n k ∧
        ∃ U, TreeChild s₂ k (max C₂ C₃) ε 120 (33/16) q n U (L n k) ∧ U ≤ treeConst*n := by
    refine (Filter.eventually_all_finset _).mpr fun n hn => ?_
    rw [Finset.mem_range] at hn
    by_cases h : A ≤ n ∧ Admissible q n
    · exact (hL n h.1 hn h.2).mono fun k hk _ _ => hk
    · exact Eventually.of_forall fun k h₁ h₂ => absurd ⟨h₁,h₂⟩ h
  have hE : 0 < errConst+27648 := by unfold errConst; positivity
  obtain ⟨k,k₁,k₂,k₃,k₄⟩ := (hall.and ((hrow (R := 120) (h := 33/16) (base := treeConst)
    (le_max_right C₂ C₃) (by norm_num) (by norm_num) (by norm_num) treeConst_nonneg hA₃ hv).and
      (((xi_tendsto hv).eventually
        (ge_mem_nhds (show 0 < κ/4/(errConst+27648) by positivity))).and
          (eventually_good hv)))).exists
  refine ⟨k,?_⟩
  obtain ⟨j,hj'⟩ := hj k
  have hx := xi_pos k₄
  have hτx : s₂.tau k ≤ s₂.xi k := tau_le_xi
  have hτ := t.tau_pos k
  have main := k₂ j (fun n => L n k) (ℓ (χ k)-(K+1)/A*s₂.xi k) (by rw [← hj']; exact hεq)
    (by rw [← hj']; omega) (by rw [← hj']; omega) (by
      rw [← hj']
      intro n h₁ h₂ h₃
      exact k₁ n (Finset.mem_range.mpr h₂) h₁ h₃)
  have m₁ : 20*capConst (33/16)*spreadConst treeConst*(A:ℝ)^(-2/5:ℝ)*s₂.tau k ≤ κ/4*s₂.xi k :=
    (mul_le_mul_of_nonneg_right hA₁ hτ.le).trans (by gcongr)
  have m₂ : (errConst+27648)*(s₂.xi k)^2 ≤ κ/4*s₂.xi k := by
    rw [le_div_iff₀ hE] at k₃
    calc _ = s₂.xi k*(errConst+27648)*s₂.xi k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k₃ hx.le
  have m₃ : (K+1)/A*s₂.xi k ≤ κ/4*s₂.xi k := mul_le_mul_of_nonneg_right hA₂ hx.le
  have m₄ : 0 < κ*s₂.xi k := mul_pos hκ hx
  linarith

end
end WindowHomogeneous
