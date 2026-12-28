module

public import Joined.WindowHomogeneous.TopPair

@[expose] public section

/-! 18.9 without the constant sizes: if the children at all sizes `A ≤ n < 2A` have mean at least
`ℓn`, then `ℓ` is at most `CA^{-2/5}τ+Cξ²`. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter
open scoped BigOperators Topology
namespace WindowHomogeneous
noncomputable section

theorem row_sum {ε : ℝ} (hε : 0 < ε) : ∃ A₀ : ℕ, ∃ C₁ : ℝ, 9 ≤ C₁ ∧ 4 ≤ A₀ ∧
    ∀ {C₀ R h base : ℝ} {A : ℕ}, C₁ ≤ C₀ → 1 ≤ R → 2 < h → h < 17/8 → 0 ≤ base → A₀ ≤ A →
    ∀ {s : HomogeneousSequence}, s.Valid ε →
    ∀ᶠ i in atTop, ∀ (k : ℕ) (L : ℕ → ℝ) (ℓ : ℝ), 8 ≤ ε*(s.r i/2^(k+1):ℕ) → 8 ≤ s.r i/2^(k+1) →
      s.r i/2^(k+1) ≤ A →
      (∀ n, A ≤ n → n < 2*A → Admissible (s.r i/2^(k+1)) n → -1 ≤ L n ∧ ℓ*n ≤ L n ∧
        ∃ U, TreeChild s i C₀ ε R h (s.r i/2^(k+1)) n U (L n) ∧ U ≤ base*n) →
      ℓ ≤ 20*capConst h*spreadConst base*(A:ℝ)^(-2/5:ℝ)*s.tau i+
        (errConst+27648)*(s.xi i)^2 := by
  obtain ⟨A₀,C₁,hC₁,hA₀,hmain⟩ := tree_above hε
  refine ⟨A₀,C₁,hC₁,hA₀,?_⟩
  intro C₀ R h base A hC hR hh hh' hb hA s hs
  filter_upwards [hmain hC hR hh hh' hb hA hs,top_sum (C₀ := C₀) (h := h) hε hs (by linarith) hR,
    eventually_scale (C := 1) hs hR,hs.1.eventually_ge_atTop (2*A+10)] with i h₁ h₂ h₃ hr
  obtain ⟨-,-,-,hτ,hτ₁,hξ₁,-⟩ := h₃
  intro k L ℓ hq hq₁ hqA hchild
  have hlev := (level_top (s.r i) (k+1)).halves
  have hsum := halves_add (s.r i)
  have hnear := halves_near (s.r i)
  set q := s.r i/2^(k+1) with hqdef
  obtain ⟨t₁,e₁,b₁,l₁⟩ := halving_leaves (A := A) (by omega) (q := q) (by omega) (loHalf (s.r i))
    (by omega) (Or.inr ⟨k,hlev.2⟩)
  obtain ⟨t₂,e₂,b₂,l₂⟩ := halving_leaves (A := A) (by omega) (q := q) (by omega) (upHalf (s.r i))
    (by omega) (Or.inr ⟨k,hlev.1⟩)
  let S (m : ℕ) : Prop := A ≤ m ∧ m < 2*A ∧ Admissible q m
  have hS (n) (hn : S n) := hchild n hn.1 hn.2.1 hn.2.2
  obtain ⟨U₁,m₁,c₁,k₁⟩ := h₁ q L t₁ S hq hq₁ hqA b₁ (by omega) l₁
    fun n hn => ⟨(hS n hn).1,(hS n hn).2.2⟩
  obtain ⟨U₂,m₂,c₂,k₂⟩ := h₁ q L t₂ S hq hq₁ hqA b₂ (by omega) l₂
    fun n hn => ⟨(hS n hn).1,(hS n hn).2.2⟩
  rw [e₁] at c₁
  rw [e₂] at c₂
  have k₃ := h₂ q (by omega) _ _ hnear.1 hnear.2 (by omega) _ _ _ _ c₁ c₂
  have k₄ := leafSum_mono (S := S) (fun n hn => (hS n hn).2.1) t₁ l₁
  have k₅ := leafSum_mono (S := S) (fun n hn => (hS n hn).2.1) t₂ l₂
  rw [leafSum_linear] at k₄ k₅
  have hrr : (t₁.rows:ℝ)+t₂.rows = s.r i := by rw [e₁,e₂]; exact_mod_cast (by omega)
  set W := 20*capConst h*spreadConst base*(A:ℝ)^(-2/5:ℝ)*s.tau i+errConst*(s.xi i)^2 with hW
  have hr₁ : (1:ℝ) ≤ s.r i := by exact_mod_cast (by omega : 1 ≤ s.r i)
  have hτξ : s.tau i ≤ s.xi i := tau_le_xi
  have k₆ : 27648*(s.tau i)^3 ≤ 27648*(s.xi i)^2*s.r i := by
    calc
      27648*(s.tau i)^3 = 27648*((s.tau i)^2*s.tau i) := by ring
      _ ≤ 27648*((s.xi i)^2*s.r i) := by gcongr; linarith
      _ = _ := by ring
  have k₇ : (ℓ-W-27648*(s.xi i)^2)*s.r i ≤ 0 := by
    rw [← hrr] at k₆ ⊢
    nlinarith
  have k₈ : ℓ-W-27648*(s.xi i)^2 ≤ 0 := by
    by_contra hh
    push Not at hh
    nlinarith
  linarith

end
end WindowHomogeneous
