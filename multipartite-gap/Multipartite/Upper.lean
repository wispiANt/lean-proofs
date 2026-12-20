module
public import Multipartite.Signed
public import Multipartite.Statements
@[expose] public section
namespace Gap
open Finset Real Filter
open scoped Classical
theorem universal : Universal := fun _ _ hk _ G => G.bound hk

theorem Graph.deficit {k r : ℕ} (G : Graph k r) (hk : 2 ≤ k) (ht : r < G.cost)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (k : ℝ) ≤ (1+z)^(2*r) / z^(4*(2*r-G.cost)) := by
  let := Fintype.ofFinite G.V
  choose a ha using G.onto
  have mate (i : Fin k) : ∃ y, G.part y = i ∧ Disjoint (G.word (a i)) (G.word y) := by
    by_contra! bad
    apply ht.not_ge
    apply le_trans _ (G.size (a i)).le
    apply G.hit
    intro y
    by_cases e : G.part y = i
    · exact not_disjoint_iff_nonempty_inter.mp (bad y e)
    · exact G.meet (by rw [ha]; exact Ne.symm e)
  choose b hb hd using mate
  refine signed (fun i => G.word (a i)) (fun i => G.word (b i)) (by omega) hd
    (fun i j hij => G.meet (x := a i) (y := b j) (by rw [ha,hb]; exact hij)) ?_ ?_ hz hz'
  · intro i j hij
    simp only [union_inter_distrib_right, inter_union_distrib_left]
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    have h₁ := G.endpoints (x := a i) (y := a j) (by rw [ha,ha]; exact hij)
    have h₂ := G.endpoints (x := a i) (y := b j) (by rw [ha,hb]; exact hij)
    have h₃ := G.endpoints (x := b i) (y := a j) (by rw [hb,ha]; exact hij)
    have h₄ := G.endpoints (x := b i) (y := b j) (by rw [hb,hb]; exact hij)
    omega
  · intro i
    apply le_trans (card_union_le _ _)
    rw [G.size,G.size]; omega

theorem upper : Upper := by
  intro c hc
  let z := min (c/8) (1/2)
  have hz : 0 < z := by unfold z; positivity
  have hz₁ : z < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hz₂ : z ≤ c/8 := min_le_left _ _
  have hl := log_neg hz hz₁
  have hn := neg_pos.mpr hl
  let ε := min (1/2) (c / (8 * (-log z)))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ 1/2 := min_le_left _ _
  have he₂ := (le_div_iff₀ (by positivity : 0 < 8 * (-log z))).mp
    (show ε ≤ c / (8 * (-log z)) from min_le_right _ _)
  refine ⟨ε,he, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr k hk h G
  have hr' : 0 < (r : ℝ) := by positivity
  by_contra! ht
  have gt : r < G.cost := by
    have : (r : ℝ) < G.cost := by nlinarith
    exact_mod_cast this
  have h₀ := h.trans (G.deficit hk gt hz hz₁.le)
  have h₁ := log_le_log (exp_pos _) h₀
  rw [log_exp, log_div (by positivity) (by positivity), log_pow, log_pow] at h₁
  have hb := G.bound hk
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : G.cost ≤ 2*r)] at h₁
  push_cast at h₁
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < 1+z)
  have h₃ := mul_le_mul_of_nonneg_right he₂ hr'.le
  have h₄ := mul_lt_mul_of_pos_right ht (neg_pos.mpr hl)
  nlinarith [mul_le_mul_of_nonneg_right h₂ hr'.le,
    mul_le_mul_of_nonneg_right hz₂ hr'.le]
end Gap
