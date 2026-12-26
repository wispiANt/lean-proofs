module
public import CrossMany.Band
@[expose] public section
noncomputable section
open EF Finset Unequal EMC
open ThreeWise (degree count bin bin_pos)
namespace CrossMany
namespace Prefix
variable {m a k : ℕ} {E : Family m} {c : ℝ}

theorem slim_exists (hr : Right E) (ha : a ≤ m) (hk : k < m) (hc : 0 < c)
    (low : (a:ℝ)/m < c/2) (rare : k*((a:ℝ)/m) ≤ 1/4)
    (miss : holeFraction E a ≤ 1/4) :
    ∃ X ∈ E, X.card = a ∧ Slim c k X ∧ X ∩ suffix m k = ∅ := by
  obtain ⟨p,hp⟩ := edge_exists hk
  let A : Family m := layer a univ
  let B := A ∩ E
  let F := B.filter fun X => X ∩ suffix m k = ∅
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hk
  have b := bin_pos ha
  have d (i : Fin m) : (degree A i:ℝ) = bin m a*(a/m:ℝ) := by
    rw [← mul_div_assoc,eq_div_iff mp.ne',mul_comm]
    unfold A bin
    exact_mod_cast full_degree i a
  have f : (F.card:ℝ) ≥ bin m a/2 := by
    have y : (B.card:ℝ) ≥ 3/4*bin m a := by
      rw [holeFraction,div_le_iff₀ b] at miss
      change _ ≤ (count E a:ℝ)
      linarith
    have u : B.card ≤ F.card + ∑ X ∈ A, (X ∩ suffix m k).card := by
      have le : B.card ≤ F.card+∑ X ∈ B, (X ∩ suffix m k).card := by
        unfold F
        rw [card_filter,← sum_add_distrib]
        conv_lhs => rw [show B.card = ∑ _X ∈ B, 1 by simp]
        apply sum_le_sum
        intro X _
        split
        · omega
        next h => exact (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).trans_le (by omega)
      exact le.trans (Nat.add_le_add_left (sum_le_sum_of_subset (inter_subset_left : B ⊆ A)) _)
    have v := avg_degree (E := A) (p := p) (suffix m k) (fun i _ => by
      exact_mod_cast (d i).trans (d p).symm |>.le)
    rw [card_suffix hk.le] at v
    have z : (B.card:ℝ) ≤ F.card+k*(degree A p:ℝ) := by
      exact_mod_cast u.trans (Nat.add_le_add_left v _)
    rw [d] at z
    linarith [mul_le_mul_of_nonneg_left rare b.le]
  by_contra! bad
  have s : ∀ X ∈ F, ¬Slim c k X := by
    intro X hx h
    obtain ⟨v,e⟩ := mem_filter.mp hx
    obtain ⟨x,y⟩ := mem_inter.mp v
    exact (bad X y (mem_powersetCard.mp x).2 h).ne_empty e
  have g := last_degree hp (E := F) (by
    intro i le X hx hi
    obtain ⟨v,e⟩ := mem_filter.mp hx
    obtain ⟨x,y⟩ := mem_inter.mp v
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (shift_card hi).trans (mem_powersetCard.mp x).2⟩,shift_in hr le y hi⟩,
      (shift_pattern hp le X).trans e⟩) s
  have l : degree F p ≤ degree A p :=
    card_le_card (filter_subset_filter _ ((filter_subset _ _).trans inter_subset_left))
  have z := g.trans (Nat.cast_le.mpr l)
  rw [d] at z
  linarith [mul_lt_mul_of_pos_left low b,mul_le_mul_of_nonneg_left f hc.le]
end Prefix

namespace Deep
variable {r n t k : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ} (h : Deep r ε p θ t n G a s)
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
include h
theorem prefix_lt (hk : k ≤ H r ε^18) : k < n+1 := by
  have u : (k:ℝ) ≤ K^18 := by exact_mod_cast hk
  have k0 := h.pos
  exact_mod_cast (show (k:ℝ) < M by linarith [h.huge (by decide : 18 ≤ 99),pow_pos k0 18])

theorem room (hk : k ≤ H r ε^18) (i : Fin r)
    (hi : ActiveRow (H r ε) (n+1) (a i)) : k+r*H r ε^3 < a i := by
  have k0 := h.pos
  have m0 : 0 < M := by positivity
  have y : (k:ℝ) ≤ K^18 := by exact_mod_cast hk
  have v := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1
  unfold ActiveRow at hi
  rw [div_lt_div_iff₀ (by positivity) m0] at hi
  have z : (k:ℝ)+r*K^3 ≤ 2*K^18 := by
    linarith [mul_le_mul_of_nonneg_right v (pow_pos k0 3).le,h.pow (by decide : 4 ≤ 18)]
  exact_mod_cast (show (k:ℝ)+r*K^3 < a i by
    apply lt_of_mul_lt_mul_right _ (pow_pos k0 40).le
    linarith [mul_le_mul_of_nonneg_right z (pow_pos k0 40).le,h.huge (by decide : 58 ≤ 99),
      pow_pos k0 58])

theorem inactive (hk : k ≤ H r ε^18) (i : Fin r)
    (hi : ¬ ActiveRow (H r ε) (n+1) (a i)) :
    ∃ X ∈ G i, X.card = a i ∧ Prefix.Slim (line p θ ε i) k X ∧ X ∩ suffix (n+1) k = ∅ := by
  have k0 := h.pos
  have u := le_of_not_gt (show ¬1/K^40 < (a i:ℝ)/M from hi)
  apply Prefix.slim_exists (h.obs.right i) (h.cap_lt_dim i).le (h.prefix_lt hk) (h.line_pos i)
  · have e : 1/K^40 < 1/K/2 := by
      field_simp
      linarith [h.pow (by decide : 1 ≤ 39),h.big]
    unfold line
    linarith [(rate_range (h.valid i) ⟨h.root.1,h.root.2.1⟩).1,
      show rates p θ i = rate (p i) θ from rfl]
  · apply (mul_le_mul (show (k:ℝ) ≤ K^18 by exact_mod_cast hk) u (by positivity)
      (by positivity)).trans
    field_simp
    linarith [h.pow (by decide : 1 ≤ 22),h.big]
  apply (h.holes i).trans
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [h.huge (by decide : 11 ≤ 99),pow_pos k0 11]
end Deep
end CrossMany
