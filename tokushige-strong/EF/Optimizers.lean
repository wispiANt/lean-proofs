module

public import EF.Star

@[expose] public section

open Finset
namespace EF
open Weighted

theorem odds_ge_one {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) : 1 ≤ odds p :=
  (le_div_iff₀ hp).mpr (by linarith)

theorem uniform_limit {r t : ℕ} (hr : 3 ≤ r) :
    (t:ℝ) ≤ threshold (1/2) r ↔ t ≤ 2^r-r-1 := by
  have hh := limit_gt hr (show (1:ℝ) ≤ 1 by norm_num)
  unfold limit at hh
  norm_num at hh
  have he : (r:ℝ) + 1 ≤ 2^r := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hn : r+1 ≤ 2^r := by exact_mod_cast he
  rw [threshold,show odds (1/2) = 1 by norm_num [odds],
    ← Nat.cast_le (α := ℝ) (m := t) (n := 2^r-r-1),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)]
  norm_num
  constructor <;> intro h <;> linarith

theorem optimizers : Optimizers := by
  intro r n t hr ht hn p hp hu
  have hw := odds_ge_one hp hu
  refine ⟨profile (single_turns hr hw),peak_card hr ht hn hw,?_,?_⟩
  · intro l hl
    exact (classify hr ht hn hw hl).imp_left fun he => ⟨he.1,he.2.1⟩
  intro h
  have a := star_sets hr ht hn hw h
  have b := star_only hr ht hn hw h
  have c : n-t ∈ peaks (n-t) (score (odds p) r n t) ↔ (t:ℝ) ≤ threshold p r :=
    ⟨fun e => b (.inl e),fun e => (a e).1.1⟩
  refine ⟨c,⟨fun e => b (.inr e),fun e => (a e).1.2⟩,
    fun e => (a e.le).2.1 e,fun e => (a e.le).2.2 e,?_⟩
  intro he
  subst p
  exact c.trans (uniform_limit hr)
end EF
