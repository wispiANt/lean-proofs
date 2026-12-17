module
public import TruncatedKatona.ExchangeStructure
public import TruncatedKatona.Reindex
public import TruncatedKatona.Tail
public import TruncatedKatona.Limit

@[expose] public section

open Finset Filter Topology Real
namespace TruncatedKatona

theorem eventual_win (t : ℕ) (ht : 2 ≤ t) :
    ∀ᶠ n in atTop, Wins n t (upperRank n t) := by
  filter_upwards [upper_grid t] with n hg
  obtain ⟨hk,hn,hlog,_,hn₀⟩ := hg
  obtain ⟨hd,hl,he⟩ := upper_test (by exact_mod_cast hn₀ : (0:ℝ) < n)
    hlog (by exact_mod_cast ht : (2:ℝ) ≤ t)
  apply Structural.upper ht hk hn
  intro T W s p L hw hT ht' hs _ hps hp hL hr hpair hc
  let _ : Nonempty ↥T := ht'.coe_sort
  apply Exchange.reindex T W L (fun w h => s.choose p * w <
    (s.choose p + s.choose (p-1)) * h) hw hT hr hpair hc
  have hN : (n:ℝ) = Fintype.card ↥T + (s:ℝ) + 1 := by
    rw [Fintype.card_coe]
    exact_mod_cast hs.symm
  have hb : (Fintype.card ↥T:ℝ)/2 + √((n:ℝ)*log n)/2 ≤ L := by
    have hp' : 2*(p:ℝ) = s + (t:ℝ) := by exact_mod_cast hp
    have hL' : (L:ℝ) + p = upperRank n t := by exact_mod_cast hL
    have hu : ((n:ℝ)+t)/2 + √((n:ℝ)*log n)/2 ≤ upperRank n t := Nat.le_ceil _
    linarith
  exact Exchange.tail_gain hp hps ht hN hd hl hb he

theorem sharp_threshold (t : ℕ) (ht : 2 ≤ t) :
    (∀ᶠ n in atTop, IsLeast {k | Wins n t k} (threshold n t)) ∧
    Tendsto (fun n => deviation n t) atTop (𝓝 (1 / 2 : ℝ)) :=
  from_upper t ht (eventual_win t ht)

end TruncatedKatona
