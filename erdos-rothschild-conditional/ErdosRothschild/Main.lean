module

public import Mathlib
public import ErdosRothschild.HostBounds
public import ErdosRothschild.Stability
public import ErdosRothschild.RedBlock
public import ErdosRothschild.Assembly

@[expose] public section

/-!
# Conjecture 1.14 conditional on the two published inputs only

`Main.conj114_conditional : (∀ r, 2 ≤ r → Hyp52 r ∧ Hyp212 r) → Conj114`.

1. `good_of_redStars`: the red-star property of `RedBlock` is `HostCount.Good` on the same host.
2. `upper`: `Assembly.Upper r` from `Hyp52 r`, `Hyp212 r` (`2 ≤ r`):
   `(1 - 2^(-εn)) Fmax ≤ #(Valid ∧ PerfectRed δ)` (`Stability`) `≤ N` (`RedBlock`, `P = Good`) `≤ h`
   (`HostCount.N_le_h`).
3. `conj114_conditional`: `Assembly.conj114_of_upper`.
Only `N ≤ h` is used here (never `F ≤ N`); `Assembly` uses only `N ≤ F`.
-/

namespace ErdosRothschild.Main

open ErdosRothschild

/-- **Bridge.** Red stars imply good on the same host. -/
theorem good_of_redStars {r L : ℕ} {m : Fin r → ℕ} (χ : (host L m).EdgeLabeling (Fin 2))
    (h : RedBlock.RedStars χ) : HostCount.Good χ := by
  rintro ⟨o, a⟩ hx
  change o = none at hx
  subst hx
  obtain ⟨i, hi⟩ := h a
  refine ⟨i, ?_⟩
  rintro ⟨o', b⟩ hy hxy
  change o' = some i at hy
  subst hy
  exact hi b hxy

/-- **Upper** at `k = r + 1` from the two published inputs (`2 ≤ r`). -/
theorem upper {r : ℕ} (hr : 2 ≤ r) (h52 : Hyp52 r) (h212 : Hyp212 r) : Assembly.Upper r := by
  obtain ⟨δ, hδ, N1, hcard⟩ := RedBlock.card_target hr
  obtain ⟨N2, ε, hε, -, hstab⟩ := Stability.stability hr h52 h212 hδ
  refine ⟨max N1 N2, ε, hε, fun n hn L m hsum hL2 hL hLm hext => ?_⟩
  have h1 := hstab n (le_of_max_le_right hn) L m hsum hL2 hLm hext
  have h2 : Nat.card {χ : (host L m).EdgeLabeling (Fin 2) //
      Valid (r + 1) χ ∧ PerfectRed r δ (host L m) χ} ≤ HostCount.N L m :=
    hcard L m hL2 hL hLm (by rw [hsum]; exact le_of_max_le_left hn) (r + 1) HostCount.Good
      (fun χ _ hχ => good_of_redStars χ hχ)
  have h2R : (Nat.card {χ : (host L m).EdgeLabeling (Fin 2) //
      Valid (r + 1) χ ∧ PerfectRed r δ (host L m) χ} : ℝ) ≤ (HostCount.N L m : ℝ) := by
    exact_mod_cast h2
  have h3 : (HostCount.N L m : ℝ) ≤ (Normalisation.h L m : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 (HostCount.N_le_h L m)
    push_cast at this
    exact this
  exact h1.trans (h2R.trans h3)

/-- **Conjecture 1.14 (`k = r + 1`), conditional on `Hyp52 r ∧ Hyp212 r` for every `r ≥ 2`.** -/
theorem conj114_conditional
    (H : ∀ r : ℕ, 2 ≤ r → ErdosRothschild.Hyp52 r ∧ ErdosRothschild.Hyp212 r) :
    ErdosRothschild.Conj114 :=
  Assembly.conj114_of_upper fun r hr => ⟨(H r hr).1, upper hr (H r hr).1 (H r hr).2⟩

end ErdosRothschild.Main
