module

public import SarvateZhang.MixedBudget

@[expose] public section

namespace SarvateZhang

/-- Counts of factor pairs, doubled triangles, and copies assigned to each
of the three distinguished prism colors. -/
theorem mixedDistribution_budget {s lam d m : ℕ} (hs : s % 6 = 0) (hs30 : 30 ≤ s)
    (hl : lam % 6 = 1) (hl7 : 7 ≤ lam) (hd : d % 6 = 2)
    (hm : m = lam * (s - 5) + d) (hcost : d * (s / 2 + 2) ≤ 10 * lam) :
    ∃ p τ π : ℕ, 2 * p + m = lam * (s - 1) ∧ p * (s / 2) = m + 3 * τ ∧
      3 * τ ≤ π * s ∧ π ≤ (lam - 1) / 2 ∧
      3 * π ≤ p ∧ p - 3 * π ≤ (s - 4) * ((lam - 1) / 2) := by
  let half := d / 2
  let e := s / 2 + 2
  have hd2 : d = 2 * half := by omega
  have he17 : 17 ≤ e := by omega
  have hhe : half * e ≤ 5 * lam := by
    change d * e ≤ 10 * lam at hcost
    rw [hd2, Nat.mul_assoc] at hcost
    omega
  have hhalf : 17 * half ≤ 5 * lam := by
    calc
      _ ≤ e * half := Nat.mul_le_mul_right half he17
      _ = half * e := Nat.mul_comm _ _
      _ ≤ _ := hhe
  have hhalf_le : half ≤ 2 * lam := by omega
  let p := 2 * lam - half
  have hp : p + half = 2 * lam := Nat.sub_add_cancel hhalf_le
  let h := 5 * lam - half * e
  have hh : h + half * e = 5 * lam := Nat.sub_add_cancel hhe
  have hmod : (half * e) % 3 = 2 := by
    rw [Nat.mul_mod, show half % 3 = 1 by omega, show e % 3 = 2 by omega]
  have hm5 : (5 * lam) % 3 = 2 := by
    rw [Nat.mul_mod, show lam % 3 = 1 by omega]
  let τ := h / 3
  have hτ : 3 * τ = h := by dsimp [τ]; omega
  let π := (3 * τ + s - 1) / s
  have hπ_le : π * s ≤ 3 * τ + s - 1 := Nat.div_mul_le_self _ _
  have hπ_lt : 3 * τ + s - 1 < π * s + s := by
    have hr := Nat.mod_lt (3 * τ + s - 1) (show 0 < s by omega)
    have hm := Nat.mod_add_div (3 * τ + s - 1) s
    rw [Nat.mul_comm s] at hm
    change (3 * τ + s - 1) % s + π * s = 3 * τ + s - 1 at hm
    omega
  have hπ_cover : 3 * τ ≤ π * s := by omega
  have hπ_small : 6 * π < lam + 6 := by
    have ha : π * s < 5 * lam + s := by omega
    have hb : 6 * (π * s) < 6 * (5 * lam + s) := Nat.mul_lt_mul_of_pos_left ha (by decide)
    have hc : 30 * lam ≤ s * lam := Nat.mul_le_mul_right _ hs30
    have hd : (6 * π) * s < (lam + 6) * s := by
      rw [Nat.add_mul]
      rw [← Nat.mul_assoc] at hb
      have he : 6 * (5 * lam + s) = 30 * lam + 6 * s := by ring
      rw [he] at hb
      rw [Nat.mul_comm s lam] at hc
      omega
    exact Nat.lt_of_mul_lt_mul_right hd
  have hdecomp : 2 * p + m = lam * (s - 1) := by
    have he : (s - 1) = (s - 5) + 4 := by omega
    rw [he, Nat.mul_add, hm, hd2, Nat.mul_comm lam 4]
    omega
  have hcount : p * (s / 2) = m + 3 * τ := by
    have ha : p * (s / 2) + half * (s / 2) = 2 * lam * (s / 2) := by rw [← Nat.add_mul, hp]
    have hb : 2 * lam * (s / 2) = lam * (s - 5) + 5 * lam := by
      have hs2 : 2 * (s / 2) = (s - 5) + 5 := by omega
      calc
        _ = lam * (2 * (s / 2)) := by ring
        _ = _ := by rw [hs2, Nat.mul_add, Nat.mul_comm lam 5]
    rw [show half * e = half * (s / 2) + 2 * half by dsimp [e]; ring] at hh
    rw [hm, hd2, hτ]
    omega
  have hcap : 2 * lam ≤ (s - 4) * ((lam - 1) / 2) := by
    have ha : 26 * ((lam - 1) / 2) ≤ (s - 4) * ((lam - 1) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨p, τ, π, hdecomp, hcount, hπ_cover, by omega, by omega, by omega⟩

#print axioms mixedDistribution_budget

end SarvateZhang
