module

public import AlonThree.Copies
public import AlonThree.Diameter
public import AlonThree.Volume

@[expose] public section

/-! # The initial block at every density below one half

Choose the cube once for the requested density. The number of copies can
then vary independently, so that their silence penalty grows linearly while
the physical size per copy remains fixed.
-/

namespace AlonThree

abbrev SeedSite (m u : ℕ) := Fin u × (CubeWord m × Fin 3)

def seedGraph (m r u : ℕ) : SimpleGraph (SeedSite m u) :=
  copyGraph u (fiberGraph (cubeGraph m r))

theorem seed_card (m u : ℕ) :
    Fintype.card (SeedSite m u) = u * (2 ^ m * 3) := by
  simp [SeedSite, CubeWord]

/-- A single choice of the base dimension and radius works for all positive
copy counts. The block admits four messages, tolerates eight extra deleted
sites and has loss equal to the copy count. -/
theorem exists_seed (c : ℝ) (hc : c < 1 / 2) :
    ∃ m r : ℕ, ∀ u : ℕ, 0 < u →
      c * Fintype.card (SeedSite m u) < ((u * (cubeVolume m r * 3) : ℕ) : ℝ) ∧
      ∃ B : Block (SeedSite m u) (seedGraph m r u) (u * (cubeVolume m r * 3)) 4 u,
        ∀ E, B.bad E ↔ E.Nonempty := by
  obtain ⟨m, r, gap, large, density⟩ := exists_cube_volume c hc
  have base := cube_block_of_volume gap large
  rw [cube_diameter (by omega)] at base
  obtain ⟨B⟩ := base
  refine ⟨m, r, fun u hu => ⟨?_, ?_⟩⟩
  · rw [seed_card]
    push_cast
    have h := (lt_div_iff₀ (show (0 : ℝ) < 2 ^ m by positivity)).mp density
    calc
      c * (u * (2 ^ m * 3)) = (c * 2 ^ m) * (u * 3) := by ring
      _ < (cubeVolume m r : ℝ) * (u * 3) := mul_lt_mul_of_pos_right h (by positivity)
      _ = u * ((cubeVolume m r : ℝ) * 3) := by ring
  · have copies : ∃ A : Block (SeedSite m u) (seedGraph m r u)
        (u * (cubeVolume m r * 3)) 4 (u * 1), ∀ E, A.bad E ↔ E.Nonempty :=
      ⟨B.copies u hu, fun _ => Iff.rfl⟩
    let P (k : ℕ) := ∃ A : Block (SeedSite m u) (seedGraph m r u)
        (u * (cubeVolume m r * 3)) 4 k, ∀ E, A.bad E ↔ E.Nonempty
    exact Eq.mp (congrArg P (Nat.mul_one u)) copies

end AlonThree
