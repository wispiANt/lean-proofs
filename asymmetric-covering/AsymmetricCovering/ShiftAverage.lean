module
public import AsymmetricCovering.Realization
public import AsymmetricCovering.BudgetStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging over the common shift, followed by extraction of one deterministic
labeling. The population in the frozen count includes every source word. -/
@[expose] public section
namespace AsymmetricCovering
open Finset
noncomputable section
variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Nonempty Y]

theorem extract_shift (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (f g : Ω → Y → X → ℝ) (d c : ℝ)
    (hc : d * Fintype.card Y ≤ ∑ z, p z * ∑ x, ∑ y, f z y x)
    (hl : (∑ z, p z * ∑ x, ∑ y, (f z y x - g z y x)) ≤ c * Fintype.card Y) :
    ∃ z y, d - c ≤ ∑ x, g z y x := by
  have h : (d-c) * Fintype.card Y ≤ ∑ z, p z * ∑ y, ∑ x, g z y x := by
    simp only [sum_sub_distrib,mul_sub] at hl
    have hg (z : Ω) : (∑ x, ∑ y, g z y x) = ∑ y, ∑ x, g z y x := sum_comm
    simp_rw [hg] at hl
    linarith
  by_contra! hn
  have hh (z : Ω) : ∑ y, ∑ x, g z y x < (d-c) * Fintype.card Y := by
    have hx := sum_lt_sum_of_nonempty (univ_nonempty (α := Y)) (fun y _ => hn z y)
    simpa only [sum_const,nsmul_eq_mul,card_univ,mul_comm (Fintype.card Y:ℝ)] using hx
  have hpos : ∃ z, 0 < p z := by
    by_contra! hn
    have h0 := sum_nonpos (s := univ) fun z _ => hn z
    linarith
  obtain ⟨z,hz'⟩ := hpos
  apply h.not_gt
  calc
    _ < ∑ z, p z * ((d-c)*Fintype.card Y) := by
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hh i).le (hp i))
        ⟨z,mem_univ _,mul_lt_mul_of_pos_left (hh z) hz'⟩
    _ = _ := by rw [← sum_mul,hs,one_mul]

namespace Geometry.Tower
open Recode Prefix Labeling
variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
  [DecidableEq I] [DecidableEq K] [DecidableEq F] [DecidableEq U]
  [Fintype I] [Fintype K] [Fintype Fˣ] [Fintype U]
variable {n Q L H : ℕ} (T : Tower F I K) (e : Fin Q ≃ F) (g : Fin L ≃ U)
  (f : Word n → Fin Q × Fin L) (s : Ω → I × K → Seed F U)
  (B : Ω → I × K → Word n → Set (Move F U))
  (Φ : Ω → State I K U → Exclusions F I K U → Fin H)
  (P : Ω → Blocks (I × K) n → Finset ((I × K) × Move F U))
  (query : Ω → State I K U → Finset (I × K))

set_option synthInstance.maxSize 4096 in
theorem extract_cube (p : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (hP : ∀ z x, ∀ a ∈ P z x, a.2 ∈ available e g f (x a.1) (s z a.1))
    (hΦ : ∀ z X E E', (∀ b ∈ query z X, E b = E' b) → Φ z X E = Φ z X E')
    (d C : ℝ)
    (hc : d * 2^(Fintype.card (I × K)*n) * Fintype.card (State I K U) ≤
      ∑ z, p z * ∑ x, ∑ X, (((P z x).image (T.frozen (Φ z) X (tableAt (B z) x))).card:ℝ))
    (hq : (∑ z, p z * ∑ X, ((query z X).card:ℝ)) ≤ C * Fintype.card (State I K U)) :
    Attains Q (Fintype.card (I × K)*n) H (d - Fintype.card (Move F U) * C) := by
  let N := Fintype.card (I × K)*n
  let Z := (2:ℝ)^N
  let D := (Fintype.card (Move F U):ℝ)
  let G := fun z w => T.cubeLabel e g f (s z) (B z) (Φ z) w
  let A := fun z w x => ((distinctUp (G z w) (pack x)).card:ℝ)
  let R := fun z w x => T.frozenNum e g f (s z) (B z) (Φ z) w (P z) x
  have hd : d * Z * Fintype.card (State I K U) ≤ ∑ z, p z * ∑ x, ∑ w, R z w x := by
    refine hc.trans (le_of_eq (sum_congr rfl fun z _ => congrArg (p z * ·)
      (sum_congr rfl fun x _ => ?_)))
    exact (Equiv.sum_comp (Equiv.addRight (T.stateSum e g f (s z) x))
      (fun X => (((P z x).image (T.frozen (Φ z) X (tableAt (B z) x))).card:ℝ))).symm
  have hl : (∑ z, p z * ∑ x, ∑ w, (R z w x - A z w x)) ≤
      D * C * Z * Fintype.card (State I K U) := by
    calc
      _ ≤ ∑ z, p z * (Z * (D * ∑ X, ((query z X).card:ℝ))) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hp z)
        have h := sum_le_sum (s := univ) (fun x _ => T.shift_loss e g f (s z) (B z)
          (Φ z) (query z) (P z) (hP z) (hΦ z) x)
        rw [sum_const,nsmul_eq_mul,card_univ,blocks_card,Nat.cast_pow,Nat.cast_ofNat] at h
        exact h
      _ = Z * (D * ∑ z, p z * ∑ X, ((query z X).card:ℝ)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ Z*D by unfold Z D; positivity)
        linarith
  obtain ⟨z,w,hw⟩ := extract_shift p hp hs R A _ _ hd hl
  refine ⟨G z w,?_⟩
  let E : Blocks (I × K) n ≃ Word N := Equiv.ofBijective pack
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨pack_surj,by rw [blocks_card]; simp [Word,N]⟩)
  rw [sub_mul,← Equiv.sum_comp E (fun x => ((distinctUp (G z w) x).card:ℝ))]
  exact hw

end Geometry.Tower
end
end AsymmetricCovering
