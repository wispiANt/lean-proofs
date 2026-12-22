module

public import EH26.Binary82
public import EH26.Half86.Reduce

/-! Two letter-free lemmas for certificates over a compact graph.

* `flat_of_slopes`: a binary code whose signs are *defined* by one slope per
  splitting block is flat. No triple is checked.
* `cost_of_gaps`: if every separation of x < y at stage e is witnessed by a
  prefix-count gap of at least e at a test time, and test times move
  monotonically along cups (resp. caps), then every cup costs at most ρ·A and
  every cap at most ρ·Z, where W j ≤ ρ·j. This is the counting argument of the
  transfer, as a potential for `Pot`. No letter is enumerated. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH26.Flat82

/-- Slope-defined binary codes are flat. -/
theorem flat_of_slopes {k m : Nat} {a : Code} {f : Nat → Nat} (hm : 0 < m)
    (legal : a.Legal k (cap k)) (σ : Nat → Nat → Rat)
    (cut : ∀ i < a.last, f i / m = a.cut i)
    (first : ∀ x y, x < y → y ≤ a.last →
      (fine a f).block ((fine a f).edge x y - 1) x = (fine a f).block ((fine a f).edge x y) x)
    (ne : ∀ x y z, x < y → y < z → z ≤ a.last →
      σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x) ≠
        σ ((fine a f).edge y z) ((fine a f).block ((fine a f).edge y z) y))
    (sgn : ∀ x y z, x < y → y < z → z ≤ a.last → a.sign x y z =
      decide (σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x) <
        σ ((fine a f).edge y z) ((fine a f).block ((fine a f).edge y z) y))) :
    Flat m a f (fork a f σ) := by
  refine Binary.flat hm legal ⟨cut, first, ?_, ?_⟩
  · intro x y z xy yz hz s
    rw [sgn x y z xy yz hz] at s
    exact of_decide_eq_true s
  · intro x y z xy yz hz s
    rw [sgn x y z xy yz hz] at s
    have h := of_decide_eq_false s
    have n := ne x y z xy yz hz
    exact Rat.lt_of_le_of_ne (Rat.not_lt.mp h) (fun e => n e.symm)

/-- A potential from gap witnesses. `cnt x s` is a count of word x at time s
(prefix ones for cups, remaining zeros for caps), `tm x y` the test time of
the separation of x < y, and `R` the direction of time along the chains. -/
theorem pot_of_gaps {a : Code} {k B : Nat} (legal : a.Legal k B) (s : Bool) (W : Nat → Rat)
    (ρ : Rat) (hρ : 0 ≤ ρ) (hW : ∀ j < k, 1 ≤ j → W j ≤ ρ * j) (A : Nat)
    (cnt : Nat → Nat → Nat) (tm : Nat → Nat → Nat) (R : Nat → Nat → Prop)
    (gap : ∀ y ≤ a.last, ∀ x < y, cnt x (tm x y) + a.edge x y ≤ cnt y (tm x y))
    (mono : ∀ x ≤ a.last, ∀ t u, R t u → cnt x t ≤ cnt x u)
    (top : ∀ x ≤ a.last, ∀ t, cnt x t ≤ A)
    (turn : ∀ z ≤ a.last, ∀ y < z, ∀ x < y, a.sign x y z = s → R (tm x y) (tm y z)) :
    Pot a s W (fun x y => ρ * ((A:Rat) - cnt x (tm x y))) (ρ * A) := by
  have We : ∀ y ≤ a.last, ∀ x < y, W (a.edge x y) ≤ ρ * (a.edge x y : Nat) := by
    intro y hy x xy
    have r := a.edge_range legal xy hy
    exact hW _ r.2 r.1
  have cast_le : ∀ {p q : Nat}, p ≤ q → (p:Rat) ≤ q := fun h => Rat.natCast_le_natCast.mpr h
  refine ⟨Rat.mul_nonneg hρ (Rat.natCast_nonneg), ?_, ?_, ?_⟩
  · intro y hy x xy
    have hy' : y ≤ a.last := by omega
    have g := gap y hy' x xy
    have t := top y hy' (tm x y)
    have e : ((cnt x (tm x y) + a.edge x y : Nat) : Rat) ≤ A := cast_le (by omega)
    rw [Rat.natCast_add] at e
    refine Rat.le_trans (We y hy' x xy) (Rat.mul_le_mul_of_nonneg_left ?_ hρ)
    grind
  · intro z hz y yz x xy sg
    have hz' : z ≤ a.last := by omega
    have g := gap y (by omega) x xy
    have mo := mono y (by omega) _ _ (turn z hz' y yz x xy sg)
    have e : ((cnt x (tm x y) + a.edge x y : Nat) : Rat) ≤ cnt y (tm y z) := cast_le (by omega)
    rw [Rat.natCast_add] at e
    have w := We y (by omega) x xy
    have q : ρ * (a.edge x y : Nat) + ρ * ((A:Rat) - cnt y (tm y z)) ≤
        ρ * ((A:Rat) - cnt x (tm x y)) := by
      rw [← Rat.mul_add]
      exact Rat.mul_le_mul_of_nonneg_left (by grind) hρ
    exact Rat.le_trans (add_le_add' w Rat.le_refl) q
  · intro y hy x xy
    have c := Rat.natCast_nonneg (a := cnt x (tm x y))
    exact Rat.mul_le_mul_of_nonneg_left (by grind) hρ

/-- Cup and cap costs from gap witnesses, without enumerating letters. -/
theorem cost_of_gaps {a : Code} {k B : Nat} (legal : a.Legal k B) (W : Nat → Rat)
    (ρ : Rat) (hρ : 0 ≤ ρ) (hW : ∀ j < k, 1 ≤ j → W j ≤ ρ * j) (A Z : Nat)
    (ones zeros : Nat → Nat → Nat) (tm : Nat → Nat → Nat)
    (gap₁ : ∀ y ≤ a.last, ∀ x < y, ones x (tm x y) + a.edge x y ≤ ones y (tm x y))
    (mono₁ : ∀ x ≤ a.last, ∀ t u, t ≤ u → ones x t ≤ ones x u)
    (top₁ : ∀ x ≤ a.last, ∀ t, ones x t ≤ A)
    (gap₂ : ∀ y ≤ a.last, ∀ x < y, zeros x (tm x y) + a.edge x y ≤ zeros y (tm x y))
    (mono₂ : ∀ x ≤ a.last, ∀ t u, u ≤ t → zeros x t ≤ zeros x u)
    (top₂ : ∀ x ≤ a.last, ∀ t, zeros x t ≤ Z)
    (cups : ∀ z ≤ a.last, ∀ y < z, ∀ x < y, a.sign x y z = true → tm x y ≤ tm y z)
    (caps : ∀ z ≤ a.last, ∀ y < z, ∀ x < y, a.sign x y z = false → tm y z ≤ tm x y) :
    a.chains.cost W ≤ ρ * A + ρ * Z :=
  cost_of_pots
    (pot_of_gaps legal true W ρ hρ hW A ones tm (· ≤ ·) gap₁ mono₁ top₁ cups)
    (pot_of_gaps legal false W ρ hρ hW Z zeros tm (fun t u => u ≤ t) gap₂ mono₂ top₂ caps)

end Half
