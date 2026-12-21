module

public import TreeSwitchZero.Twisted

@[expose] public section


/-! Scalar version of Wu and Yang, Proposition 4.1 and equations (13)–(14).
The twist changes after each exchange. The primitive is transported by
multiplication with the product of all preceding ratios. -/
namespace TreeSwitchZero.Residue
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

theorem exchange (w : Vector V) (q b h a a' : RatFun V) (ρ : Vector V)
    (hq : q ≠ 0) (hb : b ≠ 0)
    (step : b / q * a - h / q * a' =
      divergence (w + (logarithm q - logarithm b)) ρ) :
    a - h / b * a' = divergence w ((q / b) • ρ) := by
  rw [div_shift _ _ (div_ne_zero hq hb), log_ratio _ _ hq hb, ← step]
  field_simp

/-- One step stores a ratio, the next scalar and a primitive. -/
structure Step (V : Type) where
  ratio : RatFun V
  value : RatFun V
  primitive : Vector V

def Chain (w : Vector V) (a : RatFun V) : List (Step V) → RatFun V → Prop
  | [], z => z = a
  | s :: ss, z => s.ratio ≠ 0 ∧
      a - s.ratio * s.value = divergence w s.primitive ∧
      Chain (w + logarithm s.ratio) s.value ss z

def accumulated : List (Step V) → Vector V
  | [] => 0
  | s :: ss => s.primitive + s.ratio • accumulated ss

theorem telescope (w : Vector V) (a z : RatFun V) (steps : List (Step V))
    (h : Chain w a steps z) :
    a - (steps.map Step.ratio).prod * z = divergence w (accumulated steps) := by
  induction steps generalizing a w with
  | nil =>
    change z = a at h
    simp [accumulated, h]
  | cons s ss ih =>
    obtain ⟨hn,he,ht⟩ := (show s.ratio ≠ 0 ∧ _ ∧ _ from h)
    rw [accumulated, map_add, div_shift _ _ hn, ← ih _ _ ht, ← he,
      List.map_cons, List.prod_cons]
    ring

end
end TreeSwitchZero.Residue
