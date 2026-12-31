module

public import AlonThree.Recursion
public import AlonThree.Root
public import AlonThree.Stop

@[expose] public section

/-! # Reduction to a single uniform descent step -/
namespace AlonThree.Plan
open Nested.Numbers Filter

theorem stops_eventually {b C D E : ℕ} {c : ℝ} (hc : c ≤ 1) :
    ∀ᶠ v : ℕ in atTop, StopRule b C D E c v := by
  filter_upwards [eventually_ge_atTop (start (2*b) C D E)] with v hv
  intro a r p y n h hn height last
  exact stop r h hn height last hc (large hv)

theorem scales (b : ℕ) (hb : 500000 ≤ b) :
    ∃ C D E, Growth (2*b) C D E ∧ 2000000*(b+1) ≤ C := by
  obtain ⟨C,D,E,gr,eq⟩ := Nested.Numbers.growth (2*b) (by omega)
  refine ⟨C,D,E,gr,?_⟩
  have h := gr.tall
  have : 256*b ≤ D := by nlinarith
  rw [eq]
  nlinarith

/-- The initial scale may depend on c and every fixed numerical parameter. -/
def UniformDescent : Prop :=
  ∀ (b C D E : ℕ) (d : ℝ), 500000 ≤ b → Growth (2*b) C D E →
    2000000*(b+1) ≤ C → 1/3 < d → d < 1/2 →
    ∀ᶠ v : ℕ in atTop, DescentRule b C D E d v

theorem from_descent (down : UniformDescent) (c : ℝ) (hc : c < 1/2) : Construction c := by
  obtain ⟨d,hd,below⟩ := exists_between (max_lt hc (by norm_num : (1:ℝ)/3 < 1/2))
  obtain ⟨C,D,E,gr,big⟩ := scales 500000 le_rfl
  apply construction c d hd below
  exact all_orders below le_rfl gr (stops_eventually (by linarith))
    (down _ _ _ _ d le_rfl gr big ((le_max_right _ _).trans_lt hd) below)

end AlonThree.Plan
