module

public import AlonThree.Result

@[expose] public section

/-! # Reducing all orders to a terminal frame and a single descent -/
namespace AlonThree.Plan
open Nested.Numbers Filter Stage

variable {b C D E v n y : ℕ} {c : ℝ}

/-- At a nonterminal call use the next filled block. Both the block and
its unfilled variant are needed at the current site erasure rate. -/
def DescentRule (b C D E : ℕ) (c : ℝ) (v : ℕ) : Prop :=
  ∀ (a : Stage c v) (r : Stage.Step b C a) (p p' : ℝ) (y n τ : ℕ),
    0 < p → p' ≤ 1 → 1 / (2:ℝ)^(6*Stage.growth b*v) ≤ p'-p →
    RateBounds b C v → a.Survives b p →
    Large (2*b) C D E v → Window v y n → v^8 ≤ y → Step b C D E v y τ →
    Result r.next p' (slotRate b (C*v)) (y-τ) (target v y n τ) (z D E (C*v) (y-τ)) →
    Nonempty (Result a p (slotRate b v) y n (z D E v y))

def StopRule (b C D E : ℕ) (c : ℝ) (v : ℕ) : Prop :=
  ∀ (a : Stage c v) (_ : Stage.Step b C a) (p : ℝ) (y n : ℕ),
    a.Survives b p → Window v y n → v^8 ≤ y → y ≤ v^10 →
    Nonempty (Result a p (slotRate b v) y n (z D E v y))

theorem solve (gr : Growth (2*b) C D E) (base : Large (2*b) C D E v)
    {a : Stage c v} (tower : Tower b C a)
    (rates : ∀ i, RateBounds b C (scale C v i))
    (stop : ∀ u ≥ v, StopRule b C D E c u)
    (down : ∀ u ≥ v, DescentRule b C D E c u)
    (i y n : ℕ) (hn : Window (scale C v i) y n) (height : (scale C v i)^8 ≤ y) :
    Nonempty (Result (tower.level i) (exteriorRate b v i) (slotRate b (scale C v i))
      y n (z D E (scale C v i) y)) := by
  have hC : 20*(b+1) ≤ C := by have := gr.high; omega
  induction y using Nat.strong_induction_on generalizing i n with
  | ind y ih =>
    let u := scale C v i
    have hv : v ≤ u := by
      unfold u
      rw [scale_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have large := base.up hv
    have hu : 10000000 ≤ u := large.pos
    obtain ⟨r,eq⟩ := tower.link i
    obtain ⟨pos,lim⟩ := exteriorRate_bounds b v i
    have survives := tower.survives rates pos.le lim i
    by_cases ht : y ≤ u^10
    · exact stop u hv _ r _ y n survives hn height ht
    let τ := quota (2*b) D u y
    have st : Step b C D E u y τ := step gr large (lt_of_not_ge ht)
    have far : u+3 ≤ C*u := by
      have hh := Nat.mul_le_mul_right u (show 4 ≤ C by omega)
      omega
    have gap : τ + C*u + 2 ≤ y := by
      have ha := st.height
      have hx : C*u+2 ≤ (C*u)^8 := by
        have h2 : (C*u)^2 ≤ (C*u)^8 := Nat.pow_le_pow_right (by omega) (by decide)
        nlinarith
      omega
    have win := (window_step hn (by omega) far gap).1
    have child := ih _ st.smaller (i+1) _ win st.height
    rw [eq] at child
    obtain ⟨next⟩ := child
    have up : exteriorRate b v (i+1) ≤ 1 := by
      apply (exteriorRate_bounds _ _ _).2.trans
      unfold siteCeiling
      exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    exact down u hv _ r _ _ y n τ pos up
      (exteriorRate_gap b C v i hC (by have := base.pos; omega))
      (rates i) survives large hn height st next


/-- The rates and the exponent bound are fixed before the order.
Each recursive call reduces y, while the filled tower supplies the blocks. -/
theorem all_orders (hc : c < 1/2) (hb : 500000 ≤ b) (gr : Growth (2*b) C D E)
    (stop : ∀ᶠ v : ℕ in atTop, StopRule b C D E c v)
    (down : ∀ᶠ v : ℕ in atTop, DescentRule b C D E c v) (N : ℕ) :
    ∃ v ≥ N, ∃ (a : Stage c v) (p q : ℝ) (Z : ℕ), 0 < p ∧ 0 < q ∧
      ∀ᶠ n : ℕ in atTop, ∃ z ≤ Z, Nonempty (Result a p q (Nat.log 2 n) n z) := by
  have hC : 20*(b+1) ≤ C := by have := gr.high; omega
  obtain ⟨m,hm⟩ := eventually_atTop.mp (stop.and down)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (tower_rates b C hC)
  obtain ⟨v,hv,a,_,⟨tower⟩⟩ := exists_tower hc hb hC
    (max (max N m) (max k (start (2*b) C D E)))
  have large₀ : Large (2*b) C D E v := large (by omega)
  have hv' := large₀.pos
  refine ⟨v,by omega,a,exteriorRate b v 0,slotRate b v,v^(D+16),
    (exteriorRate_bounds _ _ _).1,slotRate_pos _ _,?_⟩
  filter_upwards [eventually_ge_atTop (2^(v^8)),eventually_ge_atTop 2] with n big hn
  have height : v^8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) big
  refine ⟨z D E v (Nat.log 2 n), (z_bounds D E (by omega) height).2.2, ?_⟩
  have sol := solve gr large₀ tower (hk v (by omega))
    (fun u h => (hm u (by omega)).1) (fun u h => (hm u (by omega)).2)
    0 _ _ (root_window (v := v) (by omega) hn) height
  rw [tower.start] at sol
  exact sol

end AlonThree.Plan
