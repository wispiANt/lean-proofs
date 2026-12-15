-- `CWSingle`: the single step of `ColumnWalkCore`.
module

public import Fusible.ColumnWalkCore

@[expose] public section

/-! `ColumnWalkCore.Single` asks, for one lowering between columns k and k+1, for a real
level-one state at k+1 with `τ` larger by one. In the successor case of the argument
("A successor stage goes to the positive edge on its predecessor, lowering its
clock and run length each by one before increment. This gains one on every margin without
changing Y.") τ gains one before the increment and loses it to the increment: it is
unchanged. Only the limit move gains two before the increment.

This module proves:
* `tau_det`: at a column, every real state has the same τ (ceiling cores, projection and the
  visited cell are unique). So no state can have τ+1 where the state has τ.
* `successor_no_gain`, `single_fails`: with the successor stage step (`SuccStage`),
  every real state after a successor move has exactly the old τ; `Single` therefore fails at
  every successor move (MISMATCH).
* `singleW`: the corrected statement `SingleW` (τ does not decrease, which is all that
  `carry_phase` and `propagate` use), from `SuccStage` and the limit move `LimitMove`. The successor case is proved here in full from `SuccStage`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWSingle
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore
noncomputable section

/-! ## Uniqueness: cores, projection, visit and τ -/

/-- Two ceiling cores of one roof agree (`lag_unique`, `core_unique`). -/
theorem cc_eq {P v A A' : ℚ} {k k' : ℕ} (c₁ : S3Core.CeilingCore P v A k)
    (c₂ : S3Core.CeilingCore P v A' k') (h : A = A') :
    c₁.p = c₂.p ∧ c₁.stage = c₂.stage ∧ c₁.i = c₂.i ∧ c₁.core = c₂.core ∧ c₁.j = c₂.j := by
  subst h
  obtain ⟨hp, hs, hi⟩ := StrictCharts.lag_unique c₁.lag c₂.lag
  obtain ⟨hc, hj⟩ := S3Core.core_unique c₁.limit c₂.limit (by rw [c₁.run, c₂.run, hs])
  exact ⟨hp, hs, hi, hc, hj⟩

/-- Two real visits from one start to one cell base have the same precision and time:
a walk visits a base at most once (`PullBack` `visit_unique`). -/
theorem visit_det {v R Y : ℚ} {K K' : ℕ} {d0 d0' : ℤ} (fY : IsFusible Y)
    (w : Visit v R Y K d0) (w' : Visit v R Y K' d0') (re : 0 ≤ d0) (re' : 0 ≤ d0') :
    K = K' ∧ d0 = d0' := by
  obtain ⟨d, kk, t, hK, hd⟩ := w.real re
  obtain ⟨d', kk', t', hK', hd'⟩ := w'.real re'
  obtain ⟨e1, e2⟩ := PullBack.visit_unique fY (t.lower (by norm_num)) (t'.lower (by norm_num))
  subst e1 e2
  exact ⟨by omega, by omega⟩

section Det
variable {P v X V : ℚ} {H k : ℕ}

/-- The cores and the summed run length of a state are fixed by its column. -/
theorem cores_det {R R' : ℚ} (st₁ : State P v X V H k R) (st₂ : State P v X V H k R') :
    st₁.cA.core = st₂.cA.core ∧ st₁.cB.core = st₂.cB.core ∧
      st₁.cA.j + st₁.cB.j = st₂.cA.j + st₂.cB.j := by
  have cross : st₁.A = st₂.B → st₁.B = st₂.A →
      st₁.cA.core = st₂.cA.core ∧ st₁.cB.core = st₂.cB.core ∧
        st₁.cA.j + st₁.cB.j = st₂.cA.j + st₂.cB.j := by
    intro hAB hBA
    obtain ⟨-, s1, -, -, -⟩ := cc_eq st₁.cA st₂.cB hAB
    obtain ⟨-, s2, -, -, -⟩ := cc_eq st₁.cB st₂.cA hBA
    have o1 := st₁.order
    have o2 := st₂.order
    have e : st₁.cA.stage = st₂.cA.stage :=
      le_antisymm (by rw [s1]; exact o2) (by rw [← s2]; exact o1)
    have e' : st₁.cB.stage = st₂.cB.stage := s2.trans (e.symm.trans s1)
    obtain ⟨ca, ja⟩ := S3Core.core_unique st₁.cA.limit st₂.cA.limit
      (by rw [st₁.cA.run, st₂.cA.run, e])
    obtain ⟨cb, jb⟩ := S3Core.core_unique st₁.cB.limit st₂.cB.limit
      (by rw [st₁.cB.run, st₂.cB.run, e'])
    exact ⟨ca, cb, by omega⟩
  have same : st₁.A = st₂.A → st₁.B = st₂.B →
      st₁.cA.core = st₂.cA.core ∧ st₁.cB.core = st₂.cB.core ∧
        st₁.cA.j + st₁.cB.j = st₂.cA.j + st₂.cB.j := by
    intro hA hB
    obtain ⟨-, -, -, ca, ja⟩ := cc_eq st₁.cA st₂.cA hA
    obtain ⟨-, -, -, cb, jb⟩ := cc_eq st₁.cB st₂.cB hB
    exact ⟨ca, cb, by omega⟩
  rcases st₁.sides with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases st₂.sides with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact same (a1.trans a2.symm) (b1.trans b2.symm)
  · exact cross (a1.trans b2.symm) (b1.trans a2.symm)
  · exact cross (a1.trans b2.symm) (b1.trans a2.symm)
  · exact same (a1.trans a2.symm) (b1.trans b2.symm)

/-- The projection (10) of a state is fixed by its cores (`Lag.unique`, `First.unique`). -/
theorem proj_det {R R' : ℚ} (st₁ : State P v X V H k R) (st₂ : State P v X V H k R') :
    st₁.s = st₂.s ∧ st₁.N = st₂.N := by
  obtain ⟨ca, cb, -⟩ := cores_det st₁ st₂
  have hb : baseOf st₁.cB = baseOf st₂.cB := Subtype.ext cb
  have p₁ := st₁.proj
  rw [hb, ca] at p₁
  exact ⟨S3Project.Lag.unique p₁.1 st₂.proj.1, S3Project.First.unique p₁.2.1 st₂.proj.2.1⟩

/-- Two real states with the same core a, first point N and start have the same visit. -/
theorem visit_same {k' : ℕ} {R : ℚ} (st₁ : State P v X V H k R) (st₂ : State P v X V H k' R)
    (r₁ : st₁.Real) (r₂ : st₂.Real) (ca : st₁.cA.core = st₂.cA.core) (hN : st₁.N = st₂.N) :
    st₁.K = st₂.K ∧ st₁.d0 = st₂.d0 := by
  have w₁ := st₁.visit
  rw [ca, hN] at w₁
  exact visit_det st₂.proj.2.2.2.2.2.1 w₁ st₂.visit r₁ r₂

/-- **τ is fixed at a column.** All real states at column k from one start have the same τ. -/
theorem tau_det {R : ℚ} (st₁ st₂ : State P v X V H k R) (r₁ : st₁.Real) (r₂ : st₂.Real) :
    st₁.τ = st₂.τ := by
  obtain ⟨ca, -, hj⟩ := cores_det st₁ st₂
  obtain ⟨-, hN⟩ := proj_det st₁ st₂
  obtain ⟨hK, hd⟩ := visit_same st₁ st₂ r₁ r₂ ca hN
  unfold State.τ
  rw [hK, hd]
  have : ((st₁.cA.j : ℕ) : ℤ) + st₁.cB.j = st₂.cA.j + st₂.cB.j := by exact_mod_cast hj
  linarith

end Det

/-! ## Rebuilding a state at column k+1 around the same projection and visit -/

section Reframe
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- New roofs and cores at column k+1 with the old cores a, b keep the projection and visit. -/
def reframe (st : State P v X V H k R) {A' B' : ℚ}
    (sides' : (A' = roof (V - bit H) (k+1) ∧ B' = roof (X + bit H) (k+1)) ∨
      (A' = roof (X + bit H) (k+1) ∧ B' = roof (V - bit H) (k+1)))
    (c₁ : S3Core.CeilingCore P v A' (k+1)) (c₂ : S3Core.CeilingCore P v B' (k+1))
    (order : c₂.stage ≤ c₁.stage) (h₁ : c₁.core = st.cA.core) (h₂ : c₂.core = st.cB.core) :
    State P v X V H (k+1) R where
  A := A'
  B := B'
  sides := sides'
  cA := c₁
  cB := c₂
  order := order
  s := st.s
  N := st.N
  proj := by
    have hb : baseOf c₂ = baseOf st.cB := Subtype.ext h₂
    rw [hb, h₁]
    exact st.proj
  K := st.K
  d0 := st.d0
  visit := by rw [h₁]; exact st.visit

theorem reframe_level (st : State P v X V H k R) {A' B' : ℚ}
    (sides' : (A' = roof (V - bit H) (k+1) ∧ B' = roof (X + bit H) (k+1)) ∨
      (A' = roof (X + bit H) (k+1) ∧ B' = roof (V - bit H) (k+1)))
    (c₁ : S3Core.CeilingCore P v A' (k+1)) (c₂ : S3Core.CeilingCore P v B' (k+1))
    (order : c₂.stage ≤ c₁.stage) (h₁ : c₁.core = st.cA.core) (h₂ : c₂.core = st.cB.core)
    {e : ℤ}
    (h : (e ≤ (st.K : ℤ) - (S3Core.clock (k+1) c₁.p c₁.i : ℕ) - c₂.j ∧
          e ≤ (st.K : ℤ) - st.s - (S3Core.clock (k+1) c₂.p c₂.i : ℕ) - c₁.j) ∨
        (e - 1 ≤ (st.K : ℤ) - (S3Core.clock (k+1) c₁.p c₁.i : ℕ) - c₂.j ∧
          e ≤ (st.K : ℤ) - st.s - (S3Core.clock (k+1) c₂.p c₂.i : ℕ) - c₁.j ∧
          S3Core.Eligible c₁.core) ∨
        (e ≤ (st.K : ℤ) - (S3Core.clock (k+1) c₁.p c₁.i : ℕ) - c₂.j ∧
          e - 1 ≤ (st.K : ℤ) - st.s - (S3Core.clock (k+1) c₂.p c₂.i : ℕ) - c₁.j ∧
          S3Core.Eligible c₂.core)) :
    (reframe st sides' c₁ c₂ order h₁ h₂).Level e := h

theorem reframe_τ (st : State P v X V H k R) {A' B' : ℚ}
    (sides' : (A' = roof (V - bit H) (k+1) ∧ B' = roof (X + bit H) (k+1)) ∨
      (A' = roof (X + bit H) (k+1) ∧ B' = roof (V - bit H) (k+1)))
    (c₁ : S3Core.CeilingCore P v A' (k+1)) (c₂ : S3Core.CeilingCore P v B' (k+1))
    (order : c₂.stage ≤ c₁.stage) (h₁ : c₁.core = st.cA.core) (h₂ : c₂.core = st.cB.core) :
    (reframe st sides' c₁ c₂ order h₁ h₂).τ =
      st.d0 + st.K - ((k+1 : ℕ) : ℤ) - c₁.j - c₂.j := rfl

/-- Equal cores force lag zero in (10). -/
theorem lag_zero (st : State P v X V H k R) (hab : st.cA.core = st.cB.core) : st.s = 0 := by
  by_contra hs
  have h0 := st.proj.1.2 0 (Nat.pos_of_ne_zero hs)
  simp only [Function.iterate_zero, id_eq] at h0
  change st.cB.core + 1 ≤ st.cA.core at h0
  rw [hab] at h0
  linarith

end Reframe

/-! ## The successor move -/

/-- **The successor stage step**, a statement about ceiling cores only (no walk):
when one roof lowers by one tick between columns k and k+1 and its stage `α = S^j a` is a
successor (j > 0), the lowered roof has a ceiling core at k+1 with the same limit core a and
run length j−1 ("goes to the positive edge on its predecessor, lowering its clock and run
length each by one before increment"); the clock on grid k+1 is at most the old clock on
grid k (the argument has equality). -/
def SuccStage : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l → ∀ {x : ℚ}, (x = V - bit H ∨ x = X + bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → 0 < c.j →
  ∃ c' : S3Core.CeilingCore P v (A - bit (k+1)) (k+1),
    c'.core = c.core ∧ c'.j + 1 = c.j ∧
      S3Core.clock (k+1) c'.p c'.i ≤ S3Core.clock k c.p c.i

section Succ
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- The successor move on side A (the larger stage): same cores, same Y, same visit; level
one is kept and τ is unchanged. A reorder is needed only when a = b (then the lag is 0). -/
theorem succ_A (st : State P v X V H k R) (re : st.Real) (lv : st.Level 1) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hA : st.A = roof x k) (hB : st.B = roof y k)
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    (c' : S3Core.CeilingCore P v (st.A - bit (k+1)) (k+1)) (hc : c'.core = st.cA.core)
    (hj : c'.j + 1 = st.cA.j)
    (hm : S3Core.clock (k+1) c'.p c'.i ≤ S3Core.clock k st.cA.p st.cA.i) :
    ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st'.τ = st.τ := by
  have e1 : st.A - bit (k+1) = roof x (k+1) := by rw [hA]; linarith
  have e2 : st.B = roof y (k+1) := by rw [hB, hy]
  have sides1 : (st.A - bit (k+1) = roof (V - bit H) (k+1) ∧ st.B = roof (X + bit H) (k+1)) ∨
      (st.A - bit (k+1) = roof (X + bit H) (k+1) ∧ st.B = roof (V - bit H) (k+1)) := by
    rw [e1, e2]
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have sides2 : (st.B = roof (V - bit H) (k+1) ∧ st.A - bit (k+1) = roof (X + bit H) (k+1)) ∨
      (st.B = roof (X + bit H) (k+1) ∧ st.A - bit (k+1) = roof (V - bit H) (k+1)) := by
    rcases sides1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨b, a⟩
  have lB : S3Core.clock (k+1) (liftCore st.cB).p (liftCore st.cB).i =
      S3Core.clock k st.cB.p st.cB.i + 1 := clock_lift st.cB
  have jB : (liftCore st.cB).j = st.cB.j := rfl
  have sB : (liftCore st.cB).stage = st.cB.stage := rfl
  have cB : (liftCore st.cB).core = st.cB.core := rfl
  unfold State.Level State.A0 State.B0 State.mA State.mB at lv
  unfold State.Real at re
  generalize S3Core.clock k st.cA.p st.cA.i = mA at lv hm
  generalize S3Core.clock k st.cB.p st.cB.i = mB at lv lB
  by_cases ho : st.cB.stage ≤ c'.stage
  · refine ⟨reframe st sides1 c' (liftCore st.cB) (by rw [sB]; exact ho) hc cB, re, ?_, ?_⟩
    · apply reframe_level
      rw [lB, jB]
      generalize S3Core.clock (k+1) c'.p c'.i = m' at hm ⊢
      rcases lv with ⟨a, b⟩ | ⟨a, b, el⟩ | ⟨a, b, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by rw [hc]; exact el⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
    · show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - c'.j - (liftCore st.cB).j =
        st.d0 + st.K - k - st.cA.j - st.cB.j
      rw [jB]
      push_cast
      omega
  · have lt : c'.stage < st.cB.stage := not_le.mp ho
    have h1 : c'.core ≤ st.cB.core :=
      S3Core.core_le st.cB.limit c'.limit (by rw [c'.run, st.cB.run]; exact lt.le)
    have h2 : st.cB.core ≤ st.cA.core :=
      S3Core.core_le st.cA.limit st.cB.limit (by rw [st.cA.run, st.cB.run]; exact st.order)
    have hab : st.cA.core = st.cB.core := le_antisymm (by rw [← hc]; exact h1) h2
    have hs : st.s = 0 := lag_zero st hab
    refine ⟨reframe st sides2 (liftCore st.cB) c' (by rw [sB]; exact lt.le) (by rw [cB]; exact hab.symm) (hc.trans hab), re, ?_, ?_⟩
    · apply reframe_level
      rw [lB, jB, hs]
      rw [hs] at lv
      generalize S3Core.clock (k+1) c'.p c'.i = m' at hm ⊢
      rcases lv with ⟨a, b⟩ | ⟨a, b, el⟩ | ⟨a, b, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega, by rw [hc]; exact el⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
    · show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - (liftCore st.cB).j - c'.j =
        st.d0 + st.K - k - st.cA.j - st.cB.j
      rw [jB]
      push_cast
      omega

/-- The successor move on side B (the smaller stage). -/
theorem succ_B (st : State P v X V H k R) (re : st.Real) (lv : st.Level 1) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hA : st.A = roof y k) (hB : st.B = roof x k)
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    (c' : S3Core.CeilingCore P v (st.B - bit (k+1)) (k+1)) (hc : c'.core = st.cB.core)
    (hj : c'.j + 1 = st.cB.j)
    (hm : S3Core.clock (k+1) c'.p c'.i ≤ S3Core.clock k st.cB.p st.cB.i) :
    ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st'.τ = st.τ := by
  have e1 : st.B - bit (k+1) = roof x (k+1) := by rw [hB]; linarith
  have e2 : st.A = roof y (k+1) := by rw [hA, hy]
  have sides1 : (st.A = roof (V - bit H) (k+1) ∧ st.B - bit (k+1) = roof (X + bit H) (k+1)) ∨
      (st.A = roof (X + bit H) (k+1) ∧ st.B - bit (k+1) = roof (V - bit H) (k+1)) := by
    rw [e1, e2]
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have sides2 : (st.B - bit (k+1) = roof (V - bit H) (k+1) ∧ st.A = roof (X + bit H) (k+1)) ∨
      (st.B - bit (k+1) = roof (X + bit H) (k+1) ∧ st.A = roof (V - bit H) (k+1)) := by
    rcases sides1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨b, a⟩
  have lA : S3Core.clock (k+1) (liftCore st.cA).p (liftCore st.cA).i =
      S3Core.clock k st.cA.p st.cA.i + 1 := clock_lift st.cA
  have jA : (liftCore st.cA).j = st.cA.j := rfl
  have sA : (liftCore st.cA).stage = st.cA.stage := rfl
  have cA : (liftCore st.cA).core = st.cA.core := rfl
  unfold State.Level State.A0 State.B0 State.mA State.mB at lv
  unfold State.Real at re
  generalize S3Core.clock k st.cA.p st.cA.i = mA at lv lA
  generalize S3Core.clock k st.cB.p st.cB.i = mB at lv hm
  by_cases ho : c'.stage ≤ st.cA.stage
  · refine ⟨reframe st sides1 (liftCore st.cA) c' (by rw [sA]; exact ho) cA hc, re, ?_, ?_⟩
    · apply reframe_level
      rw [lA, jA]
      generalize S3Core.clock (k+1) c'.p c'.i = m' at hm ⊢
      rcases lv with ⟨a, b⟩ | ⟨a, b, el⟩ | ⟨a, b, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, el⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, by rw [hc]; exact el⟩)
    · show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - (liftCore st.cA).j - c'.j =
        st.d0 + st.K - k - st.cA.j - st.cB.j
      rw [jA]
      push_cast
      omega
  · have lt : st.cA.stage < c'.stage := not_le.mp ho
    have h1 : st.cA.core ≤ c'.core :=
      S3Core.core_le c'.limit st.cA.limit (by rw [st.cA.run, c'.run]; exact lt.le)
    have h2 : st.cB.core ≤ st.cA.core :=
      S3Core.core_le st.cA.limit st.cB.limit (by rw [st.cA.run, st.cB.run]; exact st.order)
    have hab : st.cA.core = st.cB.core := le_antisymm (by rw [← hc]; exact h1) h2
    have hs : st.s = 0 := lag_zero st hab
    refine ⟨reframe st sides2 c' (liftCore st.cA) (by rw [sA]; exact lt.le) (hc.trans hab.symm) (by rw [cA]; exact hab), re, ?_, ?_⟩
    · apply reframe_level
      rw [lA, jA, hs]
      rw [hs] at lv
      generalize S3Core.clock (k+1) c'.p c'.i = m' at hm ⊢
      rcases lv with ⟨a, b⟩ | ⟨a, b, el⟩ | ⟨a, b, el⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega, el⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by rw [hc]; exact el⟩)
    · show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - c'.j - (liftCore st.cA).j =
        st.d0 + st.K - k - st.cA.j - st.cB.j
      rw [jA]
      push_cast
      omega

end Succ

/-! ## The move on one side, from the data -/

section Move
variable {P v X V r : ℚ} {n D l H k : ℕ}

/-- The two sides of a state are the two arm roofs: with x the lowered arm and y the other. -/
theorem sides_of {R : ℚ} (st : State P v X V H k R) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) :
    (st.A = roof x k ∧ st.B = roof y k) ∨ (st.A = roof y k ∧ st.B = roof x k) := by
  rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases st.sides with h | h <;> tauto

/-- **A successor move, from `SuccStage`:** if the lowered roof's stage is a
successor, a real level-one state at k+1 exists with exactly the old τ. -/
theorem succ_step (succ : SuccStage) (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    {A : ℚ} (c : S3Core.CeilingCore P v A k) (hcA : A = roof x k) (hcj : 0 < c.j)
    {R : ℚ} (st : State P v X V H k R) (re : st.Real) (lv : st.Level 1) :
    ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st'.τ = st.τ := by
  have xarm : x = V - bit H ∨ x = X + bit H := xy.imp And.left And.left
  rcases sides_of st xy with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hj : 0 < st.cA.j := by
      have := (cc_eq c st.cA (hcA.trans hA.symm)).2.2.2.2; omega
    obtain ⟨c', hc, hjj, hm⟩ := succ data hk kl xarm hx st.cA hA hj
    exact succ_A st re lv xy hA hB hx hy c' hc hjj hm
  · have hj : 0 < st.cB.j := by
      have := (cc_eq c st.cB (hcA.trans hB.symm)).2.2.2.2; omega
    obtain ⟨c', hc, hjj, hm⟩ := succ data hk kl xarm hx st.cB hB hj
    exact succ_B st re lv xy hA hB hx hy c' hc hjj hm

/-- **No gain at a successor move.** Every real state at column k+1 has exactly the old τ. -/
theorem successor_no_gain (succ : SuccStage) (data : Integration.Local P v X V r n D l H)
    (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    {A : ℚ} (c : S3Core.CeilingCore P v A k) (hcA : A = roof x k) (hcj : 0 < c.j)
    {R : ℚ} (st : State P v X V H k R) (re : st.Real) (lv : st.Level 1) :
    ∀ st' : State P v X V H (k+1) R, st'.Real → st'.τ = st.τ := by
  obtain ⟨st₁, re₁, -, hτ⟩ := succ_step succ data hk kl xy hx hy c hcA hcj st re lv
  exact fun st' re' => (tau_det st' st₁ re' re₁).trans hτ

/-- **MISMATCH certificate.** `Single` and the successor step together exclude every
successor move at a real level-one visit, which the argument treats as a live case
("A successor gains one on both"). -/
theorem single_fails (single : Single) (succ : SuccStage)
    (data : Integration.Local P v X V r n D l H) (hk : k0 v n D ≤ k) (kl : k < l) {x y : ℚ}
    (xy : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (hx : roof x (k+1) + bit (k+1) = roof x k) (hy : roof y (k+1) = roof y k)
    {A : ℚ} (c : S3Core.CeilingCore P v A k) (hcA : A = roof x k) (hcj : 0 < c.j)
    (st : State P v X V H k (refAt v r n (k+1))) (re : st.Real) (lv : st.Level 1) : False := by
  have hlow : roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
      roof (V - bit H) k + roof (X + bit H) k := by
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  obtain ⟨st', re', -, gain⟩ := single data hk kl hlow rfl st re lv
  have := successor_no_gain succ data hk kl xy hx hy c hcA hcj st re lv st' re'
  omega

end Move

/-! ## The corrected step and the limit move -/

/-- **Single step, corrected.** As `ColumnWalkCore.Single`, with `τ` not
decreasing in place of `τ` growing by one. This is what the argument proves for every single
move (τ unchanged at a successor, larger by one at a limit move)
and all that `carry_phase` (rows (1,0,1) and (0,1,0)) and `propagate` (τ ≥ −1) use. -/
def SingleW : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l →
  roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
    roof (V - bit H) k + roof (X + bit H) k →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ st : State P v X V H k R, st.Real → st.Level 1 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st.τ ≤ st'.τ

/-- **The limit move with the increment ("One limit change").** The lowered
roof x has a limit stage (every ceiling core of it has run length 0); the other roof y holds.
From a real level-one visit: before the increment both margins gain at least one, a moving
exception is restored and τ gains at least two; after it, a real level-one visit at k+1 with
τ larger by one. Inside: the translate on α − b_{m_A} with a new run I, fixed
lag and the fixed limit mate (1+I gains), the resets,
and the eligible zero-margin run end. -/
def LimitMove : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < l → ∀ {x y : ℚ},
  ((x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) →
  roof x (k+1) + bit (k+1) = roof x k → roof y (k+1) = roof y k →
  (∀ {A : ℚ} (c : S3Core.CeilingCore P v A k), A = roof x k → c.j = 0) →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ st : State P v X V H k R, st.Real → st.Level 1 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ st'.Level 1 ∧ st.τ + 1 ≤ st'.τ

/-- Exactly one roof lowers when the roof sum drops by one tick. -/
theorem one_mover {X V : ℚ} {H k : ℕ}
    (hlow : roof (V - bit H) (k+1) + roof (X + bit H) (k+1) + bit (k+1) =
      roof (V - bit H) k + roof (X + bit H) k) :
    ∃ x y : ℚ, ((x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H)) ∧
      roof x (k+1) + bit (k+1) = roof x k ∧ roof y (k+1) = roof y k := by
  obtain ⟨δF, δF1, hF⟩ := roof_drop (V - bit H) k
  obtain ⟨δg, δg1, hg⟩ := roof_drop (X + bit H) k
  have hb : (0 : ℚ) < bit (k+1) := by rw [bit_eq]; positivity
  rw [hF, hg] at hlow
  have h3 : ((δF : ℚ) + δg - 1) * bit (k+1) = 0 := by linear_combination (-1 : ℚ) * hlow
  have h4 : (δF : ℚ) + δg = 1 := by
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  have h5 : δF + δg = 1 := by exact_mod_cast h4
  rcases (show (δF = 1 ∧ δg = 0) ∨ (δF = 0 ∧ δg = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hF]; norm_num, by rw [hg]; norm_num⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hg]; norm_num, by rw [hF]; norm_num⟩

/-- **Single step, corrected, PROVED UNDER `SuccStage` and `LimitMove`.** The case split on the
lowered roof's stage (successor or limit) is proved here, and the successor case in full. -/
theorem singleW (succ : SuccStage) (lim : LimitMove) : SingleW := by
  intro P v X V r n D l H k data hk kl hlow R hR st re lv
  obtain ⟨x, y, xy, hx, hy⟩ := one_mover hlow
  have moving : ∃ (A : ℚ) (c : S3Core.CeilingCore P v A k), A = roof x k ∧
      ∀ {A' : ℚ} (c' : S3Core.CeilingCore P v A' k), A' = roof x k → c'.j = c.j := by
    rcases sides_of st xy with ⟨hA, -⟩ | ⟨-, hB⟩
    · exact ⟨_, st.cA, hA, fun c' h => (cc_eq c' st.cA (h.trans hA.symm)).2.2.2.2⟩
    · exact ⟨_, st.cB, hB, fun c' h => (cc_eq c' st.cB (h.trans hB.symm)).2.2.2.2⟩
  obtain ⟨A, c, hcA, uniq⟩ := moving
  by_cases hj : 0 < c.j
  · obtain ⟨st', re', lv', hτ⟩ := succ_step succ data hk kl xy hx hy c hcA hj st re lv
    exact ⟨st', re', lv', hτ.ge⟩
  · obtain ⟨st', re', lv', hτ⟩ := lim data hk kl xy hx hy
      (fun c' h => by rw [uniq c' h]; omega) hR st re lv
    exact ⟨st', re', lv', by omega⟩

#print axioms cc_eq
#print axioms visit_det
#print axioms cores_det
#print axioms proj_det
#print axioms tau_det
#print axioms lag_zero
#print axioms succ_A
#print axioms succ_B
#print axioms succ_step
#print axioms successor_no_gain
#print axioms single_fails
#print axioms one_mover
#print axioms singleW

end
end FusibleNumber.TheoremC.HeightBridge.EB.CWSingle
