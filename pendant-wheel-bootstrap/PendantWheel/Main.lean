module

public import PendantWheel.Upper
public import PendantWheel.Lower

@[expose] public section

/-!
# The pendant wheel under WheelLower (FMS II Theorem 1.4 for W)

The lemmas take the published inputs `CycleUpper` (proved in `PendantWheel.Cycle`) and
`WheelLower` (a hypothesis of the final theorems, never an axiom) as arguments.
-/

noncomputable section
namespace PendantWheel

instance wheelDec : DecidableRel W.Adj := by
  rintro (_|i) (_|j)
  · exact isFalse id
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (j = i+1 ∨ i = j+1))

theorem wheelConnected : W.Connected := by
  have reach : ∀ v, W.Reachable none v := by
    rintro (_|i)
    · exact .refl _
    · exact (show W.Adj none (some i) from trivial).reachable
  exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

theorem wheelDegrees : 2 ≤ W.minDegree ∧ 3 ≤ W.maxDegree := by
  have d : 3 ≤ W.degree none := by decide +kernel
  refine ⟨W.le_minDegree_of_forall_le_degree 2 ?_, d.trans (W.degree_le_maxDegree _)⟩
  rintro (_|i)
  · omega
  · exact (show ∀ j : Fin 6, 2 ≤ W.degree (some j) by decide +kernel) i

theorem wheelLower_of_theorem14 (thm : Theorem14) : WheelLower :=
  thm _ W wheelConnected wheelDegrees.1 wheelDegrees.2

theorem logarithmic (cycle : CycleUpper) : Theta (M F) (Nat.log 5) := by
  obtain ⟨c,N,h⟩ := cycle
  constructor
  · refine ⟨5*c+11,N+8,?_⟩
    rintro (_|n) hn
    · omega
    have b := upper (show 7 ≤ n by omega)
    have a := (h n (by omega)).trans (Nat.mul_le_mul_left c
      (Nat.log_mono_right (show n ≤ n+1 by omega)))
    have pos := Nat.log_pos (by decide : 1 < 5) (show 5 ≤ n+1 by omega)
    rw [Nat.add_mul,Nat.mul_assoc]; omega
  · refine ⟨2,8,?_⟩
    rintro (_|n) hn
    · omega
    have b := lower (show 7 ≤ n by omega)
    have a := Nat.log_mono_right (b := 5) (show n+1 ≤ (n-1)*5 by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at a
    have pos := Nat.log_pos (by decide : 1 < 5) (show 5 ≤ n-1 by omega)
    omega

/-- `M_F(n) = ω(1)`, unconditionally. -/
theorem growing : LittleO (fun _ => 1) (M F) := by
  intro c
  refine ⟨5^(c+1) + 8, ?_⟩
  intro n hn
  have ll : ∀ m, 5^(c+1) ≤ m → c+1 ≤ Nat.log 5 m :=
    fun m h => Nat.le_log_of_pow_le (by decide) h
  have p1 : 1 ≤ 5^(c+1) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have b := lower (n := m) (by omega)
  have l := ll (m - 1) (by omega)
  rw [Nat.mul_one]
  omega

theorem unbounded : ¬ BigO (M F) (fun _ => 1) := by
  rintro ⟨c,N,h⟩
  obtain ⟨L,g⟩ := growing c
  have := g (N+L) (by omega)
  have := h (N+L) (by omega)
  omega

private theorem square (k : ℕ) : k*k ≤ 5^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    by_cases h : k = 0
    · subst k; decide
    · have hk : 1 ≤ k := by omega
      nlinarith [Nat.mul_le_mul_left k hk]

theorem smaller (cycle : CycleUpper) (wheel : WheelLower) : LittleO (M F) (M W) := by
  obtain ⟨a,N,h⟩ := (logarithmic cycle).1
  obtain ⟨b,L,g⟩ := wheel
  intro c
  let d := b*c*a
  refine ⟨N + L + 5^(d+1),?_⟩
  intro n hn
  have big : N+L ≤ n := (Nat.le_add_right _ _).trans hn
  have ll := Nat.le_log_of_pow_le (by decide : 1 < 5) (show 5^(d+1) ≤ n by omega)
  have pos : n ≠ 0 := by
    have : 0 < 5^(d+1) := by positivity
    omega
  have lt : d * Nat.log 5 n < n :=
    (Nat.mul_lt_mul_of_pos_right (show d < Nat.log 5 n by omega) (by omega)).trans_le
      ((square _).trans (Nat.pow_log_le_self 5 pos))
  by_contra! bad
  apply lt.not_ge
  calc
    n ≤ b * M W n := g n (by omega)
    _ ≤ b * (c * M F n) := Nat.mul_le_mul_left _ bad
    _ ≤ b * (c * (a * Nat.log 5 n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h n (by omega)))
    _ = d * Nat.log 5 n := by simp [d,Nat.mul_assoc]

theorem disproof (cycle : CycleUpper) (wheel : WheelLower) : ¬ Conjecture79 := by
  intro conjecture
  rcases conjecture _ W wheelConnected none with h | ⟨_,c,N,h⟩
  · exact unbounded h
  obtain ⟨L,g⟩ := smaller cycle wheel c
  exact (g (N+L) (by omega)).not_ge (h _ (by omega))

/-! ## Question 8.6: removing the leaf gives the wheel -/

section Iso
variable {A B V : Type} {H : SimpleGraph A} {H' : SimpleGraph B}

theorem step_iso (e : H ≃g H') (G : SimpleGraph V) : step H G = step H' G := by
  have one : ∀ {A B : Type} {H : SimpleGraph A} {H' : SimpleGraph B} (e : H ≃g H')
      {x y : V} {f : A → V}, Copy H G x y f → Copy H' G x y (f ∘ e.symm) := by
    intro A B H H' e x y f w
    refine ⟨w.inj.comp e.symm.injective, ?_, ?_⟩
    · intro i j hij
      exact w.edges (e.symm.map_adj_iff.mpr hij)
    · obtain ⟨i,j,hij,hx,hy⟩ := w.hit
      exact ⟨e i, e j, e.map_adj_iff.mpr hij, by simpa using hx, by simpa using hy⟩
  ext x y
  constructor
  · rintro (h | ⟨f,w⟩)
    · exact .inl h
    · exact .inr ⟨_, one e w⟩
  · rintro (h | ⟨f,w⟩)
    · exact .inl h
    · exact .inr ⟨_, one e.symm w⟩

theorem M_iso (e : H ≃g H') : M H = M H' := by
  have r : ∀ {V : Type} (G : SimpleGraph V) t, run H G t = run H' G t := by
    intro V G t
    induction t with
    | zero => rfl
    | succ t ih => simp only [run, ih, step_iso e]
  funext n
  unfold M
  congr 1
  funext K
  apply le_antisymm
  · rw [tau_le]
    have := (tau_le H' K).mp le_rfl
    unfold Fixed at this ⊢
    rwa [r, r]
  · rw [tau_le]
    have := (tau_le H K).mp le_rfl
    unfold Fixed at this ⊢
    rwa [← r, ← r]

/-- `F − leaf` is the wheel. -/
def leafless : F.induce {w | w ≠ none} ≃g W where
  toFun w := w.1.get (Option.ne_none_iff_isSome.mp w.2)
  invFun a := ⟨some a, Option.some_ne_none a⟩
  left_inv := by rintro ⟨(_|a), h⟩ <;> simp_all
  right_inv := by intro a; simp
  map_rel_iff' := by
    rintro ⟨(_|a), ha⟩ ⟨(_|b), hb⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl hb
    · exact Iff.rfl

end Iso

theorem leaf_degree : ∃! w, F.Adj none w := by
  refine ⟨some none, rfl, ?_⟩
  rintro (_|w) h
  · exact h.elim
  · change w = none at h
    rw [h]

theorem answer (cycle : CycleUpper) (wheel : WheelLower) : Question86 := by
  refine ⟨_, inferInstance, F, none, leaf_degree, ?_, growing⟩
  rw [M_iso leafless]
  exact smaller cycle wheel

end PendantWheel
