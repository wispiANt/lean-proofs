module
public import Critical.Unit
import Mathlib.Tactic.Linarith

@[expose] public section
open EF Finset
noncomputable section
namespace Critical
variable {n r t : ℕ} {q : Fin r → ℝ} {U V : Fin r → Family n}

def total (q : Fin r → ℝ) (U : Fin r → Family n) :=
  ∑ i, rank n (q i) (μ (q i) (U i))

def Conclusion (q : Fin r → ℝ) (t : ℕ) (U : Fin r → Family n) :=
  total q U ≤ ((n-t : ℕ) : ℝ) ∧ (total q U = ((n-t : ℕ) : ℝ) → Balls t U)

theorem mass_strict {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {D E : Family n}
    (h : D ⊂ E) : μ a D < μ a E := by
  obtain ⟨X,hx,hx'⟩ := exists_of_ssubset h
  apply lt_of_lt_of_le _ (mass_mono ha (insert_subset hx h.1))
  rw [μ,μ,sum_insert hx']
  exact lt_add_of_pos_left _ (wt_pos ha n _)

theorem conclusion_subset (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (sub : ∀ i, U i ⊆ V i) (h : Conclusion q t V) : Conclusion q t U := by
  have le (i) : rank n (q i) (μ (q i) (U i)) ≤ rank n (q i) (μ (q i) (V i)) :=
    (rank_strict n (hq i)).monotoneOn (mass_mem (hq i) _) (mass_mem (hq i) _)
      (mass_mono (hq i) (sub i))
  have e : total q U ≤ total q V := sum_le_sum fun i _ => le i
  refine ⟨e.trans h.1,fun eq => ?_⟩
  have H : U = V := by
    funext i
    by_contra ne
    have lt := rank_strict n (hq i) (mass_mem (hq i) _) (mass_mem (hq i) _)
      (mass_strict (hq i) (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,ne⟩))
    have s : total q U < total q V :=
      sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt⟩
    exact (s.trans_le h.1).ne eq
  subst V
  exact h.2 eq

theorem shift_mass (a : ℝ) (x y : Fin n) (D : Family n) :
    μ a (shift x y D) = μ a D := by
  unfold μ shift
  rw [sum_image (step_inj x y D)]
  simp only [card_step]

theorem undo_shift {D : Family n} {x y : Fin n} {j : ℕ}
    (e : shift x y D = ball univ j) : D = ball univ j := by
  apply eq_of_subset_of_card_le
  · intro X hx
    have h : step x y D X ∈ ball univ j := e ▸ mem_image_of_mem (step x y D) hx
    simpa [card_step] using h
  rw [← e,shift,card_image_of_injOn (step_inj x y D)]

theorem undo_reachable (h : Reachable U V) (c : Conclusion q t V) : Conclusion q t U := by
  induction h with
  | refl => exact c
  | @next G x y _ _ ih =>
    apply ih
    have e : total q (fun i => shift x y (G i)) = total q G := by simp [total,shift_mass]
    refine ⟨e.ge.trans c.1, fun eq => ?_⟩
    obtain ⟨a,ha,hG⟩ := c.2 (e.trans eq)
    exact ⟨a,ha,fun i => undo_shift (hG i)⟩

theorem reduce (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i, (U i).Nonempty) (hu : UnionBound (n-t) U)
    (shifted : ∀ V : Fin r → Family n, (∀ i, (V i).Nonempty) →
      UnionBound (n-t) V → (∀ i, Downward (V i)) → (∀ i, Right (V i)) → Conclusion q t V) :
    Conclusion q t U := by
  apply conclusion_subset hq (fun i => down_contains (U i))
  obtain ⟨V,h,hr⟩ := shift_exists (fun i => down (U i))
  obtain ⟨v,d,w⟩ := h.invariants hu.downward (fun i => down_closed _) (1 : ℕ)
  apply undo_reachable h (shifted V _ v d hr)
  intro i
  rw [← card_pos, ← weight_one,w,weight_one,card_pos]
  exact (hne i).mono (down_contains _)

theorem row_size {m : ℕ} (hne : ∀ i, (U i).Nonempty) (hu : UnionBound m U)
    (i : Fin r) {X : PointSet n} (hx : X ∈ U i) : X.card ≤ m := by
  choose Y hY using hne
  let Z := Function.update Y i X
  have hz (k) : Z k ∈ U k := by
    by_cases e : k = i
    · simpa [Z,e]
    simpa [Z,e] using hY k
  exact (card_le_card (show X ⊆ univ.biUnion Z from fun z h =>
    mem_biUnion.mpr ⟨i,mem_univ _,by simpa [Z]⟩)).trans (hu Z hz)

theorem zero_rows (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ i, U i = ball univ 0) : Conclusion q t U := by
  have z : total q U = 0 := by
    unfold total
    simp_rw [h,fun i => rank_ball (hq i) (Nat.zero_le n)]
    simp
  exact ⟨z.le.trans (Nat.cast_nonneg _),fun e =>
    ⟨fun _ => 0, by rw [sum_const_zero]; exact_mod_cast (show (0 : ℝ) = ((n-t : ℕ) : ℝ) from z.symm.trans e),h⟩⟩

end Critical
