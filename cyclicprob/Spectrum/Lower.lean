module
public import Spectrum.Interface
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section
namespace Spectrum
open Ordinal Filter Topology

variable {values : Set ℝ} [IsWellOrder values (· > ·)]

/-- Every interval extending to the right of the center contains a full block.
The ordinal bounds refer to ranks in the ambient spectrum. -/
theorem blocks {k : ℕ} {S : Set ℝ} (hr : Rich k S) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 < z → (∀ x ∈ S, z*x ∈ values) →
      ∀ u : ℝ, z*c < u → ∀ α β : Ordinal.{0},
      (∀ x : values, (x : ℝ) < u → α ≤ typein (· > ·) x) →
      (∀ x : values, z*c ≤ (x : ℝ) → typein (· > ·) x < β) →
      α + ω ^ (k : Ordinal) ≤ β := by
  induction k generalizing S with
  | zero =>
    obtain ⟨c,hc,hpos⟩ := hr
    refine ⟨c,hpos,fun z _ hz u hu α β hl hh => ?_⟩
    let x : values := ⟨z*c,hz c hc⟩
    simpa using (Order.succ_le_iff.mpr ((hl x hu).trans_lt (hh x le_rfl)))
  | succ k ih =>
    obtain ⟨f,b,hb,hf,ht,hs⟩ := hr
    obtain ⟨c,hc,ih⟩ := ih hs
    refine ⟨b*c,mul_pos hb hc,fun z hz hS u hu α β hl hh => ?_⟩
    let g := fun i => z*f i*c
    have hg : StrictAnti g := fun _ _ h =>
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hf h) hz) hc
    have ht' : Tendsto g atTop (𝓝 (z*(b*c))) := by
      rw [← mul_assoc]
      exact (ht.const_mul z).mul_const c
    obtain ⟨N,hN⟩ := (ht'.eventually (gt_mem_nhds hu)).exists
    have hmin (i : ℕ) : z*(b*c) ≤ g i :=
      le_of_tendsto ht' (eventually_atTop.2 ⟨i,fun j hj => hg.antitone hj⟩)
    have aux (n : ℕ) (B : Ordinal.{0})
        (hB : ∀ x : values, g (N+n) ≤ (x : ℝ) → typein (· > ·) x < B) :
        α + ω ^ (k : Ordinal) * n ≤ B := by
      induction n generalizing B with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        have hp : 0 < z * f N :=
          pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (hmin N)) hc.le
        exact le_trans le_self_add (ih _ hp (fun x hx => by
          rw [mul_assoc]; exact hS _ (hx N)) u hN α B hl hB)
      | succ n ind =>
        have hp : 0 < z * f (N+n.succ) :=
          pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) (hmin (N+n.succ))) hc.le
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ih _ hp (fun x hx => by rw [mul_assoc]; exact hS _ (hx (N+n.succ)))
          (g (N+n)) (hg (show N+n < N+n.succ by omega)) _ _ ?_ hB
        intro x hx
        apply ind
        intro y hy
        exact (typein_lt_typein (· > ·)).mpr (show (x : ℝ) < y from hx.trans_le hy)
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    by_contra! h
    obtain ⟨d,hd,hd'⟩ := (Ordinal.lt_add_iff (opow_ne_zero _ omega0_ne_zero)).mp h
    obtain ⟨n,hn⟩ := lt_omega0_opow_succ.mp hd
    exact (not_lt_of_ge (aux n β (fun x hx => hh x ((hmin _).trans hx))))
      (hd'.trans_lt ((isNormal_add_right α).strictMono hn))

theorem lower (hr : ∀ k, Rich k values) :
    ω ^ ω ≤ type (α := values) (· > ·) := by
  apply (opow_le_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mpr
  intro a ha
  obtain ⟨n,rfl⟩ := lt_omega0.mp ha
  obtain ⟨c,_,h⟩ := blocks (values := values) (hr n)
  simpa using h 1 one_pos (by simp) (1*c+1) (by linarith) 0
    (type (α := values) (· > ·)) (fun _ _ => zero_le) (fun x _ => typein_lt_type _ x)

end Spectrum
