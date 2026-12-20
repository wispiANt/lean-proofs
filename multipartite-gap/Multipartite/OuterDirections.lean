module
public import Multipartite.Outer
@[expose] public section
namespace Gap.Outer
open Finset Real Law
open scoped Classical
noncomputable section
variable {P A I : Type} [Fintype P] [Fintype A] [Nonempty A] [Fintype I]

def agreement (d f : P → A) : ℝ :=
  (univ.filter fun i => d i = f i).card

omit [Fintype A] [Nonempty A] in
theorem agreement_symm (d f : P → A) : agreement d f = agreement f d := by
  unfold agreement
  congr 2
  ext
  simp [eq_comm]

theorem agree_bound (d : P → A) (x t : ℝ) (ht : 0 ≤ t) :
    (trials P A).prob (fun f => x ≤ agreement d f) ≤
      exp ((Fintype.card P : ℝ) / Fintype.card A * (exp t - 1) - t*x) := by
  let E (i : P) (a : A) := d i = a
  have hm : mean (β := fun _ : P => A) (fun _ => uniform A) E =
      (Fintype.card P : ℝ) / Fintype.card A := by
    have he (i : P) : (uniform A).prob (E i) = 1 / (Fintype.card A : ℝ) := by
      simpa [E,eq_comm] using uniform_mem ({d i} : Finset A)
    simp [mean,he,div_eq_mul_inv]
  have he (f : P → A) : agreement d f = hits (β := fun _ : P => A) E f := by
    have hs : (∑ _i ∈ univ.filter (fun i => d i = f i), (1:ℝ)) = agreement d f :=
      by simp [agreement]
    rw [← hs,sum_filter,hits]
  simp only [he, ← hm]
  exact chernoff _ _ _ ht

theorem directions {x t : ℝ} (ht : 0 ≤ t)
    (budget : (Fintype.card I : ℝ) *
      exp ((Fintype.card P : ℝ) / Fintype.card A * (exp t - 1) - t*x) < 1) :
    ∃ d : I → P → A, ∀ i j, i ≠ j → agreement (d i) (d j) < x := by
  suffices h : ∀ U : Finset I, ∃ d : I → P → A,
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → agreement (d i) (d j) < x by
    simpa using h univ
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.arbitrary A, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨d,hd⟩ := ih
    have h := union_bound (trials P A) _ (fun i => agree_bound (d i) x t ht)
    obtain ⟨f,hf⟩ := exists_avoid _ (lt_of_le_of_lt h budget)
    have hh (i : I) : agreement (d i) f < x := lt_of_not_ge fun hi => hf ⟨i,hi⟩
    refine ⟨Function.update d a f,?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hi
    · simpa [Function.update_of_ne hij.symm, agreement_symm f] using hh j
    rcases mem_insert.mp hj with rfl | hj
    · simpa [Function.update_of_ne hij] using hh i
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    simpa [hia,hja] using hd i hi j hj hij

variable {F : Type} [Field F] [Fintype F]

theorem nonzero_directions {x t : ℝ} (ht : 0 ≤ t)
    (budget : (Fintype.card I : ℝ) *
      exp ((Fintype.card P : ℝ) / Fintype.card {a : F // a ≠ 0} *
        (exp t - 1) - t*x) < 1) :
    ∃ d : I → P → F, (∀ i a, d i a ≠ 0) ∧
      ∀ i j, i ≠ j → agreement (d i) (d j) < x := by
  let : Nonempty {a : F // a ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  obtain ⟨d,hd⟩ := directions (A := {a : F // a ≠ 0}) (P := P) (I := I) ht budget
  refine ⟨fun i a => d i a,fun i a => (d i a).property,fun i j h => ?_⟩
  simpa [agreement,Subtype.val_inj] using hd i j h

omit [Fintype I] in
theorem ordinary_overlap {m N : ℕ} (d : I → P → F)
    (f : Index I P m N → P → F) {e : ℝ}
    (hn : (Fintype.card P : ℝ) ≤ (2-e)*m)
    (hd : ∀ i j, i ≠ j → agreement (d i) (d j) < e*m/4)
    (i j : Index I P m N) (h : i.1.1 ≠ j.1.1) :
    3*e*m/4 < ((ordinary d f i ∩ ordinary d f j).card : ℝ) := by
  have ho := overlap i.1.2.val j.1.2.val (d i.1.1) (d j.1.1) (f i) (f j)
  rw [(mem_powersetCard.mp i.1.2.property).2,(mem_powersetCard.mp j.1.2.property).2] at ho
  have hr : (m : ℝ) + m ≤ Fintype.card P + agreement (d i.1.1) (d j.1.1) +
      ((ordinary d f i ∩ ordinary d f j).card : ℝ) := by
    unfold agreement ordinary
    exact_mod_cast ho
  linarith [hd _ _ h]

omit [Fintype I] in
theorem ordinary_test {m N : ℕ} (d : I → P → F)
    (f : Index I P m N → P → F) {e : ℝ}
    (hn : (Fintype.card P : ℝ) ≤ (2-e)*m)
    (hd : ∀ i a, d i a ≠ 0)
    (i : Index I P m N) (Y : Supports P m) (y : F) :
    e*m ≤ ((ordinary d f i ∩ test Y.val y).card : ℝ) := by
  have ho := test_overlap i.1.2.val Y.val (d i.1.1) (f i) y (hd _)
  rw [(mem_powersetCard.mp i.1.2.property).2,(mem_powersetCard.mp Y.property).2] at ho
  have hr : (m : ℝ) + m ≤ Fintype.card P + ((ordinary d f i ∩ test Y.val y).card : ℝ) := by
    unfold ordinary
    exact_mod_cast ho
  linarith

end
end Gap.Outer
