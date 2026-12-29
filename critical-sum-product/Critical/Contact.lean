module
public import Critical.BitLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ} {ν : Measure (Joint r)}

def clear (i : Fin r) (n : ℕ) (x : Joint r) (j : Fin r) : Ω :=
  if j=i then fixBit n false (x j) else x j

theorem clear_meas (i : Fin r) (n : ℕ) : Measurable (clear i n) := by
  apply Measurable.of_eval
  intro j
  by_cases d : j=i
  · subst j
    simp only [clear,ite_true]
    exact (bit_meas _ _).comp (measurable_pi_apply _)
  simp only [clear,ite_eq_right d]
  exact measurable_pi_apply _

theorem clear_ac (hp : Parameters p) (w : Coupling p t P L ν) (i n j) :
    (ν.map (clear i n)).map (fun x => x j) ≪ law (p j) := by
  rw [Measure.map_map (measurable_pi_apply _) (clear_meas _ _)]
  by_cases d : j=i
  · subst j
    simp only [Function.comp_def,clear,ite_true]
    have a := (w.ac i).map (bit_meas n false)
    rw [Measure.map_map (bit_meas _ _) (measurable_pi_apply _)] at a
    exact a.trans (erase_ac (hp.valid i) _)
  simp only [Function.comp_def,clear,ite_eq_right d]
  exact w.ac j

theorem clear_le (g : Positive p t P L) (w : Coupling p t P L ν) (i n j) :
    ∀ᵐ x ∂ν, terminal p P j (x j) ≤ terminal p P j (clear i n x j) := by
  have m := terminal_ae g.hp g.adm j
  have a := ae_of_ae_map (measurable_pi_apply j).aemeasurable ((w.ac j).ae_le m)
  have b := ae_of_ae_map (clear_meas i n).aemeasurable (ae_of_ae_map (measurable_pi_apply j).aemeasurable
    ((clear_ac g.hp w i n j).ae_le m))
  filter_upwards [a,b] with x hx hy
  apply le_of_tendsto_of_tendsto' hx hy
  intro k
  apply (g.adm.order k).1 j
  intro y h
  by_cases d : j=i
  · subst j
    simp only [clear,ite_true,pref_mem,fixBit] at h
    split at h
    · contradiction
    exact (pref_mem _ _).mpr h
  simpa [clear,d] using h

theorem saturated (hp : Parameters p) {x y : Fin r → ℝ} (h : Cone p y)
    (m : ∀ i, x i ∈ interiorMass) (b : ∀ i, y i ≤ 1) (l : x ≤ y)
    (a : ∑ i, quant p x i = 0) (i) : y i = x i := by
  have u := h.interior hp (fun j => (m j).1.trans_le (l j)) b
  apply ((l i).eq_or_lt.resolve_right ?_).symm
  intro c
  have f := (h.total hp u).trans a.ge
  apply f.not_gt
  apply sum_lt_sum
  · intro j _
    apply (normal_strict hp j).le_iff_le.mp
    rw [normal_quant hp m,normal_quant hp u]
    exact l j
  refine ⟨i,mem_univ _,(normal_strict hp i).lt_iff_lt.mp ?_⟩
  rwa [normal_quant hp m,normal_quant hp u]

theorem removable (g : Positive p t P L) (w : Coupling p t P L ν) :
    ∀ᵐ x ∂ν, ∀ i n, Covers t (clear i n x) →
      terminal p P i (fixBit n false (x i)) = terminal p P i (x i) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
  have a := ae_of_ae_map (clear_meas i n).aemeasurable
    (cone_ae g.hp g.adm _ (clear_ac g.hp w i n))
  filter_upwards [a,w.interior,tight g w,ae_all_iff.mpr (clear_le g w i n)] with x hx m z l
  intro b
  have u := saturated g.hp (hx b) m (fun j => (terminal_mem _ _ _ _).2) l z i
  simpa [clear] using u

theorem normal_contact (hp : Parameters p) (v : Admissible p t P) (e : root P = M p t) :
    ∃ L : ℝ, (∀ i, intensity p P i = L) ∧
      ((L = 0 ∧ ∀ i, ∀ᵐ x ∂law (p i), terminal p P i x = 0 ∨ terminal p P i x = 1) ∨
      (0 < L ∧ ∃ ν, Coupling p t P L ν ∧
        ∀ᵐ x ∂ν, (∀ i, terminal p P i (x i) ∈ interiorMass) ∧
          (∑ i, σ (p i)*Function.invFun Φ (terminal p P i (x i))) = 0 ∧
          ∀ i n, Covers t (clear i n x) →
            terminal p P i (fixBit n false (x i)) = terminal p P i (x i))) := by
  obtain ⟨L,b,a⟩ := alternative hp v e
  refine ⟨L,b,?_⟩
  rcases a with a|a
  · have g : Positive p t P L := ⟨hp,v,e,a,b⟩
    obtain ⟨ν,w⟩ := coupling g
    exact Or.inr ⟨a,ν,w,w.interior.and ((tight g w).and (removable g w))⟩
  exact Or.inl a
end Critical.Contact
