module

public import Tilt
public import Assembly

@[expose] public section

open Finset TwoColours
namespace AllColours

/-- A finite law on terminal sets. The last implication separates
the deterministic provisional-load identities from the mean bound.
The same H and the same terminal outcome apply to every blue trace. -/
def Terminal (r : ℕ) (a b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
    0 < ∑ S ∈ T, w S → ∅ ∈ T → a^r * (∑ S ∈ T, w S) < w ∅ →
    let m := ∑ S ∈ T, w S
    let W := scale r a m w
    let Z := scale r b m w
    ∃ (A : Family V) (μ y H : Finset V → ℝ) (charge : Finset V → Finset V → ℝ),
      (∀ i ∈ A, 0 ≤ μ i) ∧ (∑ i ∈ A, μ i = 1) ∧ (∀ i ∈ A, 0 ≤ H i) ∧
      (∀ i ∈ A, a/b-(a/b-1)*y i ≤ H i) ∧ (∑ i ∈ A, μ i*y i ≤ 1) ∧
      (∀ U ∈ T, ∑ i ∈ A, μ i * (H i * charge i U) ≤ 1) ∧
      (∀ i ∈ A, 0 < H i →
        ∃ (x : V → ℝ) (p : ℝ), valid x ∧ red r T W p x ≤ 1 ∧ p ∈ Set.Ioo (0:ℝ) 1 ∧
          let C := ∑ U ∈ T, w U / m * charge i U
          ((∀ j, x j = 0 ∨ x j = 1) ∧ blu r T Z p x ≤ C ∨
            ∃ K : ℝ, 0 ≤ K ∧ Ceiling (r-1) (p/(1-p)) (1-red r T W p x) K ∧
              blu r T Z p x + K * cov r T W Z x p ≤ C))

theorem of_terminal {r : ℕ} {a b : ℝ} (hr : 4 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (ht : 1 ≤ a/b) (terminal : Terminal r a b) :
    Budget r a b := by
  intro V _ _ T w hs hw hm
  by_cases e : ∅ ∈ T → w ∅ ≤ a^r * ∑ S ∈ T, w S
  · exact endpoint ha hb hs hm e
  push Not at e
  obtain ⟨A,μ,y,H,C,hp,hμ,hn,hl,hy,hc,hd⟩ := terminal V T w hs hw hm e.1 e.2
  let m := ∑ S ∈ T, w S
  let cost := fun i => ∑ U ∈ T, w U / m * C i U
  have mean : ∑ i ∈ A, μ i * (H i * cost i) ≤ 1 := by
    calc
      _ = ∑ U ∈ T, w U / m * ∑ i ∈ A, μ i * (H i * C i U) := by
        unfold cost
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ U ∈ T, w U / m :=
        sum_le_sum fun U hU => mul_le_of_le_one_right (div_nonneg (hw U hU) hm.le) (hc U hU)
      _ = 1 := by rw [← sum_div]; exact div_self hm.ne'
  obtain ⟨i,hi,hH,hcost⟩ := select A μ y H cost ht hp hμ hn hl hy mean
  obtain ⟨x,p,hx,hf,hp',⟨hi',hg⟩|⟨K,hk,hceil,hpay⟩⟩ := hd i hi hH
  · exact ⟨x,p,hx,hf,Or.inl ⟨hi',⟨hp'.1.le,hp'.2.le⟩,hg.trans hcost⟩⟩
  exact ⟨x,p,hx,hf,Or.inr ⟨hp',r-1,K,by omega,by omega,hk,hceil,hpay.trans hcost⟩⟩

theorem of_joints
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → Terminal r a b) : Statement :=
  assemble equal fun r hr a b ha hb hs hl hu =>
    of_terminal hr ha hb (by linarith) (unequal r hr a b ha hb hs hl hu)

end AllColours
