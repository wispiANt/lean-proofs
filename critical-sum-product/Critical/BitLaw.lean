module
public import Critical.ContactTight
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

def fixBit (n : ℕ) (b : Bool) (x : Ω) : Ω := fun j => if j=n then b else x j

theorem bit_meas (n : ℕ) (b : Bool) : Measurable (fixBit n b) := by
  apply Measurable.of_eval
  intro j
  by_cases v : j=n <;> simp [fixBit,v,measurable_pi_apply]

theorem coin_split (a : ℝ) (S : Set Bool) :
    coin a {false} * (Measure.dirac false) S + coin a {true} * (Measure.dirac true) S = coin a S := by
  have y : coin a {false} + coin a {true} = 1 := by
    rw [← measure_union (by simp : Disjoint ({false} : Set Bool) {true}) (measurableSet_singleton _),
      show ({false} : Set Bool) ∪ {true} = Set.univ by ext b; cases b <;> simp,measure_univ]
  by_cases f : false ∈ S <;> by_cases g : true ∈ S
  · rw [show S = Set.univ by ext b; cases b <;> simp [f,g]]
    simpa only [measure_univ,mul_one] using y
  · rw [show S = {false} by ext b; cases b <;> simp [f,g]]
    simp
  · rw [show S = {true} by ext b; cases b <;> simp [f,g]]
    simp
  rw [show S = ∅ by ext b; cases b <;> simp [f,g]]
  simp

theorem resample (a : ℝ) (n : ℕ) :
    coin a {false} • (law a).map (fixBit n false) + coin a {true} • (law a).map (fixBit n true)
      = law a := by
  have y : coin a {false} + coin a {true} = 1 := by simpa only [measure_univ,mul_one] using coin_split a Set.univ
  let f := fun (b : Bool) (j : ℕ) (x : Bool) => if j=n then b else x
  have m (b) : (law a).map (fixBit n b) =
      Measure.infinitePi (fun j => (coin a).map (f b j)) :=
    Measure.infinitePi_map_pi (fun _ => coin a) (f := f b) fun _ => measurable_of_countable _
  apply Measure.eq_infinitePi (fun _ => coin a)
  intro s T ht
  have z (b j) : IsProbabilityMeasure ((coin a).map (f b j)) :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have u (b j) (h : j ≠ n) : (coin a).map (f b j) = coin a := by
    rw [show f b j = id by ext; simp [f,h],Measure.map_id]
  have v (b) : (coin a).map (f b n) = Measure.dirac b := by
    rw [show f b n = fun _ => b by ext; simp [f]]
    rw [Measure.map_const,measure_univ,one_smul]
  rw [m,m,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.infinitePi_pi _ (fun i _ => ht i),Measure.infinitePi_pi _ (fun i _ => ht i)]
  have e (b) (l : Finset ℕ) (h : n ∉ l) :
      (∏ j ∈ l, (coin a).map (f b j) (T j)) = ∏ j ∈ l, coin a (T j) :=
    prod_congr rfl fun j hj => by rw [u b j (by rintro rfl; contradiction)]
  by_cases h : n ∈ s
  · have w (b) : (∏ j ∈ s, (coin a).map (f b j) (T j)) =
        Measure.dirac b (T n) * ∏ j ∈ s.erase n, coin a (T j) := by
      rw [← mul_prod_erase _ _ h,v,e _ _ (notMem_erase _ _)]
    rw [w,w,← mul_assoc,← mul_assoc,← add_mul,coin_split,mul_prod_erase s (fun i => coin a (T i)) h]
  rw [e _ _ h,e _ _ h,← add_mul,y,one_mul]

theorem erase_ac (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    (law a).map (fixBit n false) ≪ law a := by
  intro s hs
  have h := congrArg (fun μ : Measure Ω => μ s) (resample a n)
  simp only [add_apply,smul_apply,smul_eq_mul,hs,add_eq_zero] at h
  have w : coin a {false} ≠ 0 := by
    intro b
    have g := coin_mass ha false
    rw [measureReal_def,b,ENNReal.toReal_zero] at g
    exact ha.1.ne' g.symm
  exact (mul_eq_zero.mp h.1).resolve_left w
end Critical.Contact
