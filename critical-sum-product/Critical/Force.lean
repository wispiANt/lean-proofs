module
public import Critical.ConeGap
public import Critical.Pivotal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Critical.Cert
namespace Critical.TwoRow
variable {r n k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {S : Finset (Fin r)}
    {D : Fin r → Family n} {U : Family n} {q : ℝ}

def lock (a : Fin n) (U : Family n) := univ.filter fun X => insert a X ∈ U

@[simp] theorem mem_lock (a : Fin n) (X : PointSet n) : X ∈ lock a U ↔ insert a X ∈ U := by
  simp [lock]

theorem lock_mass (d : Downward U) (a : Fin n) (q : ℝ) :
    μ q (lock a U) = μ q U-(1-q)*μ q (changeBit a U) := by
  have e : unlock a U = lock a U ∪ changeBit a U := by
    ext X
    simp only [mem_unlock,mem_union,mem_lock,changeBit,mem_filter,mem_univ,true_and]
    have l (h : insert a X ∈ U) : X.erase a ∈ U := d _ h _ ((erase_subset a X).trans
      (subset_insert _ _))
    tauto
  have w : Disjoint (lock a U) (changeBit a U) :=
    disjoint_left.mpr fun _ h g => (mem_filter.mp g).2.2 (mem_lock _ _ |>.mp h)
  have h : μ q (unlock a U) = μ q (lock a U)+μ q (changeBit a U) := by
    rw [e,μ,sum_union w]; rfl
  linarith only [h,unlock_mass d a q]

theorem bit_mix (d : Downward U) (a : Fin n) (q : ℝ) :
    μ q U = (1-q)*μ q (unlock a U)+q*μ q (lock a U) := by
  rw [unlock_mass d,lock_mass d]; ring

theorem lock_failure (hq : q ∈ Set.Ioo (0:ℝ) 1) (d : Downward U) (a : Fin n) :
    q*(1-μ q (lock a U)) ≤ 1-μ q U := by
  linarith only [bit_mix d a q,mul_le_of_le_one_right (sub_nonneg.mpr hq.2.le)
    (mass_mem hq (unlock a U)).2]

def conditioned (D : Fin r → Family n) (a : Fin n) (m b : Fin r) :=
  if b = m then lock a (D b) else unlock a (D b)

theorem condition_avoid (h : Avoid D) (a : Fin n) (m) : Avoid (conditioned D a m) := by
  intro X hx e
  let Y := fun b => if b = m then insert a (X b) else (X b).erase a
  apply h Y
  · intro b
    by_cases f : b=m <;> simpa [Y,conditioned,f] using hx b
  apply eq_univ_of_forall
  intro z
  by_cases f : z = a
  · exact mem_biUnion.mpr ⟨m,mem_univ _,by simp [Y,f]⟩
  obtain ⟨b,_,w⟩ := mem_biUnion.mp (show z ∈ univ.biUnion X by rw [e]; exact mem_univ _)
  exact mem_biUnion.mpr ⟨b,mem_univ _,by by_cases u : b=m <;> simp [Y,u,f,w]; simp_all⟩

def failures (p : Fin r → ℝ) (S : Finset (Fin r)) (D : Fin r → Family n) :=
  ∑ m ∈ S, (1-μ (1-p m) (D m))

theorem fail_nonneg (hp : Parameters p) (S : Finset (Fin r)) (D : Fin r → Family n) :
    0 ≤ failures p S D := sum_nonneg fun m _ => sub_nonneg.mpr (mass_mem (hp.omit m) _).2

theorem condition_failure (hp : Parameters p) (d : ∀ m, Downward (D m))
    (a : Fin n) {m} (hm : m ∈ S) :
    1-success p S (conditioned D a m) ≤ 1-μ (1-p m) (lock a (D m))+failures p S D := by
  refine (success_union hp _ _).trans ?_
  rw [← add_sum_erase _ _ hm,conditioned,ite_eq_left rfl]
  apply add_le_add le_rfl
  unfold failures
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset m S)
    (fun i _ _ => sub_nonneg.mpr (mass_mem (hp.omit i) _).2))
  apply sum_le_sum
  intro i hi
  rw [conditioned,ite_eq_right (mem_erase.mp hi).1]
  exact sub_le_sub_left (mass_mono (hp.omit i) (unlock_sub (d i) a)) _

def allowance (p : Fin r → ℝ) (S : Finset (Fin r)) (D : Fin r → Family n) (a : Fin n) :=
  ∑ m ∈ S, (1-p m)*μ (1-p m) (lock a (D m))

theorem allowed_choice (hp : Parameters p) (d : ∀ m, Downward (D m))
    (a : Fin n) (v : S.Nonempty) {η : ℝ} (g : η*share p S ≤ allowance p S D a) :
    ∃ m ∈ S, η-failures p S D ≤ success p S (conditioned D a m) ∧
      share p S*(1-success p S (conditioned D a m)) ≤ (1+share p S)*failures p S D := by
  obtain ⟨m,hm,h⟩ := exists_max_image S (fun m => μ (1-p m) (lock a (D m))) v
  let z := μ (1-p m) (lock a (D m))
  have f := condition_failure hp d a hm
  have l : 0 < share p S := sum_pos (fun i _ => (hp.omit i).1) v
  have u : allowance p S D a ≤ share p S*z := by
    rw [share,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp.omit i).1.le
  have y : share p S*(1-z) ≤ failures p S D := by
    rw [share,sum_mul]
    exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (sub_le_sub_left (h i hi) 1)
      (hp.omit i).1.le).trans (lock_failure (hp.omit i) (d i) a)
  have b : η ≤ z := le_of_mul_le_mul_left (by linarith only [g,u]) l
  change _ ≤ 1-z+_ at f
  exact ⟨m,hm,by linarith only [b,f],by linarith only [y,mul_le_mul_of_nonneg_left f l.le]⟩
end Critical.TwoRow
