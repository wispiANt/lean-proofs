module
public import Critical.Plateau
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Critical.Tree
namespace Critical
variable {r : ℕ} {p : Fin r → ℝ}

def minQ (p : Fin r → ℝ) := ⨅ i, 1-p i

theorem minQ_spec (hp : Parameters p) : minQ p ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ i, minQ p ≤ 1-p i := by
  have hr : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  obtain ⟨i,_,e⟩ := exists_min_image univ (fun i => 1-p i) univ_nonempty
  have l (i) : minQ p ≤ 1-p i := ciInf_le (f := fun j => 1-p j) (Set.finite_range _).bddBelow i
  exact ⟨⟨(hp.omit i).1.trans_le (le_ciInf fun j => e j (mem_univ _)),(l i).trans_lt (hp.omit i).2⟩,l⟩

theorem step_bound (hp : Parameters p) (t : ℕ) :
    M p (t+1)-G p ≤ (1-minQ p)*(M p t-G p) :=
  contraction hp t (Set.Ioo_subset_Icc_self (minQ_spec hp).1) (minQ_spec hp).2

theorem M_anti (hp : Parameters p) : Antitone (M p) := by
  apply antitone_nat_of_succ_le
  intro t
  linarith only [step_bound hp t,mul_nonneg (minQ_spec hp).1.1.le (sub_nonneg.mpr (G_le_M hp t))]

theorem threshold (hp : Parameters p) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ r ∧ StrictAntiOn (M p) (Set.Icc 1 T) ∧
    (∀ t, 1 ≤ t → (M p t = G p ↔ T ≤ t)) ∧
    (∀ t, M p (t+1)-G p ≤ (1-minQ p)*(M p t-G p)) ∧
    ∀ t, T < t → (∀ n, Mn p t n < G p) ∧
      ∃ c : Fin r → ℝ, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧
        ∀ P, Admissible p t P → (root P = M p t ↔
          ∀ k i A, P k i A = normalMass (p i) (c i)) := by
  classical
  have z : ∃ t, 1 ≤ t ∧ M p t = G p := ⟨r,by have := hp.rows; omega,M_eq_G hp le_rfl⟩
  let T := Nat.find z
  have e : 1 ≤ T ∧ M p T = G p := Nat.find_spec z
  have a (t) (ht : 1 ≤ t) : M p t = G p ↔ T ≤ t :=
    ⟨fun g => Nat.find_min' z ⟨ht,g⟩,fun h =>
      le_antisymm ((M_anti hp h).trans_eq e.2) (G_le_M hp t)⟩
  refine ⟨T,e.1,(a r (by have := hp.rows; omega)).mp (M_eq_G hp le_rfl),?_,a,step_bound hp,?_⟩
  · intro t ht u hu l
    have w : G p < M p t := (G_le_M hp t).lt_of_ne fun g =>
      (l.trans_le hu.2).not_ge ((a t ht.1).mp g.symm)
    apply lt_of_le_of_lt (M_anti hp (show t+1 ≤ u from l))
    linarith only [step_bound hp t,mul_pos (minQ_spec hp).1.1 (sub_pos.mpr w)]
  rintro (_|t) h
  · omega
  have m := (a t (by have := e.1; omega)).mpr (by omega)
  have g := (a (t+1) (by omega)).mpr (by omega)
  obtain ⟨_,_,_,_,c,s,u,v,_⟩ := large p hp (t := r) le_rfl
  refine ⟨fun n => no_finite hp m n g,c,s,u,fun P hP => ⟨?_,?_⟩⟩
  · intro b
    obtain ⟨d,f,j,w⟩ := plateau_profile hp hP m (b.trans g)
    rwa [v d f j] at w
  intro b
  rw [g,← u]
  exact prod_congr rfl fun i _ => b _ _ _
end Critical
