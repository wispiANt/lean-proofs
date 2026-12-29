module
public import Critical.Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Cert
variable {r k n t : ℕ} {ε η δ : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

abbrev Edge (r k : ℕ) := Fin r → PointSet k

def marginal (S : Finset (Edge r k)) (w : Edge r k → ℝ) (i : Fin r) (B : PointSet k) :=
  ∑ A ∈ S, if A i = B then w A else 0

theorem saturate [Nonempty (Fin r)] (S : Finset (Edge r k)) (c : Cells r k)
    (hc : ∀ i B, 0 ≤ c i B) :
    ∃ w : Edge r k → ℝ, (∀ A, 0 ≤ w A) ∧ (∀ i B, marginal S w i B ≤ c i B) ∧
      ∀ A ∈ S, ∃ i, marginal S w i (A i) = c i (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => le_rfl,by simpa [marginal] using hc,by simp⟩
  | @insert A S ha ih =>
    obtain ⟨w,hw,cap,sat⟩ := ih
    let d := fun i => c i (A i) - marginal S w i (A i)
    obtain ⟨j,_,hj⟩ := exists_min_image univ d univ_nonempty
    have l : 0 ≤ d j := sub_nonneg.mpr (cap _ _)
    let v := Function.update w A (d j)
    have e (i B) : marginal (insert A S) v i B =
        (if A i = B then d j else 0) + marginal S w i B := by
      unfold marginal
      rw [sum_insert ha,show v A = d j from Function.update_self ..]
      congr 1
      apply sum_congr rfl
      intro X hx
      rw [show v X = w X from Function.update_of_ne (ne_of_mem_of_not_mem hx ha) ..]
    have u (i B) : marginal (insert A S) v i B ≤ c i B := by
      rw [e]
      split
      · subst B
        exact add_le_of_le_sub_right (hj i (mem_univ _))
      · simpa using cap i B
    refine ⟨v,fun X => ?_,u,fun X hx => ?_⟩
    · by_cases a : X = A
      · simpa [v,a] using l
      simpa [v,a] using hw X
    rcases mem_insert.mp hx with rfl|b
    · exact ⟨j,by simp [e,d]⟩
    obtain ⟨i,hi⟩ := sat X b
    refine ⟨i,le_antisymm (u _ _) ?_⟩
    rw [e,hi]
    exact le_add_of_nonneg_left (by split <;> simp [l])

def edges (t : ℕ) (V : Fin r → Family k) : Finset (Edge r k) :=
  univ.filter fun A => k-(univ.biUnion A).card < t ∧ ∀ i, A i ∈ V i

theorem floor_lt (hp : Parameters p) (t : ℕ) : floorMass r < M p t := by
  have a := (gaussian_le_G (c := fun _ => 0) (by simp) p).trans (G_le_M hp t)
  simp only [gaussian,normalMass,zero_div,Phi_half,prod_const,card_univ,Fintype.card_fin] at a
  rw [floorMass,pow_succ]
  exact (mul_lt_of_lt_one_right (by positivity) (by norm_num : (1:ℝ)/2 < 1)).trans_le a

theorem packing (hp : Parameters p) (g : Rounding p ε η δ) (h : Admissible p t P)
    (e : root P = M p t) (k : ℕ) :
    let S := edges t (fun i => mid ε η (P k i))
    ∃ w : Edge r k → ℝ, (∀ A, 0 ≤ w A) ∧
      (∀ i B, marginal S w i B ≤ atomMass (1-p i) B) ∧
      (M p t-Mn p t k+δ*distance p ε (P k))/r ≤ ∑ A ∈ S, w A := by
  classical
  let V := fun i => mid ε η (P k i)
  let S := edges t V
  let c := fun i (B : PointSet k) => atomMass (1-p i) B
  have hr : 0 < r := by have := hp.rows; omega
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨w,hw,cap,sat⟩ := saturate S c (fun i B => (wt_pos (hp.omit i) _ _).le)
  let R := fun i => (V i).filter fun B => marginal S w i B = c i B
  have hit : Hits t V R := by
    refine ⟨fun _ => filter_subset _ _,fun A b u => ?_⟩
    obtain ⟨i,a⟩ := sat A (mem_filter.mpr ⟨mem_univ _,b,u⟩)
    exact ⟨i,mem_filter.mpr ⟨u i,a⟩⟩
  have a := g h ((floor_lt hp t).le.trans e.ge) R hit
  have b : cost p R ≤ r*(∑ A ∈ S, w A) := by
    unfold cost
    rw [← show (∑ _i : Fin r, ∑ A ∈ S, w A) = r*(∑ A ∈ S, w A) by simp]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑ B ∈ R i, marginal S w i B :=
        sum_congr rfl fun B hb => ((mem_filter.mp hb).2).symm
      _ ≤ ∑ B, marginal S w i B := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun B _ _ => sum_nonneg fun A _ => by split <;> simp [hw])
      _ = _ := by unfold marginal; rw [sum_comm]; simp
  refine ⟨w,hw,cap,?_⟩
  change _ ≤ ∑ A ∈ S, w A
  rw [div_le_iff₀ (by positivity : (0:ℝ) < r),mul_comm]
  linarith only [a,b,e]
end Critical.Cert
