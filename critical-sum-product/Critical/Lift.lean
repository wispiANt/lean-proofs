module
public import Critical.Split
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Real Filter Topology
namespace Critical
variable {r k l t : ℕ} {p : Fin r → ℝ} {C : Table r k}

theorem lift_cross (hp : Parameters p) (h : Feasible t C) (l : ℕ) :
    Cross t (lift p t C l) := by
  classical
  intro X hx
  let A := fun i => head l (X i)
  let B := fun i => tail k (X i)
  have e : (univ.filter fun x => ∀ i, x ∈ X i) =
      (glue (univ.biUnion A) (univ.biUnion B))ᶜ := by
    rw [← glue_biUnion]
    simp only [A,B,omissions_split]
    ext; simp
  rw [e,card_compl,Fintype.card_fin,glue_card]
  have b := card_finset_fin_le (univ.biUnion B)
  have a := card_finset_fin_le (univ.biUnion A)
  by_cases u : k-(univ.biUnion A).card < t
  · have g (i) : accepts (p i) r t l (B i).card (C i (A i)) := (mem_filter.mp (hx i)).2
    rcases h A u with ⟨i,hi⟩|⟨c,hc,s⟩
    · specialize g i
      rw [hi] at g
      exact False.elim g
    have d (i) : ((B i).card : ℝ) ≤ l*(1-p i)+√l*c i-(t : ℝ)/r := by
      specialize g i
      rw [hc i] at g
      exact g
    have f := sum_le_sum (s := univ) (fun i _ => d i)
    have hr : 0 < r := by have := hp.rows; omega
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hp.critical,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)] at f
    have z : (∑ i, (B i).card) + t ≤ l := by
      have z' : (∑ i, ((B i).card : ℝ)) + t ≤ l := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg l) s]
      exact_mod_cast z'
    have := card_biUnion_le (s := univ) (t := B)
    omega
  omega

def cell (p : ℝ) (r t l : ℕ) (c : Entry) : Family l := by
  classical
  exact univ.filter fun B => accepts p r t l B.card c

theorem lift_fiber (p : Fin r → ℝ) (t : ℕ) (C : Table r k) (l : ℕ) (i) (A : PointSet k) :
    fiber (dual (lift p t C l i)) A = cell (p i) r t l (C i A) := by
  ext B
  have h : head l (glue A B)ᶜ = A := by ext; simp [head]
  have u : tail k (glue A B)ᶜ = B := by ext; simp [tail]
  simp [lift,h,u,cell]

theorem cell_limit {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (r t : ℕ) (c : Entry) :
    Tendsto (fun l => μ (1-a) (cell a r t l c)) atTop (𝓝 (probability a c)) := by
  classical
  cases c with
  | neg =>
    have e (l) : cell a r t l .neg = ∅ := by ext; unfold cell; rw [mem_filter]; simp [accepts]
    simp [e,μ,probability]
  | pos =>
    have e (l) : cell a r t l .pos = univ := by ext; unfold cell; rw [mem_filter]; simp [accepts]
    simp [e,mass_univ,probability]
  | real c =>
    have q : 1-a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2,by linarith [ha.1]⟩
    have e (l) : cell a r t l (.real c) = cutoff l (l*(1-a)+c*√l + -((t : ℝ)/r)) := by
      ext; simp [cell,accepts,cutoff,sub_eq_add_neg,mul_comm c]
    simp_rw [e]
    simpa only [probability,normalMass,sigma_compl] using fixed_offset q c (-((t : ℝ)/r))

theorem lift_row (hp : Parameters p) (t : ℕ) (C : Table r k) (i) :
    Tendsto (fun l => μ (p i) (lift p t C l i)) atTop (𝓝 (row (p i) (C i))) := by
  simp_rw [← mass_dual (p i),mass_split (k := k),lift_fiber]
  unfold row
  apply tendsto_finsetSum
  intro A _
  simpa only [atomMass,sub_sub_cancel] using
    (cell_limit (hp.valid i) r t (C i A)).const_mul (atomMass (1-p i) A)

theorem lift_limit (hp : Parameters p) (t : ℕ) (C : Table r k) :
    Tendsto (fun l => score p (lift p t C l)) atTop (𝓝 (value p C)) :=
  tendsto_finsetProd _ (fun i _ => lift_row hp t C i)

theorem value_le_M (hp : Parameters p) (h : Feasible t C) : value p C ≤ M p t :=
  le_of_tendsto (lift_limit hp t C) (Eventually.of_forall fun l =>
    (score_le_Mn hp (lift_cross hp h l)).trans (Mn_le_M hp t _))

theorem blank_feasible (hp : Parameters p) (t k : ℕ) :
    Feasible t (fun (_ : Fin r) (_ : PointSet k) => Entry.neg) :=
  fun _ _ => Or.inl ⟨⟨0,by have := hp.rows; omega⟩,rfl⟩

theorem L_le_M (hp : Parameters p) (t k : ℕ) : L p t k ≤ M p t := by
  refine csSup_le ⟨_,_,blank_feasible hp t k,rfl⟩ ?_
  rintro _ ⟨C,h,rfl⟩
  exact value_le_M hp h

theorem value_le_L (hp : Parameters p) (h : Feasible t C) : value p C ≤ L p t k := by
  refine le_csSup ?_ (show value p C ∈ {x | ∃ D : Table r k, Feasible t D ∧ value p D = x}
    from ⟨C,h,rfl⟩)
  exact ⟨M p t,by rintro _ ⟨D,g,rfl⟩; exact value_le_M hp g⟩

end Critical
