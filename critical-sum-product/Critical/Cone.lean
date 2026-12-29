module
public import Critical.Table
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology Real
namespace Critical
variable {r k t : ℕ} {p x : Fin r → ℝ} {C : Table r k}

/-- Closed tests for the cone, with the ambient cube imposed separately. -/
def Cone (p x : Fin r → ℝ) : Prop :=
  ∀ c : Fin r → ℝ, (∀ i, normalMass (p i) (c i) < x i) → ∑ i, c i ≤ 0

theorem cone_zero {i} (h : x i = 0) (p : Fin r → ℝ) : Cone p x := by
  intro c g
  exact ((Phi_mem _).1.not_ge ((g i).trans_eq h).le).elim

theorem cone_real (hp : Parameters p) (c : Fin r → ℝ)
    (g : ∀ i, x i = normalMass (p i) (c i)) (h : ∑ i, c i ≤ 0) : Cone p x := by
  intro d l
  exact le_trans (sum_le_sum (fun i _ =>
    ((normal_strict hp i).lt_iff_lt.mp ((l i).trans_eq (g i))).le)) h

theorem Cone.interior (hp : Parameters p) (h : Cone p x)
    (l : ∀ i, 0 < x i) (u : ∀ i, x i ≤ 1) : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  let a := quant p (fun i => x i/2)
  have e (i) : normalMass (p i) (a i) < x i := by
    rw [show a = quant p (fun i => x i/2) from rfl,
      normal_quant hp (fun i => ⟨half_pos (l i), (half_lt_self (l i)).trans_le (u i)⟩)]
    exact half_lt_self (l i)
  intro j
  refine ⟨l j,lt_of_not_ge fun g => ?_⟩
  let c := fun i => a i + if i = j then 1-(∑ m, a m) else 0
  have z := h c (by
    intro i
    by_cases f : i = j
    · subst i; exact (Phi_mem _).2.trans_le g
    simpa [c,f] using e i)
  simp [c,sum_add_distrib] at z
  exact one_pos.not_ge z

theorem Cone.total (hp : Parameters p) (h : Cone p x)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) : ∑ i, quant p x i ≤ 0 := by
  by_contra! pos
  have hr : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by have := hp.rows; omega)
  let d := (∑ i, quant p x i)/r/2
  have hd : 0 < d := by unfold d; positivity
  have z := h (fun i => quant p x i-d) (fun i =>
    (normal_strict hp i (sub_lt_self _ hd)).trans_eq (normal_quant hp hx i))
  simp only [d,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_div_cancel₀ _ hr.ne'] at z
  linarith

def encode (a y : ℝ) : Entry :=
  if y = 0 then .neg else if y = 1 then .pos else .real (σ a * Function.invFun Φ y)

theorem encode_real {a y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    encode a y = .real (σ a * Function.invFun Φ y) := by simp [encode,hy.1.ne',hy.2.ne]

theorem prob_encode {a y : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    probability a (encode a y) = y := by
  rcases hy.1.eq_or_lt with e | l
  · simp [← e,encode,probability]
  rcases hy.2.eq_or_lt with e | u
  · simp [e,encode,probability]
  rw [encode_real ⟨l,u⟩,probability,normalMass,mul_div_cancel_left₀ _ (sigma_pos ha).ne',Phi_inv ⟨l,u⟩]

abbrev Cells (r k : ℕ) := Fin r → PointSet k → ℝ
def probs (p : Fin r → ℝ) (C : Table r k) : Cells r k := fun i A => probability (p i) (C i A)
def toTable (p : Fin r → ℝ) (y : Cells r k) : Table r k := fun i A => encode (p i) (y i A)
def tests (p : Fin r → ℝ) (t : ℕ) (y : Cells r k) : Prop :=
  ∀ A : Fin r → PointSet k, k - (univ.biUnion A).card < t → Cone p (fun i => y i (A i))

theorem probs_cube (p : Fin r → ℝ) (C : Table r k) : probs p C ∈ Set.Icc 0 1 := by
  have e (i) (A) : probs p C i A ∈ Set.Icc (0 : ℝ) 1 := by
    unfold probs
    cases C i A with
    | real c => exact Set.Ioo_subset_Icc_self (Phi_mem _)
    | _ => simp [probability]
  exact ⟨fun i A => (e i A).1,fun i A => (e i A).2⟩

theorem probs_tests (hp : Parameters p) (h : Feasible t C) : tests p t (probs p C) := by
  intro A g
  rcases h A g with ⟨i,e⟩|⟨c,f,s⟩
  · exact cone_zero (i := i) (by simp [probs,e,probability]) p
  exact cone_real hp c (by intro i; simp [probs,f,probability]) s

theorem tests_table (hp : Parameters p) {y : Cells r k} (hy : y ∈ Set.Icc 0 1)
    (h : tests p t y) : Feasible t (toTable p y) := by
  intro A u
  by_cases g : ∃ i, y i (A i) = 0
  · obtain ⟨i,e⟩ := g
    exact Or.inl ⟨i,by simp [toTable,encode,e]⟩
  push Not at g
  have l := h A u
  have b := l.interior hp (fun i => lt_of_le_of_ne (hy.1 i (A i)) (g i).symm) (fun i => hy.2 i (A i))
  exact Or.inr ⟨_,fun i => encode_real (b i),l.total hp b⟩

theorem tests_closed (p : Fin r → ℝ) (t k : ℕ) :
    IsClosed {y : Cells r k | tests p t y} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  change ¬tests p t y at hy
  unfold tests Cone at hy
  push Not at hy
  obtain ⟨A,u,c,g,l⟩ := hy
  have e : ∀ᶠ z : Cells r k in 𝓝 y, ∀ i, normalMass (p i) (c i) < z i (A i) :=
    eventually_all.mpr fun i => (((continuous_apply (A i)).comp (continuous_apply i)).tendsto y).eventually
      (lt_mem_nhds (g i))
  exact e.mono fun z hz h => l.not_ge (h A u c hz)

def avg (a : ℝ) (f : PointSet k → ℝ) := ∑ A, atomMass (1-a) A * f A
def objective (p : Fin r → ℝ) (y : Cells r k) := ∏ i, avg (p i) (y i)

theorem objective_probs (p : Fin r → ℝ) (C : Table r k) :
    objective p (probs p C) = value p C := by simp only [value,row_sum,objective,avg,probs]

theorem objective_cont (p : Fin r → ℝ) : Continuous (objective (k := k) p) := by
  unfold objective avg
  fun_prop

theorem probs_table (hp : Parameters p) {y : Cells r k} (hy : y ∈ Set.Icc 0 1) :
    probs p (toTable p y) = y :=
  funext fun i => funext fun A => prob_encode (hp.valid i) ⟨hy.1 i A,hy.2 i A⟩

theorem objective_le_L (hp : Parameters p) {y : Cells r k} (hy : y ∈ Set.Icc 0 1)
    (h : tests p t y) : objective p y ≤ L p t k := by
  have l := value_le_L hp (tests_table hp hy h)
  rwa [← objective_probs,probs_table hp hy] at l

theorem L_realized (hp : Parameters p) (t k : ℕ) :
    ∃ C : Table r k, Feasible t C ∧ value p C = L p t k := by
  have s := isCompact_Icc.inter_right (s := Set.Icc 0 1) (tests_closed p t k)
  have b := blank_feasible hp t k
  obtain ⟨y,⟨hy,g⟩,m⟩ := s.exists_isMaxOn ⟨_,probs_cube p _,probs_tests hp b⟩
    (objective_cont p).continuousOn
  refine ⟨toTable p y,tests_table hp hy g,le_antisymm (value_le_L hp (tests_table hp hy g)) ?_⟩
  rw [← objective_probs,probs_table hp hy]
  refine csSup_le ⟨_,_,b,rfl⟩ ?_
  rintro _ ⟨D,d,rfl⟩
  rw [← objective_probs]
  exact m ⟨probs_cube p D,probs_tests hp d⟩
end Critical
