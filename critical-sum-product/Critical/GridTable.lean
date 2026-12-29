module
public import Critical.Grid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {N : ℕ}

def Grid (p : Fin r → ℝ) (N : ℕ) (X : Cells r k) := ∀ i A, X i A ∈ grid (p i) N
def E (p : Fin r → ℝ) (N : ℕ) := ∑ i, mesh (p i) N
def loss (p : Fin r → ℝ) (X Y : Cells r k) := ∑ i, (avg (p i) (X i)-avg (p i) (Y i))

theorem grid_finite (p : Fin r → ℝ) (N k : ℕ) : {X : Cells r k | Grid p N X}.Finite :=
  Set.Finite.pi' fun i => Set.Finite.pi' fun _ => (grid (p i) N).finite_toSet

theorem Grid.cube (h : Grid p N X) : X ∈ Set.Icc 0 1 :=
  ⟨fun i A => (grid_mem _ _ (h i A)).1,fun i A => (grid_mem _ _ (h i A)).2⟩

theorem Grid.entry (hp : Parameters p) (h : Grid p N X) (i A) :
    toTable p X i A = .neg ∨ ∃ j : ℤ, -((N:ℤ)^2) ≤ j ∧ j ≤ (N:ℤ)^2 ∧
      toTable p X i A = .real ((j:ℝ)/N) := by
  rcases mem_insert.mp (h i A) with e|e
  · left; simp [toTable,encode,e]
  obtain ⟨j,b,v⟩ := mem_image.mp e
  refine Or.inr ⟨j,(mem_Icc.mp b).1,(mem_Icc.mp b).2,?_⟩
  unfold toTable
  rw [← v,normalMass,encode_real (Phi_mem _),Function.leftInverse_invFun Phi_strict.injective _,
    mul_div_cancel₀ _ (sigma_pos (hp.valid i)).ne']

theorem rounded_grid (hp : Parameters p) (hn : 0 < N) (hx : X ∈ Set.Icc 0 1)
    (u : tests p t X) :
    ∃ Y, Grid p N Y ∧ tests p t Y ∧ Y ≤ X ∧ loss p X Y ≤ E p N ∧ (Ordered X → Ordered Y) := by
  have a (i A) : ∃ y ∈ grid (p i) N, y ≤ X i A ∧
      ∀ z ∈ grid (p i) N, z ≤ X i A → z ≤ y := by
    obtain ⟨y,b,d,_⟩ := grid_close (hp.valid i) hn (show X i A ∈ Set.Icc (0:ℝ) 1 from
      ⟨hx.1 i A,hx.2 i A⟩)
    obtain ⟨z,g,m⟩ := exists_max_image ((grid (p i) N).filter fun z => z ≤ X i A) id
      ⟨y,mem_filter.mpr ⟨b,d⟩⟩
    exact ⟨z,(mem_filter.mp g).1,(mem_filter.mp g).2,fun w v e => m w (mem_filter.mpr ⟨v,e⟩)⟩
  choose Y g l m using a
  refine ⟨Y,g,fun A b c d => u A b c (fun i => (d i).trans_le (l i _)),l,?_,?_⟩
  · refine sum_le_sum fun i _ => ?_
    have w : ∑ A : PointSet k, atomMass (1-p i) A = 1 := mass_univ _ _
    unfold avg
    rw [← sum_sub_distrib,← show (∑ A : PointSet k, atomMass (1-p i) A)*mesh (p i) N = mesh (p i) N by rw [w,one_mul],sum_mul]
    refine sum_le_sum fun A _ => ?_
    obtain ⟨z,b,d,e⟩ := grid_close (hp.valid i) hn (show X i A ∈ Set.Icc (0:ℝ) 1 from
      ⟨hx.1 i A,hx.2 i A⟩)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [m i A z b d]) (wt_pos (hp.omit i) _ _).le
  have v (i A B) (e : X i A ≤ X i B) := m i B _ (g i A) ((l i A).trans e)
  exact fun o => ⟨fun i _ _ b => v i _ _ (o.1 i b),
    fun i A x h z b d => v i _ _ (o.2 i A x h z b d)⟩

theorem avg_mem {a : ℝ} (ha : 1-a ∈ Set.Ioo (0:ℝ) 1) {f : PointSet k → ℝ}
    (h : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) : avg a f ∈ Set.Icc (0:ℝ) 1 := by
  have w : ∑ A : PointSet k, atomMass (1-a) A = 1 := mass_univ _ _
  exact ⟨sum_nonneg fun A _ => mul_nonneg (wt_pos ha _ _).le (h A).1,
    le_trans (sum_le_sum fun A _ => mul_le_of_le_one_right (wt_pos ha _ _).le (h A).2) w.le⟩

theorem objective_loss (hp : Parameters p) {Y : Cells r k} (hx : X ∈ Set.Icc 0 1)
    (hy : Y ∈ Set.Icc 0 1) (l : Y ≤ X) : objective p X - objective p Y ≤ loss p X Y :=
  prod_loss (fun i => (avg_mem (hp.omit i) (f := Y i) fun A => ⟨hy.1 i A,hy.2 i A⟩).1)
    (fun i => sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (l i A) (wt_pos (hp.omit i) _ _).le)
    (fun i => (avg_mem (hp.omit i) (f := X i) fun A => ⟨hx.1 i A,hx.2 i A⟩).2) univ

def gridValues (p : Fin r → ℝ) (N : ℕ) (h : Cells r k → Prop) :=
  insert (0:ℝ) (objective p '' {X | Grid p N X ∧ h X})

def best (p : Fin r → ℝ) (N : ℕ) (h : Cells r k → Prop) := sSup (gridValues p N h)

theorem best_spec (p : Fin r → ℝ) (N : ℕ) (h : Cells r k → Prop) :
    IsGreatest (gridValues p N h) (best p N h) := by
  have a : {X | Grid p N X ∧ h X}.Finite :=
    (grid_finite p N k).subset fun _ e => e.1
  exact ((a.image (objective p)).insert 0).isCompact.isGreatest_sSup ⟨0,Set.mem_insert _ _⟩

theorem best_bound (p : Fin r → ℝ) {h : Cells r k → Prop} (g : Grid p N X) (a : h X) :
    objective p X ≤ best p N h := (best_spec p N h).2 (Set.mem_insert_of_mem _ ⟨X,⟨g,a⟩,rfl⟩)

def gridL (p : Fin r → ℝ) (t k N : ℕ) := best p N (tests (k := k) p t)

theorem grid_error (hp : Parameters p) (t k : ℕ) (hn : 0 < N) :
    L p t k - gridL p t k N ∈ Set.Icc 0 (E p N) := by
  obtain ⟨C,f,e⟩ := L_realized hp t k
  rw [← objective_probs] at e
  obtain ⟨Y,g,u,l,d,_⟩ := rounded_grid hp hn (probs_cube p C) (probs_tests hp f)
  have b : objective p Y ≤ gridL p t k N := best_bound p g u
  refine ⟨sub_nonneg.mpr ?_,by linarith [(objective_loss hp (probs_cube p C) g.cube l).trans d]⟩
  rcases (best_spec p N (tests (k := k) p t)).1 with a|⟨X,⟨v,w⟩,a⟩
  · unfold gridL
    rw [a,← e]
    exact prod_nonneg fun i _ => (avg_mem (hp.omit i) (f := probs p C i)
      fun A => ⟨(probs_cube p C).1 i A,(probs_cube p C).2 i A⟩).1
  exact a.ge.trans (objective_le_L hp v.cube w)
end Critical.Cert
