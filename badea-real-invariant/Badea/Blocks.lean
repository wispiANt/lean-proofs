module

public import Badea.Realize
public import Badea.Averaging

@[expose] public section
open IspMinimal Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace Badea

structure Block where
  K : Type
  [grp : NormedAddCommGroup K]
  [ip : InnerProductSpace ℂ K]
  [fin : FiniteDimensional ℂ K]
  g : Geometry K
  t : K →L[ℂ] K
  q : ℕ
  pos : 1 ≤ q
  cyclic : IsBlock t q
  small : ‖realize g t‖ < 1

attribute [instance] Block.grp Block.ip Block.fin

abbrev space (b : Block) := ↥b.g.embed.range

instance spaceFinite (b : Block) : FiniteDimensional ℝ (space b) :=
  (chart b.g).finiteDimensional

def op (b : Block) (p : ℂ[X]) : space b →L[ℝ] space b :=
  realize b.g (aeval b.t (X * p))

def tests (b : Block) : Set (space b →L[ℝ] space b) :=
  {D | ∃ A ∈ Alg2 b.t, ‖realize b.g A‖ ≤ 1 ∧ realize b.g A = D}

def rotation (b : Block) := realize b.g (Complex.I • 1)
def gen (b : Block) := realize b.g b.t
def imag (b : Block) := realize b.g (Complex.I • b.t)

theorem op_one (b : Block) : op b 1 = gen b := by simp [op,gen]

theorem op_i (b : Block) : op b (C Complex.I) = imag b := by
  unfold op imag
  rw [mul_comm, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]

def mono (a : ℝ) (n : ℕ) : ℂ[X] := C (a : ℂ) * X ^ (n-1)

theorem op_mono (b : Block) (a : ℝ) (n : ℕ) (hn : 0 < n) :
    op b (mono a n) = a • gen b ^ n := by
  unfold op mono gen
  rw [mul_comm X, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, map_mul, aeval_C,
    map_pow, aeval_X, ← Algebra.smul_def, Complex.coe_smul, map_smul, map_pow]

theorem rank_lower (b : Block) : b.q ≤ finrank ℝ (space b) := by
  rw [← (chart b.g).finrank_eq, ← b.cyclic.finrank_eq]
  have h := Module.finrank_mul_finrank ℝ ℂ b.K
  rw [Complex.finrank_real_complex] at h
  omega

private theorem zsmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(0 : E →L[ℝ] E)‖ < 1 := by simp

theorem exists_seed : Nonempty Block := by
  let g : Geometry ℂ := ⟨ℂ, LinearMap.id, Function.injective_id⟩
  refine ⟨⟨ℂ,g,0,1,le_rfl,?_,by rw [map_zero]; exact zsmall⟩⟩
  exact isBlock_of_cyclic (x0 := (1 : ℂ)) (by simp) (by simp)
    (fun x => ⟨C x, by rw [aeval_C, Algebra.algebraMap_eq_smul_one]; simp⟩)

/-- Finite nets in the one real operator space avoid simultaneous transfers
of an entire ball, at the cost of one further small error at the testing stage. -/
private theorem finite_net {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set (E →L[ℝ] E)) (hs : ∀ A ∈ S, ‖A‖ ≤ 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Set (E →L[ℝ] E), F ⊆ S ∧ F.Finite ∧ ∀ A ∈ S, ∃ B ∈ F, ‖B-A‖ ≤ ε := by
  let := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  have h : TotallyBounded S :=
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).totallyBounded.subset
      (fun A ha => by rw [Metric.mem_closedBall,dist_zero_right]; exact hs A ha)
  obtain ⟨F,hF,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded h ε he
  refine ⟨F,hF,hfin,?_⟩
  intro A ha
  obtain ⟨B,hB,hb⟩ := Set.mem_iUnion₂.mp (hcov ha)
  exact ⟨B,hB, by rw [← dist_eq_norm,dist_comm]; exact (Metric.mem_ball.mp hb).le⟩

theorem test_net (b : Block) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset ℂ[X], ∀ A ∈ tests b, ∃ p ∈ F, ‖op b (X*p)‖ ≤ 1 ∧ ‖op b (X*p) - A‖ ≤ ε := by
  classical
  obtain ⟨S,hS,hfin,h⟩ := finite_net (tests b) (by rintro D ⟨A,_,ha,rfl⟩; exact ha) ε he
  have hx (D : S) : ∃ p : ℂ[X], ‖op b (X*p)‖ ≤ 1 ∧ op b (X*p) = D.val := by
    obtain ⟨A,⟨p,rfl⟩,ha,heq⟩ := hS D.property
    refine ⟨p,?_⟩
    unfold op
    rw [← mul_assoc, ← pow_two]
    exact ⟨ha,heq⟩
  choose f hf using hx
  let := hfin.fintype
  refine ⟨Finset.univ.image f,?_⟩
  intro A ha
  obtain ⟨D,hD,hd⟩ := h A ha
  let x : S := ⟨D,hD⟩
  exact ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hf x).1,
    by rw [(hf x).2]; exact hd⟩

end Badea
