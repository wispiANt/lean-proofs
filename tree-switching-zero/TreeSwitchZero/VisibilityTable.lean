module

public import TreeSwitchZero.VisibilityAction

@[expose] public section


/-! Integer certificates for the local count. A certificate gives generators
bᵢ killed by the labels fᵢ and a reconstruction of a scalar matrix as a sum
of rows pᵢᵥ(A)bᵢ. Pairing with any eigenvector then eliminates all summands
except the ones indexed by its minimal polynomial. -/
namespace TreeSwitchZero.Visibility
open Polynomial Finset Matrix TreeSwitch TreePilot CensusCheck Module
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

structure Table (V I : Type) where
  f : I → List ℤ
  b : I → V → ℤ
  p : I → V → List ℤ
  k : ℤ

variable (N : V → Finset V) (t : Table V I)

def Valid : Prop :=
  (∀ i j, j ∈ N i ↔ i ∈ N j) ∧ t.k ≠ 0 ∧
  (∀ i j, act N (t.b i) 1 (t.f i) j = 0) ∧
  ∀ v j, (∑ i, act N (t.b i) 0 (t.p i v) j) = if j = v then t.k else 0

def Good (v : V) (i : I) : Prop :=
  (∀ j, t.f j = t.f i → j = i) ∧ (t.p i v).length ≤ (t.f i).length ∧
    ∃ c ∈ t.p i v, c ≠ 0

instance (v : V) : DecidablePred (Good t v) := by
  intro i
  unfold Good
  infer_instance

def labels := univ.image t.f
def shown (v : V) := (univ.filter (Good t v)).image t.f

def Counts : Prop :=
  ∀ v, 2 * (labels t).card ≤ Fintype.card V + (shown t v).card + 1 ∧
    (2 * (labels t).card = Fintype.card V + (shown t v).card + 1 →
    [-1] ∈ labels t ∧ [-1] ∉ shown t v)

open scoped Classical
variable {N t}


omit [DecidableEq I]
omit [Fintype V] in
theorem symm_of_valid (h : Valid N t) : (realAdj N).IsSymm := by
  ext i j
  simp [realAdj, adj, h.1 j i]

theorem reconstruct (h : Valid N t)
    (x : V → ℝ) (l : ℝ) (hx : realAdj N *ᵥ x = l • x) (v : V) :
    (t.k : ℝ) * x v =
      ∑ i, aeval l (hornerQ 0 (t.p i v)) * pair (t.b i) x := by
  simp_rw [← act_pair N _ _ _ (symm_of_valid h) x l hx]
  unfold pair dotProduct
  rw [sum_comm]
  simp_rw [← sum_mul, ← Int.cast_sum, h.2.2.2]
  simp [apply_ite]

theorem identify (h : Valid N t) (ir : ∀ i, Irreducible (monicPoly (t.f i)))
    (x : V → ℝ) (l : ℝ) (hx : realAdj N *ᵥ x = l • x)
    (i : I) (hi : pair (t.b i) x ≠ 0) :
    monicPoly (t.f i) = minpoly ℚ l := by
  have hz := act_pair N (t.b i) 1 (t.f i) (symm_of_valid h) x l hx
  have hz' : pair (act N (t.b i) 1 (t.f i)) x = 0 := by
    simp [pair, dotProduct, h.2.2.1]
  rw [hz', hornerQ_one] at hz
  exact minpoly.eq_of_irreducible_of_monic (ir i)
    ((mul_eq_zero.mp hz.symm).resolve_right hi) (monicPoly_spec _).1

theorem hit (h : Valid N t) (x : V → ℝ) (l : ℝ)
    (hx : realAdj N *ᵥ x = l • x) (hn : x ≠ 0) :
    ∃ i, pair (t.b i) x ≠ 0 := by
  by_contra! z
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  have hk : (t.k : ℝ) ≠ 0 := by exact_mod_cast h.2.1
  exact mul_ne_zero hk hv (by simpa [z] using reconstruct h x l hx v)

theorem covered (h : Valid N t) (ir : ∀ i, Irreducible (monicPoly (t.f i))) :
    blocks (realAdj N) ⊆ (labels t).image monicPoly := by
  intro f hf
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hf
  obtain ⟨x,hx,hn⟩ := (root_iff_vector _ (symm_of_valid h) l).mp (Multiset.mem_toFinset.mp hl)
  obtain ⟨i,hi⟩ := hit h x l hx hn
  exact mem_image.mpr ⟨t.f i,mem_image_of_mem _ (mem_univ i),identify h ir x l hx i hi⟩



theorem detected (h : Valid N t) (ir : ∀ i, Irreducible (monicPoly (t.f i)))
    {v : V} {i : I} (hg : Good t v i) (l : ℝ) (hl : minpoly ℚ l = monicPoly (t.f i))
    (x : V → ℝ) (hx : realAdj N *ᵥ x = l • x) (hn : x ≠ 0) :
    x v ≠ 0 := by
  have only (j) (hj : pair (t.b j) x ≠ 0) : j = i :=
    hg.1 j (monicPoly_injective ((identify h ir x l hx j hj).trans hl))
  obtain ⟨j,hj⟩ := hit h x l hx hn
  have hi : pair (t.b i) x ≠ 0 := only j hj ▸ hj
  have eq := reconstruct h x l hx v
  rw [sum_eq_single_of_mem i (mem_univ _)
    (fun a _ ha => mul_eq_zero_of_right _ (by_contra fun hh => ha (only a hh)))] at eq
  intro hz
  rw [hz,mul_zero] at eq
  exact mul_ne_zero (coord_eval_ne _ _ _ hl hg.2.2 hg.2.1) hi eq.symm

end TreeSwitchZero.Visibility
