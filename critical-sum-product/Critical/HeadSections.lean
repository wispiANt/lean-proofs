module
public import Critical.HeadSize
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert Critical.Tree
namespace Critical.TwoRow
variable {r k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family (k+l)}
    {U : Family (k+l)} {α ε η : ℝ} {S : Finset (Fin r)}

def tails (D : Fin r → Family (k+l)) (A : Fin r → PointSet k) (m) := fiber (D m) (A m)
def splitHead (i j : Fin r) (A B : PointSet k) (m : Fin r) :=
  if m=i then A else if m=j then B else ∅

theorem tails_down (d : ∀ m, Downward (D m)) (A : Fin r → PointSet k) (m) :
    Downward (tails D A m) := by
  intro X h Y s
  unfold tails at *
  rw [mem_fiber] at h ⊢
  exact d _ _ h _ (union_subset_union (Subset.refl _) (map_subset_map.mpr s))

theorem tails_right (u : ∀ m, Right (D m)) (A : Fin r → PointSet k) (m) :
    Right (tails D A m) := by
  intro X h x hx y g hy
  unfold tails at *
  rw [mem_fiber] at h ⊢
  have e : glue (A m) (move x y X) = move (Fin.natAdd k x) (Fin.natAdd k y) (glue (A m) X) := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [move,sep]
    | right i => simp [move]
  change glue (A m) (move x y X) ∈ D m
  rw [e]
  exact u m _ h _ ((mem_right _ _ _).mpr hx) _ (by simp [g]) (fun f => hy ((mem_right _ _ _).mp f))

theorem tails_avoid (h : Avoid D) (A : Fin r → PointSet k)
    (w : univ.biUnion A = univ) : Avoid (tails D A) := by
  intro X hx e
  apply h (fun m => glue (A m) (X m)) (fun m => (mem_fiber _ _ _).mp (hx m))
  rw [glue_biUnion,w,e]
  ext y; induction y using Fin.addCases <;> simp

theorem lock_right (U : Family (k+l)) (a : Fin l) (A : PointSet k) :
    fiber (lock (Fin.natAdd k a) U) A = lock a (fiber U A) := by
  ext Y
  have e : insert (Fin.natAdd k a) (glue A Y) = glue A (insert a Y) := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [sep]
    | right i => simp
  simp [e]

theorem lock_down {n : ℕ} {V : Family n} (d : Downward V) (a : Fin n) :
    Downward (lock a V) := by
  intro X h Y s
  exact (mem_lock _ _).mpr (d _ ((mem_lock _ _).mp h) _ (insert_subset_insert a s))

theorem tail_allowance (hp : Parameters p) (u : ∀ m, Right (D m)) (d : ∀ m, Downward (D m))
    (e : (headSet p S ε D).card = k) (A : Fin r → PointSet k) (z : ∀ m ∈ S, A m = ∅)
    (a : Fin l) : 2*threshold ε*ε ≤ allowance p S (tails D A) a := by
  have y : Fin.natAdd k a ∉ headSet p S ε D := by
    rw [head_initial hp u,e]; simp
  have b : 2*threshold ε*ε < allowance p S D (Fin.natAdd k a) :=
    lt_of_not_ge fun g => y (mem_filter.mpr ⟨mem_univ _,g⟩)
  refine b.le.trans (sum_le_sum fun m hm => ?_)
  apply mul_le_mul_of_nonneg_left _ (hp.omit m).1.le
  unfold tails
  rw [z m hm,← lock_right]
  exact (fiber_bounds (hp.omit m) (lock_down (d m) _)).2

def emptyLoss (S : Finset (Fin r)) (X : Cells r k) := ∑ m ∈ S, (1-X m ∅)

theorem empty_loss (hp : Parameters p) (d : ∀ m, Downward (D m)) (S : Finset (Fin r)) :
    emptyLoss S (sections (k := k) p D) ≤ failures p S D :=
  sum_le_sum fun m _ => sub_le_sub_left (fiber_bounds (hp.omit m) (d m)).2 _

theorem head_gap (hr : 3 ≤ r) (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family (k+l)},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Avoid D → (∀ m, Right (D m)) → (∀ m, Downward (D m)) →
      failures p (One.rest i j) D ≤ √ε → (headSet p (One.rest i j) ε D).card = k →
      ∀ A : PointSet k, let X := sections (k := k) p D
      cost ε (X i A)/(2*gapFactor r α) ≤ 1-X i A-X j Aᶜ+η*emptyLoss (One.rest i j) X := by
  filter_upwards [tail_gap hr ha v] with ε g
  intro k l p i j D hp ne e x h u d f z A
  let Y := splitHead i j A Aᶜ
  have w : univ.biUnion Y = univ := by
    apply eq_univ_of_forall
    intro m
    by_cases a : m ∈ A
    · exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [Y,splitHead,a]⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [Y,splitHead,a,ne.symm]⟩
  have o (m) (hm : m ∈ One.rest i j) : Y m = ∅ := by
    simp [Y,splitHead,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1]
  have y : failures p (One.rest i j) (tails D Y) =
      emptyLoss (One.rest i j) (sections (k := k) p D) := by
    exact sum_congr rfl fun m hm => by rw [tails,o m hm]; rfl
  have q := g hp ne e x (tails_avoid h Y w) (tails_right u Y) (tails_down d Y)
    (y.le.trans ((empty_loss hp d _).trans f)) (tail_allowance hp u d z Y o)
  rw [y] at q
  simpa only [tails,Y,splitHead,ite_true,ite_eq_right ne.symm,sections,sectionProb] using q
end Critical.TwoRow
