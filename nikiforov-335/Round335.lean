module

public import Build335
public import Center335
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

@[expose] public section

/-! An order-uniform comparison tree. The only perturbation input is Tau Ceti's
entrywise bound for the ordered eigenvalues of Hermitian matrices. -/
noncomputable section
open Matrix Polynomial Classical
namespace Trees335.Round
variable {h s : ℕ}

theorem diag_order (d : Fin h → ℝ) (hd : Antitone d) (H : (diagonal d).IsHermitian)
    (i : Fin (Fintype.card (Fin h))) :
    H.eigenvalues₀ i = d (Fin.cast (Fintype.card_fin h) i) := by
  have ord : (diagonal d).charpoly.roots.sort (· ≥ ·) = List.ofFn d := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp only [roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hd.sortedGE_ofFn
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have e : List.ofFn H.eigenvalues₀ = List.ofFn d := by
    rw [← H.sort_roots_charpoly_eq_eigenvalues₀, ← ord]
    simp
  have u := congrArg (fun l => l[i.val]?) e
  have lt : i.val < h := by simpa using i.isLt
  simpa [List.getElem?_eq_getElem, i.isLt, lt, Fin.cast] using u

theorem rounded_spectrum {A : Matrix (Fin h) (Fin h) ℝ} (ha : A.IsHermitian)
    (P : List ℝ) (hp : P.Pairwise (· ≥ ·))
    (roots : (P : Multiset ℝ) = (A.charpoly.roots.filter (0 < ·)).map Real.sqrt)
    (d : Fin h → ℝ) (hd : Antitone d) (ε : ℝ) (large : ∀ i, h*ε < d i)
    (near : ∀ i j, ‖A i j - diagonal d i j‖ ≤ ε) :
    P.length = h ∧ ∀ i : Fin h, |P[i.val]?.getD 0 ^ 2 - d i| ≤ h*ε := by
  have H : (diagonal d).IsHermitian := by simp [Matrix.IsHermitian]
  have dif (i : Fin (Fintype.card (Fin h))) :
      |ha.eigenvalues₀ i - d (Fin.cast (Fintype.card_fin h) i)| ≤ h*ε := by
    rw [← diag_order d hd H]
    simpa using ha.abs_eigenvalues₀_sub_le_of_entry_le H near i
  have pos (i) : 0 < ha.eigenvalues₀ i := by
    have e := (abs_le.mp (dif i)).1
    linarith [large (Fin.cast (Fintype.card_fin h) i)]
  have eq : P = List.ofFn (fun i => Real.sqrt (ha.eigenvalues₀ i)) := by
    have es : ((P : Multiset ℝ).sort (· ≥ ·)) = P := by
      rw [Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simpa using hp
    rw [← es, roots, ha.roots_charpoly_eq_eigenvalues₀]
    rw [Multiset.filter_eq_self.mpr (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      simpa using pos i)]
    simp only [Multiset.map_coe, List.map_ofFn, Fin.univ_val_map, Multiset.coe_sort, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (Real.sqrt_monotone.comp_antitone ha.eigenvalues₀_antitone).sortedGE_ofFn
  rw [eq]
  refine ⟨by simp, fun i => ?_⟩
  have hi : i.val < Fintype.card (Fin h) := by simp
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, Option.getD_some,
    Real.sq_sqrt (pos _).le]
  exact dif ⟨i.val,hi⟩


/-- Round all high squared target values down, compensating at the last hub. -/
def degrees (s m : ℕ) (a : ℝ) (i : Fin (s+1)) : ℕ :=
  if i.val < s then ⌊a⌋₊ else m - s*⌊a⌋₊

def target (s : ℕ) (a b : ℝ) (i : Fin (s+1)) : ℝ :=
  if i.val < s then a else b

theorem degrees_bounds {m : ℕ} {a b : ℝ} (mass : s*a + b = m)
    (ab : b ≤ a) (large : ((s:ℝ)+1)^2 < b) :
    (∀ i, 1 ≤ degrees s m a i) ∧ (∑ i, degrees s m a i) = m ∧
    ∀ i, |(degrees s m a i : ℝ) - target s a b i| ≤ (s:ℝ)+1 := by
  have big : 1 ≤ b := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have apos : 0 ≤ a := by linarith
  have lo := Nat.floor_le apos
  have hi := Nat.lt_floor_add_one a
  have e := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) s)
  have f := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) s)
  have sub : s*⌊a⌋₊ + 1 ≤ m := by
    exact_mod_cast (show (s:ℝ)*⌊a⌋₊ + 1 ≤ m by linarith)
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold degrees
    split
    · apply Nat.le_floor
      simp; linarith
    · omega
  · rw [Fin.sum_univ_castSucc]
    simp [degrees, Nat.add_sub_of_le (show s*⌊a⌋₊ ≤ m by omega)]
  · intro i
    unfold degrees target
    split
    · rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]
    · rw [Nat.cast_sub (by omega), Nat.cast_mul, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

theorem scaled_error {x u v K : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hle : x ≤ v^2) (bound : |u^2 - v^2| ≤ K) :
    x * (u-v)^2 ≤ K^2 := by
  calc
    _ ≤ (u+v)^2 * (u-v)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = |u^2-v^2|^2 := by rw [sq_abs]; ring
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) bound _

theorem list_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ab : v^2 ≤ u^2)
    (P : List ℝ) (hp : ∀ x ∈ P, 0 < x) (len : P.length = s+1)
    (dif : ∀ i : Fin (s+1), |P[i.val]?.getD 0 ^ 2 - target s (u^2) (v^2) i| ≤ ((s:ℝ)+1)^2) :
    v^2 * sqLoss P s u v ≤ ((s:ℝ)+1)^5 := by
  have nn (i : Fin (s+1)) : 0 ≤ P[i.val]?.getD 0 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (hp _ (List.getElem_mem _)).le
  have high (i : Fin s) :
      v^2 * (P[i.val]?.getD 0 - u)^2 ≤ (((s:ℝ)+1)^2)^2 := by
    apply scaled_error (nn i.castSucc) hu ab
    simpa [target] using dif i.castSucc
  have low : v^2 * (P[s]?.getD 0 - v)^2 ≤ (((s:ℝ)+1)^2)^2 := by
    apply scaled_error (nn (Fin.last s)) hv le_rfl
    simpa [target] using dif (Fin.last s)
  rw [sqLoss_of_length _ _ _ _ len.le, mul_add, Finset.mul_sum]
  apply le_trans (add_le_add (Finset.sum_le_sum (fun i _ => high i)) low)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem competitor {m : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (mass : s*u^2 + v^2 = m) (ab : v^2 ≤ u^2) (large : ((s:ℝ)+1)^2 < v^2) :
    let d := degrees s m (u^2)
    Nat.card (Center.Node d) = m+1 ∧
    v^2 * sqLoss (positives (Center.graph d)) s u v ≤ ((s:ℝ)+1)^5 := by
  intro d
  obtain ⟨hd,sum,near⟩ := degrees_bounds mass ab large
  refine ⟨(Center.size d hd).trans (congrArg (· + 1) sum), ?_⟩
  let P := positives (Center.graph d)
  let A := Center.block d * (Center.block d)ᵀ
  have H : A.IsHermitian := by simpa [A] using isHermitian_mul_conjTranspose_self (Center.block d)
  have roots : (P : Multiset ℝ) = (A.charpoly.roots.filter (0 < ·)).map Real.sqrt := by
    unfold P positives A
    rw [Multiset.sort_eq, Center.adj_eq, dilation_positive, positive_rectangular (Center.block d)]
  have ord : Antitone (target s (u^2) (v^2)) := by
    intro i j ij
    unfold target
    split_ifs <;> first | exact le_rfl | exact ab | omega
  have bound (i : Fin (s+1)) :
      ↑(s+1 : ℕ)*((s:ℝ)+1) < target s (u^2) (v^2) i := by
    rw [Nat.cast_add, Nat.cast_one, ← sq]
    unfold target
    split <;> linarith
  have err (i j : Fin (s+1)) :
      ‖A i j - diagonal (target s (u^2) (v^2)) i j‖ ≤ (s:ℝ)+1 := by
    unfold A
    rw [Center.gram d hd]
    by_cases eq : i = j
    · subst j
      simpa only [ite_true, diagonal_apply_eq, Real.norm_eq_abs] using near i
    · simp [eq]
  obtain ⟨len,dif⟩ := rounded_spectrum H P (Multiset.pairwise_sort _ _) roots _ ord _ bound err
  apply list_bound hu hv ab P _ len
  · simpa [sq] using dif
  · intro x hx
    exact (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)).2

end Trees335.Round
