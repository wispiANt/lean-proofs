module

public import NearHalf.Sampling
public import NearHalf.Models
public import NearHalf.Stability

@[expose] public section

/-! Chain comparison by permutation averaging and the second moment. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n k l r t : ℕ} {F G : Family n} {p : ℝ}

def density (F : Family n) (k : ℕ) := mean (level n k) (ind F)

theorem density_eq (F : Family n) (k : ℕ) :
    density F k = ((F.filter fun X => X.card = k).card : ℝ) / n.choose k := by
  have e : (level n k).filter (fun X => X ∈ F) = F.filter fun X => X.card = k := by
    ext; simp [and_comm]
  simp only [density,mean,ind,← sum_filter,e,card_level,sum_const,nsmul_eq_mul,mul_one]

theorem density_uniform (h : Uniform k F) : density F k = F.card / (n.choose k : ℝ) := by
  rw [density_eq,filter_true_of_mem h]

theorem density_nn (F : Family n) (k : ℕ) : 0 ≤ density F k := by
  rw [density_eq]; positivity

theorem density_le (F : Family n) (hk : k ≤ n) : density F k ≤ 1 := by
  unfold density
  rw [← mean_const (level_ne hk) 1]
  exact mean_mono fun _ _ => by unfold ind; split <;> norm_num

theorem ind_mono {X Y : PointSet n} (h : X ∈ F → Y ∈ G) : ind F X ≤ ind G Y := by
  unfold ind; split_ifs <;> first | norm_num1; done | tauto

theorem density_compare (hk : k ≤ l) (hl : l ≤ n)
    (h : ∀ X Y : PointSet n, X.card = k → Y.card = l → X ⊆ Y → X ∈ F → Y ∈ G) :
    density F k ≤ density G l := by
  obtain ⟨Y,hy⟩ := level_ne hl
  rw [mem_level] at hy
  obtain ⟨X,hs,hx⟩ := exists_subset_card_eq (show k ≤ Y.card by omega)
  have a := uniform_marginal X (ind F)
  have b := uniform_marginal Y (ind G)
  rw [hx] at a
  rw [hy] at b
  rw [density,density,← a,← b]
  exact mean_mono fun σ _ => ind_mono (h _ _ (by simpa using hx)
    (by simpa using hy) (map_subset_map.mpr hs))

theorem density_up (up : Up F) (hk : k ≤ l) (hl : l ≤ n) : density F k ≤ density F l :=
  density_compare hk hl fun _ _ _ _ s h => up h s

def closure (F : Family n) : Family n := univ.filter fun X => ∃ Y ∈ F, Y ⊆ X

@[simp] theorem in_closure {X : PointSet n} : X ∈ closure F ↔ ∃ Y ∈ F, Y ⊆ X := by
  simp [closure]

theorem closure_up (F : Family n) : Up (closure F) := by
  intro X Y hx s
  obtain ⟨Z,hz,sub⟩ := in_closure.mp hx
  exact in_closure.mpr ⟨Z,hz,sub.trans s⟩

theorem sub_closure (F : Family n) : F ⊆ closure F :=
  fun X hx => in_closure.mpr ⟨X,hx,Subset.rfl⟩

theorem closure_cross (h : Intersecting r t F) : Intersecting r t (closure F) := by
  intro X hx
  choose Y hy hs using fun i => in_closure.mp (hx i)
  apply (h Y hy).trans
  exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ z,
    fun i => hs i ((mem_filter.mp hz).2 i)⟩

theorem avg_const (p c : ℝ) (D : PointSet n) : avg p D (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul]
  have h := avg_one p D
  simp only [avg,mul_one] at h
  rw [h,one_mul]

theorem avg_add (p : ℝ) (D : PointSet n) (f g : PointSet n → ℝ) :
    avg p D (fun X => f X + g X) = avg p D f + avg p D g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_mono (hp : 0 < p) (hu : p ≤ 11/20) (D : PointSet n)
    {f g : PointSet n → ℝ} (h : ∀ X, f X ≤ g X) : avg p D f ≤ avg p D g := by
  have : 0 ≤ 1-p := by linarith
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) (by positivity)

theorem mass_density (F : Family n) (p : ℝ) :
    μ p F = avg p univ (fun X : PointSet n => density F X.card) := by
  let S := (univ : Finset (Equiv.Perm (Fin n)))
  have fixed (σ : Equiv.Perm (Fin n)) :
      avg p univ (fun X => ind F (renameSet σ X)) = μ p F := by
    rw [mass]
    unfold avg
    refine sum_bij (fun X _ => renameSet σ X) (fun _ _ => by simp)
      (fun _ _ _ _ h => map_injective σ.toEmbedding h) ?_ (fun X _ => by rw [card_rename])
    intro X _
    refine ⟨renameSet σ.symm X,by simp,?_⟩
    simp [renameSet,map_map,show σ.symm.toEmbedding.trans σ.toEmbedding =
      Function.Embedding.refl _ by ext; simp]
  calc
    _ = mean S (fun σ => avg p univ (fun X => ind F (renameSet σ X))) := by
      simp_rw [fixed]; exact (mean_const univ_nonempty _).symm
    _ = _ := by
      simp only [density,← uniform_marginal]
      unfold mean avg S
      rw [sum_comm]
      simp only [← mul_sum,← sum_div,← mul_div_assoc]

theorem avg_error {d η : ℝ} (hp : 0 < p) (hu : p ≤ 11/20)
    (hd : 0 < d) (hn : 0 < n) (big : 1 ≤ η*d^2*n) :
    avg p univ (fun X : PointSet n => (1/(d*n)^2)*(Z p X * Z p X)) ≤ η := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [scale]
  have var : avg p univ (fun X : PointSet n => Z p X * Z p X) = p*(1-p)*n := by
    cases n with
    | zero => omega
    | succ n => simpa using variance (n := n) p
  rw [var,one_div,inv_mul_le_iff₀ (by positivity)]
  have e : p*(1-p) ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right (e.trans big) np.le]

theorem chain_lower {d η : ℝ} (hp : 0 < p) (hu : p ≤ 11/20)
    (hd : 0 < d) (hn : 0 < n) (big : 1 ≤ η*d^2*n)
    (up : Up F) (hk : k ≤ n) (gap : k+d*n ≤ n*p) :
    density F k ≤ μ p F + η := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  apply le_trans _ (add_le_add le_rfl (avg_error hp hu hd hn big))
  rw [mass_density,← avg_add,← avg_const p (density F k) (univ : PointSet n)]
  apply avg_mono hp hu
  intro X
  by_cases h : k ≤ X.card
  · exact (density_up up h (card_finset_fin_le X)).trans
      (le_add_of_nonneg_right (by rw [← sq]; positivity))
  apply (density_le F hk).trans
  apply le_add_of_nonneg_of_le (density_nn _ _)
  rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one,← sq]
  have le : (X.card:ℝ) ≤ k := by exact_mod_cast (show X.card ≤ k by omega)
  have H : d*n ≤ -Z p X := by unfold Z; linarith
  nlinarith [show 0 < d*n by positivity]

theorem chain_upper {d η : ℝ} (hp : 0 < p) (hu : p ≤ 11/20)
    (hd : 0 < d) (hn : 0 < n) (big : 1 ≤ η*d^2*n)
    (up : Up F) (hk : k ≤ n) (gap : n*p+d*n ≤ k) :
    μ p F ≤ density F k + η := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  apply le_trans _ (add_le_add le_rfl (avg_error hp hu hd hn big))
  rw [mass_density,← avg_const p (density F k) (univ : PointSet n),← avg_add]
  apply avg_mono hp hu
  intro X
  by_cases h : X.card ≤ k
  · exact (density_up up h hk).trans
      (le_add_of_nonneg_right (by rw [← sq]; positivity))
  apply (density_le F (card_finset_fin_le X)).trans
  apply le_add_of_nonneg_of_le (density_nn _ _)
  rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one,← sq]
  have le : (k:ℝ) ≤ X.card := by exact_mod_cast (show k ≤ X.card by omega)
  have H : d*n ≤ Z p X := by unfold Z; linarith
  nlinarith [show 0 < d*n by positivity]
end NearHalf
