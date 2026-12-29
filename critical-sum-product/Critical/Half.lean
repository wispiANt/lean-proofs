module
public import Critical.TwoSmall
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Real
namespace Critical.One
variable {r k : ℕ} {p : Fin r → ℝ} {q : ℝ}

theorem decreasing_mass {a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (l : a ≤ b) {D : Family k} (d : Downward D) : μ b D ≤ μ a D := by
  induction k with
  | zero =>
    have e (x : ℝ) : μ x D = ∑ _ ∈ D, (1:ℝ) := by
      refine sum_congr rfl fun A _ => ?_
      simp [show A = ∅ from Subsingleton.elim _ _]
    rw [e,e]
  | succ k ih =>
    rw [mass_sections,mass_sections]
    linarith only [mul_le_mul_of_nonneg_left (ih d.absent) (sub_nonneg.mpr hb.2.le),
      mul_le_mul_of_nonneg_left (ih d.present) hb.1.le,
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (mass_mono ha d.nested))]

theorem half_down (hq : q ∈ Set.Ioo (0:ℝ) 1) (h : 1/2 ≤ q) (k : ℕ) :
    ∃ D : Family k, Downward D ∧ |μ q D-1/2| ≤ q^k/2 := by
  classical
  let T := univ.filter fun D : Family k => Downward D ∧ μ q D ≤ 1/2
  have e : (∅ : Family k) ∈ T := by simp [T,Downward,μ]
  obtain ⟨D,d,u⟩ := exists_max_image T (μ q) ⟨_,e⟩
  obtain ⟨a,b⟩ := (mem_filter.mp d).2
  have ne : Dᶜ.Nonempty := by
    by_contra w
    have z : D = univ := by simpa using not_nonempty_iff_eq_empty.mp w
    rw [z,mass_univ] at b; norm_num at b
  obtain ⟨X,x,m⟩ := exists_min_image Dᶜ card ne
  have nx := mem_compl.mp x
  have c : Downward (insert X D) := by
    intro A hA B hB
    rcases mem_insert.mp hA with rfl|v
    · by_cases f : B ∈ D
      · exact mem_insert_of_mem f
      exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le hB (m B (mem_compl.mpr f))))
    exact mem_insert_of_mem (a _ v _ hB)
  have w : μ q (insert X D) = wt k q X.card + μ q D := by rw [μ,sum_insert nx]; rfl
  have g : 1/2 < μ q (insert X D) := by
    by_contra! z
    have y := u _ (show insert X D ∈ T from mem_filter.mpr ⟨mem_univ _,c,z⟩)
    linarith [wt_pos hq k X.card]
  have l : wt k q X.card ≤ q^k := by
    unfold wt
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hq.2.le) (by linarith : 1-q ≤ q) _) (pow_nonneg hq.1.le _)) ?_
    rw [← pow_add,Nat.add_sub_of_le (card_finset_fin_le X)]
  by_cases z : 1/2 - μ q D ≤ q^k/2
  · exact ⟨D,a,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨_,c,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def partner (D : Family k) := dual Dᶜ

theorem partner_mass (q : ℝ) (D : Family k) : μ q (partner D) = 1-μ (1-q) D := by
  have g : μ (1-q) D + μ (1-q) Dᶜ = 1 := by
    rw [μ,μ,sum_add_sum_compl]; exact mass_univ _ _
  rw [partner,← mass_dual,dual_dual]
  linarith

def paired (i j : Fin r) (D : Family k) (a : Fin r) : Family k :=
  if a = i then D else if a = j then partner D else {∅}

theorem paired_cross {i j : Fin r} (e : i ≠ j) {D : Family k} (h : Downward D) :
    Cross 1 (fun a => dual (paired i j D a)) := by
  intro X hx
  have u : (X i)ᶜ ∈ D := by simpa [paired] using hx i
  have v : X j ∉ D := by simpa [paired,e.symm,partner] using hx j
  by_contra! w
  apply v
  apply h _ u
  intro a ha
  rw [mem_compl]
  intro b
  have m : ∀ z, a ∈ X z := by
    intro z
    by_cases f : z = i
    · exact f.symm ▸ b
    by_cases g : z = j
    · exact g.symm ▸ ha
    have y : (X z)ᶜ = ∅ := by simpa only [paired,ite_eq_right f,ite_eq_right g,mem_dual,mem_singleton] using (hx z)
    by_contra l
    exact notMem_empty a (y ▸ mem_compl.mpr l)
  exact w.not_ge (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,m⟩⟩)

theorem paired_value {i j : Fin r} (e : i ≠ j) (p : Fin r → ℝ) (D : Family k) :
    score p (fun a => dual (paired i j D a)) =
      μ (1-p i) D * (1-μ (p j) D) * (∏ a ∈ rest i j, p a)^k := by
  unfold score
  simp only [← mass_dual (p _),dual_dual]
  rw [← rest_prod e]
  have g : ∏ a ∈ rest i j, μ (1-p a) (paired i j D a) = (∏ a ∈ rest i j, p a)^k := by
    rw [← prod_pow]
    apply prod_congr rfl
    intro a ha
    simp [paired,(mem_erase.mp ha).1,(mem_erase.mp (mem_erase.mp ha).2).1,μ]
  rw [g]
  simp [paired,e.symm,partner_mass,mul_assoc,mass_dual]
end Critical.One
