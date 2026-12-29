module
public import Critical.Trim
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Function
namespace Critical
variable {r n k l t : ℕ} {p : Fin r → ℝ} {D : Fin r → Family (k+l)}

theorem trimmed_upper (hp : Parameters p) (hu : UnionBound (k+l-t) D) (hr : ∀ i, Right (D i))
    (hd : ∀ i, Downward (D i)) (ht : t ≤ k+l) (hl : r ≤ l) (b : Fin r) :
    ∏ i, μ (1-p i) (D i) ≤ L p t k + window (r-1) k (1-p b) := by
  let f := sections (k := k) p D
  obtain ⟨g,hg,u,e⟩ := exists_trim (r-1) (f b) (sections_mem hp D b)
  let y := update f b g
  have m (i) (A) : y i A ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i = b
    · subst i; simpa [y] using hg A
    simpa [y,h,f] using sections_mem hp D i A
  have hy : y ∈ Set.Icc 0 1 := ⟨fun i A => (m i A).1,fun i A => (m i A).2⟩
  have w := objective_le_L hp hy (trim_tests hp hu hr ht hl b e)
  let z := ∏ i ∈ univ.erase b, μ (1-p i) (D i)
  have z0 : 0 ≤ z := prod_nonneg fun i _ => (mass_mem (hp.omit i) _).1
  have z1 : z ≤ 1 := prod_le_one₀ (fun i _ => (mass_mem (hp.omit i) _).1)
    (fun i _ => (mass_mem (hp.omit i) _).2)
  have a : objective p y = avg (p b) g * z := by
    unfold objective
    rw [← mul_prod_erase _ _ (mem_univ b)]
    congr 1
    · simp [y]
    refine prod_congr rfl fun i hi => ?_
    rw [show y i = f i from update_of_ne (mem_erase.mp hi).1 _ _]
    exact sections_avg p D i
  rw [a] at w
  have loss := avg_loss (hp.omit b) (sections_mem hp D b) (sections_down hp hd b)
    (fun A => (hg A).1) (r-1) u
  rw [sections_avg] at loss
  have h := (mul_le_mul_of_nonneg_right loss z0).trans
    (mul_le_of_le_one_right (window_nonneg (hp.omit b) _ _) z1)
  rw [← mul_prod_erase _ _ (mem_univ b)]
  change μ (1-p b) (D b) * z ≤ _
  linarith

theorem reach_mass {U V : Fin r → Family n} (h : Reachable U V) (q : ℝ) (i) :
    μ q (V i) = μ q (U i) := by
  induction h with
  | refl => rfl
  | next _ _ ih => exact (shift_mass _ _ _ _).trans ih

theorem row_upper (hp : Parameters p) (t k : ℕ) (b : Fin r) :
    M p t ≤ L p t k + window (r-1) k (1-p b) := by
  apply ciSup_le
  intro n
  obtain ⟨U,h,e⟩ := Mn_realized hp t (n+t)
  let l := n+t+r
  have ht : t ≤ k+l := by unfold l; omega
  obtain ⟨V,hv,m⟩ := extend_cross h p (show n+t ≤ k+l by unfold l; omega)
  let E := fun i => down (dual (V i))
  obtain ⟨F,f,hr⟩ := shift_exists E
  have inv := f.invariants ((cross_iff ht V).mp hv).downward (fun i => down_closed _) (1 : ℝ)
  rw [← e]
  refine le_trans ?_ (trimmed_upper hp inv.1 hr inv.2.1 ht (by unfold l; omega) b)
  apply prod_le_prod₀ (fun i _ => (mass_mem (hp.valid i) _).1)
  intro i _
  rw [← m i,← mass_dual,reach_mass f]
  exact mass_mono (hp.omit i) (down_contains _)

theorem M_le_L_error (hp : Parameters p) (t k : ℕ) : M p t ≤ L p t k + error p k := by
  have : Nonempty (Fin r) := ⟨⟨0,by have := hp.rows; omega⟩⟩
  rw [add_comm,← sub_le_iff_le_add]
  apply le_ciInf
  intro i
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact row_upper hp t k i)
end Critical
