module

public import FixedProof.Ma.Stage
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 5: counting the exchanges in both directions, (5.5). -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- good pivots without `z` -/
noncomputable def Gout (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) : Family n := (Gs p e D).filter (z ∉ ·)
/-- good pivots with `z` -/
noncomputable def Gin (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) : Family n := (Gs p e D).filter (z ∈ ·)

theorem mem_Gout {e z : Fin n} {D : Family n} {F : PointSet n} : F ∈ Gout p e D z ↔ F ∈ Gs p e D ∧ z ∉ F := by simp [Gout]
theorem mem_Gin {e z : Fin n} {D : Family n} {F : PointSet n} : F ∈ Gin p e D z ↔ F ∈ Gs p e D ∧ z ∈ F := by simp [Gin]

namespace Stage
variable {e : Fin n} {D : Family n}

/-- successful exchanges, counted from both sides -/
theorem swap (z : Fin n) (hz : z ∈ Tp p e) (φ : PointSet n → PointSet n → ℝ) :
    ∑ F ∈ Gout p e D z, ∑ x ∈ (F ∩ seg n p).filter (fun x => insert z (F.erase x) ∈ Gs p e D), φ F (insert z (F.erase x)) =
    ∑ W ∈ Gin p e D z, ∑ y ∈ (seg n p \ W).filter (fun y => insert y (W.erase z) ∈ Gs p e D), φ (insert y (W.erase z)) W := by
  rw [sum_sigma', sum_sigma']
  have key1 : ∀ (F : PointSet n) (x : Fin n), x ∈ F → z ∉ F → insert x ((insert z (F.erase x)).erase z) = F := fun F x hx hzF => by
    rw [erase_insert fun h => hzF (mem_of_mem_erase h), insert_erase hx]
  have key2 : ∀ (W : PointSet n) (y : Fin n), y ∉ W → z ∈ W → insert z ((insert y (W.erase z)).erase y) = W := fun W y hy hzW => by
    rw [erase_insert fun h => hy (mem_of_mem_erase h), insert_erase hzW]
  have nz : ∀ x ∈ seg n p, x ≠ z := fun x hx h => disjoint_left.mp PT hx (h ▸ hz)
  refine sum_bij' (fun a _ => (⟨insert z (a.1.erase a.2), a.2⟩ : Σ _ : PointSet n, Fin n))
    (fun a _ => (⟨insert a.2 (a.1.erase z), a.2⟩ : Σ _ : PointSet n, Fin n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F, x⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.mp h
    obtain ⟨h3, h4⟩ := mem_Gout.mp h1
    obtain ⟨h5, h6⟩ := mem_filter.mp h2
    obtain ⟨h7, h8⟩ := mem_inter.mp h5
    refine mem_sigma.mpr ⟨mem_Gin.mpr ⟨h6, mem_insert_self _ _⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨h8, ?_⟩, ?_⟩⟩
    · change x ∉ insert z (F.erase x)
      rw [mem_insert]; rintro (h | h)
      · exact nz x h8 h
      · exact notMem_erase _ _ h
    · change insert x ((insert z (F.erase x)).erase z) ∈ _
      rw [key1 F x h7 h4]; exact h3
  · rintro ⟨W, y⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.mp h
    obtain ⟨h3, h4⟩ := mem_Gin.mp h1
    obtain ⟨h5, h6⟩ := mem_filter.mp h2
    obtain ⟨h7, h8⟩ := mem_sdiff.mp h5
    refine mem_sigma.mpr ⟨mem_Gout.mpr ⟨h6, ?_⟩, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_insert_self _ _, h7⟩, ?_⟩⟩
    · exact (trace_out h7 hz h4).2
    · change insert z ((insert y (W.erase z)).erase y) ∈ _
      rw [key2 W y h8 h4]; exact h3
  · rintro ⟨F, x⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.mp h
    have h4 := (mem_Gout.mp h1).2
    have h7 := (mem_inter.mp (mem_filter.mp h2).1).1
    exact Sigma.ext (key1 F x h7 h4) HEq.rfl
  · rintro ⟨W, y⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.mp h
    have h4 := (mem_Gin.mp h1).2
    have h8 := (mem_sdiff.mp (mem_filter.mp h2).1).2
    exact Sigma.ext (key2 W y h8 h4) HEq.rfl
  · rintro ⟨F, x⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.mp h
    have h4 := (mem_Gout.mp h1).2
    have h7 := (mem_inter.mp (mem_filter.mp h2).1).1
    change φ F _ = φ (insert x ((insert z (F.erase x)).erase z)) _
    rw [key1 F x h7 h4]

theorem el_add (z : Fin n) (F : PointSet n) :
    (((F ∩ seg n p).filter fun x => insert z (F.erase x) ∈ Gs p e D).card : ℝ) = (F ∩ seg n p).card - el p e D z F := by
  have := card_filter_add_card_filter_not (s := F ∩ seg n p) (fun x => insert z (F.erase x) ∈ Gs p e D)
  rw [el, ← this]; push_cast; ring

theorem mu_add (z : Fin n) (W : PointSet n) :
    (((seg n p \ W).filter fun y => insert y (W.erase z) ∈ Gs p e D).card : ℝ) = (seg n p \ W).card - mu p e D z W := by
  have := card_filter_add_card_filter_not (s := seg n p \ W) (fun y => insert y (W.erase z) ∈ Gs p e D)
  rw [mu, ← this]; push_cast; ring

theorem tr_le (S : Stage r t m p s e D) (F : PointSet n) : tr p e F ≤ r - 1 := by
  rw [← S.card_Tp]; exact card_le_card inter_subset_right

theorem gs_P (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ Gs p e D) : ((F ∩ seg n p).card : ℝ) = s - tr p e F := by
  rw [← S.piv_card (gs_piv hF)]; push_cast; ring

theorem gs_out (S : Stage r t m p s e D) {W : PointSet n} (hW : W ∈ Gs p e D) : ((seg n p \ W).card : ℝ) = p - s + tr p e W := by
  have h1 := card_sdiff_add_card_inter (seg n p) W
  have h2 := S.piv_card (gs_piv hW)
  rw [inter_comm, S.card_P] at h1
  have h1' : ((seg n p \ W).card : ℝ) + (W ∩ seg n p).card = p := by exact_mod_cast h1
  have h2' : ((W ∩ seg n p).card : ℝ) + tr p e W = s := by exact_mod_cast h2
  linarith

/-- **(5.5)** for one `z`, with weights that depend on the number of points in `T'` -/
theorem swap_wt (S : Stage r t m p s e D) (z : Fin n) (hz : z ∈ Tp p e) (f : ℕ → ℝ) :
    ∑ F ∈ Gout p e D z, f (tr p e F) * (s - tr p e F - el p e D z F) =
    ∑ W ∈ Gin p e D z, f (tr p e W - 1) * (p - s + tr p e W - mu p e D z W) := by
  have h := swap (D := D) z hz fun F _ => f (tr p e F)
  have e1 : ∀ F ∈ Gout p e D z, f (tr p e F) * (s - tr p e F - el p e D z F) =
      ∑ x ∈ (F ∩ seg n p).filter (fun x => insert z (F.erase x) ∈ Gs p e D), f (tr p e F) := fun F hF => by
    rw [sum_const, nsmul_eq_mul, el_add, S.gs_P (mem_Gout.mp hF).1]; ring
  rw [sum_congr rfl e1, h]
  refine sum_congr rfl fun W hW => ?_
  obtain ⟨h1, h2⟩ := mem_Gin.mp hW
  rw [← S.gs_out h1, ← mu_add, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  have h3 := (trace_out (mem_sdiff.mp (mem_filter.mp hy).1).1 hz h2).1
  rw [← h3, Nat.add_sub_cancel]

/-- summing over `z ∈ T'` -/
theorem sum_out (S : Stage r t m p s e D) (f : PointSet n → ℝ) :
    ∑ z ∈ Tp p e, ∑ F ∈ Gout p e D z, f F = ∑ F ∈ Gs p e D, ((r - 1 : ℕ) - (tr p e F : ℝ)) * f F := by
  simp only [Gout, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have h1 := card_sdiff_add_card_inter (Tp p e) F
  rw [inter_comm, S.card_Tp] at h1
  have h2 : (Tp p e).filter (fun z => z ∉ F) = Tp p e \ F := by ext x; simp
  rw [h2, ← h1, tr]; push_cast; ring

theorem sum_in (f : PointSet n → ℝ) :
    ∑ z ∈ Tp p e, ∑ F ∈ Gin p e D z, f F = ∑ F ∈ Gs p e D, (tr p e F : ℝ) * f F := by
  simp only [Gin, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext x; simp [and_comm]

/-- **(5.5)** summed over `z` -/
theorem total (S : Stage r t m p s e D) (f : ℕ → ℝ) :
    ∑ F ∈ Gs p e D, (((r - 1 : ℕ) - (tr p e F : ℝ)) * (f (tr p e F) * (s - tr p e F)) -
      tr p e F * (f (tr p e F - 1) * (p - s + tr p e F))) =
    ∑ z ∈ Tp p e, (∑ F ∈ Gout p e D z, f (tr p e F) * el p e D z F - ∑ W ∈ Gin p e D z, f (tr p e W - 1) * mu p e D z W) := by
  rw [sum_sub_distrib, ← S.sum_out (fun F => f (tr p e F) * (s - tr p e F)), ← sum_in (fun F => f (tr p e F - 1) * (p - s + tr p e F)),
    ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have h := S.swap_wt z hz f
  simp only [mul_sub, sum_sub_distrib] at h ⊢
  linarith

end Stage
end Ma
