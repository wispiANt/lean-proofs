module

public import FixedProof.Exchange.PrefixCondition
public import FixedProof.Exchange.R18

@[expose] public section

/-! The rectangular maximal inequality for the two independent orders. -/

open Finset MulOpposite
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

abbrev SideGroup (M : ℕ) := (Equiv.Perm (Fin M))ᵐᵒᵖ

noncomputable instance sideGroupFintype (M : ℕ) : Fintype (SideGroup M) :=
  Fintype.ofEquiv (Equiv.Perm (Fin M)) MulOpposite.opEquiv

def sidePrefix (M : ℕ) (a : ℤ) : Subgroup (SideGroup M) where
  carrier := {g | ∀ x ∈ orderPrefix (1 : Equiv.Perm (Fin M)) a, g.unop x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x hx
    change h.unop (g.unop x) = x
    rw [hg x hx, hh x hx]
  inv_mem' := by
    intro g hg x hx
    apply g.unop.injective
    change g.unop (g.unop.symm x) = g.unop x
    rw [g.unop.apply_symm_apply, hg x hx]

theorem sidePrefix_anti {M : ℕ} {a b : ℤ} (ha : a ≤ b) :
    sidePrefix M b ≤ sidePrefix M a :=
  fun _ hg x hx => hg x (orderPrefix_mono _ ha hx)

private def prefixEquiv (m N : ℕ) (a b : ℤ) :
    (prefixH m N a b) ≃ (sidePrefix m a × sidePrefix N b) where
  toFun s :=
    (⟨op s.val.unop.1, fun _ hx => s.property.1 _ (by simpa using hx)⟩,
     ⟨op s.val.unop.2, fun _ hx => s.property.2 _ (by simpa using hx)⟩)
  invFun s :=
    ⟨op (s.1.val.unop, s.2.val.unop),
      ⟨fun _ hx => s.1.property _ (by simpa using hx),
       fun _ hx => s.2.property _ (by simpa using hx)⟩⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

theorem ce_prefix_rectangle {m N : ℕ} (a b : ℤ) (F : Orders m N → ℝ) (w : Orders m N) :
    ce (prefixH m N a b) F w =
      rectangle (sidePrefix m a) (sidePrefix N b) (fun u v => F (u, v)) w.1 w.2 := by
  rw [ce, rectangle]
  trans 𝔼 s : (sidePrefix m a × sidePrefix N b), F ((s.1.val • w.1), (s.2.val • w.2))
  · exact Fintype.expect_equiv (prefixEquiv m N a b) _ _ fun _ => rfl
  · rw [← univ_product_univ, expect_product]

/-- Bound an arbitrary collection of prefix projections by the maximum on
the two independent prefix chains. -/
theorem prefix_rect_max {m N : ℕ} {I : Type*} (J : Finset I) (u v : I → ℤ)
    (a b : ℕ) (g : Orders m N → ℝ) (f : I → Orders m N → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (bounds : ∀ i ∈ J, 0 ≤ u i ∧ u i ≤ a ∧ 0 ≤ v i ∧ v i ≤ b)
    (hf : ∀ i ∈ J, ∀ w, |f i w| ≤ C * |ce (prefixH m N (u i) (v i)) g w|) :
    EE (fun w => ((insert 0 (J.image fun i => |f i w|)).sup' (by simp) id) ^ 2) ≤
      16 * C ^ 2 * EE (fun w => g w ^ 2) := by
  let G := fun x y => g (x, y)
  let A := fun i : ℕ => sidePrefix m (i : ℤ)
  let B := fun i : ℕ => sidePrefix N (i : ℤ)
  let M := fun w : Orders m N => runningMax (fun i =>
      runningMax (fun j => |rectangle (A i) (B j) G w.1 w.2|) b) a
  have maxeq (f' : ℕ → ℝ) (n : ℕ) : runningMax f' n = rmax f' n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [runningMax, rmax_succ, ih]
  have M0 (w : Orders m N) : 0 ≤ M w := by
    simp only [M, maxeq]
    exact rmax_nonneg (fun _ => rmax_nonneg (fun _ => abs_nonneg _) _) _
  have compare (w : Orders m N) :
      (insert 0 (J.image fun i => |f i w|)).sup' (by simp) id ≤ C * M w := by
    apply sup'_le
    intro t ht
    change t ≤ C * M w
    rcases mem_insert.1 ht with rfl | ht
    · exact mul_nonneg hC (M0 w)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      obtain ⟨hu, hu', hv, hv'⟩ := bounds i hi
      refine (hf i hi w).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [ce_prefix_rectangle]
      have hu'' : (u i).toNat ≤ a := by omega
      have hv'' : (v i).toNat ≤ b := by omega
      have e₁ : A (u i).toNat = sidePrefix m (u i) := by simp [A, Int.toNat_of_nonneg hu]
      have e₂ : B (v i).toNat = sidePrefix N (v i) := by simp [B, Int.toNat_of_nonneg hv]
      simp only [M, maxeq]
      rw [← e₁, ← e₂]
      exact (le_rmax (fun j => |rectangle (A (u i).toNat) (B j) G w.1 w.2|) hv'').trans
        (le_rmax (fun k => rmax (fun j => |rectangle (A k) (B j) G w.1 w.2|) b) hu'')
  have Csq := EE_mono fun w => pow_le_pow_left₀
    (show 0 ≤ (insert 0 (J.image fun i => |f i w|)).sup' (by simp) id from
      le_sup' id (mem_insert_self _ _)) (compare w) 2
  have rect := r18 (A := A) (B := B)
    (fun i => sidePrefix_anti (by omega : (i : ℤ) ≤ (↑(i + 1) : ℤ)))
    (fun j => sidePrefix_anti (by omega : (j : ℤ) ≤ (↑(j + 1) : ℤ))) G a b
  have lift_rect : EE (fun w => M w ^ 2) ≤ 16 * EE (fun w => g w ^ 2) := by
    simp only [EE, ← univ_product_univ, expect_product]
    exact rect
  refine Csq.trans ?_
  simp_rw [mul_pow]
  rw [EE_mul]
  nlinarith [mul_le_mul_of_nonneg_left lift_rect (sq_nonneg C)]

end Exchange
