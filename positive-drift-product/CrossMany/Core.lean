module
public import CrossMany.Statements
public import Many.Bias
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section
noncomputable section
open Finset EF
namespace CrossMany
variable {r n t : ℕ} {p : Fin r → ℝ} {F G : Fin r → Family n}

theorem mass_mono {a : ℝ} (ha : 0 < a ∧ a < 1) {U V : Family n} (h : U ⊆ V) :
    μ a U ≤ μ a V :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (pow_nonneg ha.1.le _) (pow_nonneg (sub_nonneg.mpr ha.2.le) _)

theorem mass_strict {a : ℝ} (ha : 0 < a ∧ a < 1) {U V : Family n} (h : U ⊂ V) :
    μ a U < μ a V :=
  by
    obtain ⟨X,hx,hx'⟩ := exists_of_ssubset h
    apply lt_of_lt_of_le _ (mass_mono ha (insert_subset hx h.1))
    unfold μ
    rw [sum_insert hx']
    exact lt_add_of_pos_left _ (mul_pos (pow_pos ha.1 _) (pow_pos (sub_pos.mpr ha.2) _))

theorem mass_ge_zero {a : ℝ} (ha : 0 < a ∧ a < 1) (U : Family n) : 0 ≤ μ a U :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ha.1.le _) (pow_nonneg (sub_nonneg.mpr ha.2.le) _)

theorem mass_supersets {a : ℝ} (ha : 0 < a) (C : PointSet n) :
    μ a (univ.filter fun X => C ⊆ X) = a^C.card := by
  have e : (univ.filter fun X : PointSet n => C ⊆ X) = omissions C 0 := by
    ext X
    simp [omissions, sdiff_eq_empty_iff_subset]
  rw [e, measure_dual ha, dual_omissions, weight_ball, ← mul_assoc,
    cancel_free ha (Nat.sub_le _ _), Nat.sub_sub_self (card_finset_fin_le C)]
  simp [S]

theorem mass_le_one {a : ℝ} (ha : 0 < a ∧ a < 1) (U : Family n) : μ a U ≤ 1 := by
  have h := mass_supersets ha.1 (∅ : PointSet n)
  simp at h
  exact (mass_mono ha (subset_univ U)).trans h.le

theorem score_pos (hp : Valid p) (hn : t ≤ n) (h : Best p t F) : 0 < score p F := by
  let G : Fin r → Family n := fun _ => {univ}
  have hg : Cross t G := by
    intro X hx
    have he : ∀ i, X i = univ := fun i => mem_singleton.mp (hx i)
    simpa [he] using hn
  apply lt_of_lt_of_le _ (h.2 G hg)
  apply prod_pos
  intro i _
  simp [G, μ, pow_pos (hp i).1]

theorem rows_nonempty (h : 0 < score p F) (i : Fin r) : (F i).Nonempty := by
  by_contra! he
  have e : score p F = 0 := prod_eq_zero (mem_univ i) (by simp [he, μ])
  exact h.ne' e

theorem maximal (hp : Valid p) (hn : t ≤ n) (h : Best p t F)
    (hc : Cross t G) (hs : ∀ i, F i ⊆ G i) : F = G := by
  funext i
  by_contra he
  have m (j : Fin r) : 0 < μ (p j) (F j) :=
    sum_pos (fun _ _ => mul_pos (pow_pos (hp j).1 _) (pow_pos (sub_pos.mpr (hp j).2) _))
      (rows_nonempty (score_pos hp hn h) j)
  exact (h.2 G hc).not_gt (prod_lt_prod₀ (fun j _ => m j)
    (fun j _ => mass_mono (hp j) (hs j))
    ⟨i,mem_univ _,mass_strict (hp i) (ssubset_of_subset_of_ne (hs i) he)⟩)

theorem restrict_support {X : PointSet n} {i : Fin r} (hx : X ∈ F i) :
    X ∩ support F ∈ F i := by
  have aux (D : PointSet n) (hd : ∀ x ∈ D, x ∉ support F) : X \ D ∈ F i := by
    induction D using Finset.induction_on with
    | empty => simpa
    | @insert x D _ ih =>
      have hy := ih fun y h => hd y (mem_insert_of_mem h)
      have ex := hd x (mem_insert_self _ _)
      simp only [support,mem_filter,mem_univ,true_and,not_exists,not_not] at ex
      rw [sdiff_insert]
      by_cases hx' : x ∈ X \ D
      · exact (ex i _).mpr (by rwa [insert_erase hx'])
      rwa [erase_eq_of_notMem hx']
  simpa [sdiff_eq_inter_compl] using aux (support F)ᶜ (fun _ h => mem_compl.mp h)
end CrossMany
