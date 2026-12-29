module

public import GeneralPosition.Exchange
public import GeneralPosition.Deletion

@[expose] public section

open Matrix
namespace Cascade
open Generic Degree
noncomputable section

theorem sum_exchange_zero {I L E : Type} [DecidableEq I] [DecidableEq L] [Fintype L]
    [AddCommGroup E] [Module ℝ E] {J : Finset I}
    (S : Finset ↥J) (F : Order J L → E)
    (h : ∀ l, F l + ∑ j ∈ S, F (exchange j l) = 0) :
    ∑ l, F l = 0 := by
  have he := Finset.sum_eq_zero (s := Finset.univ) (fun l _ => h l)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := S)] at he
  simp_rw [Equiv.sum_comp (exchange _) F] at he
  rw [Finset.sum_const,add_comm,← succ_nsmul] at he
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

namespace Failure
variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
  (e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ)) (p : Params f.Slot ↥f.U)
  (h : f.NoMotion (decode e p)) (hc : Complete J Sigma.fst p)
  (x : f.Slot → ℝ) (b : Fin r)

include h hc in
theorem assignment_balance [Fintype ↥f.U] (a : ↥J → Fin r) :
    ∑ l : Order J ↥f.U, contribution Sigma.fst p x b l a •
      (decode e p).1 b ((decode e p).2 (l none)) = 0 := by
  classical
  apply sum_exchange_zero (Finset.univ.filter fun j => a j = b)
  intro l
  let M := minor Sigma.fst p l a
  let z := -offer J Sigma.fst p (l none) b
  let w := M⁻¹ *ᵥ z
  let v := fun u => (decode e p).1 b ((decode e p).2 u)
  let t := contribution Sigma.fst p x b l a
  have he : (∑ j ∈ Finset.univ.filter (fun j => a j = b),
      contribution Sigma.fst p x b (exchange j l) a • v ((exchange j l) none)) =
      t • ∑ j : ↥J, (if a j = b then w j.val else 0) • v (l (some j)) := by
    rw [Finset.smul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = b
    · rw [ite_eq_left hj,ite_eq_left hj,exchange_formula _ _ hc x b l a j hj,mul_smul]
      have hl : (exchange j l) none = l (some j) := by simp [exchange]
      rw [hl]
      rfl
    simp [hj]
  change t • v (l none) + _ = 0
  rw [he,← smul_add]
  by_cases ht : t = 0
  · rw [ht,zero_smul]
  have hn : near J M z x := by
    by_contra ha
    exact ht (ite_eq_right ha)
  have hd : M.det ≠ 0 := by
    intro hz
    apply ht
    change localTerm J M z x = 0
    simp [localTerm,hz]
  have hw : ∀ j ∈ J, 0 ≤ w j :=
    fun j hj => (hn j hj).elim le_of_lt (fun h => h.1.ge)
  have hz : M *ᵥ w = z := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  exact (congrArg (t • ·) (deleted_weights e p l (labels l) (labels_apply l) a b w h hw hz)).trans
    (smul_zero _)

include h hc in
theorem regular_balance [Fintype ↥f.U] [Nonempty (Fin r)] :
    ∃ y : f.Slot → ℝ,
      (∀ l : Order J ↥f.U, Chambers.Regular (forms (minor Sigma.fst p l)) y) ∧
      (∀ l : Order J ↥f.U, 0 < weight J (minor Sigma.fst p l) y) ∧
      ∑ l : Order J ↥f.U, weight J (minor Sigma.fst p l) y • (decode e p).2 (l none) = 0 := by
  classical
  let A := fun t : Order J ↥f.U × (↥J → Fin r) => minor Sigma.fst p t.1 t.2
  obtain ⟨y,hy⟩ := exists_regular A
  have hr (l : Order J ↥f.U) : Chambers.Regular (forms (minor Sigma.fst p l)) y := by
    rintro ⟨⟨a,ha⟩,i⟩
    exact hy (⟨(l,a),ha⟩,i)
  refine ⟨y,hr,fun l => ?_, ?_⟩
  · exact weight_pos J (balanced J Sigma.fst (labels l) p) (hr l) _
      (hc.basis J Sigma.fst _ (labels_inj l))
  apply h.sum_zero (fun _ => Classical.arbitrary _) (fun _ => 0) (fun _ => le_rfl)
  intro i
  rw [map_sum]
  simp only [map_smul,zero_smul,ite_self,Finset.sum_const_zero]
  have hw (l : Order J ↥f.U) :
      weight J (minor Sigma.fst p l) y = ∑ a, contribution Sigma.fst p y i l a :=
    weight_at J (balanced J Sigma.fst (labels l) p) (hr l) _
  simp_rw [hw,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => assignment_balance e p h hc y i a

include h hc in
theorem joint_balance [Fintype ↥f.U] [Nonempty (Fin r)] :
    ∃ W : Order J ↥f.U → ℝ, (∀ l, 0 < W l) ∧
      ∑ l, W l • (decode e p).2 (l none) = 0 := by
  obtain ⟨y,_,hp,he⟩ := regular_balance e p h hc
  exact ⟨fun l => weight J (minor Sigma.fst p l) y,hp,he⟩

end Failure
end
end Cascade
