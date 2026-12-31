module
public import AsymmetricCovering.LiuColumns
import Mathlib.GroupTheory.Index

/-! A union bound loses a factor (q+1)/q on the missing fraction,
which is immaterial for the limit. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section
variable {K E I H J : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype H] [Fintype K] [Fintype E]
    {W : Type} [Fintype W]

theorem slice_count (he : finrank K E = 2)
    (L : Submodule K E) (hl : finrank K L = 1) (y : H) :
    (univ.filter (fun x : H → E => x y ∈ L)).card * Fintype.card K = Fintype.card (H → E) := by
  have hq := L.finrank_quotient_add_finrank
  rw [hl,he] at hq
  let e := LinearEquiv.ofFinrankEq (E ⧸ L) K (R := K) (by rw [finrank_self]; omega)
  let f := (e.toLinearMap.comp (L.mkQ.comp (LinearMap.proj (φ := fun _ : H => E) y))).toAddMonoidHom
  have hs : Function.Surjective f := e.surjective.comp (L.mkQ_surjective.comp (LinearMap.proj_surjective y))
  have hh := AddSubgroup.card_ker_mul_card_of_surjective hs
  have eq : univ.filter (fun x : H → E => x y ∈ L) = univ.filter (fun x => x ∈ f.ker) := by
    ext x
    rw [mem_filter,mem_filter,AddMonoidHom.mem_ker]
    change _ ↔ _ ∧ e (L.mkQ (x y)) = 0
    rw [map_eq_zero_iff e e.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rw [eq,← Fintype.card_subtype,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact hh

variable [Fintype J] [AddCommGroup H] [AddCommGroup W]

theorem missed_count {D : Type} (v : D → H × (H → E) × W) {R : ℕ}
    (he : finrank K E = 2) (L : J → Submodule K E)
    (hl : ∀ j, finrank K (L j) = 1) (cover : ∀ a : E, ∃ j, a ∈ L j)
    (B : Finset (H × J)) (hb : B.card * (Fintype.card K - 1) ≤ Fintype.card H * Fintype.card J)
    (h : ∀ y j, (y,j) ∉ B → ∀ x : H → E, x y ∈ L j → ∀ c : W, represented R v (y,x,c)) :
    (univ.filter (fun g => ¬represented R v g)).card * Fintype.card K * (Fintype.card K - 1) ≤
      Fintype.card (H × (H → E) × W) * Fintype.card J := by
  let T := fun b : H × J => ({b.1} : Finset H) ×ˢ
    ((univ.filter (fun x : H → E => x b.1 ∈ L b.2)) ×ˢ (univ : Finset W))
  have sub : univ.filter (fun g => ¬represented R v g) ⊆ B.biUnion T := by
    rintro ⟨y,x,c⟩ hg
    obtain ⟨j,hj⟩ := cover (x y)
    have hm : (y,j) ∈ B := by
      by_contra hn
      exact (mem_filter.mp hg).2 (h y j hn x hj c)
    exact mem_biUnion.mpr ⟨(y,j),hm,by simp [T,hj]⟩
  have hc (b : H × J) : (T b).card * Fintype.card K = Fintype.card ((H → E) × W) := by
    unfold T
    rw [card_product,card_singleton,one_mul,card_product,card_univ,
      mul_right_comm,slice_count he (L b.2) (hl _) b.1,Fintype.card_prod]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((card_le_card sub).trans card_biUnion_le)))
  rw [sum_mul,sum_congr rfl (fun b _ => hc b),sum_const,smul_eq_mul,mul_right_comm,
    Fintype.card_prod H,mul_right_comm (Fintype.card H)]
  exact Nat.mul_le_mul_right _ hb

end
end AsymmetricCovering.Liu
