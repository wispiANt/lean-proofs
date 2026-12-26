module
public import CrossMany.Table
@[expose] public section
noncomputable section
open EF Unequal Finset
namespace CrossMany

/-- Includes every optimizer tying for the maximum. -/
def Rigidity : Prop :=
  ∀ (r n t : ℕ), 2 ≤ r → 1 ≤ t → t ≤ n → ∀ ε : ℝ, 0 < ε →
  ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p → H r ε ^ 100 ≤ t →
  ∀ F : Fin r → Family n, Best p t F → IsBlock t F

theorem result_of_rigid {n t r : ℕ} {p : Fin r → ℝ} (hn : t ≤ n) (hp : Valid p)
    (h : ∀ F : Fin r → Family n, Best p t F → IsBlock t F) :
    Result p n t := by
  obtain ⟨G,hg⟩ := best_exists p hn
  have winner (F : Fin r → Family n) (hf : Best p t F) :
      ∃ d ∈ data r n t, value p d = score p F ∧ Model d F := by
    obtain ⟨d,hd,hm⟩ := h F hf
    exact ⟨d,hd,(model_measure (fun i => (hp i).1) (mem_data.mp hd).2.1 hm).symm,hm⟩
  obtain ⟨d,hd,he,_⟩ := winner G hg
  refine ⟨score p G,?_,⟨d,hd,he⟩,⟨G,hg.1,rfl⟩,?_⟩
  · intro a ha
    obtain ⟨C,_,hc⟩ := exists_subset_card_eq (show a.1 ≤ (univ : PointSet n).card by
      simpa using (mem_data.mp ha).2.1)
    have hm : Model a (fun i => omissions C (a.2 i)) := ⟨C,hc,fun _ => rfl⟩
    rw [← model_measure (fun i => (hp i).1) (mem_data.mp ha).2.1 hm]
    exact hg.2 _ (model_cross hn ha hm)
  · intro F hf
    refine ⟨hg.2 F hf,?_,?_⟩
    · intro eq
      change score p F = score p G at eq
      rw [← eq]
      exact winner F ⟨hf,fun U hu => (hg.2 U hu).trans_eq eq.symm⟩
    · rintro ⟨a,ha,e,m⟩
      exact (model_measure (fun i => (hp i).1) (mem_data.mp ha).2.1 m).trans e

theorem theorem_one_of_rigidity (h : Rigidity) : TheoremOne := by
  intro r n t hr ht hn ε he p hp hd
  have big := h r n t hr ht hn ε he p hp hd
  refine ⟨fun F hf => ⟨support_bound hr ht hn he hp hd hf,fun hnb => ?_⟩,
    fun hl => result_of_rigid hn hp (big hl)⟩
  have small : t < H r ε ^ 100 := lt_of_not_ge fun hl => hnb (big hl F hf)
  have u := support_lt_Ht hr ht hn he hp hd hf
  have a : H r ε ≠ 0 := fun e => by simp [e] at u
  calc
    _ ≤ H r ε * t := u.le
    _ ≤ H r ε * H r ε ^ 100 := Nat.mul_le_mul_left _ small.le
    _ = H r ε ^ 101 := (pow_succ' _ 100).symm
    _ ≤ H r ε ^ 102 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero a) (by decide)
end CrossMany
