module
public import SignBounds.EqualityRestrict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

namespace Rigidity

/-- Equality in the one-sided contraction forces boundary neighbors to be zeros. -/
theorem zero_edge (B : Mat n)
    (he : ∑ i, ∑ x, diff i (fun y => max (centered B y) 0) x ^ 2 =
      2 * ∑ x, max (centered B x) 0 ^ 2)
    (x : Cube n) (i : Fin n) (hx : centered B x > 0)
    (hi : ¬ centered B (flip i x) > 0) :
    centered B (flip i x) = 0 := by
  let f := fun y => max (centered B y) 0
  have edge (a b : ℝ) :
      ((max a 0 - max b 0)/2)^2 ≤ ((max a 0 - max b 0)/2)*((a-b)/2) := by
    rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
      simp [ha, hb] <;> nlinarith
  have hl (j : Fin n) (z : Cube n) : diff j f z ^ 2 ≤ diff j f z * diff j (centered B) z :=
    edge _ _
  have ht : ∑ j, ∑ z, diff j f z ^ 2 = ∑ j, ∑ z, diff j f z * diff j (centered B) z := by
    simp_rw [pair_diff]
    rw [Finset.sum_comm (f := fun j z => f z * diff j (centered B) z)]
    refine he.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum, ← lap, eigen]
    unfold f
    rcases le_total (centered B z) 0 with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hj := (Finset.sum_eq_sum_iff_of_le
    (fun j _ => Finset.sum_le_sum (fun z _ => hl j z))).mp ht i (Finset.mem_univ i)
  have hz := (Finset.sum_eq_sum_iff_of_le (fun z _ => hl i z)).mp hj x (Finset.mem_univ x)
  simp only [diff, f, max_eq_left hx.le, max_eq_right (le_of_not_gt hi)] at hz
  apply (mul_eq_zero.mp (show centered B x * centered B (flip i x) = 0 by linarith)).resolve_left
  exact hx.ne'

theorem put_flip (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) (y : Cube 4) (k : Fin 4) :
    put ι σ x (flip k y) = flip (ι k) (put ι σ x y) := by
  funext j
  by_cases hj : ∃ l, ι l = j
  · obtain ⟨l,rfl⟩ := hj
    simp only [flip, put_head, ι.injective.eq_iff]
    by_cases h : l = k
    · subst l; rcases Bool.eq_false_or_eq_true (y k) with hy | hy <;> simp [hy]
    · simp [h]
  · have h : j ≠ ι k := fun e => hj ⟨k, e.symm⟩
    simp [put, Function.extend_apply' _ _ _ hj, flip, h]

theorem put_back (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) :
    put ι σ x (fun i => x (ι i) == σ i) = x := by
  funext j
  by_cases hj : ∃ l, ι l = j
  · obtain ⟨l,rfl⟩ := hj
    rw [put_head]
    cases x (ι l) <;> cases σ l <;> rfl
  · exact Function.extend_apply' _ _ _ hj

theorem put_agree (ι : Fin 4 ↪ Fin n) (σ : Cube 4) (x : Cube n) (y : Cube 4) :
    ((∀ i, put ι σ x y (ι i) = σ i) ∨ (∀ i, put ι σ x y (ι i) = !(σ i))) ↔
    (∀ i, y i = true) ∨ (∀ i, y i = false) := by
  apply or_congr <;> apply forall_congr' <;> intro i <;> rw [put_head] <;>
    cases y i <;> cases σ i <;> decide

theorem eliminate (a b c d e f t u v w r : ℝ)
    (hz : ∀ (k : Fin 4) (q : Bool), quad a b c d e f t u v w r (flip k (fun _ => q)) = 0) :
    t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 ∧ r = 0 ∧ d = c ∧ e = b ∧ f = a := by
  have z0 := hz 0 false
  have z1 := hz 1 false
  have z2 := hz 2 false
  have z3 := hz 3 false
  have h0 := hz 0 true
  have h1 := hz 1 true
  have h2 := hz 2 true
  have h3 := hz 3 true
  norm_num [quad, flip, sign] at z0 z1 z2 z3 h0 h1 h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem signs_bound (a b c : ℝ)
    (h : ∀ y, quad a b c c b a 0 0 0 0 0 y > 0 ↔
      (∀ i, y i = true) ∨ (∀ i, y i = false)) :
    0 < a+b+c ∧ 2*a ≤ a+b+c ∧ 2*b ≤ a+b+c ∧ 2*c ≤ a+b+c := by
  have hp := (h (fun _ => true)).mpr (.inl (fun _ => rfl))
  have ha : ¬ quad a b c c b a 0 0 0 0 0 ![true,true,false,false] > 0 := by
    rw [h]
    rintro (e|e)
    · exact Bool.false_ne_true (e 2)
    · exact Bool.false_ne_true (e 0).symm
  have hb : ¬ quad a b c c b a 0 0 0 0 0 ![true,false,true,false] > 0 := by
    rw [h]
    rintro (e|e)
    · exact Bool.false_ne_true (e 1)
    · exact Bool.false_ne_true (e 0).symm
  have hc : ¬ quad a b c c b a 0 0 0 0 0 ![true,false,false,true] > 0 := by
    rw [h]
    rintro (e|e)
    · exact Bool.false_ne_true (e 1)
    · exact Bool.false_ne_true (e 0).symm
  norm_num [quad, sign] at hp ha hb hc
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Rigidity
open Rigidity

theorem extremal_of_agree (B : Mat n) (ι : Fin 4 ↪ Fin n) (σ : Cube 4)
    (hs : ∀ x, centered B x > 0 ↔ (∀ i, x (ι i) = σ i) ∨ (∀ i, x (ι i) = !(σ i)))
    (he : ∑ i, ∑ x, diff i (fun y => max (centered B y) 0) x ^ 2 =
      2 * ∑ x, max (centered B x) 0 ^ 2) : extremal (centered B) := by
  obtain ⟨a,b,c,d,e,f,t,u,v,w,r,h⟩ := restricted_centered B ι σ
  dsimp only at h
  have hp (x : Cube n) (y : Cube 4) :
      centered B (put ι σ x y) > 0 ↔ (∀ i, y i = true) ∨ (∀ i, y i = false) :=
    (hs _).trans (put_agree _ _ _ _)
  have hz (x : Cube n) (k : Fin 4) (q : Bool) :
      quad a b c d e f (t x) (u x) (v x) (w x) (r x) (flip k (fun _ => q)) = 0 := by
    rw [← h, put_flip]
    apply zero_edge B he
    · rw [hp]; cases q <;> simp
    · rw [← put_flip, hp]
      intro hf
      obtain ⟨j,hj⟩ := exists_ne k
      rcases hf with hf | hf <;> have hk := hf k <;> have hj' := hf j <;>
        cases q <;> simp [flip, hj] at hk hj'
  have hq (x : Cube n) (y : Cube 4) :
      centered B (put ι σ x y) = quad a b c c b a 0 0 0 0 0 y := by
    obtain ⟨ht,hu,hv,hw,hr,hd,he',hf⟩ := eliminate _ _ _ _ _ _ _ _ _ _ _ (hz x)
    rw [h, ht, hu, hv, hw, hr, hd, he', hf]
  obtain ⟨hs',ha,hb,hc⟩ := signs_bound a b c (by
    intro y
    rw [← hq (fun _ => true), hp])
  refine ⟨ι, σ, a, b, c, hs', ha, hb, hc, ?_⟩
  intro x
  have hxy := hq x (fun i => x (ι i) == σ i)
  rw [put_back] at hxy
  have s (i : Fin 4) : sign (x (ι i) == σ i) = sign (σ i) * sign (x (ι i)) := by
    cases x (ι i) <;> cases σ i <;> norm_num [sign]
  simp only [hxy, quad, s]
  ring
end QuadraticSigns
