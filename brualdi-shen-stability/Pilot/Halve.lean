module

public import Pilot.Survival
public import Shen.Long.Halving.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Long.Halving
open Finset Rice
variable {I X : Type} [Fintype I] [Fintype X] {d : ℕ}

def sign (e : Edge I X) : ℝ := if e.1 then 1 else -1

omit [Fintype I] [Fintype X] in
theorem sign_flip (F : Bool → I → Equiv.Perm X) (e : Edge I X) :
    sign (step F e) = -sign e := by
  simp only [sign,step_flip]
  cases e.1 <;> simp

theorem signed (F : Bool → I → Equiv.Perm X) (v : Edge I X → Fin d → ℝ) :
    ∃ (B : Finset (Edge I X)) (q : Edge I X → ℝ), B.card ≤ 2*d ∧
      (∀ e, |q e| ≤ 1) ∧ (∀ e ∉ B, q e = 1 ∨ q e = -1) ∧
      (∀ e ∉ B, step F e ∉ B → q (step F e) = -q e) ∧
      ∀ j, ∑ e, q e * v e j = 0 := by
  classical
  obtain ⟨r,L,ord,follow⟩ := enumerate (step F)
  let w := fun a j => sign (r.symm a) * v (r.symm a) j
  obtain ⟨l,s,hl,h1,hs,part⟩ := finite_partition w
  obtain ⟨D,p,hD,whole,adj,wrap⟩ := survival L ord hl h1
  let B := D.image r.symm
  have mem (e) : e ∈ B ↔ r e ∈ D := by simp [B,Equiv.symm_apply_eq]
  let q := fun e => ∑ i, s i * mass l (r e) i * sign e
  have clean (e) (he : e ∉ B) : q e = s (p (r e)) * sign e := by
    have hr : r e ∉ D := mt (mem e).mpr he
    unfold q
    rw [sum_eq_single (p (r e))]
    · simp [whole _ hr]
    · intro i _ hi
      simp [whole _ hr,hi]
    · simp
  refine ⟨B,q,card_image_le.trans hD,?_,?_,?_,?_⟩
  · intro e
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (i) : |s i * mass l (r e) i * sign e| = mass l (r e) i := by
      have hn : 0 ≤ mass l (r e) i := fraction_nonneg l hl (r e) i
      rcases hs i with t|t <;> cases h : e.1 <;>
        simp [sign,h,t,abs_of_nonneg hn]
    simp only [he]
    exact (edge_mass l h1 (r e)).le
  · intro e he
    rw [clean e he]
    rcases hs (p (r e)) with t|t <;> cases h : e.1 <;> simp [sign,h,t]
  · intro e he hn
    have a := mt (mem e).mpr he
    have b := mt (mem _).mpr hn
    have same : p (r e) = p (r (step F e)) := by
      rcases follow e with h|⟨ha,hb⟩
      · exact adj _ _ h a b
      · simpa only [hb] using (wrap _ ha b (by rwa [hb])).symm
    rw [clean e he,clean _ hn,same,sign_flip,mul_neg]
  · intro j
    unfold q
    simp only [sum_mul]
    rw [sum_comm, ← part j]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply Fintype.sum_equiv r
    intro e
    simp only [mass,w,Equiv.symm_apply_apply]
    ring

/-- Simultaneously halve paired permutations in all slots. Each slot
can use its own weight function and its own labeling of the two sides. -/
theorem halve (F : Bool → I → Equiv.Perm X) (w : I → X → X → Fin d → ℝ)
    (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1) :
    ∃ G : I → Equiv.Perm X,
      ∑ j, |(∑ a : I × X, w a.1 a.2 (G a.1 a.2) j) -
        (∑ e : Edge I X, w e.2.1 e.2.2 (dst F e) j) / 2| ≤ 2*(d : ℝ) := by
  let v := fun e : Edge I X => w e.2.1 e.2.2 (dst F e)
  obtain ⟨B,q,hB,hq,hb,ha,hz⟩ := signed F v
  let f := fun e => (1 + q e) / 2
  have hc : Coloring F v B f := by
    constructor
    · intro e
      unfold f
      linarith [(abs_le.mp (hq e)).1]
    · intro e he
      rcases hb e he with h|h <;> norm_num [f,h]
    · intro e he hn
      unfold f
      rw [ha e he hn]
      ring
    · intro j
      simp only [f,div_mul_eq_mul_div,add_mul,one_mul,← sum_div,sum_add_distrib,hz,add_zero]
  obtain ⟨S,g,hg⟩ := choose_color hc (fun e => by
    unfold f
    linarith [(abs_le.mp (hq e)).2])
  obtain ⟨G,hG⟩ := replacement w hw hg
  exact ⟨G,hG.trans (by exact_mod_cast hB)⟩

end BrualdiShen.Long.Halving
