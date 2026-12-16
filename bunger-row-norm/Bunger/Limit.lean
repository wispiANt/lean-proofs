module

public import Bunger.Support

@[expose] public section

open Matrix Finset Set
noncomputable section
namespace Bunger

variable {I : Type} [Fintype I] [DecidableEq I]

def ClosedCert (A : Matrix I I ℝ) (m t : ℝ) (d : I → ℝ) (q : I → Cube I → ℝ) :=
  (∑ i, d i) = 1 ∧ (∀ i, ∑ s, q i s = 1) ∧ Balanced (Matrix.of (moment q)) ∧
  ∀ j (v : I → ℝ), 2*m*(∑ i, d i * (t*A i j) * (Matrix.of (moment q) *ᵥ v) i) ≤
    (m*d j)^2 + ∑ s, q j s * proj v s ^ 2

theorem boundary (A : Matrix I I ℝ) [Nonempty I] {m : ℝ} (hm : 0 < m) (hn : ¬Gain A) :
    ∃ d q, (∀ i, 0 ≤ d i) ∧ (∀ i s, 0 ≤ q i s) ∧ ClosedCert A m 1 d q := by
  let V := ℝ × (I → ℝ) × (I → Cube I → ℝ)
  let K : Set V := Set.Icc 0 1 ∩ {x : V | ClosedCert A m x.1 x.2.1 x.2.2}
  have hc : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [ClosedCert, Balanced, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const).inter
          (isClosed_iInter fun j ↦ isClosed_iInter fun v ↦ isClosed_le ?_ ?_)))
    all_goals
      try simp only [mulVec, dotProduct, of_apply, moment]
      fun_prop
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ Prod.fst '' K := by
    intro t ht
    obtain ⟨d,q,⟨hd,hq,hu,hb,he⟩,hd'⟩ := certificate (t • A)
      (fun h ↦ hn (scale_gain A ht.1 ht.2 h)) hm
    refine ⟨(t,d,q),⟨⟨⟨ht.1.le,fun i ↦ (hd i).le,hq⟩,⟨ht.2.le,?_,?_⟩⟩,
      hd',hu,hb,fun j v ↦ (he j v).le⟩,rfl⟩
    · intro i
      exact (single_le_sum (f := d) (fun k _ ↦ (hd k).le) (mem_univ i)).trans_eq hd'
    intro i s
    exact (single_le_sum (f := q i) (fun k _ ↦ hq i k) (mem_univ s)).trans_eq (hu i)
  have hb := closure_minimal hs (hc.image continuous_fst).isClosed
  rw [closure_Ioo zero_ne_one] at hb
  obtain ⟨⟨t,d,q⟩,⟨hi,he⟩,et⟩ := hb (Set.right_mem_Icc.mpr zero_le_one)
  change t = 1 at et
  subst t
  exact ⟨d,q,hi.1.2.1,hi.1.2.2,he⟩

end Bunger
