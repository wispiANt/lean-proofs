module

public import CrossBiased.Atoms

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased
variable {d n t L : ℕ} {p q : ℝ} {f : Heights d} {R : Rows n} {a : Fin d}
    {D : Family d} {k l : ℕ}

def complementHeight (t L : ℕ) (f : Heights d) (X : Point d) := (L : ℤ)-t-f X

def leftCost (p : ℝ) (L k : ℕ) (D : Family d) := mu p D * jump L p k
def rightCost (q : ℝ) (L l : ℕ) (D : Family d) (a : Fin d) :=
  mu (1-q) (D.image (insert a)) * jump L q l

def secondSum (t L : ℕ) (q : ℝ) (f : Heights d) :=
  ∑ X, atom d (1-q) X.card * H L q (complementHeight t L f X)

structure FlatSet (f : Heights d) (D : Family d) (a : Fin d) (k : ℕ) : Prop where
  absent : ∀ X ∈ D, a ∉ X
  low : ∀ X ∈ D, f X = k
  high : ∀ X ∈ D, f (insert a X) = k

theorem FlatSet.upper (h : FlatSet f D a k) {X} (hx : X ∈ D.image (insert a)) :
    f X = k := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact h.high _ hy

theorem left_loss (h : FlatSet f D a k) :
    weightSum L p f - weightSum L p (lower f D) = leftCost p L k D := by
  apply sum_change
  · intro X hx
    simp [lower,hx,h.low X hx]
  · intro X hx
    simp [lower,hx]

theorem left_gain (hp : 0 < p) (hk : k < L) (h : FlatSet f D a k) :
    ((k : ℝ)+1) * (weightSum L p (raise f a D) - weightSum L p f) =
      ((L : ℝ)-k) * leftCost p L k D := by
  have e : weightSum L p (raise f a D) - weightSum L p f =
      mu p (D.image (insert a)) * jump L p ((k : ℤ)+1) := by
    apply sum_change
    · intro X hx
      simp [raise,(raise_iff h.absent _).mpr hx,h.upper hx]
    · intro X hx
      simp only [raise,if_neg (mt (raise_iff h.absent _).mp hx)]
  rw [e,leftCost]
  apply mul_left_cancel₀ hp.ne'
  linear_combination mu p (D.image (insert a)) * jump_step p hk +
    (((L : ℝ)-k) * jump L p k) * atom_step D a h.absent p

theorem right_loss (h : FlatSet f D a k) (hl : L = t+k+l) :
    secondSum t L q f - secondSum t L q (raise f a D) = rightCost q L l D a := by
  apply sum_change L (1-q) q (complementHeight t L f) (complementHeight t L (raise f a D))
  · intro X hx
    have := h.upper hx
    simp only [complementHeight,raise,if_pos ((raise_iff h.absent _).mpr hx)]
    omega
  · intro X hx
    simp only [complementHeight,raise,if_neg (mt (raise_iff h.absent _).mp hx)]

theorem right_gain (hq : 0 < q) (hl : l < L) (h : FlatSet f D a k) (he : L = t+k+l) :
    ((l : ℝ)+1) * (secondSum t L q (lower f D) - secondSum t L q f) =
      ((L : ℝ)-l) * rightCost q L l D a := by
  have e : secondSum t L q (lower f D) - secondSum t L q f =
      mu (1-q) D * jump L q ((l : ℤ)+1) := by
    apply sum_change L (1-q) q (complementHeight t L (lower f D)) (complementHeight t L f)
    · intro X hx
      have := h.low X hx
      simp only [complementHeight,lower,if_pos hx]
      omega
    · intro X hx
      simp [complementHeight,lower,hx]
  rw [e,rightCost]
  apply mul_left_cancel₀ hq.ne'
  have hstep := atom_step D a h.absent (1-q)
  rw [sub_sub_cancel] at hstep
  linear_combination mu (1-q) D * jump_step q hl -
    (((L : ℝ)-l) * jump L q l) * hstep

theorem costs_pos (b : Bias p q) (hD : D.Nonempty) (hk : k ≤ L) (hl : l ≤ L) (a : Fin d) :
    0 < leftCost p L k D ∧ 0 < rightCost q L l D a := by
  have hp := b.hp
  have hq := b.hq
  have hP := b.P
  have hQ := b.Q
  constructor
  · exact mul_pos (sum_pos (fun _ _ => atom_pos hp b.hp' _ _) hD) (jump_pos hp b.hp' hk)
  · refine mul_pos (sum_pos (fun _ _ => ?_) (hD.image (insert a))) (jump_pos hq b.hq' hl)
    unfold atom
    rw [sub_sub_cancel]
    positivity

theorem layout_weights (S : Point n) (e : Fin d ↪ Fin n) (he : ∀ i, e i ∉ S)
    (t : ℕ) (p q : ℝ) (f : Heights d) :
    mu p (layout t S e f).1 = weightSum S.card p f ∧
    mu q (layout t S e f).2 = secondSum t S.card q f := by
  constructor
  · apply layout_mass S e he p f
    intro x
    simp only [layout,mem_filter,mem_univ,true_and]
    omega
  · rw [layout_mass S e he q (fun Y => (S.card : ℤ) - t - f Yᶜ) _ (by
      intro x
      simp only [layout,mem_filter,mem_univ,true_and]
      omega)]
    symm
    refine sum_nbij' (fun X => Xᶜ) (fun X => Xᶜ) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
    intro X _
    have h : X.card ≤ d := by simpa using card_le_univ X
    simp only [complementHeight,atom,card_compl,Fintype.card_fin,compl_compl,sub_sub_cancel,
      Nat.sub_sub_self h]
    ring
end CrossBiased
