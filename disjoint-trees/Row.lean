module
public import Score

@[expose] public noncomputable section
namespace Shore
open Module exteriorPower
variable {Y : Type*} {n p : ℕ}

lemma loss_sum {ι : Type*} [Fintype ι] (r : ι → ℕ) (h : p ≤ n) :
    ∑ i, loss n p (r i) = (Fintype.card ι : ℚ) - ↑(∑ i, r i) / n.choose p := by
  have hn : (n.choose p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  unfold loss
  simp_rw [sub_div,div_self hn]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  simp only [div_eq_mul_inv]

lemma basis_row (v : Y → Vec n) (b : Basis (Fin (n+1)) ℚ (Vec n)) (f : Fin (n+1) → Y)
    (hf : ∀ i, b i = v (f i))
    (R : Family Y (1+p)) (Q : Y → Family Y p) (hn : 1+p ≤ n)
    (attach : ∀ i a, Q (f i) a → R (Fin.append (fun _ : Fin 1 => f i) a)) :
    ∑ i, score v (f i) R ≤ ∑ i, score v (f i) (Q (f i)) := by
  let W := space ℚ v R
  let U := fun i => marked v (f i) (Q (f i))
  have hm (i k) : prepend (v (f i)) k = mark b k i := by
    rw [← hf i,prepend_basis]
  have hu : ∀ i, U i ≤ LinearMap.ker (mark b (1+p) i) := by
    rintro i _ ⟨x,_,rfl⟩
    rw [LinearMap.mem_ker,hm]
    exact mark_twice b i x
  have hk := kernel_budget b W U (fun i => attach_span v _ (attach i)) hu
  have hi := image_budget b W
  let A := fun i => finrank ℚ (marked v (f i) R)
  let B := fun i => finrank ℚ (U i)
  have ha : ∀ i, A i = finrank ℚ (W.map (mark b (1+p) i)) := by
    intro i
    unfold A marked W
    rw [hm]
  have h : n.choose (1+p) * ∑ i, B i ≤ n.choose p * ∑ i, A i := by
    simp_rw [ha]
    refine (Nat.mul_le_mul_left _ hk).trans (le_trans ?_ (Nat.mul_le_mul_left _ hi))
    generalize finrank ℚ W = d
    rw [Nat.add_comm 1 p,← Nat.mul_assoc,Nat.choose_succ_right_eq,Nat.add_sub_add_right,
      Nat.mul_assoc]
  change ∑ i, loss n (1+p) (A i) ≤ ∑ i, loss n p (B i)
  have hp : p ≤ n := by omega
  rw [loss_sum A hn,loss_sum B hp,sub_le_sub_iff_left,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hp)) (Nat.cast_pos.mpr (Nat.choose_pos hn)),
    mul_comm, mul_comm _ (↑(n.choose p) : ℚ)]
  exact_mod_cast h

def General (v : Y → Vec n) := ∀ f : Fin (n+1) ↪ Y,
  ∃ b : Basis (Fin (n+1)) ℚ (Vec n), ∀ i, b i = v (f i)

theorem score_row (v : Y → Vec n) (hv : General v) (s : Finset Y) (hs : n+1 ≤ s.card)
    (R : Family Y (1+p)) (Q : Y → Family Y p) (hn : 1+p ≤ n)
    (attach : ∀ y ∈ s, ∀ a, Q y a → R (Fin.append (fun _ : Fin 1 => y) a)) :
    ∑ y ∈ s, score v y R ≤ ∑ y ∈ s, score v y (Q y) := by
  classical
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  apply average_subsets _ _ (Nat.succ_pos _) hs
  intro t ht et
  let e : Fin (n+1) ≃ ↥t := (Fintype.equivFinOfCardEq (by simpa using et)).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb⟩ := hv f
  have h := basis_row v b f hb R Q hn (fun i => attach _ (ht (e i).property))
  let d := fun y => score v y R - score v y (Q y)
  have eq : ∑ i, d (f i) = ∑ y ∈ t, d y := by
    rw [← Finset.sum_attach t d]
    exact e.sum_comp (fun y => d y.val)
  change ∑ y ∈ t, d y ≤ 0
  rw [← eq]
  unfold d
  rw [Finset.sum_sub_distrib,sub_nonpos]
  exact h

end Shore
