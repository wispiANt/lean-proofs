module

public import Gram.PairMean

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram.Strings.Pair
variable {n N m : ℕ} (P : Params)

lemma energy_mono {d : ℕ} (X : Fin n → Mat d) (l : ℕ) {s t : Finset (Fin n)}
    (hst : s ⊆ t) (x : Fin d → ℝ) : energy X l s x ≤ energy X l t x := by
  have h : gramSum X false l s ≤ gramSum X false l t := by
    induction l generalizing s t with
    | zero => simp [gramSum]
    | succ l ih =>
      simp only [gramSum,Bool.false_eq_true,ite_false]
      refine le_trans (sum_le_sum (s := s) fun i _ =>
        star_left_conjugate_le_conjugate (ih (erase_subset_erase i hst)) (X i)) ?_
      exact sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
        star_left_conjugate_nonneg (sum_nonneg _ _ _ _) (X i)
  have he := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).dotProduct_mulVec_nonneg x
  rwa [sub_mulVec,dotProduct_sub,sub_nonneg] at he

lemma cancel (e : Lab N n) (l : ℕ) (s : Finset (Fin n)) (i : Fin N) (w : V N)
    (hw : depth w < m) (hi : i ∈ fresh w) :
    (∑ b, energy (A P m e) l s (B P m i b *ᵥ basis w)) =
      2 * (P.a (depth w) * energy (A P m e) l s (basis w) +
        P.u (depth w) * energy (A P m e) l s (basis (child w i))) := by
  rw [Fintype.sum_bool, action P hw hi, action P hw hi]
  rw [← ts P (depth w)]
  have he : P.u (depth w) = √(P.u (depth w))^2 := (sq_sqrt (P.up _).le).symm
  conv_rhs => rw [he]
  simp only [energy,sign,ite_true,Bool.false_eq_true,ite_false,star_trivial,
    mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul]
  ring

def D (N m : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | l+1 => fun k => ((N-(m-(l+1)) : ℕ) : ℝ)/N * out P (D N m l) k

set_option maxHeartbeats 1000000 in
theorem pool (e : Lab N n) (hN : 0 < N) (l : ℕ)
    (s : Finset (Fin n)) (t : Finset (Fin N)) (w : V N)
    (hc : t.card + m = N+l) (hw : depth w+l ≤ m) (hf : t ⊆ fresh w)
    (hs : ∀ i ∈ t, ∀ b, e (i,b) ∈ s) :
    (2*(N:ℝ))^l * D P N m l (depth w) ≤ energy (A P m e) l s (basis w) := by
  induction l generalizing s t w with
  | zero => simp [D,energy,gramSum,basis,single_dotProduct]
  | succ l ih =>
    let X := A P m e
    have per (i : Fin N) (hi : i ∈ t) :
        2 * ((2*(N:ℝ))^l * out P (D P N m l) (depth w)) ≤
          ∑ b, energy X l (s.erase (e (i,b))) (X (e (i,b)) *ᵥ basis w) := by
      let s' := s.filter fun j => ∀ b, j ≠ e (i,b)
      have hc' : (t.erase i).card + m = N+l := by
        have := card_pos.mpr ⟨i,hi⟩
        rw [card_erase_of_mem hi]; omega
      have hs' : ∀ j ∈ t.erase i, ∀ b, e (j,b) ∈ s' := by
        intro j hj b
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨hs j hj b,fun c eq => hne (congrArg Prod.fst (e.injective eq))⟩
      have ha := ih s' (t.erase i) w hc' (by omega) ((erase_subset _ _).trans hf) hs'
      have hf' : t.erase i ⊆ fresh (child w i) := by
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        simpa [fresh,word_child (hf hi),hne] using hf hj
      have hb := ih s' (t.erase i) (child w i) hc' (by rw [child_depth (hf hi)]; omega) hf' hs'
      rw [child_depth (hf hi)] at hb
      have hh := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ha (P.ap (depth w)).le)
        (mul_le_mul_of_nonneg_left hb (P.up (depth w)).le)) (by norm_num : (0:ℝ) ≤ 2)
      rw [← cancel P e l s' i w (by omega) (hf hi)] at hh
      refine le_trans (le_trans (le_of_eq ?_) hh) ?_
      · unfold out; ring
      apply sum_le_sum
      intro b _
      have sub : s' ⊆ s.erase (e (i,b)) := by
        intro j hj
        obtain ⟨h1,h2⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨h2 b,h1⟩
      unfold X
      rw [on]
      exact energy_mono _ _ sub _
    let r := (t ×ˢ (univ : Finset Bool)).image e
    have hr : r ⊆ s := by
      intro j hj
      obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp hj
      exact hs i (mem_product.mp hi).1 b
    rw [energy_succ]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => energy_nonneg _ _ _ _))
    unfold r
    rw [sum_image e.injective.injOn,sum_product]
    refine le_trans ?_ (sum_le_sum per)
    rw [sum_const,nsmul_eq_mul,D,pow_succ,show N-(m-(l+1)) = t.card by omega]
    exact le_of_eq (by field_simp)

theorem norm_lower (e : Lab N n) (hN : 0 < N) (m : ℕ) :
    (2*(N:ℝ))^m * D P N m m 0 ≤ ‖gramSum (A P m e) false m univ‖ := by
  have h := pool (m := m) P e hN m univ univ (root N) (by simp) (by simp [depth,root,word])
    (by simp [fresh,root,word]) (by simp)
  let Y := gramSum (A P m e) false m univ
  have px : 0 ≤ Y := sum_nonneg _ _ _ _
  have he := (norm_iff px (norm_nonneg Y)).mp le_rfl
  rw [Algebra.algebraMap_eq_smul_one, ← sub_nonneg, nonneg_iff_posSemidef] at he
  have hu := he.diag_nonneg (i := root N)
  simp [sub_nonneg] at hu
  refine le_trans ?_ hu
  simpa [energy,basis,depth,root,word,mulVec_single_one,single_dotProduct,Y] using h
end Gram.Strings.Pair
