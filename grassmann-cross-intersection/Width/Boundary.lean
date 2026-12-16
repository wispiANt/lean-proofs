module

public import Width.Projection
public import Width.Pair

@[expose] public section

noncomputable section
open Module Finset FT
open scoped Classical
namespace Width
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

private lemma half {u : ℝ} (hq : 1 < u) (hd : 0 < d) :
    Numeric.density u (2*d) d = 1/(u^d+1) ∧ Numeric.odds u (2*d) d = 1/u^d := by
  have hp := qnum_pos hq hd
  have pq : 0 < u := by linarith
  rw [Numeric.density,Numeric.odds,two_mul,Nat.add_sub_cancel,qnum_add hq,add_sub_cancel_left]
  constructor
  · rw [← one_add_mul,add_comm 1,mul_comm _ (qnum u d)]
    field_simp
  · field_simp

private lemma odds_test {Q x y a : ℝ} (hQ : 1 < Q) (ha : a = 1/(Q+1))
    (h : x*y ≤ 1/Q*(1/Q)*((1-x)*(1-y))) :
    (Q-1)*(x/a*(y/a))+x/a+y/a ≤ Q+1 := by
  rw [ha]
  have pq : 0 < Q := by linarith
  field_simp at h ⊢
  linarith only [h]

lemma pair_boundary (hd : 2 ≤ d) (hn : n = 2*d) : Rect K V 2 d := by
  intro F w hc hw hs
  have hq := field_gt_one K
  rw [Fin.sum_univ_two] at hs
  push_cast at hs
  have hn' : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have hdn : (d:ℝ)+2 ≤ n := by exact_mod_cast (show d+2 ≤ n by omega)
  have hc' : ∀ A ∈ F 0, ∀ B ∈ F 1, ¬Disjoint A.val B.val := by
    intro A ha B hb hab
    let D : Fin 2 → Gr K V d := fun i => if i = 0 then A else B
    have hm (i) : D i ∈ F i := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [D,ha,hb]
    apply hc D hm
    have he := Submodule.finrank_sup_add_finrank_inf_eq A.val B.val
    rw [A.property,B.property,hab.eq_bot,finrank_bot] at he
    have ht := Submodule.eq_top_of_finrank_eq (show finrank K (A.val ⊔ B.val : Submodule K V) = n by omega)
    apply top_unique
    rw [← ht]
    exact sup_le (by simpa [D] using le_iSup (fun i => (D i).val) (0:Fin 2))
      (by simpa [D] using le_iSup (fun i => (D i).val) (1:Fin 2))
  have ho := cross_odds_bound _ _ (by omega) (by omega) (by omega) hc'
  change _ ≤ Numeric.odds q n d * Numeric.odds q n d * _ at ho
  have hh := half hq (show 0 < d by omega)
  have ha := at_center (show d < n by omega)
  rw [show Numeric.odds q n d = 1/q^d by rw [hn,hh.2],
    ← mass_dens (hw 0),← mass_dens (hw 1)] at ho
  let D := mass q d n
  let a := D (↑(n)-1)
  have he : a = 1/(q^d+1) := ha.trans (by rw [hn,hh.1])
  have pa : 0 < a := by rw [he]; positivity
  have pq := one_lt_pow₀ hq (show d ≠ 0 by omega)
  have H := odds_test pq he ho
  have aux (i j : Fin 2) (hs' : 2*(↑(n)-1 : ℝ) ≤ w i + w j)
      (h : (q^d-1)*(D (w i)/a*(D (w j)/a))+D (w i)/a+D (w j)/a ≤ q^d+1) :
      w i ≤ ↑(n)-1 := by
    by_contra! hi
    let t := w i - (↑(n)-1)
    have ht : 0 < t := sub_pos.mpr hi
    have ht' : t ≤ 1 := by unfold t; linarith [(hw i).hi]
    have htst := pair_test (card_ge_two K) hd hn ht ht'
    dsimp only at htst
    rw [show (↑(n):ℝ)-1+t = w i by unfold t; ring] at htst
    have hl : ↑(n)-1-t ≤ w j := by unfold t; linarith
    have hg : D (↑(n)-1-t) ≤ D (w j) := by
      rcases hl.eq_or_lt with e|e
      · rw [e]
      · exact (mass_mono hq (by omega) hn' (by linarith) e).le
    have h1 := div_le_div_of_nonneg_right hg pa.le
    have h2 := mul_le_mul_of_nonneg_left h1
      (div_pos (mass_pos hq hn' (hw i).lo) pa).le
    apply htst.not_ge
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr pq.le))
      le_rfl) h1).trans h
  have h0 := aux 0 1 hs H
  have h1 := aux 1 0 (by linarith) (by unfold D at *; linarith only [H])
  intro i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> linarith

lemma line_boundary (hr : 2 ≤ r) (hn : n = r) : Rect K V r 1 := by
  intro F w hc hw hs
  let G := fun i => dualFam (F i)
  have hle : 1 ≤ n := by omega
  have hx := (cross_iff G).mp ((dual_cross F (fun _ => hle)).mp hc)
  have bad : ∃ J : Finset (Fin r), n < finrank K (J.inf (common G) : Submodule K (Dual K V)) +
      J.card := by
    by_contra! h
    obtain ⟨f,hf,he⟩ := cut_transversal G univ ⊤ (by
      intro J _
      rw [top_inf_eq,finrank_top,Subspace.dual_finrank_eq]; exact h J)
    rw [finrank_top,Subspace.dual_finrank_eq,card_univ,Fintype.card_fin] at he
    exact hx f hf (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨J,hJ⟩ := bad
  let C : Submodule K (Dual K V) := J.inf (common G)
  let U := C.dualCoannihilator
  have he : finrank K C + finrank K U = n :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq C
  change n < finrank K C + J.card at hJ
  have hU : finrank K U < J.card := by omega
  have hl (i) (hi : i ∈ J) : F i ⊆ inside 1 U := by
    intro A ha
    have h : C ≤ A.val.dualAnnihilator :=
      (Finset.inf_le (f := common G) hi).trans
        (Finset.inf_le (f := Subtype.val) ((dual_mem hle A).mpr ha))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff]
    unfold U
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨A,hA⟩ := (hw i).ne
  have hu : 1 ≤ finrank K U :=
    A.property.ge.trans (Submodule.finrank_mono (mem_filter.mp (hl i hi hA)).2)
  have hbound (i) (hi : i ∈ J) : w i ≤ (J.card:ℝ)-1 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (hl i hi))
    rw [inside_card,← total hu,← (hw i).count] at h
    refine (reflect (field_gt_one K) (by omega) (by exact_mod_cast hu) h).trans ?_
    have : (finrank K U:ℝ)+1 ≤ J.card := by exact_mod_cast hU
    linarith
  have hsub := subset_univ J
  have hr' := card_le_card hsub
  rw [card_univ,Fintype.card_fin] at hr'
  have hj : J.card = r := by
    by_contra h
    have h1 : (1:ℝ) < J.card := by exact_mod_cast (by omega : 1 < J.card)
    have h2 : (J.card:ℝ) < r := by exact_mod_cast (by omega : J.card < r)
    have ht := add_le_add (sum_le_sum hbound)
      (sum_le_sum (s := univ \ J) fun i _ => (hw i).hi)
    rw [add_comm, sum_sdiff hsub] at ht
    simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,card_univ,Fintype.card_fin,
      Nat.cast_sub hr',hn] at ht
    rw [hn] at hs
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  have hj' := eq_of_subset_of_card_le hsub (by simp [hj])
  rw [hj',card_univ,Fintype.card_fin] at hbound
  rw [hn] at hs ⊢
  exact tight (u := fun _ => (↑r:ℝ)-1) (fun i => hbound i (mem_univ _)) (fun _ => rfl) hs

theorem boundary (K : Type) [Field K] [Fintype K] (hr : 2 ≤ r) (hd : 0 < d) :
    Boundary K r d := by
  intro V _ _ _ hn
  by_cases h : d = 1
  · subst d; rw [mul_one] at hn; exact line_boundary hr hn
  by_cases h' : r = 2
  · subst r; exact pair_boundary (by omega) hn
  exact large_boundary (by omega) (by omega) hn

end Width
