module

public import Chord.IndependentFractionalTail
public import Chord.IndependentEqualRanges

@[expose] public section

/-! The two fractional vertex types in dimension six cannot maximize
acceptance. Equal-range variation gives two parameters, and the
certified strict comparison with the zero-quota candidate excludes both. -/

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

set_option maxHeartbeats 400000 in
theorem weighted_maximum_no_fractional_six (p : Fin 6 → I)
    {w : Fin 6 → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    {c x b : ℝ} (hc : 1 ≤ c) (hx : x ∈ Ioo 0 (6 : ℝ))
    (hdef : x ≤ (∑ i, (p i : ℝ)*w i)-c*b)
    (hred : ExcludesReducedDimension 5 c x
      (independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b))
    (hmax : ∀ p' : Fin 6 → I, x ≤ (∑ i, (p' i : ℝ)*w i)-c*b →
      independentLowerTail (fun i => weightedBernoulliUnit (p' i) (hw i)) b ≤
        independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b)
    (hval : V 6 c (x/c) ≤ independentLowerTail (fun i => weightedBernoulliUnit (p i) (hw i)) b)
    (hb : b = 2 ∨ b = 8/3) (P : Finset (Fin 6)) (hP : P.card = 2)
    (hunit : ∀ i ∈ P, w i = 1) (hfrac : ∀ i ∉ P, w i = 2/3) : False := by
  classical
  let μ (i : Fin 6) := weightedBernoulliUnit (p i) (hw i)
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hP
  obtain ⟨e,he₀,he₁⟩ := exists_pair_perm_to_front hij
  let a := p i
  let q := p (e ((0 : Fin 4).succ.succ))
  have hwi : w i = 1 := hunit i (by simp)
  have hwj : w j = 1 := hunit j (by simp)
  have hws (k : Fin 4) : w (e k.succ.succ) = 2/3 := by
    apply hfrac
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have hz := e.injective (h.trans he₀.symm)
      have hz' := congrArg Fin.val hz
      simp at hz'
    · have hz := e.injective (h.trans he₁.symm)
      have hz' := congrArg Fin.val hz
      simp at hz'
  have heq := weighted_maximum_equal_parameters_of_equal_ranges_of_reduction (n := 4)
    p hw hc hx hdef hred hmax
  have hj : p j = a := heq j i (hwj.trans hwi.symm)
  have hs (k : Fin 4) : p (e k.succ.succ) = q :=
    heq _ _ ((hws k).trans (hws 0).symm)
  have hint := weighted_maximum_parameters_interior_of_reduction (n := 4) p hw hc hx hdef hred
  obtain ⟨T,hT,hquota⟩ : ∃ T : ℕ, (T = 6 ∨ T = 8) ∧ b = (T : ℝ)/3 := by
    rcases hb with rfl | rfl
    · exact ⟨6,Or.inl rfl,by norm_num⟩
    · exact ⟨8,Or.inr rfl,by norm_num⟩
  have htail : independentLowerTail μ b = fractionalVertexTail T a q := by
    rw [← reindex_independentLowerTail μ e b, hquota]
    apply independentLowerTail_fractional_front
    · change Ber(w (e 0),0,p (e 0)) = Ber((1 : ℝ),0,a)
      rw [he₀,hwi]
    · change Ber(w (e 1),0,p (e 1)) = Ber((1 : ℝ),0,a)
      rw [he₁,hwj,hj]
    · intro k
      change Ber(w (e k.succ.succ),0,p (e k.succ.succ)) = Ber((2/3 : ℝ),0,q)
      rw [hws,hs]
    · exact hT
  have hmean : (∑ l, (p l : ℝ)*w l) = 2*(a : ℝ)+8*(q : ℝ)/3 := by
    rw [← e.sum_comp (fun l => (p l : ℝ)*w l), Fin.sum_univ_succ, Fin.sum_univ_succ]
    change (p (e 0) : ℝ)*w (e 0) + ((p (e 1) : ℝ)*w (e 1) +
      ∑ k : Fin 4, (p (e k.succ.succ) : ℝ)*w (e k.succ.succ)) = _
    simp only [he₀, he₁, hwi, hwj, hj, hws, hs, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (a : ℝ)+((a : ℝ)+4*((q : ℝ)*(2/3))) = _
    ring
  have hz : 0 ≤ b := by rcases hb with rfl | rfl <;> norm_num
  have hδ : x ≤ 2*(a : ℝ)+8*(q : ℝ)/3-(T : ℝ)/3 := by
    rw [← hmean, ← hquota]
    linarith only [hdef, mul_le_mul_of_nonneg_right hc hz]
  have hbase : 0 ≤ 1-(2*(a : ℝ)+8*(q : ℝ)/3-(T : ℝ)/3)/6 := by
    rw [← hmean, ← hquota]
    have hsum : (∑ l, (p l : ℝ)*w l) ≤ 6 := by
      calc
        _ ≤ ∑ _l : Fin 6, (1 : ℝ) :=
          Finset.sum_le_sum fun l _ => (μ l).mean_mem.2
        _ = _ := by simp
    linarith only [hsum,hz]
  have hstrict := fractional_vertex_strict hT a.2.1 (hint i).2 q.2.1 (hint _).2
  have hV : (1-x/6)^6 ≤ V 6 c (x/c) := by
    have hc₀ := zero_lt_one.trans_le hc
    have he : c*(x/c) = x := mul_div_cancel₀ _ hc₀.ne'
    have hk : c*((0 : ℕ)+(x/c)) ≤ (6 : ℕ) := by simpa [he] using hx.2.le
    have hh : candidate 6 c (x/c) 0 ≤ V 6 c (x/c) := le_csSup (feasible_bounded (d := 6) hc (div_pos hx.1 hc₀))
      (mem_insert_of_mem _ ⟨0,hk,rfl⟩)
    simpa [candidate_zero_formula, he] using hh
  rw [htail] at hval
  apply hstrict.not_ge
  apply le_trans _ (hV.trans hval)
  exact pow_le_pow_left₀ hbase (by linarith only [hδ]) 6

end Chord
