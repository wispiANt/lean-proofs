module

-- Section induction adapted from EF.WeightedAssembly and WeightedReduction
-- (Apache-2.0), using the new saturation and frequency theorems.
public import Many.Exhaust

@[expose] public section


open Finset
namespace EF.Weighted
variable {r n t : ℕ} {p : ℝ}

def Saturated (p : ℝ) (r n t : ℕ) : Prop :=
  ∀ m < n, t ≤ m → ∀ (G : Fin r → Family (m+1)) (K : Fin r → ℕ),
    UnionBound (m+1-t) G → (∀ i, (G i).Nonempty) →
    (∀ i, Downward (G i)) → (∀ i, Right (G i)) →
    M (odds p) r (m+1) t ≤ N (odds p) G →
    (∀ i, freq (odds p) (G i) ≤ 27/100/r) →
    (∀ i, ThreeWise.Peak (G i) (2*r) (K i)) →
    (∑ i, K i) = m+1-t → (∀ i, ThreeWise.Reflection (G i) (K i)) →
    (∏ i, S (odds p) (m+1) (K i)) ≤ N (odds p) G →
    ∀ i, G i ⊆ ball univ (K i)

theorem shifted_induction (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (hp : 1/2 < p) (hu' : p < 1) (hc : 5/2 ≤ r*(1-p))
    (sat : Saturated p r n t) : Goal (odds p) r n t := by
  let q := odds p
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hr6 : 6 ≤ r := by
    by_contra! hn
    have h5 : (r:ℝ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
    linarith [mul_le_mul_of_nonneg_right h5 (sub_pos.mpr hu').le]
  have hc' : 5 ≤ 2*r*q := by
    unfold q odds
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith
  change Goal q r n t
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n
    · have prev := ih h (fun m hm => sat m (by omega))
      apply from_shifted hq hr ht hn
      intro G hu ne hd hs hb
      obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => freq q (G i))
        ⟨⟨0,by omega⟩,mem_univ _⟩
      by_cases he : weight q (absent (G j)) ≤ weight q (present (G j))
      · exact free_induction hq (by omega) h prev hu ne hd hb j he
      have b := section_frequency hq (by omega) h prev hu hb ne j (fun i => hj i (mem_univ _))
      have hl : (1+q)*freq q (G j) < q := by
        unfold freq
        rw [← mul_div_assoc,div_lt_iff₀ (positive hq (ne j)),section_weight]
        linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge he) hq]
      have hf (i) := (hj i (mem_univ _)).trans (section_small hp hu' hc hl b).le
      have emp (i) : ∅ ∈ G i := by
        obtain ⟨X,hx⟩ := ne i
        exact hd i X hx _ (empty_subset _)
      choose K hk using fun i => ThreeWise.peak_exists (emp i) (2*r)
      have eq := exhaust hr6 hq hc' hs hd ne hf hk hu hb
      have ref := ThreeWise.General.reflect hr hu hs hk eq
      have cover := sat n (by omega) h G K hu ne hd hs hb hf hk eq ref
        ((balls_dom hq (by omega) eq.le).trans hb)
      exact ⟨0,by omega,univ,by simp,K,by omega,cover⟩
    rw [show t = n+1 by omega]
    intro G hu ne hd _
    refine ⟨0,by simp,univ,by simp,fun _ => 0,by simp,?_⟩
    intro i A ha
    choose X hx using ne
    have hh := hu (Function.update X i A) (fun j => by
      by_cases he : j = i
      · subst j;simpa
      simpa [he] using hx j)
    have le : A ⊆ univ.biUnion (Function.update X i A) :=
      fun x h => mem_biUnion.mpr ⟨i,mem_univ _,by simpa⟩
    exact mem_ball.mpr ((card_le_card inter_subset_left).trans
      ((card_le_card le).trans (hh.trans (by omega))))

theorem topP_normal (hr : 0 < r) (hp : 0 < p) :
    topP p r n t = p^(n*r)*M (odds p) r n t := by
  let f := fun l => P p r t (n-l)
  obtain ⟨l,hl⟩ := exists_peak (n-t) f
  have he : peaks (n-t) f = peaks (n-t) (score (odds p) r n t) :=
    peaks_scale (show 0 < p^(n*r) by positivity) fun i hi =>
      (product_normal hp hr (by omega)).symm
  have h := (mem_filter.mp hl).2
  have le := (peak_iff.mp hl).1
  rw [he] at hl
  exact h.symm.trans ((product_normal hp hr (by omega)).symm.trans
    (congrArg (p^(n*r)*·) (mem_filter.mp hl).2))

theorem product_of_saturated (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (hp : 1/2 < p) (hu : p < 1) (hc : 5/2 ≤ r*(1-p))
    (sat : Saturated p r n t) : ProductResult p r n t := by
  have h0 : 0 < p := by linarith
  have hq : 0 < odds p := div_pos (by linarith) h0
  have hrp : 0 < r := by omega
  refine ⟨product_attained hrp hn h0,fun F hf => ?_⟩
  let H := fun i => dual (F i)
  have hb : UnionBound (n-t) H := (cross_iff hn _).mp hf
  have goal := shifted_induction hr ht hn hp hu hc sat
  have le := upper hq hrp goal hb
  have e : (∏ i, μ p (F i)) = p^(n*r)*N (odds p) H := by
    simp_rw [measure_dual h0]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
    rfl
  refine ⟨e.trans_le ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq
    (topP_normal hrp h0).symm),?_,?_⟩
  · intro he
    rw [e,topP_normal hrp h0] at he
    have eq := mul_left_cancel₀ (by positivity : p^(n*r) ≠ 0) he
    obtain ⟨_,l,hl,sc,bl⟩ := exact_cover hq hrp eq.ge (all_cover hq goal hb eq.ge)
    refine ⟨l,hl,?_,by simpa only [H,dual_dual] using bl⟩
    rw [← product_normal h0 hrp (by omega : l ≤ n),sc,topP_normal hrp h0]
  · rintro ⟨l,hl,he,hbl⟩
    rw [hbl.measure hrp (by omega) h0,product_normal h0 hrp (by omega),he]

theorem product_first (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (hp : 1/2 < p) (hu : p < 1) (hc : 5/2 ≤ r*(1-p))
    (hs : n-t ≤ 1) : ProductResult p r n t := by
  apply product_of_saturated hr ht hn hp hu hc
  intro m hm h G K _ _ _ _ _ _ _ eq ref _ i X hx
  rw [mem_ball,inter_univ]
  have hk := (single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq eq
  by_contra! he
  have z := (ref i (X.card-K i) (by omega)).2 (by omega)
  have pos : 0 < ThreeWise.count (G i) (K i+(X.card-K i)) :=
    card_pos.mpr ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,hx⟩⟩
  omega
end EF.Weighted
