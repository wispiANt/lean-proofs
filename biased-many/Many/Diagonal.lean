module

public import Many.Measure

@[expose] public section

-- The cap rigidity argument is adapted from EF.SingleTheorem (Apache-2.0).
open Finset
namespace EF
variable {n r t : ℕ}

private theorem cap_le {C : PointSet n} {a b : ℕ} (ha : a ≤ C.card)
    (he : ball C a = ball C b) : a ≤ b := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq ha
  have h : A ∈ ball C a := mem_ball.mpr (by rw [inter_eq_left.mpr hA,hc])
  rwa [he,mem_ball,inter_eq_left.mpr hA,hc] at h

theorem constant_block (hr : 0 < r) (ht : t ≤ n) {l : ℕ} (hl : l ≤ n-t)
    {F : Family n} (h : Block t l (fun _ : Fin r => F)) :
    ∃ a, r*a ≤ n-t ∧ Shape r t a F := by
  obtain ⟨C,hC,a,ha,hf⟩ := h
  have small (i) : a i ≤ C.card := by
    have he := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ha.1
    omega
  let j : Fin r := ⟨0,hr⟩
  have eq (i) : a i = a j := by
    have he : ball C (a i) = ball C (a j) := by simpa using congrArg dual ((hf i).symm.trans (hf j))
    exact le_antisymm (cap_le (small i) he) (cap_le (small j) he.symm)
  have he : r*a j = n-t-l := by
    calc
      _ = ∑ _i : Fin r, a j := by simp
      _ = ∑ i, a i := sum_congr rfl fun i _ => (eq i).symm
      _ = _ := ha.1
  exact ⟨a j,by omega,C,by omega,hf j⟩

variable {p : ℝ}

theorem mu_strict (hp : 0 < p) (hu : p < 1) {F G : Family n} (h : F ⊂ G) :
    μ p F < μ p G := by
  have hn := sub_pos.mpr hu
  unfold μ
  rw [← sum_sdiff h.1]
  exact lt_add_of_pos_left _ (sum_pos (fun _ _ => by positivity)
    (sdiff_nonempty.mpr (not_subset.mpr (exists_of_ssubset h))))

theorem short_result (hr : 0 < r) (hn : t ≤ n) (hp : 0 < p) (hu : p < 1)
    (hs : n-t < r) : DiagonalResult p r n t := by
  refine ⟨diagonal_attained hr hn hp, fun F h => ?_⟩
  have hb := small_support hs ((cross_iff hn _).mp h)
  obtain ⟨U,hsu,_,hc⟩ := exists_subsuperset_card_eq
    (subset_univ ((dual F).biUnion id)) hb (by simp)
  have hg : Shape r t 0 (omissions Uᶜ 0) := by
    refine ⟨Uᶜ,?_,rfl⟩
    rw [card_compl,Fintype.card_fin,hc]
    simp [Nat.sub_sub_self hn]
  have sub : F ⊆ omissions Uᶜ 0 := by
    intro X hx
    simp only [omissions,mem_filter,mem_univ,true_and,Nat.le_zero,card_eq_zero,
      sdiff_eq_empty_iff_subset]
    intro x he
    by_contra hx'
    exact mem_compl.mp he (hsu (mem_biUnion.mpr ⟨Xᶜ,by simpa using hx,mem_compl.mpr hx'⟩))
  have e : topV p r n t = V p r t 0 := by simp [topV,best,Nat.div_eq_of_lt hs]
  have ev := (hg.value hp).trans e.symm
  have strict (hne : F ≠ omissions Uᶜ 0) :=
    (mu_strict hp hu (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩)).trans_eq ev
  refine ⟨?_,?_,?_⟩
  · by_cases he : F = omissions Uᶜ 0
    · exact (he ▸ ev : μ p F = topV p r n t).le
    exact (strict he).le
  · intro he
    have eq : F = omissions Uᶜ 0 := by_contra fun hne => (strict hne).ne he
    exact ⟨0,Nat.zero_le _,e.symm,eq.symm ▸ hg⟩
  · rintro ⟨i,_,hv,hg'⟩
    exact (hg'.value hp).trans hv

theorem short_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    n-t < r → DiagonalResult p r n t := by
  exact short_result (by omega) hn (by linarith) hp'

theorem complete_value (hr : 0 < r) (i : ℕ) :
    P p r t (t+r*i) = V p r t i ^ r := by
  simp [P,V,Nat.mul_div_cancel_left _ hr]

theorem diagonal_of_product (hr : 0 < r) (hn : t ≤ n) (hp : 0 < p) (hu : p < 1)
    (prod : ProductResult p r n t) (hc : Complete p r n t) :
    DiagonalResult p r n t := by
  obtain ⟨i,hi,he⟩ := hc
  obtain ⟨G,hg⟩ := shape_exists hr hn hi
  rw [complete_value hr,← hg.value hp] at he
  have hq := sub_pos.mpr hu
  have pos (F : Family n) : 0 ≤ μ p F := sum_nonneg fun _ _ => by positivity
  have bound (F : Family n) (h : Cross t (fun _ : Fin r => F)) : μ p F ≤ μ p G := by
    have le := (prod.2 _ h).1
    rw [prod_const,card_univ,Fintype.card_fin,← he] at le
    exact le_of_not_gt fun hlt => (pow_lt_pow_left₀ hlt (pos G) hr.ne').not_ge le
  obtain ⟨H,hH,eh⟩ := diagonal_attained hr hn hp
  have eg : μ p G = topV p r n t := by
    refine le_antisymm ?_ (eh.symm.trans_le (bound H hH))
    rw [hg.value hp]
    exact le_sup' (V p r t) (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨⟨G,hg.cross hn,eg⟩,fun F h => ⟨(bound F h).trans_eq eg,?_,?_⟩⟩
  · intro eq
    obtain ⟨l,hl,_,hb⟩ := (prod.2 _ h).2.mp (by
      rw [prod_const,card_univ,Fintype.card_fin,eq,← eg,he])
    obtain ⟨a,ha,hs⟩ := constant_block hr hn hl hb
    rw [Nat.mul_comm] at ha
    exact ⟨a,(Nat.le_div_iff_mul_le hr).mpr ha,(hs.value hp).symm.trans eq,hs⟩
  · rintro ⟨a,_,hv,hs⟩
    exact (hs.value hp).trans hv

theorem complete_of_divisible (hr : 0 < r) (hn : t ≤ n) (hm : Models p r n t)
    (hd : r ∣ n-t) : Complete p r n t := by
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup' (s := range (n-t+1)) ⟨0,by simp⟩
    (fun l => P p r t (n-l))
  obtain h | ⟨a,ha,ea⟩ := hm.2.2.1 l (mem_filter.mpr ⟨hl,he.symm⟩)
  · exact (h.2 hd).elim
  have hi := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)
  have hle := (Nat.le_div_iff_mul_le hr).mp hi
  rw [Nat.mul_comm] at hle
  refine ⟨a,hi,?_⟩
  rw [show t+r*a = n-l by omega]
  exact he.symm
end EF
