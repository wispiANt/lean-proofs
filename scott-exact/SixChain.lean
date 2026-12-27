module

public import SixLocal

@[expose] public section

/-! Join pointwise certificates while retaining an antitone upper
bound for the weighted price on every suffix of the probability mesh. -/
open Set
noncomputable section
namespace TwoColours.Six

def Chain (A B : ℕ → ℝ) (a b ha hb U V : ℝ) : Prop :=
  ∃ S : ℝ → ℝ, AntitoneOn S (Ico a b) ∧ (∀ v ∈ Ico a b, V ≤ S v ∧ S v ≤ U) ∧
    Segment (fun v h d R => 0 < v → Regular v h d ∧
      Local A B v h d R (growth v h d) (S v)) a b ha hb

namespace Chain
variable {A B : ℕ → ℝ} {a b c ha hb hc U V W d R E : ℝ}

theorem join (left : Chain A B a b ha hb U V) (right : Chain A B b c hb hc V W)
    (hab : a < b) (hbc : b < c) : Chain A B a c ha hc U W := by
  obtain ⟨L,hL,hl,sl⟩ := left
  obtain ⟨H,hH,hh,sh⟩ := right
  let S := fun v => if v < b then L v else H v
  refine ⟨S,?_,?_,Segment.join (hb := hb) ?_ ?_ hab hbc⟩
  · intro x hx y hy hxy
    unfold S
    rcases lt_or_ge y b with h|h
    · have h' := hxy.trans_lt h
      rw [ite_eq_left h,ite_eq_left h']
      exact hL ⟨hx.1,h'⟩ ⟨hy.1,h⟩ hxy
    rw [ite_eq_right (not_lt.mpr h)]
    split
    next h' => exact (hh y ⟨h,hy.2⟩).2.trans (hl x ⟨hx.1,h'⟩).1
    next h' => exact hH ⟨le_of_not_gt h',hx.2⟩ ⟨h,hy.2⟩ hxy
  · intro v hv
    unfold S
    split
    next h =>
      have h₁ := hh b ⟨le_rfl,hbc⟩
      have h₂ := hl v ⟨hv.1,h⟩
      exact ⟨(h₁.1.trans h₁.2).trans h₂.1,h₂.2⟩
    next h =>
      have h₁ := hl a ⟨le_rfl,hab⟩
      have h₂ := hh v ⟨le_of_not_gt h,hv.2⟩
      exact ⟨h₂.1,h₂.2.trans (h₁.1.trans h₁.2)⟩
  · exact sl.mono fun v hv _ _ _ hp => by simpa only [S,ite_eq_left hv.2] using hp
  · exact sh.mono fun v hv _ _ _ hp => by
      simpa only [S,ite_eq_right (not_lt.mpr hv.1)] using hp

theorem line (hab : a < b) (hd : d = (hb-ha)/(b-a)) (hVU : V ≤ U)
    (hp : ∀ v ∈ Ico a b, 0 < v →
      Regular v (ha+(v-a)*d) d ∧
      Local A B v (ha+(v-a)*d) d R (growth v (ha+(v-a)*d) d) U) :
    Chain A B a b ha hb U V :=
  ⟨fun _ => U,fun _ _ _ _ _ => le_rfl,fun _ _ => ⟨hVU,le_rfl⟩,
    Segment.line hab hd (R := R) hp⟩

lemma final_growth {v : ℝ} (hv : 0.60 ≤ v) (ht : v < 1) :
    growth v v 1 = (11*v-5)/(1-v) := by
  have h : ¬ v < 12/25 := by linarith
  have hp : 0 < v := by linarith
  have hq := sub_pos.mpr ht
  rw [growth,dt,tau,ite_eq_right h,ite_eq_right h]
  field_simp
  ring

private lemma tail_zero (j : ℕ) : Binomial.tail 5 j 0 = 0 := by
  unfold Binomial.tail
  rw [Finset.sum_eq_single 0]
  · simp [Binomial.prob]
  · intro i _ hi
    simp [Binomial.prob,zero_pow hi]
  · simp

/-- Beyond E the provisional coloring is integral. Only the ordinary
index-zero term survives, and is largest at the left endpoint. -/
theorem endpiece (hE : 0.60 ≤ E) (hE' : E < 1) (hc : 1/(11*E-5) ≤ A 0)
    (ha : ∀ j < 5, 0 ≤ A j) (hb : ∀ j < 5, 0 ≤ B j) :
    Chain A B E 1 E 1 0 0 := by
  apply line (d := 1) (R := 0) hE' (by rw [div_self (sub_pos.mpr hE').ne']) le_rfl
  intro v hv hp
  rw [mul_one,add_sub_cancel]
  have hq := sub_pos.mpr hv.2
  have hl := hE.trans hv.1
  have hd : 0 < 11*v-5 := by linarith
  have hg := final_growth hl hv.2
  refine ⟨⟨le_rfl,one_pos,by simp,hg.symm ▸ div_pos hd hq⟩,?_⟩
  have hy : y v v = 0 := by simp [y]
  have he : b6 v v (growth v v 1) = 1/(11*v-5) := by
    have h : ¬ v < 12/25 := by linarith
    rw [b6,a6,tau,ite_eq_right h,div_self (by positivity),hg]
    field_simp
  refine ⟨le_rfl,by rw [hy]; norm_num,fun h => False.elim ((lt_irrefl _) h),
    by simp,by norm_num [hy],by norm_num,?_,?_⟩
  · intro j hj
    rw [charge,hy,he,tail_zero]
    rcases eq_or_ne j 0 with h|h
    · subst j
      simpa [Binomial.prob] using
        (one_div_le_one_div_of_le (by linarith : 0 < 11*E-5)
          (by linarith [hv.1] : 11*E-5 ≤ 11*v-5)).trans hc
    simpa [Binomial.prob,h,zero_pow h] using ha j hj
  · intro j hj
    simpa [delay] using hb j hj

end Chain
end TwoColours.Six
