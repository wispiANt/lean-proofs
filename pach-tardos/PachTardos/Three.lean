module

public import PachTardos.PairTies

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

variable {d : Sizes n}

lemma Triple.rigid (hp : capped p) (ht : 2 ≤ t) (h : Triple p t s)
    (ha : a.val = t+2*s) (hb : b.val = t+2*s+1)
    (hint : odds p a < odds p b → 1+odds p a ≤ odds p b) :
    s = 0 ∧ 1+odds p a = odds p b ∧
      (∑ j ∈ first n t, odds p j) = odds p a * odds p b := by
  let I := first n (t+2*s)
  let w := odds p
  have h2 := h.2.2
  rw [show t+2*s+2 = t+2*(s+1) by omega] at h2
  have hv := (h.1.single hp).eq (h2.single hp)
  have hr : total w I (s+1) = w a * w b * total w I s := by
    have he := G_change hp ha hb
    rw [hv,sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (factor_pos hp _).ne')
  have he := (left_eq hp ha).mp (h.1.eq h.2.1)
  have hw : ∀ i ∈ I, 1 ≤ w i := fun i _ => odds_unit hp i
  have hc : I.card = t+2*s := first_card (by omega)
  have hu := total_pos hw (show s ≤ I.card by omega)
  have hf := prefix_pos hw s
  have hpa : 0 < w a := zero_lt_one.trans_le (odds_unit hp _)
  have hpb : 0 < w b := zero_lt_one.trans_le (odds_unit hp _)
  have hl := left_high hp ht ha (h.1.eq h.2.1).le
  change w a*w a*total w I s < total w I (s+1) at hl
  rw [hr] at hl
  have hh : 1+w a ≤ w b := hint (lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_right hl hu.le) hpa.le)
  change w a*(1+w a)*total w I s*F w I (s+1) =
    total w I (s+1)*(F w I (s+1)+w a*F w I s) at he
  rw [hr] at he
  have h3 : (1+w a)*F w I (s+1) = w b*(F w I (s+1)+w a*F w I s) := by
    apply mul_left_cancel₀ (mul_pos hpa hu).ne'
    linarith only [he]
  have hs : s = 0 := by
    by_contra hn
    have hf' : 0 < F w I s := by
      cases s with
      | zero => contradiction
      | succ s => exact prefix_pos hw _
    linarith only [h3,mul_le_mul_of_nonneg_right hh hf.le,mul_pos hpb (mul_pos hpa hf')]
  have h4 : 1+w a = w b := by simpa [hs] using h3
  refine ⟨hs,h4,?_⟩
  have hh' := mark w (first n t) 0
  simp at hh'
  simpa [I,hs,← hh'] using hr

lemma triple_zero (hp : capped p) (ht : 2 ≤ t) (ha : a.val = t) (hb : b.val = t+1)
    (he : 1+odds p a = odds p b) (hv : (∑ j ∈ first n t, odds p j) = odds p a * odds p b) :
    Triple p t 0 := by
  have h0 : total (odds p) (first n t) 1 = odds p a * odds p b := by
    simpa [hv] using (mark (odds p) (first n t) 0).symm
  have h1 : G p t (0+1) = G p t 0 := by
    apply sub_eq_zero.mp
    rw [G_change hp (a := a) (b := b) (by simpa) (by simpa)]
    simp [h0]
  have h2 : P p t (t+2*0) = P p t (t+2*0+1) := by
    apply (left_eq hp (a := a) (s := 0) (t := t) (by simpa)).mpr
    simp [h0,he]
  have h3 : P p t (t+2*(0+1)) = P p t (t+2*0+1) := by
    rw [← h2,P_even,P_even,h1]
  have hw := Dominates.win hp ht (s := 0) ⟨by omega,h2.le,fun _ => h3.le⟩
  have aux (m) (hm : t ≤ m) (hn : m ≤ n) (he : P p t m = P p t (t+2*0+1)) :
      winsPair p t m := ⟨hm,hn,fun _ h h' => (hw.2.2 _ h h').trans he.ge⟩
  exact ⟨aux _ (by omega) (by omega) h2,hw,aux _ (by omega) (by omega) h3⟩

theorem threeWay_proof : ThreeWay := by
  intro n d t hd ht hn
  have hp := prob_capped hd
  have hsum : (∑ j ∈ first n t, odds (prob d) j) =
      ((∑ j ∈ first n t, (d j - 1) : ℕ) : ℝ) := by simp [odds_integral hd]
  have aux (s) (h : Triple (prob d) t s) :
      s = 0 ∧ ∃ i j : Fin n, i.val = t ∧ j.val = t+1 ∧ d j = d i+1 ∧
        (∑ k ∈ first n t, (d k - 1)) = (d i - 1)*d i := by
    have hn' := h.2.2.2.1
    let i : Fin n := ⟨t+2*s,by omega⟩
    let j : Fin n := ⟨t+2*s+1,by omega⟩
    have hi := hd.2 i
    have hj := hd.2 j
    obtain ⟨hs,he,hv⟩ := h.rigid (a := i) (b := j) hp ht rfl rfl (by
      rw [odds_integral hd,odds_integral hd];norm_cast;omega)
    rw [odds_integral hd,odds_integral hd] at he
    rw [hsum,odds_integral hd,odds_integral hd] at hv
    norm_cast at he hv
    have hh : d j - 1 = d i := by omega
    rw [hh] at hv
    exact ⟨hs,i,j,by simp [i,hs],by simp [j,hs],by omega,hv⟩
  dsimp only
  rw [three_iff hp ht hn]
  constructor
  · constructor
    · rintro ⟨s,h⟩;exact (aux s h).2
    rintro ⟨i,j,hi,hj,he,hv⟩
    have hl := hd.2 i
    refine ⟨0,triple_zero hp ht hi hj ?_ ?_⟩
    · rw [odds_integral hd,odds_integral hd];norm_cast;omega
    rw [hsum,odds_integral hd,odds_integral hd,hv,he,Nat.add_sub_cancel,Nat.cast_mul]
  rintro ⟨s,h⟩
  simpa [(aux s h).1] using h.list hp ht
end PT
