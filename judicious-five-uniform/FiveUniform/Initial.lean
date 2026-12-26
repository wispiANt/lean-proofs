module

public import FiveUniform.Prefix

@[expose] public section

section

open Finset
noncomputable section
namespace RankFive
variable {V : Type*} [DecidableEq V]

def piece (I X : Finset V) (n : ℕ) (m : ℕ) : ℝ :=
  if I.card = n ∧ I ⊆ X then 1 / (m:ℝ) else 0

def sliceW (E : Family V) (K X : Finset V) (n m : ℕ) :=
  ∑ e ∈ E, piece (e ∩ K) X n m

lemma slice_nn (E : Family V) (K X : Finset V) (n m : ℕ) : 0 ≤ sliceW E K X n m := by
  apply sum_nonneg
  intro e _
  unfold piece
  split <;> positivity

def weights (E : Family V) (K : Finset V) (m : ℕ) (X : Finset V) : Weights :=
  ⟨sliceW E K X 1 m,sliceW E K X 2 m,sliceW E K X 3 m,sliceW E K X 4 m,
   slice_nn ..,slice_nn ..,slice_nn ..,slice_nn ..⟩

lemma piece_sum (K I : Finset V) (n m r : ℕ) (hi : I ⊆ K) (hn : n ≤ r) :
    ∑ X ∈ K.powersetCard r, (piece I X n m + piece I (K \ X) n m) =
      (((K.card-n).choose (r-n) : ℝ) + (K.card-n).choose r) * piece I K n m := by
  by_cases h : I.card = n
  · have H : ((K.powersetCard r).filter fun X => I ⊆ K \ X) = (K \ I).powersetCard r := by
      ext X
      simp only [mem_filter,mem_powersetCard]
      have hs (A B : Finset V) : A ⊆ K \ B ↔ A ⊆ K ∧ Disjoint A B := by
        simp only [subset_iff,mem_sdiff,disjoint_left]
        grind
      rw [hs,hs,disjoint_comm]
      tauto
    simp only [piece,h,true_and,ite_eq_left hi,sum_add_distrib,← sum_filter,sum_const,
      H,card_filter_powersetCard_subset I K r hi (by omega),card_powersetCard,
      card_sdiff_of_subset hi,nsmul_eq_mul,add_mul]
  · simp [piece,h]

def frequency (k n : ℕ) : ℝ :=
  (((k-n).choose (k/2-n) : ℝ) + (k-n).choose (k/2)) / k.choose (k/2)

lemma slice_sum (E : Family V) (K : Finset V) (n m : ℕ) (hn : n ≤ K.card/2) :
    ∑ X ∈ K.powersetCard (K.card/2), (sliceW E K X n m + sliceW E K (K \ X) n m) =
      ((K.powersetCard (K.card/2)).card : ℝ) * frequency K.card n * sliceW E K K n m := by
  unfold sliceW frequency
  rw [card_powersetCard, mul_div_cancel₀ _ (by exact_mod_cast
    (Nat.choose_pos (Nat.div_le_self K.card 2)).ne'),mul_sum]
  simp only [← sum_add_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => piece_sum K _ n m _ inter_subset_right hn

lemma avg_dot (E : Family V) (K : Finset V) (m : ℕ)
    (hk : K.card = 16 ∨ K.card = 26) (i j k l : ℝ) :
    ∃ X, (weights E K m X).dot i j k l + (weights E K m (K \ X)).dot i j k l ≤
      (weights E K m K).dot (i*frequency K.card 1) (j*frequency K.card 2)
        (k*frequency K.card 3) (l*frequency K.card 4) := by
  let S := K.powersetCard (K.card/2)
  have hS : S.Nonempty := card_pos.mp (by
    rw [show S = _ from rfl,card_powersetCard]
    exact Nat.choose_pos (Nat.div_le_self _ _))
  by_contra! h
  have H := sum_lt_sum_of_nonempty hS (fun X _ => h X)
  simp only [Weights.dot,weights,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at H
  have a := slice_sum E K 1 m (by omega)
  have b := slice_sum E K 2 m (by omega)
  have c := slice_sum E K 3 m (by omega)
  have d := slice_sum E K 4 m (by omega)
  simp only [sum_add_distrib] at a b c d
  unfold S at H
  linarith only [H,congrArg (i * ·) a,congrArg (j * ·) b,congrArg (k * ·) c,congrArg (l * ·) d]

lemma avg_prefix (E : Family V) (K : Finset V) (m : ℕ) (τ : ℝ)
    (hs : (K.card = 16 ∧ (τ > 0 → 999/1000 * τ ≤ 14/100 ∧
      16*(999/1000)*τ ≤ (weights E K m K).dot 1 2 3 4)) ∨
      (K.card = 26 ∧ (τ > 0 → 238/100 + 9*(999/1000)*τ ≤ (weights E K m K).dot 1 2 3 4))) :
    PrefixBounds (weights E K m) (fun X => weights E K m (K \ X)) (weights E K m K) τ := by
  rcases hs with ⟨h,H⟩|⟨h,H⟩
  · refine .inl ⟨fun i j k l => ?_,H⟩
    obtain ⟨X,hX⟩ := avg_dot E K m (.inl h) i j k l
    refine ⟨X,hX.trans ?_⟩
    rw [h]
    norm_num [frequency,Nat.choose,Weights.dot]
    linarith
  · refine .inr ⟨fun i j k l => ?_,H⟩
    obtain ⟨X,hX⟩ := avg_dot E K m (.inr h) i j k l
    refine ⟨X,hX.trans ?_⟩
    rw [h]
    norm_num [frequency,Nat.choose,Weights.dot]
    linarith

lemma all_red (E : Family V) (K : Finset V) (m : ℕ) :
    ∃ x, weights E K m x = weights E K m K ∧ (weights E K m (K \ x)).dot 1 1 1 1 = 0 := by
  refine ⟨K,rfl,?_⟩
  have h (n : ℕ) (hn : n ≠ 0) : sliceW E K ∅ n m = 0 := by
    refine sum_eq_zero fun e _ => ?_
    unfold piece
    rw [ite_eq_right]
    rintro ⟨h1,h2⟩
    simp at h2
    simp [h2,Ne.symm hn] at h1
  simp [Weights.dot,weights,h]

lemma fourth (E : Family V) (K : Finset V) (m : ℕ) (X : Finset V) :
    (weights E K m X).d + (weights E K m (K \ X)).d ≤ (weights E K m K).d := by
  simp only [weights,sliceW,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hs : e ∩ K ⊆ K := inter_subset_right
  by_cases h : (e ∩ K).card = 4
  · have hn : ¬ (e ∩ K ⊆ X ∧ e ∩ K ⊆ K \ X) := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (e ∩ K).card by omega)
      exact fun ⟨a,b⟩ => (mem_sdiff.mp (b hi)).2 (a hi)
    simp only [piece,h,hs,and_self,true_and,ite_true]
    have h0 : (0:ℝ) ≤ 1 / (m:ℝ) := by positivity
    split_ifs <;> grind
  · simp [piece,h]

lemma layer_totals (E : Family V) (K : Finset V) (m : ℕ)
    (he : ∀ e ∈ E, (e ∩ K).card ≤ 4) :
    let w := weights E K m K
    (sliceW E K K 0 m + w.a + w.b + w.c + w.d = E.card / (m:ℝ)) ∧
    w.dot 1 2 3 4 = (∑ e ∈ E, ((e ∩ K).card : ℝ)) / m := by
  have H : E.card / (m:ℝ) = ∑ _e ∈ E, 1 / (m:ℝ) := by simp [div_eq_mul_inv]
  simp only [Weights.dot,weights,sliceW,H,← sum_add_distrib,mul_sum]
  constructor
  · refine sum_congr rfl fun e h => ?_
    have hh := he e h
    have hs : e ∩ K ⊆ K := inter_subset_right
    interval_cases hc : (e ∩ K).card <;> norm_num [piece,hc,hs]
  · rw [sum_div]
    refine sum_congr rfl fun e h => ?_
    have hh := he e h
    have hs : e ∩ K ⊆ K := inter_subset_right
    interval_cases hc : (e ∩ K).card <;> norm_num [piece,hc,hs] <;> ring

def start (K X : Finset V) (P : ℝ) (i : V) : ℝ :=
  if i ∈ K then if i ∈ X then 1 else 0 else P

lemma flip_start (K X : Finset V) (P : ℝ) :
    flip (start K X P) = start K (K \ X) (1-P) := by
  funext i
  by_cases h : i ∈ K <;> by_cases hx : i ∈ X <;> simp [flip,start,h,hx]

lemma start_mass (E : Family V) (K X : Finset V) (m : ℕ) (P : ℝ)
    (hu : Uniform E) (he : ∀ e ∈ E, (e ∩ K).card ≤ 4) :
    (weights E K m X).load (sliceW E K K 0 m) P = 32 * (mass E (start K X P) / m) := by
  simp only [Weights.load,weights,sliceW,mass,sum_div,sum_mul,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun e h => ?_
  rw [← prod_inter_mul_prod_sdiff e K]
  have h1 : ∏ i ∈ e ∩ K, start K X P i = if e ∩ K ⊆ X then 1 else 0 := by
    split
    next H => exact prod_eq_one fun i hi => by simp [start,(mem_inter.mp hi).2,H hi]
    next H =>
      obtain ⟨i,hi,hx⟩ := not_subset.mp H
      exact prod_eq_zero hi (by simp [start,(mem_inter.mp hi).2,hx])
  have h2 : ∏ i ∈ e \ K, start K X P i = P ^ (5-(e ∩ K).card) := by
    have hec := card_sdiff_add_card_inter e K
    rw [hu e h] at hec
    rw [show 5-(e ∩ K).card = (e \ K).card by omega,← prod_const]
    exact prod_congr rfl fun i hi => by simp [start,(mem_sdiff.mp hi).2]
  rw [h1,h2]
  have hh := he e h
  have hs : e ∩ K ⊆ K := inter_subset_right
  by_cases h0 : (e ∩ K).card = 0
  · simp [piece,card_eq_zero.mp h0]; ring
  have hh' : 1 ≤ (e ∩ K).card := by omega
  interval_cases hc : (e ∩ K).card <;> by_cases hx : e ∩ K ⊆ X <;>
    norm_num [piece,hc,hs,hx] <;> ring
end RankFive
end

end

section

open Finset
noncomputable section
namespace RankFive
variable {V : Type*} [DecidableEq V]

lemma initial (E : Family V) (K : Finset V) (hE : Uniform E) (hm : 0 < E.card)
    (τ L : ℝ) (ht : 0 ≤ τ) (hl : L ∈ Set.Icc (0:ℝ) (1/10))
    (he : L*(1-L)^2 = 18/5 * τ^2)
    (hs : let F := E \ internal E K
          let s := (∑ e ∈ F, ((e ∩ K).card : ℝ)) / E.card
          (K.card = 16 ∧ (τ > 0 → 999/1000 * τ ≤ 14/100 ∧ 16*(999/1000)*τ ≤ s)) ∨
          (K.card = 26 ∧ (τ > 0 → 238/100 + 9*(999/1000)*τ ≤ s))) :
    let F := E \ internal E K
    ∃ p : V → ℝ, ∃ P ∈ Set.Icc (0:ℝ) 1, box p ∧
      (∀ i ∈ K, fixed p i) ∧ (∀ i ∉ K, p i = P) ∧
      32 * mass F p ≤ (1-L)*E.card ∧ 32 * mass F (flip p) ≤ (1-L)*E.card := by
  let F := E \ internal E K
  have hu : Uniform F := fun e h => hE e (mem_sdiff.mp h).1
  have h4 : ∀ e ∈ F, (e ∩ K).card ≤ 4 := by
    intro e h
    have hh : e ∩ K ⊂ e := by
      refine ⟨inter_subset_left,fun hh => (mem_sdiff.mp h).2 ?_⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,hh.trans inter_subset_right⟩
    have := card_lt_card hh
    rw [hu e h] at this
    omega
  let m := E.card
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let w := weights F K m K
  obtain ⟨htot,hdot⟩ := layer_totals F K m h4
  let a := sliceW F K K 0 m
  let b := 1 - F.card / (m:ℝ)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hm').mpr
    (Nat.cast_le.mpr (card_le_card (sdiff_subset : F ⊆ E))))
  have ha : 0 ≤ a := slice_nn ..
  have hsum : a+b + w.a + w.b + w.c + w.d = 1 := by
    unfold a b w
    linarith
  have havg := avg_prefix F K m τ (by rw [hdot]; exact hs)
  obtain ⟨X,P,hP,hP',hr,hb'⟩ := prefixChoice _ _ w (a+b) τ L (add_nonneg ha hb)
    hsum ht hl.1 hl.2 he (all_red F K m) (fourth F K m) havg
  have go (Y : Finset V) (Q : ℝ) (hq : 0 ≤ Q)
      (h : (weights F K m Y).load (a+b) Q ≤ 1-L) :
      32 * mass F (start K Y Q) ≤ (1-L)*E.card := by
    apply (div_le_iff₀ hm').mp
    rw [mul_div_assoc,← start_mass F K Y m Q hu h4]
    change (weights F K m Y).load a Q ≤ _
    unfold Weights.load at *
    linarith only [h,mul_nonneg hb (pow_nonneg hq 5)]
  refine ⟨start K X P,P,⟨hP,hP'⟩,?_,?_,?_,go X P hP hr,?_⟩
  · intro i
    unfold start
    split_ifs <;> simp [hP,hP']
  · intro i hi
    by_cases hx : i ∈ X <;> simp [fixed,start,hi,hx]
  · intro i hi
    simp [start,hi]
  · rw [flip_start]
    exact go _ _ (sub_nonneg.mpr hP') hb'
end RankFive
end

end
