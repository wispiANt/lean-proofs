module

public import FiveUniform.Rounding

@[expose] public section

section

namespace RankFive
variable {V : Type*} [DecidableEq V]
def internal (E : Family V) (K : Finset V) := E.filter (· ⊆ K)
end RankFive

end

section

open Finset
namespace RankFive

private lemma fifth (m : ℝ) (hm : 0 ≤ m) :
    (m ^ (1/5:ℝ)) ^ 5 = m ∧ (m ^ (1/5:ℝ)) ^ 4 = m ^ (4/5:ℝ) := by
  constructor <;> rw [← Real.rpow_mul_natCast hm] <;> norm_num

theorem small_arith (m : ℕ) (hm : m ≤ 64^5) :
    (m:ℝ)/16 ≤ (m:ℝ)/32 + 4*(m:ℝ)^(4/5:ℝ) := by
  let t := (m : ℝ) ^ (1/5:ℝ)
  obtain ⟨h5,h4⟩ := fifth m (Nat.cast_nonneg m)
  have ht : t ≤ 64 := by
    by_contra! h
    have hu : (m:ℝ) ≤ 64^5 := by exact_mod_cast hm
    exact (not_lt_of_ge (h5.trans_le hu)) (pow_lt_pow_left₀ h (by norm_num) (by decide))
  have hu := mul_le_mul_of_nonneg_right ht (show 0 ≤ t^4 by positivity)
  change t^5 = _ at h5
  change t^4 = _ at h4
  linarith

variable {V : Type*} [DecidableEq V] {E : Family V}

theorem internal_le_choose (hE : Uniform E) (H : Finset V) :
    (internal E H).card ≤ H.card.choose 5 := by
  rw [← card_powersetCard]
  apply card_le_card
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  exact mem_powersetCard.mpr ⟨h2,hE _ h1⟩

private lemma degree_sum (E : Family V) (H : Finset V) :
    ∑ i ∈ H, degree E i = ∑ e ∈ E, (H ∩ e).card := by
  simp only [degree, card_filter]
  rw [sum_comm]
  simp

private lemma degree_cap (hE : Uniform E) (H : Finset V) :
    ∑ i ∈ H, degree E i ≤ 4*E.card + (internal E H).card := by
  rw [degree_sum]
  have h : 4 * E.card + (internal E H).card =
      ∑ e ∈ E, (4 + if e ⊆ H then 1 else 0) := by
    simp [sum_add_distrib, internal, mul_comm]
  rw [h]
  refine sum_le_sum fun e he => ?_
  have he5 := hE e he
  split_ifs with hsub
  · exact (card_le_card inter_subset_right).trans (by omega)
  · have hlt : (H ∩ e).card < e.card :=
      card_lt_card ⟨inter_subset_right, fun h => hsub (h.trans inter_subset_left)⟩
    omega

private def Leads (d : V → ℕ) (H K : Finset V) :=
  ∀ i ∈ K, ∀ j ∈ H \ K, d j ≤ d i

private lemma add_peak {d : V → ℕ} {H K : Finset V} (hl : Leads d H K)
    {i : V} (_hi : i ∈ H \ K) (hm : ∀ j ∈ H \ K, d j ≤ d i) :
    Leads d H (insert i K) := by
  intro u hu j hj
  obtain ⟨hjh,hji⟩ := mem_sdiff.mp hj
  have hj' := mem_sdiff.mpr ⟨hjh, fun h => hji (mem_insert_of_mem h)⟩
  rcases mem_insert.mp hu with rfl|hu
  · exact hm _ hj'
  · exact hl _ hu _ hj'

private lemma extend_leads {d : V → ℕ} {H S : Finset V} (hs : S ⊆ H)
    (hl : Leads d H S) (n : ℕ) (hn : S.card + n ≤ H.card) :
    ∃ K, S ⊆ K ∧ K ⊆ H ∧ K.card = S.card + n ∧ Leads d H K := by
  induction n with
  | zero => exact ⟨S, Subset.rfl, hs, rfl, hl⟩
  | succ n ih =>
    obtain ⟨K,hsk,hkh,hk,hkl⟩ := ih (by omega)
    obtain ⟨i,hi,him⟩ := exists_max_image (H \ K) d
      (sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨hih,hik⟩ := mem_sdiff.mp hi
    exact ⟨insert i K, hsk.trans (subset_insert _ _), insert_subset hih hkh,
      by rw [card_insert_of_notMem hik, hk]; omega, add_peak hkl hi him⟩

omit [DecidableEq V] in
private lemma lower_sum {d : V → ℕ} {K : Finset V} {D : ℕ}
    (h : ∀ i ∈ K, D ≤ d i) : K.card * D ≤ ∑ i ∈ K, d i := by
  simpa using (sum_le_sum h)

private lemma select_hubs (hE : Uniform E) (H : Finset V) (hh : 27 ≤ H.card)
    (hδ : 32 * ((internal E H).card : ℝ) ≤ (1/1000) * E.card) :
    ∃ K : Finset V, ∃ D : ℕ, K ⊆ H ∧
    (∀ i ∈ H \ K, degree E i ≤ D) ∧
    (D : ℝ) ≤ 15/100 * (999/1000) * E.card ∧
    ((K.card = 16 ∧ (D : ℝ) ≤ 14/100 * E.card ∧ 16*D ≤ ∑ i ∈ K, degree E i) ∨
     (K.card = 26 ∧ (D > 0 → 238/100 * (E.card : ℝ) + 9*D ≤ ∑ i ∈ K, (degree E i : ℝ)))) := by
  obtain ⟨A,_,ha,ha16,hla⟩ := extend_leads (d := degree E) (empty_subset H)
    (by simp [Leads]) 16 (by simp; omega)
  simp only [card_empty, zero_add] at ha16
  obtain ⟨v,hv,hvm⟩ := exists_max_image (H \ A) (degree E)
    (sdiff_nonempty_of_card_lt_card (by omega))
  have hlow := lower_sum (K := A) (D := degree E v) (d := degree E)
    (fun i hi => hla i hi v hv)
  rw [ha16] at hlow
  by_cases hcut : (degree E v : ℝ) ≤ 14/100 * E.card
  · exact ⟨A,degree E v,ha,hvm,by linarith [Nat.cast_nonneg (α := ℝ) E.card],
      Or.inl ⟨ha16,hcut,hlow⟩⟩
  obtain ⟨hvh,hva⟩ := mem_sdiff.mp hv
  let B := insert v A
  have hb : B ⊆ H := insert_subset hvh ha
  have hb17 : B.card = 17 := by simp [B,hva,ha16]
  obtain ⟨K,hbk,hk,hk26,hlk⟩ := extend_leads hb (add_peak hla hv hvm) 9 (by omega)
  rw [hb17] at hk26
  change K.card = 26 at hk26
  obtain ⟨w,hw,hwm⟩ := exists_max_image (H \ K) (degree E)
    (sdiff_nonempty_of_card_lt_card (by omega))
  obtain ⟨hwh,hwk⟩ := mem_sdiff.mp hw
  have hd : ∀ i ∈ K, degree E w ≤ degree E i := fun i hi => hlk i hi w hw
  refine ⟨K,degree E w,hk,hwm,?_,Or.inr ⟨hk26,fun _ => ?_⟩⟩
  · have h27 : 27 * degree E w ≤ 4*E.card + (internal E H).card := by
      have h1 := lower_sum hd
      rw [hk26] at h1
      have h2 := (sum_le_sum_of_subset (f := degree E) (insert_subset hwh hk)).trans
        (degree_cap hE H)
      rw [sum_insert hwk] at h2
      omega
    have h27' : 27 * (degree E w : ℝ) ≤ 4*E.card + (internal E H).card := by exact_mod_cast h27
    linarith [Nat.cast_nonneg (α := ℝ) E.card]
  · have h9 := lower_sum (d := degree E) (K := K \ B) (D := degree E w)
      (fun i hi => hd i (mem_sdiff.mp hi).1)
    rw [card_sdiff_of_subset hbk, hk26, hb17] at h9
    have hsum : 17 * degree E v + 9 * degree E w ≤ ∑ i ∈ K, degree E i := by
      rw [← sum_sdiff hbk]
      unfold B at h9 ⊢
      rw [sum_insert hva]
      omega
    have hsum' : 17 * (degree E v : ℝ) + 9 * degree E w ≤ ∑ i ∈ K, (degree E i : ℝ) := by
      exact_mod_cast hsum
    linarith

private lemma hub_budget (hE : Uniform E) (H K : Finset V)
    (t : ℝ) (ht : 64 ≤ t) (hh : (H.card : ℝ) ≤ t) (hk : K.card ≤ 26) :
    2 * ((internal E K).card : ℝ) + H.card.choose 4 ≤ t^4 / 8 := by
  have hs : ((internal E K).card : ℝ) ≤ 65780 := by
    exact_mod_cast ((internal_le_choose hE K).trans
      ((Nat.choose_le_choose 5 hk).trans (show Nat.choose 26 5 ≤ 65780 by decide)))
  have hu := Nat.choose_le_pow_div (α := ℝ) 4 H.card
  norm_num [Nat.factorial] at hu
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 4
  have hc := pow_le_pow_left₀ (by norm_num) ht 4
  linarith

private lemma hub_reserve (hE : Uniform E) (H : Finset V)
    (t : ℝ) (h5 : t^5 = E.card) (hh : (H.card : ℝ) ≤ 10/31*t) :
    32 * ((internal E H).card : ℝ) ≤ (1/1000) * E.card := by
  have hi : ((internal E H).card : ℝ) ≤ H.card.choose 5 := by
    exact_mod_cast internal_le_choose hE H
  have hu := Nat.choose_le_pow_div (α := ℝ) 5 H.card
  norm_num [Nat.factorial] at hu
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 5
  rw [mul_pow, h5] at hb
  linarith [Nat.cast_nonneg (α := ℝ) E.card]

private lemma hub_count (hE : Uniform E) (H : Finset V) (t : ℝ) (ht : 64 ≤ t)
    (h5 : t^5 = E.card) (hl : ∀ i ∈ H, 31/2 * t^4 ≤ (degree E i : ℝ)) :
    (H.card : ℝ) ≤ 10/31*t := by
  have hu : ∑ i ∈ H, degree E i ≤ 5 * E.card := by
    rw [degree_sum]
    calc
      _ ≤ ∑ _e ∈ E, 5 := sum_le_sum fun e he =>
        (card_le_card inter_subset_right).trans_eq (hE e he)
      _ = _ := by simp [mul_comm]
  have hu' : ∑ i ∈ H, (degree E i : ℝ) ≤ 5 * E.card := by exact_mod_cast hu
  have hb := (sum_le_sum hl).trans hu'
  rw [sum_const, nsmul_eq_mul] at hb
  have ht0 : 0 < t := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos ht0 4)
  linarith

theorem hubs (E : Family V) (hE : Uniform E) (hm : 64^5 < E.card) :
    ∃ H K : Finset V, ∃ D : ℕ, K ⊆ H ∧
    (∀ i ∉ H, (degree E i : ℝ) ≤ 31/2 * (E.card : ℝ) ^ (4/5:ℝ)) ∧
    (∀ i ∈ H \ K, degree E i ≤ D) ∧
    (D : ℝ) ≤ 15/100 * (999/1000) * E.card ∧
    ((K.card = 16 ∧ (D : ℝ) ≤ 14/100 * E.card ∧ 16*D ≤ ∑ i ∈ K, degree E i) ∨
     (K.card = 26 ∧ (D > 0 → 238/100 * (E.card : ℝ) + 9*D ≤ ∑ i ∈ K, (degree E i : ℝ)))) ∧
    (H = K ∨ 32 * ((internal E H).card : ℝ) ≤ (1/1000) * E.card) ∧
    2 * ((internal E K).card : ℝ) + H.card.choose 4 ≤
      (E.card : ℝ) ^ (4/5:ℝ) / 8 := by
  let t := (E.card : ℝ) ^ (1/5:ℝ)
  obtain ⟨h5,h4⟩ := fifth E.card (Nat.cast_nonneg E.card)
  change t^5 = _ at h5
  change t^4 = _ at h4
  have ht : 64 ≤ t := by
    by_contra! h
    have hu : (64:ℝ)^5 < E.card := by exact_mod_cast hm
    exact (not_lt_of_ge h5.ge) ((pow_lt_pow_left₀ h (by unfold t; positivity) (by decide : 5 ≠ 0)).trans hu)
  let S := E.biUnion id
  have hs : 26 ≤ S.card := by
    by_contra! h
    have he : internal E S = E := filter_true_of_mem fun e he i hi =>
      mem_biUnion.mpr ⟨e,he,hi⟩
    have hc := internal_le_choose hE S
    rw [he] at hc
    exact (not_lt_of_ge (hc.trans ((Nat.choose_le_choose 5 h.le).trans
      (show Nat.choose 26 5 ≤ 64^5 by decide)))) hm
  let H := S.filter fun i => 31/2 * t^4 < (degree E i : ℝ)
  have hl : ∀ i ∉ H, (degree E i : ℝ) ≤ 31/2 * t^4 := by
    intro i hi
    by_cases his : i ∈ S
    · exact le_of_not_gt fun hc => hi (mem_filter.mpr ⟨his,hc⟩)
    have hz : degree E i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      exact his (mem_biUnion.mpr ⟨e,he,hi⟩)
    rw [hz, Nat.cast_zero]
    positivity
  rw [← h4]
  by_cases hc : H.card ≤ 26
  · obtain ⟨K,hk,_,hk26⟩ := exists_subsuperset_card_eq (filter_subset _ _ : H ⊆ S) hc hs
    refine ⟨K,K,0,Subset.rfl,fun i hi => hl i (fun h => hi (hk h)),by simp,
      by simp; positivity,Or.inr ⟨hk26,by simp⟩,Or.inl rfl,?_⟩
    exact hub_budget hE K K t ht (by rw [hk26]; norm_num; linarith) hk26.le
  have hh := hub_count hE H t ht h5 fun _ hi => (mem_filter.mp hi).2.le
  have hδ := hub_reserve hE H t h5 hh
  obtain ⟨K,D,hk,hD,hD',hor⟩ := select_hubs hE H (by omega) hδ
  exact ⟨H,K,D,hk,hl,hD,hD',hor,Or.inr hδ,
    hub_budget hE H K t ht (by linarith) (by rcases hor with h|h <;> omega)⟩

end RankFive

end

section

open Finset

namespace RankFive
variable {V : Type*} [DecidableEq V]
theorem margin (E : Family V) (K : Finset V) (D : ℕ) (hE : Uniform E) (hm : 0 < E.card)
    (hD : (D : ℝ) ≤ 15/100 * (999/1000) * E.card)
    (hs : (K.card = 16 ∧ (D : ℝ) ≤ 14/100 * E.card ∧ 16*D ≤ ∑ i ∈ K, degree E i) ∨
     (K.card = 26 ∧ (D > 0 → 238/100 * (E.card : ℝ) + 9*D ≤ ∑ i ∈ K, (degree E i : ℝ)))) :
    let F := E \ internal E K
    let s := (∑ e ∈ F, ((e ∩ K).card : ℝ)) / E.card
    ∃ τ L : ℝ, τ ∈ Set.Icc (0:ℝ) (15/100) ∧ L ∈ Set.Icc (0:ℝ) (1/10) ∧
      L*(1-L)^2 = 18/5 * τ^2 ∧
      ((D - (internal E K).card : ℕ) : ℝ) ≤ (999/1000)*τ*E.card ∧
      ((K.card = 16 ∧ (τ > 0 → 999/1000 * τ ≤ 14/100 ∧ 16*(999/1000)*τ ≤ s)) ∨
       (K.card = 26 ∧ (τ > 0 → 238/100 + 9*(999/1000)*τ ≤ s))) := by
  let I := internal E K
  let F := E \ I
  have hI : I ⊆ E := filter_subset _ _
  have hsum : (∑ i ∈ K, degree E i) = (∑ e ∈ F, (e ∩ K).card) + 5 * I.card := by
    have hinc : (∑ i ∈ K, degree E i) = ∑ e ∈ E, (e ∩ K).card := by
      simp only [degree,card_filter]
      rw [sum_comm]
      simp [inter_comm]
    have hint : (∑ e ∈ I, (e ∩ K).card) = 5 * I.card := by
      calc
        _ = ∑ _e ∈ I, 5 := by
          refine sum_congr rfl fun e he => ?_
          rw [inter_eq_left.mpr (mem_filter.mp he).2, hE e (hI he)]
        _ = _ := by simp [mul_comm]
    rw [hinc, ← hint]
    exact (sum_sdiff hI).symm
  have hsum' : (∑ i ∈ K, (degree E i : ℝ)) =
      (∑ e ∈ F, ((e ∩ K).card : ℝ)) + 5 * I.card := by exact_mod_cast hsum
  have hm' : (0:ℝ) < E.card := by exact_mod_cast hm
  let τ := ((D-I.card : ℕ) : ℝ) / (999/1000 * E.card)
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have he : ((D-I.card : ℕ) : ℝ) = 999/1000*τ*E.card := by
    unfold τ
    field_simp
  have ht : τ ≤ 15/100 := by
    have ha : ((D-I.card : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D I.card
    apply (mul_le_mul_iff_left₀ hm').mp
    linarith only [ha,hD,he]
  let f := fun L : ℝ => L*(1-L)^2
  have hc : Continuous f := by unfold f; fun_prop
  have hval : 18/5 * τ^2 ∈ Set.Icc (f 0) (f (1/10)) := by
    unfold f
    constructor
    · linarith only [sq_nonneg τ]
    · linarith only [pow_le_pow_left₀ hτ ht 2]
  obtain ⟨L,hL,heq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/10) hc.continuousOn hval
  dsimp only
  refine ⟨τ,L,⟨hτ,ht⟩,hL,heq,he.le,?_⟩
  have hd (h : τ > 0) : I.card < D ∧ (D:ℝ) - I.card = 999/1000*τ*E.card := by
    have hn : 0 < ((D-I.card : ℕ) : ℝ) := lt_of_lt_of_eq (mul_pos (mul_pos (by norm_num) h) hm') he.symm
    have hl : I.card < D := Nat.sub_pos_iff_lt.mp (by exact_mod_cast hn)
    rw [Nat.cast_sub hl.le] at he
    exact ⟨hl,he⟩
  rcases hs with ⟨h16,hub,hdeg⟩ | ⟨h26,hdeg⟩
  · refine Or.inl ⟨h16, fun h => ?_⟩
    have hi := (hd h).2
    have hdeg' : 16*(D : ℝ) ≤ ∑ i ∈ K, (degree E i : ℝ) := by exact_mod_cast hdeg
    constructor
    · apply (mul_le_mul_iff_left₀ hm').mp
      linarith only [hi,hub,Nat.cast_nonneg (α:=ℝ) I.card]
    · apply (le_div_iff₀ hm').mpr
      linarith only [hi,hdeg',hsum',Nat.cast_nonneg (α:=ℝ) I.card]
  · refine Or.inr ⟨h26, fun h => ?_⟩
    obtain ⟨hl,hi⟩ := hd h
    apply (le_div_iff₀ hm').mpr
    linarith only [hi,hdeg (Nat.pos_of_ne_zero (by omega)),hsum',Nat.cast_nonneg (α:=ℝ) I.card]

end RankFive

end

section

open Finset
namespace RankFive
variable {V : Type*} [DecidableEq V]

/-- Delete the hub-only edges through the exceptional vertex and a second set
of at most B incident edges. The two deletion sets may overlap. -/
theorem prune (E F : Family V) (hE : Uniform E) (hf : F ⊆ E) (H : Finset V)
    (i : V) (hi : i ∈ H) (D B : ℕ) (hdi : degree E i ≤ D) :
    ∃ G : Family V, G ⊆ F ∧ (∀ e ∈ G, i ∈ e → ¬ e ⊆ H) ∧
      degree G i ≤ D-B ∧ (F \ G).card ≤ H.card.choose 4 + B := by
  let S := E.filter (i ∈ ·)
  let A := internal S H
  have hA : A.card ≤ H.card.choose 4 := by
    refine le_trans ?_ (Nat.choose_le_choose 4 (Nat.sub_le H.card 1))
    rw [← card_erase_of_mem hi, ← card_powersetCard]
    refine card_le_card_of_injOn (fun e => e.erase i) ?_ ?_
    · intro e he
      obtain ⟨hes,heh⟩ := mem_filter.mp he
      obtain ⟨hee,hie⟩ := mem_filter.mp hes
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ heh,
        by rw [card_erase_of_mem hie, hE e hee]⟩
    · intro e he f hf' hef
      have hie : i ∈ e := (mem_filter.mp (mem_filter.mp he).1).2
      have hif : i ∈ f := (mem_filter.mp (mem_filter.mp hf').1).2
      exact (insert_erase hie).symm.trans ((congrArg (insert i) hef).trans (insert_erase hif))
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (min_le_right B S.card)
  refine ⟨F \ (A ∪ T),sdiff_subset,?_,?_,?_⟩
  · intro e he hie heh
    obtain ⟨hef,hen⟩ := mem_sdiff.mp he
    exact hen (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hf hef,hie⟩,heh⟩))
  · have hsub : ((F \ (A ∪ T)).filter (i ∈ ·)) ⊆ S \ T := by
      intro e he
      obtain ⟨heg,hie⟩ := mem_filter.mp he
      obtain ⟨hef,hen⟩ := mem_sdiff.mp heg
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf hef,hie⟩,fun h => hen (mem_union_right _ h)⟩
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset ht, hc]
    change S.card ≤ D at hdi
    omega
  · have hsub : F \ (F \ (A ∪ T)) ⊆ A ∪ T := by
      intro e he
      obtain ⟨hef,hen⟩ := mem_sdiff.mp he
      exact by_contra fun ha => hen (mem_sdiff.mpr ⟨hef,ha⟩)
    exact (card_le_card hsub).trans ((card_union_le A T).trans
      (Nat.add_le_add hA (hc.trans_le (min_le_left _ _))))

end RankFive

end
