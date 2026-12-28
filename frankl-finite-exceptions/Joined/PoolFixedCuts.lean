module

public import Joined.PoolSwitchPath

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def membershipRow {M : ℕ} (h : Fin M → Bool) : Finset (Fin M) :=
  univ.filter fun j => h j = true

theorem membership_row_card {M : ℕ} (h : Fin M → Bool) :
    (membershipRow h).card = membershipCount h := by
  rw [membershipRow, card_filter]
  rfl

def poolSuffix {M : ℕ} (i : ℕ) : Finset (Fin M) :=
  univ.filter fun j => i ≤ j.val

theorem pool_suffix_card {M : ℕ} (i : ℕ) (hi : i ≤ M) :
    (poolSuffix (M := M) i).card = M-i := by
  let f : Fin (M-i) ↪ Fin M :=
    ⟨fun j => ⟨i+j,by omega⟩, fun j l h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩
  have he : poolSuffix (M := M) i = univ.map f := by
    ext j
    simp only [poolSuffix, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj
      refine ⟨⟨j.val-i,by omega⟩,Fin.ext ?_⟩
      change i + (j.val-i) = j.val
      omega
    · rintro ⟨l,_,rfl⟩
      change i ≤ i+l
      omega
  rw [he, card_map, card_univ, Fintype.card_fin]

theorem pool_suffix_inter_card {M : ℕ} (h : Fin M → Bool) (i : ℕ) (hi : i ≤ M) :
    (membershipRow h ∩ poolSuffix i).card = membershipCount (fun j : Fin (M-i) => h ⟨i+j,by omega⟩) := by
  let f : Fin (M-i) ↪ Fin M :=
    ⟨fun j => ⟨i+j,by omega⟩, fun j l h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩
  have he : membershipRow h ∩ poolSuffix i = (membershipRow (h ∘ f)).map f := by
    ext j
    simp only [poolSuffix, mem_filter, mem_univ, true_and, mem_map, mem_inter, membershipRow, Function.comp_apply]
    constructor
    · rintro ⟨hj,hi'⟩
      refine ⟨⟨j.val-i,by omega⟩,?_,Fin.ext ?_⟩
      · have he : f ⟨j.val-i,by omega⟩ = j := Fin.ext (by change i + (j.val-i) = j.val; omega)
        simpa only [he] using hj
      · change i + (j.val-i) = j.val
        omega
    · rintro ⟨l,hl,rfl⟩
      exact ⟨hl,by change i ≤ i+l; omega⟩
  rw [he, card_map, membership_row_card]
  rfl

noncomputable def poolFixedCut (M k : ℕ) (t : ℝ) (j : ℕ) : Finset (Fin M) :=
  poolSuffix (M - ⌈(j : ℝ) * M / (k*t)⌉₊)

theorem pool_fixed_cut_card (M k j : ℕ) (hjk : j ≤ k) (hk : 0 < k) {t : ℝ} (ht : 1 ≤ t) :
    (poolFixedCut M k t j).card = ⌈(j : ℝ) * M / (k*t)⌉₊ := by
  have hk' : 0 < (k : ℝ)*t := mul_pos (by exact_mod_cast hk) (by linarith)
  have hle : (j : ℝ) * M / (k*t) ≤ M := by
    apply (div_le_iff₀ hk').mpr
    rw [mul_comm (j : ℝ) (M : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((by exact_mod_cast hjk : (j : ℝ) ≤ k).trans (le_mul_of_one_le_right (by positivity) ht))
      (by positivity)
  have h := Nat.ceil_le.mpr hle
  rw [poolFixedCut, pool_suffix_card _ (Nat.sub_le _ _)]
  omega

def poolTailEvent {M : ℕ} (k : ℕ) (t : ℝ) (j : ℕ) (h : Fin M → PoolStepOutcome) : Prop :=
  j ≤ (membershipRow (Prod.fst ∘ h) ∩ poolFixedCut M k t j).card ∨
    ((membershipRow (poolMembership ∘ h) ∩ poolFixedCut M k t j).card : ℝ) ≤ t^2*j

noncomputable instance (M k : ℕ) (t : ℝ) (j : ℕ) (h : Fin M → PoolStepOutcome) :
    Decidable (poolTailEvent k t j h) := Classical.propDecidable _

theorem pool_switch_path_bound {M : ℕ} (initial : PoolCounts) (R t : ℝ)
    (hR : 16 ≤ R) (ht : Real.sqrt R = t^2)
    (heq : initial.original = initial.selected) (hin : initial.switched = false)
    (h : Fin M → PoolStepOutcome) (hrank : membershipCount (Prod.fst ∘ h) = initial.original)
    (hsrank : membershipCount (selectedMembership ∘ Prod.snd ∘ h) = initial.selected)
    (hprank : membershipCount (poolMembership ∘ h) = initial.pool) :
    (membershipCount (isPoolMiss ∘ h) : ℝ) ≤
      2 * traceReward (poolEarlyMiss initial R) M h +
        ∑ j ∈ range (initial.original+1), if poolTailEvent initial.original t j h then (j : ℝ) else 0 := by
  classical
  let E (j : ℕ) := if poolTailEvent initial.original t j h then (j : ℝ) else 0
  let early := traceReward (poolEarlyMiss initial R) M h
  let sw (i : Fin (M+1)) := (poolTraceState initial R h i).switch R
  have hE (j : ℕ) : 0 ≤ E j := by dsimp [E]; split <;> positivity
  have hE₀ : 0 ≤ ∑ j ∈ range (initial.original+1), E j := sum_nonneg fun j _ => hE j
  have hearly : 0 ≤ early := by
    simpa only [early, traceReward, show traceTake h M le_rfl = h by rfl] using trace_reward_take_le (poolEarlyMiss initial R)
      (pool_early_miss_nonnegative initial R) h (Nat.zero_le M) (le_rfl : M ≤ M)
  by_cases hsw : ∃ i : ℕ, ∃ hi : i < M, sw ⟨i, by omega⟩ = true
  · let A (i : ℕ) := ∃ hi : i < M, sw ⟨i, by omega⟩ = true
    have ha : ∃ i, A i := hsw
    let i := Nat.find ha
    obtain ⟨hi,hstop⟩ := Nat.find_spec ha
    have hbefore (j : ℕ) (hj : j < i) :
        (poolHistoryState initial R j (traceTake h j (hj.le.trans hi.le))).switch R = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hj'
      exact (Nat.find_min ha hj) ⟨hj.trans hi,hj'⟩
    let s := poolHistoryState initial R i (traceTake h i hi.le)
    have hlate : (membershipCount (isPoolMiss ∘ h) : ℝ) ≤ early + s.original :=
      pool_misses_split initial R h hi.le hbefore hrank
    have hb : s.switched = false :=
      pool_switch_false_before initial R h hi.le hin hbefore
    have hx := trace_take_last_count Prod.fst h hi.le
    have hy := trace_take_last_count (selectedMembership ∘ Prod.snd) h hi.le
    have hz := trace_take_last_count poolMembership h hi.le
    rw [hrank] at hx
    simp only [Function.comp_assoc, hsrank] at hy
    rw [hprank] at hz
    have hxe : s.original = (membershipRow (Prod.fst ∘ h) ∩ poolSuffix i).card := by
      rw [pool_suffix_inter_card _ _ hi.le]
      change (poolHistoryState initial R i (traceTake h i hi.le)).original = _
      rw [pool_history_original, hx]
      exact Nat.add_sub_cancel_left _ _
    have hze : s.pool = (membershipRow (poolMembership ∘ h) ∩ poolSuffix i).card := by
      rw [pool_suffix_inter_card _ _ hi.le]
      change (poolHistoryState initial R i (traceTake h i hi.le)).pool = _
      rw [pool_history_count, hz]
      exact Nat.add_sub_cancel_left _ _
    by_cases hlarge : 2*s.original ≤ s.selected
    · have hd := pool_historical_difference initial R h hi.le hbefore heq (by omega) (by omega)
      have hd' := hd.trans (by
        simpa only [early, traceReward, show traceTake h M le_rfl = h by rfl] using trace_reward_take_le (poolEarlyMiss initial R)
          (pool_early_miss_nonnegative initial R) h hi.le (le_rfl : M ≤ M))
      change (s.selected : ℝ) - s.original ≤ early at hd'
      have hlarge' : 2 * (s.original : ℝ) ≤ s.selected := by exact_mod_cast hlarge
      linarith
    · by_cases hzero : s.original = 0
      · rw [hzero, Nat.cast_zero, add_zero] at hlate
        linarith
      · have hsmall := pool_first_switch_pool_small hR hb hstop (lt_of_not_ge hlarge)
        rw [ht, hze] at hsmall
        have hnest : poolFixedCut M initial.original t s.original ⊆ poolSuffix i ∨
            poolSuffix i ⊆ poolFixedCut M initial.original t s.original := by
          unfold poolFixedCut
          rcases le_total i (M - ⌈(s.original : ℝ) * M / (initial.original*t)⌉₊) with hh | hh
          · exact Or.inl (fun x hx => mem_filter.mpr
              ⟨mem_univ _, hh.trans (mem_filter.mp hx).2⟩)
          · exact Or.inr (fun x hx => mem_filter.mpr
              ⟨mem_univ _, hh.trans (mem_filter.mp hx).2⟩)
        have hbad : poolTailEvent initial.original t s.original h :=
          pool_switch_cut_dichotomy _ _ _ _ hnest hxe.symm hsmall
        have hle : s.original ≤ initial.original := by
          change (poolHistoryState initial R i (traceTake h i hi.le)).original ≤ initial.original
          rw [pool_history_original]
          exact Nat.sub_le _ _
        have hcharge : (s.original : ℝ) ≤ ∑ j ∈ range (initial.original+1), E j := by
          have hh := single_le_sum (f := E) (fun j _ => hE j)
            (mem_range.mpr (Nat.lt_succ_of_le hle))
          simpa [E, hbad] using hh
        linarith
  · have hbefore (j : ℕ) (hj : j < M) :
        (poolHistoryState initial R j (traceTake h j hj.le)).switch R = false := by
      apply Bool.eq_false_of_not_eq_true
      intro h
      exact hsw ⟨j,hj,h⟩
    have hh := pool_misses_split initial R h le_rfl hbefore hrank
    rw [pool_history_original, show traceTake h M le_rfl = h by rfl, hrank, Nat.sub_self,
      Nat.cast_zero, add_zero] at hh
    linarith

end WindowCompare
