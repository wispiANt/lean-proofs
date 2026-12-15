module

public import Lee.Exposure
public import Lee.Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Finset Real
variable {α : Type} [DecidableEq α] {V : Finset α} {H P : Finset (Finset α)} {k t : ℕ}

structure LinearOn (V : Finset α) (H : Finset (Finset α)) (k : ℕ) : Prop where
  edges : ∀ e ∈ H, e ⊆ V
  uniform : ∀ e ∈ H, e.card = k
  linear : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

def remove (H : Finset (Finset α)) (e : Finset α) :=
  H.filter (Disjoint e)

lemma LinearOn.remove_edge (g : LinearOn V H k) (e : Finset α) :
    LinearOn (V \ e) (remove H e) k where
  edges f hf _v hv := mem_sdiff.mpr ⟨g.edges f (mem_filter.mp hf).1 hv,
    fun h => disjoint_left.mp (mem_filter.mp hf).2 h hv⟩
  uniform f hf := g.uniform f (mem_filter.mp hf).1
  linear f hf b hb := g.linear f (mem_filter.mp hf).1 b (mem_filter.mp hb).1

lemma block_count (g : LinearOn V H k) (hp : P ∈ matchings H) (hv : P.biUnion id = V)
    {b : Finset α} (hb : b ∈ H \ P) :
    ((P.filter fun e => Disjoint e b).card : ℝ) = P.card - (k : ℝ) := by
  obtain ⟨hs, hd⟩ := mem_matchings.mp hp
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
  have h : (P.filter fun e => Disjoint e b).card + b.card = P.card := by
    have eq : b = P.biUnion (fun e => b ∩ e) := by
      change b = P.biUnion (fun e => b ∩ id e)
      rw [← inter_biUnion b P id, hv, inter_eq_left.mpr (g.edges b hb)]
    have hsum : b.card = ∑ e ∈ P, (b ∩ e).card := by
      calc
        _ = (P.biUnion (fun e => b ∩ e)).card := congrArg card eq
        _ = _ := card_biUnion fun e he f hf h =>
          (hd he hf h).mono inter_subset_right inter_subset_right
    rw [hsum, card_filter, ← sum_add_distrib]
    conv_rhs => rw [show P.card = ∑ _e ∈ P, 1 by simp]
    apply sum_congr rfl
    intro e he
    have hle := g.linear b hb e (hs he) (by rintro rfl; contradiction)
    by_cases h : Disjoint e b
    · simp [h, disjoint_iff_inter_eq_empty.mp h.symm]
    · have hne : (b ∩ e).card ≠ 0 := by
        intro hz
        exact h (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)).symm
      simp only [h, ite_false]
      omega
  rw [g.uniform b hb] at h
  exact eq_sub_iff_add_eq.mpr (by exact_mod_cast h)

lemma alternative_sum (g : LinearOn V H k) (hp : P ∈ matchings H) (hv : P.biUnion id = V) :
    ∑ e ∈ P, (((H \ P).filter (Disjoint e)).card : ℝ) =
      (P.card - (k : ℝ)) * (H \ P).card := by
  calc
    _ = ∑ e ∈ P, ∑ b ∈ H \ P, if Disjoint e b then (1 : ℝ) else 0 := by
      simp only [sum_boole]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole]
      rw [sum_congr rfl (fun b hb => block_count g hp hv hb), sum_const, nsmul_eq_mul, mul_comm]

lemma erase_perfect (hp : P ∈ matchings H) (hv : P.biUnion id = V) {e : Finset α}
    (he : e ∈ P) : P.erase e ∈ matchings (remove H e) ∧ (P.erase e).biUnion id = V \ e := by
  obtain ⟨hs, hd⟩ := mem_matchings.mp hp
  have ha : ∀ f ∈ P.erase e, Disjoint e f := fun f hf =>
    hd he (mem_erase.mp hf).2 (Ne.symm (mem_erase.mp hf).1)
  refine ⟨mem_matchings.mpr ⟨fun f hf => mem_filter.mpr
    ⟨hs (mem_erase.mp hf).2, ha f hf⟩, hd.mono (coe_subset.mpr (erase_subset _ _))⟩, ?_⟩
  rw [← hv]
  ext v
  simp only [mem_biUnion, id_eq, mem_sdiff]
  constructor
  · rintro ⟨f, hf, hvf⟩
    exact ⟨⟨f, (mem_erase.mp hf).2, hvf⟩, fun h => disjoint_left.mp (ha f hf) h hvf⟩
  · rintro ⟨⟨f, hf, hvf⟩, hn⟩
    exact ⟨f, mem_erase.mpr ⟨by rintro rfl; contradiction, hf⟩, hvf⟩


noncomputable def pay (k t : ℕ) (H : Finset (Finset α)) :=
  exp (-cost k t (((H.card : ℝ) - t) / (t : ℝ)^k))

lemma pay_step (hk : 0 < k) (g : LinearOn V H k) (hp : P ∈ matchings H)
    (hv : P.biUnion id = V) (ht : P.card = t + 1) :
    H.card * pay k (t+1) H ≤ ∑ e ∈ P, pay k t (remove H e) := by
  let x := ((H \ P).card : ℝ) / (P.card : ℝ)^k
  let f := fun e => (((H \ P).filter (Disjoint e)).card : ℝ)
  have h := normalized_average (f := f) ht (by positivity) (alternative_sum g hp hv).le
  have a := cost_average k t (x := x) (f := fun e => f e / (t : ℝ)^k)
    (by unfold x; positivity) (fun e _ => by unfold f; positivity) h
  have hs := (mem_matchings.mp hp).1
  have ht' : (P.card : ℝ) = (t : ℝ) + 1 := by rw [ht]; push_cast; rfl
  have hpos : 0 < (P.card : ℝ) := by rw [ht']; positivity
  have hc : ((H \ P).card : ℝ) = H.card - (P.card : ℝ) := by
    rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  have hh : 0 < (H.card : ℝ) := lt_of_lt_of_le hpos (by exact_mod_cast card_le_card hs)
  calc
    _ = P.card * exp (-cost k t x) := by
      have eq : 1 + x * ((t : ℝ) + 1) ^ (k-1) = H.card / (P.card : ℝ) := by
        unfold x
        rw [← ht', hc, show (P.card : ℝ)^k = (P.card : ℝ)^(k-1) * P.card by
          rw [← pow_succ, Nat.sub_add_cancel hk]]
        field_simp
        ring
      unfold pay
      rw [← ht, ← hc]
      change H.card * exp (-cost k P.card x) = _
      conv_lhs => arg 2; arg 1; arg 1; arg 2; rw [ht]
      unfold cost
      rw [sum_range_succ, eq, neg_add, exp_add, exp_neg (log _), exp_log (div_pos hh hpos)]
      field_simp
    _ ≤ _ := a
    _ = _ := by
      apply sum_congr rfl
      intro e he
      have hs' := (mem_matchings.mp (erase_perfect hp hv he).1).1
      have hne : ¬Disjoint e e := by
        have hcard := g.uniform e (hs he)
        simpa [disjoint_self] using (card_pos.mp (hcard.symm ▸ hk : 0 < e.card)).ne_empty
      have eq : (H \ P).filter (Disjoint e) = remove H e \ P.erase e := by
        ext b
        by_cases hb : b = e
        · simp [hb, remove, show e ≠ ∅ from (by simpa using hne)]
        · simp [remove, hb, and_assoc, and_comm]
      unfold f pay
      rw [eq, card_sdiff_of_subset hs', Nat.cast_sub (card_le_card hs'), card_erase_of_mem he, ht,
        Nat.add_sub_cancel]


/-- Upper bound for any family of perfect matchings, with no assumption on
the degree sequence. Deleting a block decreases the number of alternatives
by exactly k incidences per alternative, averaged over all blocks. -/
theorem perfect_mass (hk : 0 < k) (g : LinearOn V H k)
    (F : Finset (Finset (Finset α)))
    (hf : ∀ P ∈ F, P ∈ matchings H ∧ P.biUnion id = V ∧ P.card = t) :
    F.card * pay k t H ≤ 1 := by
  induction t generalizing V H F with
  | zero =>
    have hs : F ⊆ {∅} := fun P hp => mem_singleton.mpr (card_eq_zero.mp (hf P hp).2.2)
    have h := card_le_card hs
    simp only [card_singleton] at h
    simpa [pay, cost] using (show (F.card : ℝ) ≤ 1 by exact_mod_cast h)
  | succ t ih =>
    by_cases hF : F.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hF]
    obtain ⟨P, hp⟩ := hF
    have hH : 0 < (H.card : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (show 0 < P.card by rw [(hf P hp).2.2]; omega)
        (card_le_card (mem_matchings.mp (hf P hp).1).1)
    apply le_of_mul_le_mul_left _ hH
    calc
      _ = ∑ _P ∈ F, H.card * pay k (t+1) H := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ M ∈ F, ∑ e ∈ H, if e ∈ M then pay k t (remove H e) else 0 := by
        apply sum_le_sum
        intro M hm
        obtain ⟨ha, hb, hc⟩ := hf M hm
        have eq : H.filter (· ∈ M) = M := by
          ext e
          exact mem_filter.trans ⟨And.right, fun he => ⟨(mem_matchings.mp ha).1 he, he⟩⟩
        rw [← sum_filter, eq]
        exact pay_step hk g ha hb hc
      _ ≤ ∑ _e ∈ H, (1 : ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro e _
        let B := F.filter (e ∈ ·)
        let R := fun M : Finset (Finset α) => M.erase e
        have hi : Set.InjOn R B := by
          intro M hm N hn he
          rw [← insert_erase (mem_filter.mp hm).2, ← insert_erase (mem_filter.mp hn).2]
          exact congrArg (insert e) he
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← card_image_of_injOn hi]
        apply ih (g.remove_edge e)
        intro N hn
        obtain ⟨M, hm, rfl⟩ := mem_image.mp hn
        obtain ⟨hm, he⟩ := mem_filter.mp hm
        obtain ⟨ha, hb, hc⟩ := hf M hm
        obtain ⟨hr, hv⟩ := erase_perfect ha hb he
        exact ⟨hr, hv, by simp [R, card_erase_of_mem he, hc]⟩
      _ = _ := by simp

theorem log_perfect (hk : 0 < k) (g : LinearOn V H k)
    (F : Finset (Finset (Finset α))) (hne : F.Nonempty)
    (hf : ∀ P ∈ F, P ∈ matchings H ∧ P.biUnion id = V ∧ P.card = t) :
    log F.card ≤ cost k t ((H.card - (t : ℝ)) / (t : ℝ)^k) := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have h := log_le_log (mul_pos hc (exp_pos _)) (perfect_mass hk g F hf)
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp, log_one] at h
  linarith

end Lee
