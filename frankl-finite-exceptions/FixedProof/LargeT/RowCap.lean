module

public import FixedProof.LargeT.Step
public import FixedProof.LargeT.Last

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j : ℕ} {ρ a b w : ℝ}

theorem dom_move {S : Finset (Finset ℕ)} (h : DomC (m+1) S) (hS : S ⊆ (range (m+1)).powerset) {J : Finset ℕ} (hJ : J ∈ S)
    {x : ℕ} (hx : x ∈ J) (hm : m ∉ J) : insert m (J.erase x) ∈ S := by
  have hJm := mem_powerset.mp (hS hJ)
  have hsub : insert m (J.erase x) ⊆ range (m+1) :=
    insert_subset (mem_range.mpr (by omega)) ((erase_subset _ _).trans hJm)
  refine h J hJ _ hsub fun j hj => ?_
  rcases Nat.lt_or_ge j (m+1) with h1 | h1
  · refine card_le_card fun y hy => ?_
    simp only [mem_inter, mem_insert, mem_erase, mem_range] at hy ⊢
    rcases hy with ⟨h2 | h2, h3⟩
    · omega
    · exact ⟨h2.2, h3⟩
  · have : j = m + 1 := by omega
    subst this
    unfold sz
    rw [inter_eq_left.mpr hsub, inter_eq_left.mpr hJm, card_insert_of_notMem (by simp [hm]), card_erase_of_mem hx]
    have : 0 < J.card := card_pos.mpr ⟨x, hx⟩
    omega

/-- the last label is the most frequent one -/
theorem share_ge {S : Finset (Finset ℕ)} (h : DomC (m+1) S) (hS : S ⊆ (range (m+1)).powerset) (j : ℕ) :
    j * (S.filter fun J => J.card = j).card ≤ (m + 1) * ((S.filter fun J => J.card = j).filter fun J => m ∈ J).card := by
  set R := S.filter fun J => J.card = j
  have h1 : ∀ x ∈ range (m+1), (R.filter fun J => x ∈ J).card ≤ (R.filter fun J => m ∈ J).card := by
    intro x _
    by_cases hxm : x = m
    · rw [hxm]
    refine card_le_card_of_injOn (fun J => if m ∈ J then J else insert m (J.erase x)) (fun J hJ => ?_) fun J hJ J' hJ' e => ?_
    · obtain ⟨h2, h3⟩ := mem_filter.mp hJ
      obtain ⟨h4, h5⟩ := mem_filter.mp h2
      change (if m ∈ J then J else insert m (J.erase x)) ∈ _
      split
      · next hm => exact mem_filter.mpr ⟨h2, hm⟩
      · next hm =>
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨dom_move h hS h4 h3 hm, ?_⟩, mem_insert_self _ _⟩
        rw [card_insert_of_notMem (by simp [hm]), card_erase_of_mem h3, h5]
        have : 0 < J.card := card_pos.mpr ⟨x, h3⟩
        omega
    · have hx := (mem_filter.mp hJ).2
      have hx' := (mem_filter.mp hJ').2
      dsimp only at e
      have k : ∀ A : Finset ℕ, x ∈ A → (m ∈ A ↔ x ∈ if m ∈ A then A else insert m (A.erase x)) := fun A hA => by
        split
        · next h => exact ⟨fun _ => hA, fun _ => h⟩
        · next h => simp [h, hxm]
      have k1 : m ∈ J ↔ m ∈ J' := by rw [k J hx, k J' hx', e]
      by_cases hm : m ∈ J
      · rwa [ite_eq_left hm, ite_eq_left (k1.mp hm)] at e
      · have hm' : m ∉ J' := fun h => hm (k1.mpr h)
        rw [ite_eq_right hm, ite_eq_right hm'] at e
        have k2 : ∀ {A : Finset ℕ}, x ∈ A → m ∉ A → insert x ((insert m (A.erase x)).erase m) = A := fun {A} h1 h2 => by
          rw [erase_insert (by simp [h2]), insert_erase h1]
        rw [← k2 hx hm, ← k2 hx' hm', e]
  have h2 : ∑ x ∈ range (m+1), (R.filter fun J => x ∈ J).card = R.card * j := by
    simp only [card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨h3, h4⟩ := mem_filter.mp hJ
    rw [← card_filter, one_mul, ← h4]
    congr 1; ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp (hS h3) h, h⟩⟩
  rw [mul_comm j, ← h2]
  calc _ ≤ ∑ _x ∈ range (m+1), (R.filter fun J => m ∈ J).card := sum_le_sum h1
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- all traces of one size have equally many extensions -/
theorem layer_lift (hm : m ≤ n) {S : Finset (Finset ℕ)} (hS : S ⊆ (range m).powerset) (hj : j ≤ d) (p : Finset ℕ → Prop)
    [DecidablePred p] (hp : ∀ A, p (A ∩ range m) ↔ p A) :
    (((lift n d m S).filter fun A => sz m A = j).filter p).card =
      ((S.filter fun J => J.card = j).filter p).card * (n - m).choose (d - j) := by
  have h : ∀ A ∈ ((lift n d m S).filter fun A => sz m A = j).filter p,
      A ∩ range m ∈ (S.filter fun J => J.card = j).filter p := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨h1, h3⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_lift.mp h1).2, h3⟩, (hp A).mpr h2⟩
  rw [card_eq_sum_card_fiberwise h, sum_congr rfl (g := fun _ => (n - m).choose (d - j)), sum_const, smul_eq_mul]
  intro J hJ
  obtain ⟨h1, h2⟩ := mem_filter.mp hJ
  obtain ⟨h1, h3⟩ := mem_filter.mp h1
  rw [← h3, ← fib_card hm (mem_powerset.mp (hS h1)) (by omega)]
  congr 1; ext A
  simp only [mem_filter, mem_lift, mem_fib]
  constructor
  · rintro ⟨⟨⟨⟨h4, _⟩, _⟩, _⟩, h5⟩; exact ⟨h4, h5⟩
  · rintro ⟨h4, h5⟩
    exact ⟨⟨⟨⟨h4, by rw [h5]; exact h1⟩, by unfold sz; rw [h5]⟩, (hp A).mp (by rw [h5]; exact h2)⟩, h5⟩

theorem row_cap (P : Par r c n t d ρ a b w) {ε C : ℝ} (hε : 0 < ε) (hε1 : r / c * (C + 8) * ε + ε < 1)
    (hε2 : 7 * ε ≤ a)
    (hmn : m + 1 ≤ n) (hm : |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t) {S : Finset (Finset ℕ)} (hd : DomC (m+1) S)
    (hS : S ⊆ (range (m+1)).powerset) (hN : (0:ℝ) < (lift n d (m+1) S).card)
    (hat : (((lift n d (m+1) S).filter fun A => 5 * ε * t < |(sz (m+1) A : ℝ) - a * w|).card : ℝ) ≤ ε * (lift n d (m+1) S).card)
    (hsh : (((lift n d (m+1) S).filter fun A => m ∈ A).card : ℝ) ≤ (a + C * ε) * (lift n d (m+1) S).card) :
    ∃ K : ℕ, (S.filter fun J => J.card = K).Nonempty ∧
      r * ((S.filter fun J => J.card = K).filter fun J => m ∈ J).card < (S.filter fun J => J.card = K).card ∧
      a * w - 5 * ε * t ≤ K ∧
      (((lift n d (m+1) S).filter fun A => K < sz (m+1) A).card : ℝ) ≤ r / c * (C + 8) * ε * (lift n d (m+1) S).card := by
  classical
  set L := lift n d (m+1) S with hL
  have hr := P.r3'; have c0 := P.c0; have a0 := P.a0; have a13 := P.a13; have ahi := P.ahi
  have ht1 := P.t1'; have tw := P.tw
  have hr0 : (0:ℝ) < r := by linarith
  let good : ℕ → Prop := fun j => r * ((S.filter fun J => J.card = j).filter fun J => m ∈ J).card < (S.filter fun J => J.card = j).card
  have hle : ∀ A ∈ L, sz (m+1) A ≤ d := fun A hA => sz_le_card (mem_lift.mp hA).1
  have mp : ∀ A : Finset ℕ, m ∈ A ∩ range (m+1) ↔ m ∈ A := fun A => by simp
  have cnt : ∀ j ≤ d, (L.filter fun A => sz (m+1) A = j).card = (S.filter fun J => J.card = j).card * (n - (m+1)).choose (d - j) :=
    fun j hj => by
      have := layer_lift hmn hS hj (fun _ => True) fun _ => Iff.rfl
      simpa using this
  have cnt' : ∀ j ≤ d, ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card =
      ((S.filter fun J => J.card = j).filter fun J => m ∈ J).card * (n - (m+1)).choose (d - j) :=
    fun j hj => layer_lift hmn hS hj (fun A => m ∈ A) mp
  -- lower bounds for the share, layer by layer
  let φ : ℕ → ℝ := fun j => if good j then (if a * w - 5 * ε * t ≤ j then a - 7 * ε else 0) else 1 / r
  have low : ∀ j ≤ d, φ j * (L.filter fun A => sz (m+1) A = j).card ≤ ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card := by
    intro j hj
    change (if good j then (if a * w - 5 * ε * t ≤ j then a - 7 * ε else 0) else 1 / r) * _ ≤ _
    split
    · split
      · next h1 h2 =>
        have h3 : j * (L.filter fun A => sz (m+1) A = j).card ≤ (m + 1) * ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card := by
          rw [cnt j hj, cnt' j hj, ← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (share_ge hd hS j)
        have h4 : (a - 7 * ε) * ((m:ℝ) + 1) ≤ j := by
          have h5 := (abs_le.mp hm).2
          push_cast at h5
          have h6 : (a - 7 * ε) * ((m:ℝ) + 1) ≤ (a - 7 * ε) * (w + 2 * ε * t) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h7 : 7 * ε * t ≤ 7 * ε * w := by gcongr
          have h8 : a * (2 * ε * t) ≤ 1 * (2 * ε * t) := by gcongr; linarith
          have h9 : 0 ≤ 7 * ε * (2 * ε * t) := by positivity
          linarith
        have h3 : (j:ℝ) * (L.filter fun A => sz (m+1) A = j).card ≤ (m + 1) * ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card := by
          exact_mod_cast h3
        refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < m + 1 by positivity)
        refine le_trans ?_ h3
        rw [← mul_assoc, mul_comm ((m:ℝ) + 1)]
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
      · rw [zero_mul]; exact Nat.cast_nonneg _
    · next h1 =>
      have h2 : (L.filter fun A => sz (m+1) A = j).card ≤ r * ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card := by
        rw [cnt j hj, cnt' j hj, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (not_lt.mp h1)
      have h2 : ((L.filter fun A => sz (m+1) A = j).card : ℝ) ≤ r * ((L.filter fun A => sz (m+1) A = j).filter fun A => m ∈ A).card := by
        exact_mod_cast h2
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hr0, mul_comm _ (r:ℝ)]; exact h2
  have hmaps : ∀ A ∈ L, sz (m+1) A ∈ range (d+1) := fun A hA => mem_range.mpr (by have := hle A hA; omega)
  have tot : ∑ A ∈ L, φ (sz (m+1) A) ≤ (L.filter fun A => m ∈ A).card := by
    rw [← sum_fiberwise_of_maps_to hmaps, card_eq_sum_card_fiberwise (f := sz (m+1)) (t := range (d+1))
      (fun A hA => hmaps A (mem_filter.mp hA).1)]
    push_cast
    refine sum_le_sum fun j hj => ?_
    have h1 : ∑ A ∈ L.filter (fun A => sz (m+1) A = j), φ (sz (m+1) A) = φ j * (L.filter fun A => sz (m+1) A = j).card := by
      rw [sum_congr rfl (g := fun _ => φ j) (fun A hA => by rw [(mem_filter.mp hA).2]), sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, filter_comm]
    exact low j (by have := mem_range.mp hj; omega)
  -- the sum of the lower bounds
  set B := L.filter fun A => ¬ good (sz (m+1) A) with hB
  set Y := L.filter fun A => 5 * ε * t < |(sz (m+1) A : ℝ) - a * w| with hY
  have ha7 : 0 ≤ a - 7 * ε := by linarith
  have sumlow : (B.card : ℝ) * (1 / r) + ((L.card : ℝ) - B.card - Y.card) * (a - 7 * ε) ≤ ∑ A ∈ L, φ (sz (m+1) A) := by
    have h1 : ∀ A ∈ L, (if ¬ good (sz (m+1) A) then 1 / (r:ℝ) - (a - 7 * ε) else 0) + (a - 7 * ε) -
        (if 5 * ε * t < |(sz (m+1) A : ℝ) - a * w| then (a - 7 * ε) else 0) ≤ φ (sz (m+1) A) := by
      intro A _
      change _ ≤ if good _ then (if a * w - 5 * ε * t ≤ _ then a - 7 * ε else 0) else 1 / (r:ℝ)
      by_cases h1 : good (sz (m+1) A)
      · simp only [h1, not_true, ite_false, ite_true]
        by_cases h2 : 5 * ε * t < |(sz (m+1) A : ℝ) - a * w|
        · rw [ite_eq_left h2]; split <;> linarith
        · rw [ite_eq_right h2, ite_eq_left (by have := (abs_le.mp (not_lt.mp h2)).1; linarith)]; linarith
      · simp only [h1, not_false_eq_true, ite_false, ite_true]
        split <;> linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum h1)
    rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hBb : (B.card : ℝ) ≤ r / c * (C + 8) * ε * L.card := by
    have h1 := sumlow.trans (tot.trans hsh)
    have h2 : c / r ≤ 1 / r - a := by
      rw [div_le_iff₀ hr0, sub_mul, one_div, inv_mul_cancel₀ hr0.ne']; linarith
    have hB0 : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
    have h3 : c / r * (B.card : ℝ) ≤ (1 / r - a) * B.card := by gcongr
    have h4 : (Y.card : ℝ) * (a - 7 * ε) ≤ ε * L.card * 1 := by
      refine mul_le_mul hat (by linarith) ha7 (by positivity)
    have h5 : 0 ≤ 7 * ε * (B.card : ℝ) := by positivity
    have h6 : c / r * (B.card : ℝ) ≤ (C + 8) * ε * L.card := by linarith
    calc (B.card : ℝ) = r / c * (c / r * B.card) := by field_simp
      _ ≤ r / c * ((C + 8) * ε * L.card) := by gcongr
      _ = _ := by ring
  -- a typical good member
  have ex : ∃ A ∈ L, good (sz (m+1) A) ∧ ¬ 5 * ε * t < |(sz (m+1) A : ℝ) - a * w| := by
    by_contra hcon
    push Not at hcon
    have h1 : L ⊆ B ∪ Y := fun A hA => by
      by_cases h : good (sz (m+1) A)
      · exact mem_union_right _ (mem_filter.mpr ⟨hA, hcon A hA h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hA, h⟩)
    have h2 : (L.card : ℝ) ≤ B.card + Y.card := by exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have h3 : (r / c * (C + 8) * ε + ε) * (L.card : ℝ) < 1 * L.card := by gcongr
    linarith
  obtain ⟨A₀, hA₀, hg, ht0⟩ := ex
  have hne : (((range (d+1)).filter fun j => good j)).Nonempty := ⟨_, mem_filter.mpr ⟨hmaps A₀ hA₀, hg⟩⟩
  obtain ⟨K, hK, hmax⟩ := exists_max_image _ id hne
  have hKg := (mem_filter.mp hK).2
  refine ⟨K, card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hKg), hKg, ?_, le_trans ?_ hBb⟩
  · have h1 : sz (m+1) A₀ ≤ K := hmax _ (mem_filter.mpr ⟨hmaps A₀ hA₀, hg⟩)
    have h1 : (sz (m+1) A₀ : ℝ) ≤ K := by exact_mod_cast h1
    have := (abs_le.mp (not_lt.mp ht0)).1
    linarith
  · refine Nat.cast_le.mpr (card_le_card fun A hA => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨h1, fun h => ?_⟩
    have : sz (m+1) A ≤ K := hmax _ (mem_filter.mpr ⟨hmaps A h1, h⟩)
    omega

end LargeT
