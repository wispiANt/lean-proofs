module

public import Myers.Reduction

@[expose] public section

/-! Tied thresholds and the closure condition at zero slack. -/
open Finset
namespace Myers.K4
variable {n : ℕ}

abbrev pairs (r : Fin n → Fin n → Prop) [DecidableRel r] := ch r 2 univ
abbrev m (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] (v : Fin n) :=
  pairs r v + pairs s v
variable (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

def low (i : ℕ) : Finset (Fin n) := {x | m r s x < R 2 i}
def slack (i : ℕ) := 4*w 4 i - ∑ x, (R 2 i - m r s x)

theorem slack_eq (L : Lines r s 2) (i : ℕ) :
    (∑ x, (R 2 i - m r s x)) + slack r s i = 4*w 4 i :=
  Nat.add_sub_of_le (thresh r s L univ i)

theorem balance {v : Fin n} {i : ℕ} (L : Lines r s 2) (hv : m r s v = R 2 i) :
    (∑ x ∈ insert v (low r s i), m r s x) + 4*w 4 i =
      #(insert v (low r s i)) * R 2 i + slack r s i := by
  let V := insert v (low r s i)
  have e : (∑ x ∈ V, m r s x) + (∑ x, (R 2 i - m r s x)) = #V * R 2 i := by
    rw [← sum_subset (subset_univ V) (fun x _ hx => by
      have hx' : x ∉ low r s i := fun h => hx (mem_insert_of_mem h)
      simp [low] at hx'
      exact Nat.sub_eq_zero_of_le hx'), ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => Nat.add_sub_of_le ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact hv.le
    · exact (mem_filter.mp hx).2.le
  change (∑ x ∈ V, _) + _ = #V * _ + _
  have := slack_eq r s L i
  omega

theorem endpoint {v : Fin n} {i : ℕ} (L : Lines r s 2) (hv : m r s v = R 2 i)
    {z : Fin n} (hz : z ∈ insert v (low r s i)) :
    m r s z ≤ ch r 2 (insert v (low r s i)) z +
      ch s 2 (insert v (low r s i)) z + slack r s i := by
  let V := insert v (low r s i)
  let f x := ch r 2 V x + ch s 2 V x
  have e : #V * R 2 i ≤ (∑ x ∈ V, f x) + 4*w 4 i := by
    unfold f
    rw [sum_add_distrib]
    exact L V i
  have le : ∑ x ∈ V.erase z, f x ≤ ∑ x ∈ V.erase z, m r s x :=
    sum_le_sum fun x _ => add_le_add (ch_mono r (subset_univ V) 2 x) (ch_mono s (subset_univ V) 2 x)
  have e' : (∑ x ∈ V, m r s x) + 4*w 4 i = #V * R 2 i + slack r s i :=
    balance r s L hv
  rw [← sum_erase_add V _ hz] at e e'
  change m r s z ≤ f z + _
  omega

theorem low_size {v : Fin n} {i : ℕ} (L : Lines r s 2) (hv : m r s v = R 2 i)
    (he : slack r s i = 0) : #(low r s i) ≤ 2*i+5 := by
  let V := insert v (low r s i)
  have e : (∑ x ∈ V, m r s x) + 4*w 4 i = #V * R 2 i + slack r s i :=
    balance r s L hv
  have le : #V * R 2 (i+1) ≤ (∑ x ∈ V, m r s x) + 4*w 4 (i+1) := by
    apply (L V (i+1)).trans
    unfold tot
    rw [← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun x _ =>
      add_le_add (ch_mono r (subset_univ V) 2 x) (ch_mono s (subset_univ V) 2 x)) _
  have step : R 2 (i+1) = R 2 i + (i+2) := by
    rw [R, R, w_choose, w_choose, show i+1+2 = i+2+1 by omega, Nat.choose_succ_succ']
    simp [add_comm]
  have step' : w 4 (i+1) = w 4 i + R 2 (i+1) := by
    rw [w_succ 3, P_succ]
  rw [step', step, mul_add] at le
  have hr : 2 * R 2 (i+1) = (i+3)*(i+2) := by
    rw [R, w_choose, show i+1+2 = i+2+1 by omega]
    rw [mul_comm, ← Nat.add_one_mul_choose_eq (i+2) 1, Nat.choose_one_right]
  have h : #V * (i+2) ≤ (2*i+6) * (i+2) := by
    nlinarith
  have ev : #V = #(low r s i) + 1 := card_insert_of_notMem (by simp [low, hv])
  have := Nat.le_of_mul_le_mul_right h (by omega)
  omega

theorem pairs_pos [IsTrans (Fin n) r] [Std.Irrefl r] (v : Fin n) (hp : 0 < pairs r v) :
    ∃ x, r x v ∧ 0 < deg r univ x := by
  by_contra! h
  have e : pairs r v = 0 := by
    rw [pairs, ch]
    refine sum_eq_zero fun x hx => ?_
    rw [ch_one]
    exact Nat.eq_zero_of_le_zero (h x (mem_filter.mp hx).2)
  omega

theorem deg_two [IsTrans (Fin n) r] [Std.Irrefl r] (v : Fin n) (hp : 0 < pairs r v) :
    2 ≤ deg r univ v := by
  obtain ⟨x,hx,h⟩ := pairs_pos r v hp
  have := deg_lt r (mem_univ _) hx
  omega

theorem dropped (T V : Finset (Fin n)) (v : Fin n) (hd : Disjoint T V) :
    ch r 2 V v + (∑ x ∈ T with r x v, deg r univ x) ≤ pairs r v := by
  rw [pairs, ch, ch]
  simp only [ch_one]
  have h : (∑ x ∈ V with r x v, deg r V x) ≤ ∑ x ∈ V with r x v, deg r univ x :=
    sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_univ _))
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd.symm)]
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hx).elim
    (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)⟩

theorem pay [IsTrans (Fin n) r] [Std.Irrefl r] [IsTrans (Fin n) s] [Std.Irrefl s]
    (L : Lines r s 2) (f : Fin n → ℕ) (hf : ∀ x y, x ≠ y → f x ≤ f y → r x y ∨ s x y)
    (i : ℕ) (he : 0 < slack r s i) (T : Finset (Fin n))
    (ht : ∀ x ∈ T, m r s x = R 2 i ∧ 0 < pairs r x ∧ 0 < pairs s x) :
    #T ≤ slack r s i := by
  by_cases hsmall : #T ≤ 1
  · omega
  obtain ⟨v, hv, hmax⟩ := T.exists_max_image f (card_pos.mp (by omega))
  let V := insert v (low r s i)
  have hd : Disjoint (T.erase v) V := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    rcases mem_insert.mp hx' with h | h
    · exact (mem_erase.mp hx).1 h
    · exact (mem_filter.mp h).2.ne (ht x (mem_of_mem_erase hx)).1
  have e := endpoint r s L (ht v hv).1 (mem_insert_self v _)
  have a := dropped r (T.erase v) V v hd
  have b := dropped s (T.erase v) V v hd
  have lower : #(T.erase v) * 2 ≤ (∑ x ∈ T.erase v with r x v, deg r univ x) +
      ∑ x ∈ T.erase v with s x v, deg s univ x := by
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    rcases hf x v hne (hmax x hx') with h | h
    · rw [ite_eq_left h]; exact (deg_two r x (ht x hx').2.1).trans (Nat.le_add_right _ _)
    · rw [ite_eq_left h]; exact (deg_two s x (ht x hx').2.2).trans (Nat.le_add_left _ _)
  rw [card_erase_of_mem hv] at lower
  change pairs r v + pairs s v ≤ ch r 2 V v + ch s 2 V v + slack r s i at e
  omega

def Closed (V : Finset (Fin n)) : Prop :=
  ∀ ⦃x y z⦄, r x y → r y z → z ∈ V → x ∈ V ∧ y ∈ V

theorem closed_of_eq (V : Finset (Fin n))
    (h : ∀ z ∈ V, pairs r z ≤ ch r 2 V z) : Closed r V := by
  intro x y z hxy hyz hz
  specialize h z hz
  rw [pairs, ch, ch] at h
  simp only [ch_one] at h
  by_contra hn
  have e : (∑ u ∈ V with r u z, deg r V u) < ∑ u : Fin n with r u z, deg r univ u := by
    by_cases hy : y ∈ V
    · refine lt_of_lt_of_le (sum_lt_sum ?_ ⟨y, mem_filter.mpr ⟨hy,hyz⟩, ?_⟩)
        (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ _)))
      · exact fun u _ => card_le_card (filter_subset_filter _ (subset_univ _))
      · exact card_lt_card ⟨filter_subset_filter _ (subset_univ _),
          fun hsub => hn ⟨(mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,hxy⟩))).1,hy⟩⟩
    · have le : (∑ u ∈ V with r u z, deg r V u) ≤
          ∑ u ∈ ({u | r u z} : Finset (Fin n)).erase y, deg r univ u := by
        refine le_trans (sum_le_sum (g := deg r univ) fun u _ =>
          card_le_card (filter_subset_filter _ (subset_univ _))) (sum_le_sum_of_subset ?_)
        intro u hu
        exact mem_erase.mpr ⟨fun e => hy (e ▸ (mem_filter.mp hu).1),
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩⟩
      rw [← sum_erase_add _ _ (mem_filter.mpr ⟨mem_univ y, hyz⟩)]
      exact lt_of_le_of_lt le (Nat.lt_add_of_pos_right
        (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hxy⟩⟩))
  exact e.not_ge h

theorem zero_closed {v : Fin n} {i : ℕ} (L : Lines r s 2) (hv : m r s v = R 2 i)
    (he : slack r s i = 0) :
    Closed r (insert v (low r s i)) ∧ Closed s (insert v (low r s i)) := by
  constructor <;> apply closed_of_eq <;> intro z hz
  all_goals
    have h := endpoint r s L hv hz
    have hr : ch r 2 (insert v (low r s i)) z ≤ pairs r z := ch_mono r (subset_univ _) _ _
    have hs : ch s 2 (insert v (low r s i)) z ≤ pairs s z := ch_mono s (subset_univ _) _ _
    unfold m at h
    omega

end Myers.K4
