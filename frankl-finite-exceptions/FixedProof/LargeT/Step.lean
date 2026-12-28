module

public import FixedProof.LargeT.Low

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m v j : ℕ} {ρ a b w : ℝ} {A J : Finset ℕ}

theorem sz_drop {J' : Finset ℕ} (h : J' ⊆ J) (j : ℕ) : sz j J' ≤ sz j J := card_le_card (inter_subset_inter_right h)

theorem DomC.sub {S : Finset (Finset ℕ)} (h : DomC m S) (hS : S ⊆ (range m).powerset) (hJ : J ∈ S) {J' : Finset ℕ}
    (h' : J' ⊆ J) : J' ∈ S :=
  h J hJ J' (h'.trans (mem_powerset.mp (hS hJ))) fun j _ => sz_drop h' j

/-- the sets that stay in `S` after adding the label `m` -/
def plus (m : ℕ) (S : Finset (Finset ℕ)) : Finset (Finset ℕ) := (range m).powerset.filter fun J => insert m J ∈ S

def minus (m : ℕ) (S : Finset (Finset ℕ)) : Finset (Finset ℕ) := (range m).powerset.filter fun J => J ∈ S

theorem lift_minus (S : Finset (Finset ℕ)) : lift n d m (minus m S) = lift n d m S := by
  ext A; simp only [mem_lift, minus, mem_filter, mem_powerset]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inter_subset_right, h.2⟩⟩

theorem mem_lift_succ {S : Finset (Finset ℕ)} (hd : DomC (m+1) S) (hS : S ⊆ (range (m+1)).powerset) :
    A ∈ lift n d (m+1) S ↔ A ∈ lift n d m S ∧ (m ∈ A → A ∈ lift n d m (plus m S)) := by
  simp only [mem_lift, plus, mem_filter, mem_powerset]
  rw [trace_succ]
  by_cases hm : m ∈ A
  · simp only [hm, ite_true, true_implies]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, hd.sub hS h2 (subset_insert _ _)⟩, h1, inter_subset_right, h2⟩
    · rintro ⟨-, h1, -, h2⟩; exact ⟨h1, h2⟩
  · simp [hm]

/-- few sets of a row have an atypical trace size -/
theorem atyp (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ c ^ 2 / 16) (hε2 : 10 * r * ε ≤ c ^ 2 / 8) :
    ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t →
    ∀ m : ℕ, |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t → ∀ S : Fin r → Finset (Finset ℕ), Tm t (m+1) S →
    (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) → ∀ i,
    (((lift n d m (S i)).filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w|).card : ℝ) ≤
      (2 / c + 1) * (ε / t) * (lift n d m (S i)).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩
  have hcc : c ^ 2 ≤ c := by nlinarith
  obtain ⟨T₁, h1⟩ := loc r hc hε (by linarith)
  obtain ⟨T₂, h2⟩ := low_small r hc (show 0 < c ^ 2 / 8 by positivity) hε (by linarith) hε2
  refine ⟨T₁ + T₂ + ⌈1 / ε⌉₊, fun n t d ρ a b w P ht m hm S hS hO i => ?_⟩
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have hεt : 1 ≤ ε * t := ceil_mul hε (by omega)
  have hm' := hm
  push_cast at hm'
  obtain ⟨g1, g2⟩ := abs_le.mp hm'
  obtain ⟨r1, r2, r3⟩ := P.room2 hε (by linarith) (v := m + 1) (by push_cast; linarith)
  have hmn1 : m + 1 ≤ n := by exact_mod_cast r1
  have hmn : m < n := by omega
  push_cast at r2
  have hrows := hS.rows (n := n) (d := d) hmn1
  obtain ⟨-, hB, -⟩ := h1 n t d ρ a b w P (by omega) _ hrows hO
  have hB := hB i (m+1) hm
  have hL := h2 n t d ρ a b w P (by omega) m hm _ hrows hO i
  have tn := P.tn
  have hnm : c / 2 * t ≤ n - m := by
    have : c / 2 * t ≤ c / 2 * n := by gcongr
    linarith
  have hnm0 : (0:ℝ) < n - m := lt_of_lt_of_le (by positivity) hnm
  have wd := P.wd
  have b0 := P.b0; have b1 := P.b1; have bhi := P.bhi
  classical
  set U := lift n d m (S i) with hU
  set N := lift n d (m+1) (S i) with hN
  have hNU : N ⊆ U := fun A hA => ((mem_lift_succ (hS.dom i) (hS.sub i)).mp hA).1
  have hNU' : (N.card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card hNU)
  have hδ : 0 ≤ ε / t := by positivity
  -- the traces of atypical size
  set Q := U.filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w| ∧ a * w - c ^ 2 / 8 * t ≤ (sz m A : ℝ) with hQ
  have trace_sz : ∀ A B : Finset ℕ, B ∩ range m = A ∩ range m → sz m B = sz m A := fun A B h => by unfold sz; rw [h]
  have Qsub : Q ⊆ Cn n d := fun A hA => (mem_lift.mp (mem_filter.mp hA).1).1
  have hQ1 := share_near (x := (1 - c / 2) / 2) (y := (1 - c / 2) / 2) hmn Qsub (fun A hA B hB h => by
      obtain ⟨h3, h4⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_lift.mpr ⟨hB, by rw [h]; exact (mem_lift.mp h3).2⟩, ?_⟩
      rw [trace_sz A B h]; exact h4) (fun A hA => by
      obtain ⟨h3, h4, h5⟩ := mem_filter.mp hA
      have h6 : (sz m A : ℝ) ≤ d := by exact_mod_cast sz_le_card (Qsub hA)
      have z0 : 0 ≤ ((d:ℝ) - sz m A) / (n - m) := div_nonneg (by linarith) hnm0.le
      have z1 : ((d:ℝ) - sz m A) / (n - m) ≤ 1 - c / 2 := by
        rw [div_le_iff₀ hnm0]
        have h7 : (d:ℝ) - sz m A ≤ b * (n - m) + b * (m - w) + c ^ 2 / 8 * t := by linarith
        have h8 : b * (m - w) ≤ 1 * (2 * ε * t) := by
          by_cases h : 0 ≤ (m:ℝ) - w
          · exact mul_le_mul b1.le (by linarith) h (by norm_num)
          · push Not at h
            have := mul_nonpos_of_nonneg_of_nonpos b0.le h.le
            have : 0 < 2 * ε * t := by positivity
            linarith
        have h9 : 2 * ε * t ≤ c ^ 2 / 8 * t := by gcongr; linarith
        have h10 : c / 2 * (c / 2 * t) ≤ c / 2 * (n - m) := by gcongr
        have h11 : b * (n - m) ≤ (1 - c) * (n - m) := by gcongr
        nlinarith
      rw [abs_le]; constructor <;> linarith)
  have hQ2 : ((Q.filter fun A => m ∉ A).card : ℝ) ≤ ε / t * N.card := by
    refine le_trans (Nat.cast_le.mpr (card_le_card fun A hA => ?_)) hB
    obtain ⟨h3, h4⟩ := mem_filter.mp hA
    obtain ⟨h5, h6, -⟩ := mem_filter.mp h3
    refine mem_filter.mpr ⟨(mem_lift_succ (hS.dom i) (hS.sub i)).mpr ⟨h5, fun h => absurd h h4⟩, ?_⟩
    have e : sz (m+1) A = sz m A := by unfold sz; rw [trace_succ, ite_eq_right h4]
    rw [e]
    have : 0 < ε * t := by positivity
    linarith
  have hQ3 : (Q.card : ℝ) = (Q.filter fun A => m ∈ A).card + (Q.filter fun A => m ∉ A).card := by
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  have hQ4 : (Q.card : ℝ) ≤ 2 / c * (ε / t * N.card) := by
    have := (abs_le.mp hQ1).2
    have h3 : c / 2 * (Q.card : ℝ) ≤ ε / t * N.card := by linarith
    calc (Q.card : ℝ) = 2 / c * (c / 2 * Q.card) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : (U.filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w|) ⊆
      Q ∪ (Cn n d).filter fun A => (sz m A : ℝ) < a * w - c ^ 2 / 8 * t := by
    intro A hA
    obtain ⟨h4, h5⟩ := mem_filter.mp hA
    by_cases h : (sz m A : ℝ) < a * w - c ^ 2 / 8 * t
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_lift.mp h4).1, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h4, h5, not_lt.mp h⟩)
  have h4 : ((U.filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w|).card : ℝ) ≤
      Q.card + ((Cn n d).filter fun A => (sz m A : ℝ) < a * w - c ^ 2 / 8 * t).card := by
    exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
  calc _ ≤ 2 / c * (ε / t * N.card) + ε / t * N.card := by linarith
    _ = (2 / c + 1) * (ε / t) * N.card := by ring
    _ ≤ _ := by gcongr

/-- the share of the label `m` in a trace-determined part of a row is close to `b` -/
theorem share (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ c ^ 2 / 16) (hε2 : 10 * r * ε ≤ c ^ 2 / 8) :
    ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t →
    ∀ m : ℕ, |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t → ∀ S : Fin r → Finset (Finset ℕ), Tm t (m+1) S →
    (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) → ∀ i, ∀ R ⊆ S i,
    |(((lift n d m R).filter fun A => m ∈ A).card : ℝ) - b * (lift n d m R).card| ≤
      18 / c * ε * (lift n d m R).card + (2 / c + 1) * (ε / t) * (lift n d m (S i)).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩
  have hcc : c ^ 2 ≤ c := by nlinarith
  obtain ⟨T₁, h1⟩ := atyp r hc hε hε1 hε2
  refine ⟨T₁ + ⌈1 / ε⌉₊, fun n t d ρ a b w P ht m hm S hS hO i R hR => ?_⟩
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have hεt : 1 ≤ ε * t := ceil_mul hε (by omega)
  have hAt := h1 n t d ρ a b w P (by omega) m hm S hS hO i
  push_cast at hm
  obtain ⟨g1, g2⟩ := abs_le.mp hm
  obtain ⟨r1, r2, r3⟩ := P.room2 hε (by linarith) (v := m + 1) (by push_cast; linarith)
  have hmn : m < n := by
    have : m + 1 ≤ n := by exact_mod_cast r1
    omega
  push_cast at r2
  have tn := P.tn
  have hnm : c / 2 * t ≤ n - m := by
    have : c / 2 * t ≤ c / 2 * n := by gcongr
    linarith
  have hnm0 : (0:ℝ) < n - m := lt_of_lt_of_le (by positivity) hnm
  have wd := P.wd
  have b0 := P.b0; have b1 := P.b1
  classical
  have trace_sz : ∀ A B : Finset ℕ, B ∩ range m = A ∩ range m → sz m B = sz m A := fun A B h => by unfold sz; rw [h]
  set U := lift n d m (S i) with hU
  -- the given set of traces
  set W := lift n d m R with hW
  set W1 := W.filter fun A => ¬ 6 * ε * t < |(sz m A : ℝ) - a * w| with hW1
  set W2 := W.filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w| with hW2
  have W1sub : W1 ⊆ Cn n d := fun A hA => (mem_lift.mp (mem_filter.mp hA).1).1
  have h3 := share_near (x := b) (y := 18 / c * ε) hmn W1sub (fun A hA B hB h => by
      obtain ⟨h3, h4⟩ := mem_filter.mp hA
      refine mem_filter.mpr ⟨mem_lift.mpr ⟨hB, by rw [h]; exact (mem_lift.mp h3).2⟩, ?_⟩
      rw [trace_sz A B h]; exact h4) (fun A hA => by
      have h4 := (mem_filter.mp hA).2
      push Not at h4
      obtain ⟨h5, h6⟩ := abs_le.mp h4
      have e : ((d:ℝ) - sz m A) / (n - m) - b = ((a * w - sz m A) + b * (m - w)) / (n - m) := by
        rw [← wd]; field_simp; ring
      have h7 : |b * (m - w)| ≤ 3 * ε * t := by
        rw [abs_mul, abs_of_pos b0]
        have : |(m:ℝ) - w| ≤ 3 * ε * t := by rw [abs_le]; constructor <;> linarith
        have := abs_nonneg ((m:ℝ) - w)
        nlinarith
      obtain ⟨h8, h9⟩ := abs_le.mp h7
      rw [e, abs_div, abs_of_pos hnm0, div_le_iff₀ hnm0]
      calc |a * w - sz m A + b * (m - w)| ≤ 9 * ε * t := by rw [abs_le]; constructor <;> linarith
        _ = 18 / c * ε * (c / 2 * t) := by field_simp; ring
        _ ≤ _ := by gcongr)
  have h4 : (W2.card : ℝ) ≤ (2 / c + 1) * (ε / t) * U.card := by
    refine le_trans (Nat.cast_le.mpr (card_le_card fun A hA => ?_)) hAt
    obtain ⟨h5, h6⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_lift.mpr ⟨(mem_lift.mp h5).1, hR (mem_lift.mp h5).2⟩, h6⟩
  have e1 : (W.card : ℝ) = W2.card + W1.card := by exact_mod_cast (card_filter_add_card_filter_not _).symm
  have e2 : ((W.filter fun A => m ∈ A).card : ℝ) = (W2.filter fun A => m ∈ A).card + (W1.filter fun A => m ∈ A).card := by
    have e3 : W2.filter (fun A => m ∈ A) = (W.filter fun A => m ∈ A).filter fun A => 6 * ε * t < |(sz m A : ℝ) - a * w| := by
      rw [hW2, filter_comm]
    have e4 : W1.filter (fun A => m ∈ A) = (W.filter fun A => m ∈ A).filter fun A => ¬ 6 * ε * t < |(sz m A : ℝ) - a * w| := by
      rw [hW1, filter_comm]
    rw [e3, e4]
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  have h5 : ((W2.filter fun A => m ∈ A).card : ℝ) ≤ W2.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have h6 : (0:ℝ) ≤ (W2.filter fun A => m ∈ A).card := by positivity
  have h7 : (0:ℝ) ≤ W2.card := by positivity
  have h8 : b * (W2.card : ℝ) ≤ W2.card := mul_le_of_le_one_left h7 b1.le
  have h9 : 0 ≤ b * (W2.card : ℝ) := by positivity
  have h10 : 18 / c * ε * (W1.card : ℝ) ≤ 18 / c * ε * W.card := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  obtain ⟨h11, h12⟩ := abs_le.mp h3
  rw [e2, abs_le]
  have h13 : b * (W.card : ℝ) = b * W2.card + b * W1.card := by rw [e1]; ring
  constructor <;> linarith

/-- the size of a row before and after removing the label `m`, **Lemma 9** -/
theorem step_sizes {ε X Y : ℝ} {S : Finset (Finset ℕ)} (hd : DomC (m+1) S) (hS : S ⊆ (range (m+1)).powerset)
    (h : ∀ R ⊆ S, |(((lift n d m R).filter fun A => m ∈ A).card : ℝ) - b * (lift n d m R).card| ≤
      X * ε * (lift n d m R).card + Y * (lift n d m S).card) :
    (lift n d m (plus m S)).card ≤ (lift n d m S).card ∧
    |((lift n d (m+1) S).card : ℝ) - ((lift n d m S).card - b * ((lift n d m S).card - (lift n d m (plus m S)).card))| ≤
      X * ε * ((lift n d m S).card - (lift n d m (plus m S)).card) + Y * (lift n d m S).card ∧
    (((lift n d (m+1) S).filter fun A => m ∈ A).card : ℝ) ≤ (b + X * ε) * (lift n d m (plus m S)).card +
      Y * (lift n d m S).card ∧ lift n d (m+1) S ⊆ lift n d m S ∧ lift n d m (plus m S) ⊆ lift n d m S := by
  classical
  have hp : plus m S ⊆ S := fun J hJ => hd.sub hS (mem_filter.mp hJ).2 (subset_insert _ _)
  have hPU : lift n d m (plus m S) ⊆ lift n d m S := fun A hA =>
    mem_lift.mpr ⟨(mem_lift.mp hA).1, hp (mem_lift.mp hA).2⟩
  have hNU : lift n d (m+1) S ⊆ lift n d m S := fun A hA => ((mem_lift_succ hd hS).mp hA).1
  have e1 : lift n d m (S \ plus m S) = lift n d m S \ lift n d m (plus m S) := by
    ext A; simp only [mem_lift, mem_sdiff]; tauto
  have h1 := h (S \ plus m S) sdiff_subset
  have h2 := h (plus m S) hp
  have e2 : (((lift n d m S \ lift n d m (plus m S)).card : ℕ) : ℝ) = (lift n d m S).card - (lift n d m (plus m S)).card :=
    by
    rw [card_sdiff_of_subset hPU, Nat.cast_sub (card_le_card hPU)]
  rw [e1, e2] at h1
  have e3 : (lift n d m S \ lift n d m (plus m S)).filter (fun A => m ∈ A) = lift n d m S \ lift n d (m+1) S := by
    ext A; simp only [mem_filter, mem_sdiff, mem_lift_succ hd hS]; tauto
  have e4 : (((lift n d m S \ lift n d (m+1) S).card : ℕ) : ℝ) = (lift n d m S).card - (lift n d (m+1) S).card :=
    by
    rw [card_sdiff_of_subset hNU, Nat.cast_sub (card_le_card hNU)]
  rw [e3, e4] at h1
  have e5 : (lift n d (m+1) S).filter (fun A => m ∈ A) = (lift n d m (plus m S)).filter fun A => m ∈ A := by
    ext A; simp only [mem_filter, mem_lift_succ hd hS]
    exact ⟨fun h => ⟨h.1.2 h.2, h.2⟩, fun h => ⟨⟨hPU h.1, fun _ => h.1⟩, h.2⟩⟩
  refine ⟨card_le_card hPU, ?_, ?_, hNU, hPU⟩
  · rw [abs_sub_comm]; convert h1 using 2; ring
  · rw [e5]
    have := (abs_le.mp h2).2
    linarith

/-- **Lemma 10** -/
theorem Tm.step {S : Fin r → Finset (Finset ℕ)} (hS : Tm t (m+1) S) (l : Fin r) :
    Tm t m fun i => if i = l then plus m (S i) else minus m (S i) := by
  have dsub : ∀ {J' J : Finset ℕ}, J' ⊆ range m → J ⊆ range m → (∀ j ≤ m, sz j J' ≤ sz j J) →
      ∀ j ≤ m + 1, sz j J' ≤ sz j J := fun {J' J} h1 h2 h j hj => by
    rcases Nat.lt_or_ge j (m+1) with h3 | h3
    · exact h j (by omega)
    · have : ∀ B ⊆ range m, sz j B = sz m B := fun B hB => by
        unfold sz
        rw [inter_eq_left.mpr hB, inter_eq_left.mpr (hB.trans (range_subset_range.mpr (by omega)))]
      rw [this _ h1, this _ h2]; exact h m le_rfl
  have hins : ∀ {J : Finset ℕ}, J ⊆ range m → (∀ j ≤ m, sz j (insert m J) = sz j J) ∧
      sz (m+1) (insert m J) = sz m J + 1 := fun {J} hJ => by
    have hmJ : m ∉ J := fun h => by have := mem_range.mp (hJ h); omega
    constructor
    · intro j hj
      unfold sz; congr 1; ext x; simp only [mem_inter, mem_insert, mem_range]; grind
    · unfold sz
      rw [inter_eq_left.mpr hJ, inter_eq_left.mpr, card_insert_of_notMem hmJ]
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_range.mpr (by omega)
      · have := mem_range.mp (hJ h); exact mem_range.mpr (by omega)
  refine ⟨fun i => ?_, fun i => ?_, fun J hJ => ?_⟩
  · split <;> exact filter_subset _ _
  · intro J hJ J' hJ' h
    by_cases hi : i = l
    · simp only [hi, ite_true] at hJ ⊢
      obtain ⟨h1, h2⟩ := mem_filter.mp hJ
      have h1 := mem_powerset.mp h1
      refine mem_filter.mpr ⟨mem_powerset.mpr hJ', hS.dom l _ h2 _ ?_ fun j hj => ?_⟩
      · exact insert_subset (mem_range.mpr (by omega)) (hJ'.trans (range_subset_range.mpr (by omega)))
      · rcases Nat.lt_or_ge j (m+1) with h3 | h3
        · rw [(hins hJ').1 j (by omega), (hins h1).1 j (by omega)]; exact h j (by omega)
        · have : j = m + 1 := by omega
          subst this
          rw [(hins hJ').2, (hins h1).2]; exact Nat.add_le_add_right (h m le_rfl) 1
    · simp only [hi, ite_false] at hJ ⊢
      obtain ⟨h1, h2⟩ := mem_filter.mp hJ
      exact mem_filter.mpr ⟨mem_powerset.mpr hJ', hS.dom i _ h2 _ (hJ'.trans (range_subset_range.mpr (by omega)))
        (dsub hJ' (mem_powerset.mp h1) h)⟩
  · have hJm : ∀ i, J i ⊆ range m := fun i => by
      have := hJ i
      split at this <;> exact mem_powerset.mp (mem_filter.mp this).1
    obtain ⟨j, h1, h2⟩ := hS.wit (fun i => if i = l then insert m (J i) else J i) fun i => by
      have := hJ i
      by_cases hi : i = l
      · simp only [hi, ite_true] at this ⊢; exact (mem_filter.mp this).2
      · simp only [hi, ite_false] at this ⊢; exact (mem_filter.mp this).2
    rcases Nat.lt_or_ge j (m+1) with h3 | h3
    · refine ⟨j, by omega, le_trans (le_of_eq ?_) h2⟩
      congr 1; refine sum_congr rfl fun i _ => ?_
      split
      · exact ((hins (hJm i)).1 j (by omega)).symm
      · rfl
    · have : j = m + 1 := by omega
      subst this
      refine ⟨m, le_rfl, ?_⟩
      have h4 : ∑ i, sz (m+1) (if i = l then insert m (J i) else J i) = ∑ i, (sz m (J i) + if i = l then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        split
        · exact (hins (hJm i)).2
        · unfold sz
          rw [inter_eq_left.mpr (hJm i), inter_eq_left.mpr ((hJm i).trans (range_subset_range.mpr (by omega)))]; rfl
      rw [h4, sum_add_distrib, sum_ite_eq' univ l] at h2
      simp only [mem_univ, ite_true] at h2
      omega

end LargeT
