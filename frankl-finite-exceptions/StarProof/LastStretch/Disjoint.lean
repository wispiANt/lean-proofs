module

public import StarProof.LastStretch.Spectral

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {V : Finset ℕ} {a b c m : ℕ} {f g : Finset ℕ → ℝ}

/-- exchange the order in which two disjoint sets are drawn -/
theorem avg_swap (h : a + b ≤ V.card) (F : Finset ℕ → Finset ℕ → ℝ) :
    avg V a (fun A => avg (V \ A) b (F A)) = avg V b (fun B => avg (V \ B) a (fun A => F A B)) := by
  have h1 : ∀ (a b : ℕ) (F : Finset ℕ → Finset ℕ → ℝ), avg V a (fun A => avg (V \ A) b (F A)) =
      (∑ A ∈ V.powersetCard a, ∑ B ∈ (V \ A).powersetCard b, F A B) /
        (V.card.choose a * (V.card - a).choose b) := by
    intro a b F
    unfold avg
    rw [← div_div, sum_div, sum_div, sum_div]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
    rw [card_sdiff_of_subset h1, h2, div_right_comm]
  rw [h1, h1]
  congr 1
  · refine sum_comm' fun A B => ?_
    simp only [mem_powersetCard, subset_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3, h5⟩
    · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3, h5⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4.symm⟩, h5⟩
  · have e1 := Nat.choose_mul (n := V.card) (k := a + b) (s := a) (by omega)
    have e2 := Nat.choose_mul (n := V.card) (k := a + b) (s := b) (by omega)
    rw [Nat.add_sub_cancel_left] at e1
    rw [Nat.add_sub_cancel] at e2
    have e3 := Nat.choose_symm_add (a := a) (b := b)
    exact_mod_cast (e1.symm.trans (by rw [e3])).trans e2

/-- averaging over the subsets of a random set -/
theorem avg_tower (hac : a ≤ c) (hc : c ≤ V.card) (f : Finset ℕ → ℝ) :
    avg V c (fun C => avg C a f) = avg V a f := by
  have h1 := avg_compl (V := V) (b := V.card - c) (by omega) (fun C => avg C a f)
  rw [show V.card - (V.card - c) = c by omega] at h1
  rw [← h1, ← avg_swap (by omega) (fun A _ => f A)]
  refine avg_congr fun A hA hAc => avg_const ?_ _
  rw [card_sdiff_of_subset hA, hAc]; omega

theorem avg_disj (h : a + b ≤ V.card) (f : Finset ℕ → ℝ) :
    avg V b (fun B => avg (V \ B) a f) = avg V a f := by
  rw [avg_compl (by omega) (fun C => avg C a f), avg_tower (by omega) (by omega)]

/-- one more point: `avg` over the `c+1`-set is the normalised `up` -/
theorem avg_eq_up {C : Finset ℕ} (hC : C.card = c + 1) (hac : a ≤ c) (f : Finset ℕ → ℝ) :
    avg C a f = up (fun D => avg D a f) C / (c + 1) := by
  rw [← avg_tower (V := C) hac (by omega) f]
  have h := avg_pair (V := C) (a := 0) (by omega) (fun _ x => avg (C.erase x) a f)
  have h2 : avg C c (fun D => avg D a f) = avg C 1 (fun B => avg (C \ B) a f) := by
    rw [avg_compl (by omega) (fun D => avg D a f), hC]; rfl
  rw [h2]
  have h3 : avg C 1 (fun B => avg (C \ B) a f) = avg C 1 (fun S => ∑ x ∈ S, avg (C.erase x) a f) := by
    refine avg_congr fun A _ hA => ?_
    obtain ⟨x, rfl⟩ := card_eq_one.mp hA
    rw [sum_singleton, sdiff_singleton_eq_erase]
  rw [h3, eq_div_iff (by positivity)]
  simp only [avg_zero, sdiff_empty, hC] at h
  push_cast at h
  rw [zero_add, sub_zero, mul_one] at h
  exact h

theorem Null1.avg_eq_zero (h : Null1 V a f) : avg V a f = 0 := by
  unfold avg; rw [h, zero_div]

theorem null1_of_avg (ha : a ≤ V.card) (h : avg V a f = 0) : Null1 V a f := by
  unfold avg at h
  exact (div_eq_zero_iff.mp h).resolve_right (choose_pos' ha).ne'

theorem Null1.smul (h : Null1 V a f) (r : ℝ) : Null1 V a (fun A => f A / r) := by
  unfold Null1 at *; rw [← sum_div, h, zero_div]

theorem Null2.smul (h : Null2 V a f) (r : ℝ) : Null2 V a (fun A => f A / r) :=
  ⟨h.1.smul r, fun i hi => by rw [← sum_div, h.2 i hi, zero_div]⟩

theorem null_congr2 (hfg : ∀ A ∈ V.powersetCard a, f A = g A) (h : Null2 V a f) : Null2 V a g := by
  refine ⟨by unfold Null1; rw [← sum_congr rfl hfg]; exact h.1, fun i hi => ?_⟩
  rw [← h.2 i hi]
  exact (sum_congr rfl fun A hA => hfg A (mem_of_mem_filter _ hA)).symm

theorem null_congr1 (hfg : ∀ A ∈ V.powersetCard a, f A = g A) (h : Null1 V a f) : Null1 V a g := by
  unfold Null1; rw [← sum_congr rfl hfg]; exact h

theorem avg_sq_step (hc : c + 1 ≤ V.card) {K : ℝ}
    (h : ∑ S ∈ V.powersetCard (c+1), up f S ^ 2 ≤ K * ∑ A ∈ V.powersetCard c, f A ^ 2) :
    (c+1) * (V.card - c) * avg V (c+1) (fun C => (up f C / (c+1)) ^ 2) ≤
      K * avg V c (fun C => f C ^ 2) := by
  have h1 := choose_pos' hc
  have h2 := choose_pos' (V := V) (a := c) (by omega)
  have h3 : (V.card.choose (c+1) : ℝ) * (c+1) = V.card.choose c * (V.card - c) := by
    have := Nat.choose_succ_right_eq V.card c
    rw [← Nat.cast_sub (by omega : c ≤ V.card)]
    exact_mod_cast this
  have h4 : (0:ℝ) < V.card - c := by
    have : (c:ℝ) + 1 ≤ V.card := by exact_mod_cast hc
    linarith
  unfold avg
  simp only [div_pow]
  rw [← sum_div]
  have e : (c+1) * (V.card - c : ℝ) * ((∑ S ∈ V.powersetCard (c+1), up f S ^ 2) / (c+1) ^ 2 /
      V.card.choose (c+1)) = (∑ S ∈ V.powersetCard (c+1), up f S ^ 2) / V.card.choose c := by
    field_simp
    linear_combination (-∑ S ∈ V.powersetCard (c+1), up f S ^ 2) * h3
  rw [e, mul_div_assoc']
  gcongr

/-- **Lemma 3(a)**, form for subsets of a random `c`-set -/
theorem var_sub (ha : 0 < a) (haM : a < V.card) (f : Finset ℕ → ℝ) (h : Null1 V a f) :
    ∀ c, a ≤ c → c ≤ V.card → Null1 V c (fun C => avg C a f) ∧
      c * (V.card - a) * avg V c (fun C => avg C a f ^ 2) ≤
        a * (V.card - c) * avg V a (fun A => f A ^ 2) := by
  intro c hac
  induction c, hac using Nat.le_induction with
  | base =>
    intro _
    have e : ∀ A ∈ V.powersetCard a, f A = avg A a f := fun A hA => by
      obtain ⟨_, rfl⟩ := mem_powersetCard.mp hA; exact avg_self.symm
    refine ⟨null_congr1 e h, le_of_eq ?_⟩
    congr 1
    exact avg_congr fun A h1 h2 => by rw [← e A (mem_powersetCard.mpr ⟨h1, h2⟩)]
  | succ c hac ih =>
    intro hc
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : ∀ C ∈ V.powersetCard (c+1), up (fun D => avg D a f) C / ((c:ℝ)+1) = avg C a f :=
      fun C hC => (avg_eq_up (mem_powersetCard.mp hC).2 hac f).symm
    refine ⟨null_congr1 e (h1.up.smul _), ?_⟩
    have h3 := avg_sq_step hc (norm_up1 c _ hc h1)
    rw [avg_congr (g := fun C => avg C a f ^ 2)
      fun A h1 h2 => by rw [e A (mem_powersetCard.mpr ⟨h1, h2⟩)]] at h3
    have hc' : (c:ℝ) + 1 ≤ V.card := by exact_mod_cast hc
    have ha' : (a:ℝ) + 1 ≤ V.card := by exact_mod_cast haM
    have hc0 : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    set X := avg V (c+1) (fun C => avg C a f ^ 2)
    set Y := avg V c (fun C => avg C a f ^ 2)
    set Z := avg V a (fun A => f A ^ 2)
    push_cast
    have h4 : (0:ℝ) < V.card - c := by linarith
    refine le_of_mul_le_mul_right ?_ h4
    calc ((c:ℝ)+1) * (V.card - a) * X * (V.card - c) = (V.card - a) * ((c+1) * (V.card - c) * X) := by ring
      _ ≤ (V.card - a) * (c * (V.card - c - 1) * Y) := by gcongr; linarith
      _ = (V.card - c - 1) * (c * (V.card - a) * Y) := by ring
      _ ≤ (V.card - c - 1) * (a * (V.card - c) * Z) := by gcongr; linarith
      _ = _ := by ring

/-- **Lemma 3(b)**, the part orthogonal to the linear functions -/
theorem var_sub2 (ha : 0 < a) (haM : a + 1 < V.card) (f : Finset ℕ → ℝ) (h : Null2 V a f) :
    ∀ c, a ≤ c → c ≤ V.card → Null2 V c (fun C => avg C a f) ∧
      c * (c - 1) * ((V.card - a) * (V.card - a - 1)) * avg V c (fun C => avg C a f ^ 2) ≤
        a * (a - 1) * ((V.card - c) * (V.card - c - 1)) * avg V a (fun A => f A ^ 2) := by
  intro c hac
  induction c, hac using Nat.le_induction with
  | base =>
    intro _
    have e : ∀ A ∈ V.powersetCard a, f A = avg A a f := fun A hA => by
      obtain ⟨_, rfl⟩ := mem_powersetCard.mp hA; exact avg_self.symm
    refine ⟨null_congr2 e h, le_of_eq ?_⟩
    congr 1
    exact avg_congr fun A h1 h2 => by rw [← e A (mem_powersetCard.mpr ⟨h1, h2⟩)]
  | succ c hac ih =>
    intro hc
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : ∀ C ∈ V.powersetCard (c+1), up (fun D => avg D a f) C / ((c:ℝ)+1) = avg C a f :=
      fun C hC => (avg_eq_up (mem_powersetCard.mp hC).2 hac f).symm
    refine ⟨null_congr2 e (h1.up.smul _), ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    have h3 := avg_sq_step hc (norm_up2 d _ hc h1)
    rw [avg_congr (g := fun C => avg C a f ^ 2)
      fun A h1 h2 => by rw [e A (mem_powersetCard.mpr ⟨h1, h2⟩)]] at h3
    have hc' : (d:ℝ) + 2 ≤ V.card := by exact_mod_cast hc
    have ha' : (a:ℝ) + 2 ≤ V.card := by exact_mod_cast haM
    have hd0 : (0:ℝ) ≤ d := by positivity
    set X := avg V (d+1+1) (fun C => avg C a f ^ 2)
    set Y := avg V (d+1) (fun C => avg C a f ^ 2)
    set Z := avg V a (fun A => f A ^ 2)
    push_cast at h2 h3 ⊢
    have hX : 0 ≤ X := avg_nonneg fun _ _ _ => sq_nonneg _
    have hY : 0 ≤ Y := avg_nonneg fun _ _ _ => sq_nonneg _
    have hZ : 0 ≤ Z := avg_nonneg fun _ _ _ => sq_nonneg _
    rcases (hc'.eq_or_lt : (d:ℝ) + 2 = V.card ∨ _) with h5 | h5
    · -- the top layer
      have : (d:ℝ) * (V.card - d - 3) * Y ≤ 0 := by
        have : (V.card:ℝ) - d - 3 = -1 := by linarith
        rw [this]; nlinarith
      have h6 : X = 0 := by
        have h7 : ((d:ℝ)+1+1) * (V.card - (d+1)) * X ≤ 0 := h3.trans this
        have h8 : (V.card:ℝ) - (d+1) = 1 := by linarith
        rw [h8] at h7
        nlinarith
      rw [h6, ← h5]
      have : ((d:ℝ) + 2 - (d+1+1)) = 0 := by ring
      rw [this]; simp
    · have h5' : (d:ℝ) + 3 ≤ V.card := by
        have : d + 2 < V.card := by exact_mod_cast h5
        exact_mod_cast this
      have h4 : (0:ℝ) < V.card - d - 1 := by linarith
      refine le_of_mul_le_mul_right ?_ h4
      have hA : (0:ℝ) ≤ (V.card - a) * (V.card - a - 1) := by
        apply mul_nonneg <;> linarith
      have hB : (0:ℝ) ≤ V.card - d - 3 := by linarith
      calc ((d:ℝ)+1+1) * (d+1+1-1) * ((V.card - a) * (V.card - a - 1)) * X * (V.card - d - 1)
          = ((d+1) * ((V.card - a) * (V.card - a - 1))) * ((d+1+1) * (V.card - (d+1)) * X) := by ring
        _ ≤ ((d+1) * ((V.card - a) * (V.card - a - 1))) * (d * (V.card - d - 3) * Y) := by gcongr
        _ = (V.card - d - 3) * ((d+1) * (d+1-1) * ((V.card - a) * (V.card - a - 1)) * Y) := by ring
        _ ≤ (V.card - d - 3) * (a * (a-1) * ((V.card - (d+1)) * (V.card - (d+1) - 1)) * Z) := by gcongr
        _ = _ := by ring

/-- **Lemma 3(a)** for the disjointness operator -/
theorem var_disj (ha : 0 < a) (hab : a + b ≤ V.card) (haM : a < V.card) (f : Finset ℕ → ℝ)
    (h : Null1 V a f) :
    (V.card - b) * (V.card - a) * avg V b (fun B => avg (V \ B) a f ^ 2) ≤
      a * b * avg V a (fun A => f A ^ 2) := by
  have h1 := (var_sub ha haM f h (V.card - b) (by omega) (by omega)).2
  rw [avg_compl (by omega) (fun C => avg C a f ^ 2)]
  rw [Nat.cast_sub (by omega)] at h1
  linarith

theorem var_disj2 (ha : 0 < a) (hab : a + b ≤ V.card) (haM : a + 1 < V.card) (f : Finset ℕ → ℝ)
    (h : Null2 V a f) :
    (V.card - b) * (V.card - b - 1) * ((V.card - a) * (V.card - a - 1)) *
      avg V b (fun B => avg (V \ B) a f ^ 2) ≤
      a * (a - 1) * (b * (b - 1)) * avg V a (fun A => f A ^ 2) := by
  have h1 := (var_sub2 ha haM f h (V.card - b) (by omega) (by omega)).2
  rw [avg_compl (by omega) (fun C => avg C a f ^ 2)]
  rw [Nat.cast_sub (by omega)] at h1
  linarith

end StarProofLastStretch
