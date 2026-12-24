module

public import Chains.Moves

/-! The levers turn inside a half turn, and each letter is nearest to its lever.
The lever idea goes back to Gaur 075, a preprint posted on 17 December 2026. No code was taken from there. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

theorem det_unit (ρ σ x y : ℝ) : det (ρ • unit x) (σ • unit y) = ρ * σ * sin (y - x) := by
  simp only [det, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sin_sub]; ring

/-- A maximal letter can be lifted to within `t` of the lever direction. -/
theorem near_lift {k : ℕ} (hk : 5 ≤ k) (h : ℤ) (φ : ℝ)
    (hmax : ∀ x : ℤ, (x - h) % 2 = 0 → cos (x * ang k - φ) ≤ cos (h * ang k - φ)) :
    ∃ g : ℤ, g ≡ h [ZMOD 2 * k] ∧ |g * ang k - φ| ≤ ang k ∧
      cos (g * ang k - φ) = cos (h * ang k - φ) := by
  obtain ⟨h0, h1, _⟩ := ang_facts hk
  have hpi := pi_pos
  set n := round ((h * ang k - φ) / (2 * π)) with hn
  have hr := abs_sub_round ((h * ang k - φ) / (2 * π))
  rw [← hn] at hr
  have e : ((h - 2 * k * n : ℤ) : ℝ) * ang k - φ = (h * ang k - φ) - n * (2 * π) := by
    push_cast; rw [← k_ang hk]; ring
  refine ⟨h - 2 * k * n, by simp [Int.ModEq, Int.sub_emod], ?_, by rw [e, cos_sub_int_mul_two_pi]⟩
  set y := ((h - 2 * k * n : ℤ) : ℝ) * ang k - φ with hy
  have hyp : |y| ≤ π := by
    rw [e, show (h * ang k - φ) - n * (2 * π) = ((h * ang k - φ) / (2 * π) - n) * (2 * π) by
      field_simp, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith
  by_contra! hlt
  have hcy : cos (h * ang k - φ) = cos |y| := by rw [cos_abs, e, cos_sub_int_mul_two_pi]
  have step : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → cos |y - 2 * ε * ang k| ≤ cos |y| := by
    intro ε _
    have := hmax (h - 2 * ε) (by omega)
    rw [hcy] at this
    refine le_trans (le_of_eq ?_) this
    rw [cos_abs, e, show (h * ang k - φ) - n * (2 * π) - 2 * ε * ang k =
      (((h - 2 * ε : ℤ) : ℝ) * ang k - φ) - n * (2 * π) by push_cast; ring, cos_sub_int_mul_two_pi]
  have lt : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ¬ |y - 2 * ε * ang k| < |y| := fun ε hε h' =>
    absurd (step ε hε) (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hyp h'))
  rcases le_total 0 y with hs | hs
  · rw [abs_of_nonneg hs] at hlt lt
    refine lt 1 (Or.inl rfl) (abs_lt.mpr ⟨?_, ?_⟩) <;> push_cast <;> linarith
  · rw [abs_of_nonpos hs] at hlt lt
    refine lt (-1) (Or.inr rfl) (abs_lt.mpr ⟨?_, ?_⟩) <;> push_cast <;> linarith

/-- Polar form relative to a direction, for vectors to its left. -/
theorem polar_left {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) {F : Point} (h : 0 < det (ρ • unit x) F) :
    ∃ α σ : ℝ, 0 < σ ∧ 0 ≤ α ∧ α < π ∧ F = σ • unit (x + α) := by
  have hG : 0 < cos x * F.2 - sin x * F.1 := by
    simp only [det, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    exact (mul_pos_iff_of_pos_left hρ).mp (by linarith)
  obtain ⟨σ, hσ, α, h1, h2, e⟩ := polar (F := (cos x * F.1 + sin x * F.2, cos x * F.2 - sin x * F.1))
    (fun h0 => hG.ne' (congrArg Prod.snd h0))
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have hs : 0 < sin α := by rw [e2] at hG; exact (mul_pos_iff_of_pos_left hσ).mp hG
  refine ⟨α, σ, hσ, ?_, ?_, ?_⟩
  · by_contra! hα
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le hα.le h1.le) (not_le.mpr hs)
  · refine lt_of_le_of_ne h2 fun h' => ?_
    rw [h', sin_pi] at hs; exact lt_irrefl _ hs
  · have hp := sin_sq_add_cos_sq x
    ext <;> simp only [unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_add, sin_add]
    · linear_combination cos x * e1 - sin x * e2 - F.1 * hp
    · linear_combination sin x * e1 + cos x * e2 - F.2 * hp

theorem det_lever (u v p q u' v' : Point) :
    det (lever u v p q) (lever u' v' p q) = (1/8) * (turn p u u' + turn p u v' + turn p v u' +
      turn p v v' + turn u u' q + turn u v' q + turn v u' q + turn v v' q) := by
  simp only [det, lever, J, turn, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

/-- The `i`-th corner of the list. -/
def nth (L : List Label) (i : ℕ) : Label := L.getD i (0, 0)

theorem nth_eq {i : ℕ} (hi : i < L.length) : nth L i = L[i] := by simp [nth, hi]

theorem Best.index_pos (B : Best k m h L) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l < L.length) :
    0 < turn (pos k h (nth L i)) (pos k h (nth L j)) (pos k h (nth L l)) := by
  rw [nth_eq (hij.trans (hjl.trans hl)), nth_eq (hjl.trans hl), nth_eq hl]
  refine B.mem.convex _ _ _ ?_
  have := map_getElem_sublist (l := L)
    (is := [⟨i, hij.trans (hjl.trans hl)⟩, ⟨j, hjl.trans hl⟩, ⟨l, hl⟩]) (by
      simp [hij, hjl, hij.trans hjl])
  simpa using this

theorem Best.index_nonneg (B : Best k m h L) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hl : l < L.length) :
    0 ≤ turn (pos k h (nth L i)) (pos k h (nth L j)) (pos k h (nth L l)) := by
  rcases hij.eq_or_lt with rfl | hij
  · simp
  rcases hjl.eq_or_lt with rfl | hjl
  · simp
  exact (B.index_pos hij hjl hl).le

theorem Best.index_mono (B : Best k m h L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (nth L i).1 ≤ (nth L j).1 := by
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  rw [nth_eq (hij.trans hj), nth_eq hj]
  exact pairwise_iff_getElem.mp B.mem.mono i j _ _ hij

theorem edge_index {u v : Label} : Edge L u v ↔ ∃ a, a + 1 < L.length ∧ nth L a = u ∧ nth L (a+1) = v := by
  constructor
  · rintro ⟨A, C, rfl⟩
    exact ⟨A.length, by simp, by simp [nth], by simp [nth]⟩
  · rintro ⟨a, ha, rfl, rfl⟩
    refine ⟨L.take a, L.drop (a+2), ?_⟩
    rw [nth_eq ha, nth_eq (by omega)]
    conv_rhs => rw [← take_append_drop a L, drop_eq_getElem_cons (by omega : a < L.length),
      drop_eq_getElem_cons ha]
    simp

theorem Best.base_index (B : Best k m h L) {p q : Label} :
    Base L p q ↔ nth L 0 = p ∧ nth L (L.length - 1) = q := by
  have h3 := B.mem.three
  have h0 : 0 < L.length := by omega
  rw [Base, nth_eq h0, nth_eq (by omega : L.length - 1 < L.length), head?_eq_getElem?,
    getLast?_eq_getElem?, getElem?_eq_getElem h0, getElem?_eq_getElem (by omega)]
  simp

/-- The letter inequality in terms of the lever. -/
theorem Best.letter_lever (B : Best k m h L) {i : ℕ} {u v p q : Label} (he : Edge L u v)
    (hi : Crosses i u v) (hb : Base L p q) {x : ℤ} (hx : (x - i) % 2 = 0) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hF : lever (pos k h u) (pos k h v) (pos k h p) (pos k h q) = ρ • unit φ) :
    cos (x * ang k - φ) ≤ cos (h i * ang k - φ) := by
  obtain ⟨A, C, hL⟩ := he
  have hm := B.mem.mono
  rw [← hL] at hm
  simp only [append_assoc, cons_append, nil_append, pairwise_append, pairwise_cons, mem_cons] at hm
  have hL' : L = (A ++ [u]) ++ (v :: C) := by rw [← hL]; simp
  have key := B.letter hL' (by simp) (by simp) (fun a ha => by
    rcases mem_append.mp ha with ha | ha
    · exact (hm.2.2 a ha u (by simp)).trans hi.1
    · rw [mem_singleton.mp ha]; exact hi.1) (fun a ha => by
    rcases mem_cons.mp ha with rfl | ha
    · exact hi.2
    · exact hi.2.trans_le (hm.2.1.2.1 a ha)) hx
  have e1 : (A ++ [u]).head (by simp) = p := by
    have := hb.1
    rw [hL', head?_append_of_ne_nil _ (by simp), head?_eq_some_head (by simp)] at this
    exact Option.some.inj this
  have e2 : (v :: C).getLast (by simp) = q := by
    have := hb.2
    rw [hL', getLast?_append_of_ne_nil _ (by simp), getLast?_eq_some_getLast (by simp)] at this
    exact Option.some.inj this
  rw [e1, e2] at key
  simp only [getLast_append_singleton, head_cons] at key
  have h1 := congrArg Prod.fst hF
  have h2 := congrArg Prod.snd hF
  simp only [lever, J, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] at h1 h2
  simp only [det, unit, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at key
  rw [show (pos k h p).2 + (pos k h q).2 - (pos k h u).2 - (pos k h v).2 = 2 * (ρ * cos φ) by linarith,
    show (pos k h p).1 + (pos k h q).1 - (pos k h u).1 - (pos k h v).1 = -2 * (ρ * sin φ) by linarith]
    at key
  rw [cos_sub, cos_sub]
  refine le_of_mul_le_mul_left ?_ hρ
  linarith

/-- Proof of `Target.levers`. -/
theorem levers : Target.levers := by
  intro k m h L hk ho B
  have h3 := B.mem.three
  set N := L.length with hN
  have hb : Base L (nth L 0) (nth L (N-1)) := B.base_index.mpr ⟨rfl, rfl⟩
  obtain ⟨hp0, hqm⟩ := ends k m h L hk ho B _ _ hb
  -- the hop crossed by step `i`
  have hop : ∀ i, i < m → ∃ a, a + 1 < N ∧ (nth L a).1 ≤ i ∧ i < (nth L (a+1)).1 := by
    intro i hi
    have : ∀ n, i < (nth L n).1 → ∃ a < n, (nth L a).1 ≤ i ∧ i < (nth L (a+1)).1 := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro h
        by_cases hn : i < (nth L n).1
        · obtain ⟨a, ha, h⟩ := ih hn; exact ⟨a, by omega, h⟩
        · exact ⟨n, by omega, by omega, h⟩
    obtain ⟨a, ha, h⟩ := this (N-1) (by omega)
    exact ⟨a, by omega, h⟩
  choose! a ha1 ha2 ha3 using hop
  have amono : ∀ i j i' b, b + 1 < N → a i + 1 < N → (nth L (a i)).1 ≤ i → i < (nth L (a i + 1)).1 →
      (nth L b).1 ≤ i' → i' < (nth L (b+1)).1 → i ≤ i' → j = b → a i ≤ j := by
    rintro i j i' b hb1 hb2 h1 h2 h3 h4 h5 rfl
    by_contra! hlt
    have := B.index_mono (show j + 1 ≤ a i by omega) (by omega)
    omega
  have uniq : ∀ i < m, ∀ b, b + 1 < N → (nth L b).1 ≤ i → i < (nth L (b+1)).1 → a i = b := by
    intro i hi b hb1 hb2 hb3
    have h1 := ha1 i hi; have h2 := ha2 i hi; have h3 := ha3 i hi
    refine le_antisymm (amono i b i b hb1 h1 h2 h3 hb2 hb3 le_rfl rfl) ?_
    by_contra! hlt
    have := B.index_mono (show a i + 1 ≤ b by omega) (by omega)
    omega
  have amono' : ∀ i j, i ≤ j → j < m → a i ≤ a j := fun i j hij hj =>
    amono i (a j) j (a j) (ha1 j hj) (ha1 i (by omega)) (ha2 i (by omega)) (ha3 i (by omega))
      (ha2 j hj) (ha3 j hj) hij rfl
  set x : ℕ → Point := fun i => pos k h (nth L i) with hx
  set F : ℕ → Point := fun a => lever (x a) (x (a+1)) (x 0) (x (N-1)) with hF
  have turnF : ∀ a b, a < b → b + 1 < N → 0 < det (F a) (F b) := by
    intro a b hab hb1
    simp only [hF, det_lever]
    have := B.index_pos (show 0 < a + 1 by omega) (show a + 1 < b + 1 by omega) (by omega)
    have := B.index_nonneg (Nat.zero_le a) (show a ≤ b by omega) (by omega)
    have := B.index_nonneg (Nat.zero_le a) (show a ≤ b + 1 by omega) (by omega)
    have := B.index_nonneg (Nat.zero_le (a+1)) (show a + 1 ≤ b by omega) (by omega)
    have := B.index_nonneg (show a ≤ b by omega) (show b ≤ N-1 by omega) (by omega)
    have := B.index_nonneg (show a ≤ b+1 by omega) (show b+1 ≤ N-1 by omega) (by omega)
    have := B.index_nonneg (show a+1 ≤ b by omega) (show b ≤ N-1 by omega) (by omega)
    have := B.index_nonneg (show a+1 ≤ b+1 by omega) (show b+1 ≤ N-1 by omega) (by omega)
    simp only [hx]; linarith
  have neF : ∀ a, a + 1 < N → F a ≠ 0 := by
    intro a ha h0
    have e1 := congrArg Prod.fst h0
    have e2 := congrArg Prod.snd h0
    have h1 := B.index_nonneg (Nat.zero_le a) (show a ≤ N-1 by omega) (by omega)
    have h2 := B.index_nonneg (Nat.zero_le (a+1)) (show a+1 ≤ N-1 by omega) (by omega)
    have h4 : 0 < turn (x 0) (x a) (x (N-1)) + turn (x 0) (x (a+1)) (x (N-1)) := by
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · exact add_pos_of_nonneg_of_pos h1 (B.index_pos (by omega) (by omega) (by omega))
      · exact add_pos_of_pos_of_nonneg (B.index_pos hp (by omega) (by omega)) h2
    simp only [hF, lever, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e1 e2
    have : turn (x 0) (x a) (x (N-1)) + turn (x 0) (x (a+1)) (x (N-1)) = 0 := by
      simp only [turn, det, Prod.fst_sub, Prod.snd_sub]
      linear_combination 2 * ((x (N-1)).2 - (x 0).2) * e2 + 2 * ((x (N-1)).1 - (x 0).1) * e1
    linarith
  obtain ⟨ρ0, hρ0, φ0, _, _, hF0⟩ := polar (neF (a 0 ⊓ (N-2)) (by omega))
  have pol : ∀ i, i < m → ∃ α σ : ℝ, 0 < σ ∧ 0 ≤ α ∧ α < π ∧ F (a i) = σ • unit (φ0 + α) := by
    intro i hi
    have e0 : a 0 ⊓ (N-2) = a 0 := by have := ha1 0 (by omega); omega
    rw [e0] at hF0
    rcases (amono' 0 i (Nat.zero_le i) hi).eq_or_lt with he | hlt
    · exact ⟨0, ρ0, hρ0, le_rfl, pi_pos, by rw [← he, hF0, add_zero]⟩
    · exact polar_left hρ0 φ0 (by rw [← hF0]; exact turnF _ _ hlt (ha1 i hi))
  choose! α σ hσ hα0 hα1 hFα using pol
  have hdet : ∀ i j, i < m → j < m → det (F (a i)) (F (a j)) = σ i * σ j * sin (α j - α i) := by
    intro i j hi hj
    rw [hFα i hi, hFα j hj, det_unit]; congr 2; ring
  have αlt : ∀ i j, i < m → j < m → a i < a j → α i < α j := by
    intro i j hi hj hlt
    have h1 := turnF _ _ hlt (ha1 j hj)
    rw [hdet i j hi hj, mul_pos_iff_of_pos_left (mul_pos (hσ i hi) (hσ j hj))] at h1
    by_contra! hle
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith [hα0 j hj, hα1 i hi])) (not_le.mpr h1)
  have αeq : ∀ i j, i < m → j < m → a i = a j → α i = α j := by
    intro i j hi hj he
    have h1 := hdet i j hi hj
    rw [he] at h1
    have h2 : det (F (a j)) (F (a j)) = 0 := by simp [det, mul_comm]
    rw [h2] at h1
    have h3 := (mul_eq_zero.mp h1.symm).resolve_left (mul_pos (hσ i hi) (hσ j hj)).ne'
    have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [hα0 j hj, hα1 i hi])
      (by linarith [hα0 i hi, hα1 j hj])).mp h3
    linarith
  -- lifts of the letters
  have lift : ∀ i, i < m → ∃ g : ℤ, g ≡ h i [ZMOD 2 * k] ∧ |g * ang k - (φ0 + α i)| ≤ ang k := by
    intro i hi
    obtain ⟨g, h1, h2, _⟩ := near_lift hk (h i) (φ0 + α i) fun y hy =>
      B.letter_lever (edge_index.mpr ⟨a i, ha1 i hi, rfl, rfl⟩) ⟨ha2 i hi, ha3 i hi⟩ hb
      (by have := B.mem.word i hi; omega) (hσ i hi) (hFα i hi)
    exact ⟨g, h1, h2⟩
  choose! g hg1 hg2 using lift
  have hcentre : ∀ v ≤ m, centre k g v = centre k h v := by
    intro v hv
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨n, hn⟩ := (hg1 i (by have := Finset.mem_range.mp hi; omega)).symm.dvd
    have : (g i : ℝ) * ang k = h i * ang k + n * (2 * π) := by
      have : (g i : ℝ) = h i + 2 * k * n := by exact_mod_cast (by linarith : g i = h i + 2 * k * n)
      rw [this, ← k_ang hk]; ring
    simp [unit, this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hpos : ∀ c ∈ L, pos k g c = pos k h c := fun c hc => by
    simp only [pos, hcentre c.1 (B.mem.corner c hc).1]
  have hword : Word m g := by
    intro i hi
    obtain ⟨n, hn⟩ := (hg1 i hi).symm.dvd
    have h1 := B.mem.word i hi
    have : g i - i = h i - i + 2 * (k * n) := by linarith
    omega
  refine ⟨g, fun i => φ0 + α i, hg1, hpos, B.translate hword 0 (by simpa using hpos), ?_, ?_, ?_, hg2, ?_⟩
  · intro i j hij hj
    rcases (amono' i j hij hj).eq_or_lt with he | hlt
    · exact (congrArg (φ0 + ·) (αeq i j (by omega) hj he)).le
    · linarith [αlt i j (by omega) hj hlt]
  · intro i j hi hj
    linarith [hα0 i hi, hα1 j hj]
  · intro i j hi hj
    constructor
    · intro he
      have he : α i = α j := by linarith
      have e : a i = a j := by
        rcases lt_trichotomy (a i) (a j) with h | h | h
        · exact absurd he (αlt i j hi hj h).ne
        · exact h
        · exact absurd he (αlt j i hj hi h).ne'
      refine ⟨_, _, ⟨edge_index.mpr ⟨a i, ha1 i hi, rfl, rfl⟩, ?_⟩, ⟨ha2 i hi, ha3 i hi⟩, ?_⟩
      · exact (ha2 i hi).trans_lt (ha3 i hi)
      · rw [e]; exact ⟨ha2 j hj, ha3 j hj⟩
    · rintro ⟨u, v, ⟨hE, _⟩, hc1, hc2⟩
      obtain ⟨b, hb1, rfl, rfl⟩ := edge_index.mp hE
      exact congrArg (φ0 + ·) (αeq i j hi hj
        ((uniq i hi b hb1 hc1.1 hc1.2).trans (uniq j hj b hb1 hc2.1 hc2.2).symm))
  · rintro i hi u v p q ⟨hE, _⟩ hc hbase
    obtain ⟨b, hb1, rfl, rfl⟩ := edge_index.mp hE
    obtain ⟨rfl, rfl⟩ := B.base_index.mp hbase
    refine ⟨σ i, hσ i hi, ?_⟩
    have mem : ∀ n, n < N → nth L n ∈ L := fun n hn => by rw [nth_eq hn]; exact getElem_mem hn
    rw [hpos _ (mem _ (by omega)), hpos _ (mem _ hb1), hpos _ (mem _ (by omega)),
      hpos _ (mem _ (by omega)), ← hFα i hi, uniq i hi b hb1 hc.1 hc.2]

end Best
end Chains
