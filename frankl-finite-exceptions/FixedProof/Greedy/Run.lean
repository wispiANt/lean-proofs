module

public import FixedProof.Greedy.Feas

@[expose] public section

/-! Lemma 31: the largest sum `J a` with which the first `a` rows can be filled, the recursion, and the tails, for a fixed
arrangement of the labels. -/
open Finset
open scoped BigOperators

namespace Last.Greedy
variable {M M' r K B L : ℕ} {e : ℕ → ℕ} {G : Acc M M'}

namespace Sizes
variable (s : Sizes M M' r K B L e)
include s

theorem LB : L ≤ B := by
  have := s.hr; rw [s.hB]; exact Nat.le_mul_of_pos_left _ (by omega)
theorem BK : B + r ≤ K := by have := s.hK; nlinarith
theorem rB : (r : ℤ) * B + 2 * B + r * r + 2 * r ≤ K := by have := s.hK; zify at this; linarith
theorem re {i : ℕ} (h : i < r) : (r : ℤ) * B + 2 * B + r * r + 2 * r ≤ e i := by have := s.he i h; zify at this; linarith
theorem Le {i : ℕ} (h : i < r) : L ≤ e i := by have := s.he i h; have := s.LB; nlinarith
omit s in
theorem mulB {a : ℕ} (h : a ≤ r) : (a : ℤ) * B ≤ r * B := by gcongr
theorem mulL {a : ℕ} (h : a ≤ r - 1) : (a : ℤ) * L ≤ B := by
  rw [s.hB]; push_cast; gcongr
theorem last : E e r = E e (r - 1) + e (r - 1) := by
  have := s.hr; rw [← E_succ, Nat.sub_add_cancel (by omega)]
theorem MZ : (M : ℤ) = r * K + 1 := by rw [s.hM]; push_cast; ring
omit s in
theorem mulK {a : ℕ} (h : a + 1 ≤ r) : (a : ℤ) * K + K ≤ r * K := by
  have : ((a : ℤ) + 1) * K ≤ r * K := by gcongr; exact_mod_cast h
  linarith

/-- starts of a row before the last one -/
theorem room {i : ℕ} (hi : i + 1 < r) {x : ℤ} (h1 : -(r * B : ℤ) ≤ x) (h2 : x ≤ r * B) (h0 : i = 0 → x = 0) :
    Room M M' K B L e i (i * K + x) (E e i - x) := by
  have a1 := s.rB; have a2 := s.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := i + 1) (by omega); have a4 := s.LB
  have a5 := s.re (i := r - 1) (by omega); have a6 := s.last; have a7 := s.hM'
  have a8 := E_mono e (show i + 1 ≤ r - 1 by omega); rw [E_succ] at a8
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  push_cast at a3
  have a9 : ((i : ℤ) + 1) * K = i * K + K := by ring
  rw [a9] at a3
  rcases Nat.eq_zero_or_pos i with h | h
  · have hx := h0 h
    subst h; subst hx
    have := E_zero e
    constructor <;> push_cast at * <;> omega
  · have b1 : (K : ℤ) ≤ i * K := by
      have : (1 : ℤ) * K ≤ i * K := by gcongr; exact_mod_cast h
      linarith
    have b2 := E_mono e (show 1 ≤ i by omega)
    have b3 := s.re (i := 0) (by omega)
    rw [E_succ, E_zero] at b2
    constructor <;> omega

end Sizes

/-- the prefixes at `-a B` can be filled with rows of offset `-B` -/
theorem Pre.bottom (s : Sizes M M' r K B L e) (g : Rules B L G) : ∀ {a : ℕ}, a + 1 ≤ r → Pre K e G a (-(a * B : ℤ))
  | 0, _ => by simpa using Pre.zero (K := K) (e := e) (G := G)
  | a + 1, h => by
    have hm := Sizes.mulB (r := r) (B := B) (a := a) (by omega)
    have hr := s.room (i := a) (by omega) (x := -(a * B : ℤ)) (by omega) (by have : (0 : ℤ) ≤ a * B := by positivity
                                                                             have : (0 : ℤ) ≤ r * B := by positivity
                                                                             omega) (by rintro rfl; simp)
    obtain ⟨r1, r2, r3, r4⟩ := hr
    have hBK := s.BK
    have := (Pre.bottom s g (a := a) (by omega)).join (l := -(B : ℤ)) (g.low _ _ _ _ le_rfl) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rwa [show -((a + 1 : ℕ) * B : ℤ) = -(a * B : ℤ) + -(B : ℤ) by push_cast; ring]

theorem Pre.pred (s : Sizes M M' r K B L e) (g : Rules B L G) {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ r) {j : ℤ} (h3 : -(a * B : ℤ) < j)
    (h4 : j ≤ a * L) (h : Pre K e G a j) : Pre K e G a (j - 1) := by
  have a1 := s.rB; have a2 := s.MZ; have a3 := Sizes.mulK (r := r) (K := K) h2; have a4 := s.LB
  have a5 := s.re (i := r - 1) (by omega); have a6 := s.last; have a7 := s.hM'
  have a8 := E_mono e (show a ≤ r - 1 by omega)
  have a9 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a10 := s.mulL (a := a) (by omega)
  have b1 : (K : ℤ) ≤ a * K := by
    have : (1 : ℤ) * K ≤ a * K := by gcongr; exact_mod_cast h1
    linarith
  have b2 := E_mono e (show 1 ≤ a by omega)
  have b3 := s.re (i := 0) (by omega)
  rw [E_succ, E_zero] at b2
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have key := Feas.step g a (x := (⟨(a * K + j - 1).toNat, by omega⟩ : Fin M)) (y := (⟨(E e a - j).toNat, by omega⟩ : Fin M')) h
    (by rw [mem_iv]; dsimp only; omega) (by rw [mem_iv]; dsimp only; omega)
  unfold Pre
  convert key using 1
  · ext x; rw [mem_erase, mem_iv, mem_iv, Ne, Fin.ext_iff]; dsimp only; omega
  · ext x; rw [mem_insert, mem_iv, mem_iv, Fin.ext_iff]; dsimp only; omega

/-- the largest `j` in `[-a B, a L]` for which the first `a` rows can be filled -/
noncomputable def J (K B L : ℕ) (e : ℕ → ℕ) (G : Acc M M') (a : ℕ) : ℤ := by
  classical exact -(a * B : ℤ) + ((Ioc (-(a * B : ℤ)) (a * L)).filter fun j => Pre K e G a j).card

theorem J_ge (a : ℕ) : -(a * B : ℤ) ≤ J K B L e G a := by unfold J; omega
theorem J_le (a : ℕ) : J K B L e G a ≤ a * L := by
  classical
  unfold J
  have := card_filter_le (Ioc (-(a * B : ℤ)) (a * L)) fun j => Pre K e G a j
  have h1 : (0 : ℤ) ≤ a * B := by positivity
  have h2 : (0 : ℤ) ≤ a * L := by positivity
  rw [Int.card_Ioc] at this; omega

theorem J_zero : J K B L e G 0 = 0 := by unfold J; simp

theorem le_J (s : Sizes M M' r K B L e) (g : Rules B L G) {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ r) {j : ℤ} (h3 : -(a * B : ℤ) < j)
    (h4 : j ≤ a * L) : j ≤ J K B L e G a ↔ Pre K e G a j := by
  classical
  unfold J
  refine down_card (fun j => Pre K e G a j) (fun i k hi hik hk h => ?_) h3 h4
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hik)
  have : ∀ p : ℕ, p ≤ q → Pre K e G a (k - p) := by
    intro p
    induction p with
    | zero => intro _; simpa using h
    | succ p ih =>
      intro hp
      have := (ih (by omega)).pred s g h1 h2 (by omega) (by omega)
      rwa [show k - ((p + 1 : ℕ) : ℤ) = k - p - 1 by push_cast; ring]
  have := this q le_rfl
  rwa [show k - (q : ℤ) = i by omega] at this

/-- the largest sum is attained -/
theorem Pre_J (s : Sizes M M' r K B L e) (g : Rules B L G) {a : ℕ} (h2 : a + 1 ≤ r) : Pre K e G a (J K B L e G a) := by
  rcases Nat.eq_zero_or_pos a with rfl | h1
  · rw [J_zero]; exact Pre.zero
  rcases (J_ge (K := K) (B := B) (L := L) (e := e) (G := G) a).lt_or_eq with h | h
  · exact (le_J s g h1 h2 h (J_le a)).mp le_rfl
  · rw [← h]; exact Pre.bottom s g h2

theorem Tc_at (g : Rules B L G) (hBK : B ≤ K) {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hLe : L ≤ e i) :
    At K e G i p p' (Tc K B L e G i p p') := (le_Tc g hBK hr hLe).mp le_rfl

theorem J_bound (s : Sizes M M' r K B L e) {a : ℕ} (h : a + 1 ≤ r) :
    -(r * B : ℤ) ≤ J K B L e G a ∧ J K B L e G a ≤ r * B := by
  have a1 := J_ge (K := K) (B := B) (L := L) (e := e) (G := G) a
  have a2 := J_le (K := K) (B := B) (L := L) (e := e) (G := G) a
  have := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have := s.mulL (a := a) (by omega)
  have : (1 : ℤ) * B ≤ r * B := by have := s.hr; gcongr; exact_mod_cast (by omega : 1 ≤ r)
  constructor <;> omega

/-- the recursion `J (a + 1) ≥ J a + T_a(J a)` -/
theorem J_succ (s : Sizes M M' r K B L e) (g : Rules B L G) {a : ℕ} (h : a + 2 ≤ r) :
    J K B L e G a + Tc K B L e G a (a * K + J K B L e G a) (E e a - J K B L e G a) ≤ J K B L e G (a + 1) := by
  set j := J K B L e G a with hj
  have hb := J_bound (G := G) s (a := a) (by omega)
  rw [← hj] at hb
  have hr := s.room (i := a) (by omega) hb.1 hb.2 (by rintro rfl; exact J_zero)
  have hBK := s.BK
  have hat := Tc_at g (by omega) hr (s.Le (by omega))
  set t := Tc K B L e G a (a * K + j) (E e a - j) with ht
  have t1 : -(B : ℤ) ≤ t := Tc_ge _ _ _
  have t2 : t ≤ L := Tc_le _ _ _
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hLe := s.Le (i := a) (by omega)
  have key := (Pre_J s g (a := a) (by omega)).join (l := t) hat (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hj] at key
  by_cases hbot : j + t ≤ -((a + 1 : ℕ) * B : ℤ)
  · exact hbot.trans (J_ge _)
  · refine (le_J s g (by omega) (by omega) (by omega) ?_).mpr key
    have : j ≤ a * L := J_le a
    push_cast; linarith

/-- the last row is read from the right ends; `T` is its cutoff -/
structure LastCut (K B L : ℕ) (e : ℕ → ℕ) (G : Acc M M') (r : ℕ) (T : ℤ) : Prop where
  ge : -(B : ℤ) ≤ T
  le : T ≤ L
  acc : ∀ l, l ≤ T → G (r - 1) l (iv M (M - K - l) M) (iv M' (M' - e (r - 1) + l) M')

/-- the prefixes and the last row cannot fill everything with the sum one -/
theorem J_last (s : Sizes M M' r K B L e) (g : Rules B L G) (hno : ¬ Feas K e G r 1 univ univ) {T : ℤ} (hT : LastCut K B L e G r T) :
    J K B L e G (r - 1) + T ≤ 0 := by
  by_contra h
  push Not at h
  have hr := s.hr
  set j := J K B L e G (r - 1) with hj
  have hb := J_bound (G := G) s (a := r - 1) (by omega)
  rw [← hj] at hb
  have a2 := s.MZ; have a6 := s.last; have a7 := s.hM'; have a5 := s.re (i := r - 1) (by omega); have a1 := s.rB
  have j2 : j ≤ B := (J_le (r - 1)).trans (s.mulL le_rfl)
  have t2 := hT.le
  have hLB := s.LB
  have a3 : ((r - 1 : ℕ) : ℤ) * K + K = r * K := by
    have : ((r - 1 : ℕ) : ℤ) = r - 1 := by omega
    rw [this]; ring
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have r3 : (K : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * K := by
    have : (1 : ℤ) * K ≤ ((r - 1 : ℕ) : ℤ) * K := by gcongr; exact_mod_cast (by omega : 1 ≤ r - 1)
    linarith
  have r4 := E_mono e (show 1 ≤ r - 1 by omega); rw [E_succ, E_zero] at r4
  have r5 := s.re (i := 0) (by omega)
  apply hno
  have key : Feas K e G (r - 1 + 1) 1 (univ : Finset (Fin M)) (univ : Finset (Fin M')) := by
    refine ⟨_, subset_univ _, _, subset_univ _, 1 - j, hT.acc (1 - j) (by omega), ?_, ?_, ?_⟩
    · rw [card_iv (by omega) (by omega) le_rfl]; ring
    · rw [card_iv (by omega) (by omega) le_rfl]; ring
    · have := Pre_J (G := G) s g (a := r - 1) (by omega)
      rw [← hj] at this
      unfold Pre at this
      rw [show (1 : ℤ) - (1 - j) = j by ring]
      convert this using 1
      · ext x; simp only [mem_sdiff, mem_univ, true_and, mem_iv]; have := x.2; omega
      · ext x; simp only [mem_sdiff, mem_univ, true_and, mem_iv]; have := x.2; omega
  rwa [Nat.sub_add_cancel (by omega)] at key

/-! ## Tails -/

/-- `k` further rows of offset `-c` -/
theorem Pre.run {a : ℕ} {j : ℤ} {c : ℕ} (h : Pre K e G a j) (hcK : c ≤ K) : ∀ k : ℕ,
    (∀ i < k, At K e G (a + i) ((a + i : ℕ) * K + (j - i * c)) (E e (a + i) - (j - i * c)) (-(c : ℤ)) ∧
      0 ≤ ((a + i : ℕ) : ℤ) * K + (j - i * c) ∧ ((a + i : ℕ) : ℤ) * K + (j - i * c) + K ≤ M ∧
      0 ≤ E e (a + i) - (j - i * c) ∧ E e (a + i) - (j - i * c) + e (a + i) + c ≤ M') → Pre K e G (a + k) (j - k * c)
  | 0, _ => by simpa using h
  | k + 1, H => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := H k (by omega)
    have := (Pre.run h hcK k fun i hi => H i (by omega)).join (l := -(c : ℤ)) h1 h2 (by omega) (by omega) h4 (by omega) (by omega)
    rwa [show j - ((k + 1 : ℕ) : ℤ) * c = j - k * c + -(c : ℤ) by push_cast; ring]

theorem abs_of_fail (g : Rules B L G) (hBK : B ≤ K) {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hLe : L ≤ e i) {c : ℕ}
    (h : ¬ At K e G i p p' (-(c : ℤ))) : (c : ℤ) + 1 ≤ |Tc K B L e G i p p'| := by
  rw [← le_Tc g hBK hr hLe] at h
  rw [le_abs]; right; omega

/-- lower tail of `J a` -/
theorem J_low (s : Sizes M M' r K B L e) (g : Rules B L G) {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ r) {q : ℕ} (hq : q < a * B)
    (h : J K B L e G a < -(q : ℤ)) : ∃ i < a, (q : ℤ) + 1 ≤ r * |Tc K B L e G i (i * K + (0 - i * (q / a : ℕ))) (E e i - (0 - i * (q / a : ℕ)))| := by
  by_contra hc
  push Not at hc
  set c := q / a with hcdef
  have c1 : a * c ≤ q := Nat.mul_div_le q a
  have c2 : q < a * c + a := by have := Nat.lt_mul_div_succ q (show 0 < a by omega); rw [mul_add, mul_one] at this; exact this
  clear_value c; clear hcdef
  have cB : c ≤ B := by
    by_contra h'; push Not at h'
    have : a * B ≤ a * c := Nat.mul_le_mul_left _ h'.le
    omega
  have hBK := s.BK
  have hLL : (0 : ℤ) ≤ a * L := by positivity
  have rm : ∀ i < a, Room M M' K B L e i (i * K + (0 - i * c)) (E e i - (0 - i * c)) := fun i hi => by
    have b1 : (i : ℤ) * c ≤ r * B := by gcongr; exact_mod_cast (by omega : i ≤ r)
    have b2 : (0 : ℤ) ≤ i * c := by positivity
    have b3 : (0 : ℤ) ≤ r * B := by positivity
    exact s.room (by omega) (by omega) (by omega) (by rintro rfl; simp)
  have acc : ∀ i < a, ∀ x : ℕ, (x : ℤ) * r ≥ q + 1 - r → At K e G i (i * K + (0 - i * c)) (E e i - (0 - i * c)) (-(x : ℤ)) := fun i hi x hx => by
    by_contra h'
    have := abs_of_fail g (by omega) (rm i hi) (s.Le (by omega)) h'
    have h3 := hc i hi
    have : (r : ℤ) * ((x : ℤ) + 1) ≤ r * |Tc K B L e G i (i * K + (0 - i * c)) (E e i - (0 - i * c))| := by gcongr
    nlinarith
  have hc' : (c : ℤ) * r ≥ q + 1 - r := by
    have : a * c + a ≤ r * c + r := by nlinarith
    zify at this c2; linarith
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have e1 : (a' + 1) * c = a' * c + c := by ring
  have hrun := (Pre.zero (K := K) (e := e) (G := G)).run (c := c) (by omega) a' fun i hi => by
    obtain ⟨r1, r2, r3, r4⟩ := rm i (by omega)
    simp only [zero_add]
    exact ⟨acc i (by omega) c hc', r1, by omega, r3, by omega⟩
  simp only [zero_add] at hrun
  -- the last of the rows takes the rest
  obtain ⟨x, hx⟩ : ∃ x, q = a' * c + x := ⟨q - a' * c, by omega⟩
  have x1 : c ≤ x := by omega
  have x2 : x ≤ c + r := by omega
  obtain ⟨r1, r2, r3, r4⟩ := rm a' (by omega)
  have a5 := s.re (i := r - 1) (by omega); have a6 := s.last; have a7 := s.hM'
  have a8 := E_mono e (show a' + 1 ≤ r - 1 by omega); rw [E_succ] at a8
  have b1 : (a' : ℤ) * c ≤ r * B := by gcongr; exact_mod_cast (by omega : a' ≤ r)
  have b4 : (0 : ℤ) ≤ r * r := by positivity
  have b5 : (0 : ℤ) ≤ a' * c := by positivity
  have hj := hrun.join (l := -(x : ℤ)) (acc a' (by omega) x (by
      have : (c : ℤ) * r ≤ x * r := by gcongr
      linarith)) r1 (by omega) (by omega) r3 (by omega) (by omega)
  rw [show (0 : ℤ) - a' * c + -(x : ℤ) = -(q : ℤ) by rw [hx]; push_cast; ring] at hj
  have := (le_J s g h1 h2 (j := -(q : ℤ)) (by have : (q : ℤ) < ((a' + 1 : ℕ) : ℤ) * B := by exact_mod_cast hq
                                              omega) (by omega)).mpr hj
  omega

/-- upper tail of `J a` -/
theorem J_high (s : Sizes M M' r K B L e) (g : Rules B L G) (hno : ¬ Feas K e G r 1 univ univ) {T : ℤ} (hT : LastCut K B L e G r T) {a : ℕ}
    (h1 : 1 ≤ a) (h2 : a + 1 ≤ r) {q : ℕ} (hq : (q : ℤ) + 1 ≤ J K B L e G a) :
    (∃ i, a ≤ i ∧ i + 1 < r ∧ (q : ℤ) + 1 ≤ r * |Tc K B L e G i (i * K + (q + 1 - (i - a : ℕ) * (q / (r - a) : ℕ)))
      (E e i - (q + 1 - (i - a : ℕ) * (q / (r - a) : ℕ)))|) ∨ (q : ℤ) + 1 ≤ r * |T| := by
  by_contra hc
  push Not at hc
  obtain ⟨hc, hcT⟩ := hc
  obtain ⟨k, hk⟩ : ∃ k, r = a + k + 1 := ⟨r - a - 1, by omega⟩
  have hra : r - a = k + 1 := by omega
  rw [hra] at hc
  set c := q / (k + 1) with hcdef
  have c1 : (k + 1) * c ≤ q := Nat.mul_div_le q (k + 1)
  have c2 : q < (k + 1) * c + (k + 1) := by
    have := Nat.lt_mul_div_succ q (show 0 < k + 1 by omega); rw [mul_add, mul_one] at this; exact this
  clear_value c; clear hcdef
  have hqB : (q : ℤ) + 1 ≤ B := hq.trans ((J_le a).trans (s.mulL (by omega)))
  have cB : c ≤ B := by
    have : c ≤ q := by nlinarith [Nat.zero_le (k * c)]
    omega
  have hBK := s.BK
  have e1 : (k + 1) * c = k * c + c := by ring
  have b3 : (B : ℤ) ≤ r * B := by
    have : (1 : ℤ) * B ≤ r * B := by gcongr; exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hJ1 := J_ge (K := K) (B := B) (L := L) (e := e) (G := G) a
  have hpos : (0 : ℤ) ≤ a * B := by positivity
  have hpre : Pre K e G a ((q : ℤ) + 1) := (le_J s g h1 h2 (by omega) (hq.trans (J_le a))).mp hq
  have rm : ∀ i < k, Room M M' K B L e (a + i) ((a + i : ℕ) * K + ((q : ℤ) + 1 - i * c)) (E e (a + i) - ((q : ℤ) + 1 - i * c)) := fun i hi => by
    have b1 : (i : ℤ) * c ≤ r * B := by gcongr; exact_mod_cast (by omega : i ≤ r)
    have b2 : (0 : ℤ) ≤ i * c := by positivity
    exact s.room (by omega) (by omega) (by omega) (by omega)
  have hc' : (q : ℤ) + 1 ≤ r * (c + 1) := by
    have : (k + 1) * c + (k + 1) ≤ r * c + r := by nlinarith
    zify at this c2; linarith
  have hrun := hpre.run (c := c) (by omega) k fun i hi => by
    obtain ⟨r1, r2, r3, r4⟩ := rm i hi
    refine ⟨?_, r1, by omega, r3, by omega⟩
    by_contra h'
    have h3 := abs_of_fail g (by omega) (rm i hi) (s.Le (by omega)) h'
    have h4 := hc (a + i) (by omega) (by omega)
    rw [show a + i - a = i by omega] at h4
    have : (r : ℤ) * ((c : ℤ) + 1) ≤ r * |Tc K B L e G (a + i) ((a + i : ℕ) * K + ((q : ℤ) + 1 - i * c)) (E e (a + i) - ((q : ℤ) + 1 - i * c))| := by
      gcongr
    linarith
  have hk' : r - 1 = a + k := by omega
  have hl := J_last s g hno hT
  rw [hk'] at hl
  have k1 : (k : ℤ) * c ≤ q := by exact_mod_cast (by omega : k * c ≤ q)
  have h5 := (le_J s g (a := a + k) (by omega) (by omega) (j := (q : ℤ) + 1 - k * c) (by
    have : (0 : ℤ) ≤ (a + k : ℕ) * B := by positivity
    omega) (by
      have h6 := hq.trans (J_le a)
      have h7 : (a : ℤ) * L ≤ (a + k : ℕ) * L := by gcongr; omega
      have : (0 : ℤ) ≤ k * c := by positivity
      omega)).mpr hrun
  have h6 : (q : ℤ) + 1 - k * c ≤ |T| := by rw [le_abs]; right; omega
  have h7 : (c : ℤ) + 1 ≤ |T| := by
    have : (k : ℤ) * c + c ≤ q := by exact_mod_cast (by omega : k * c + c ≤ q)
    omega
  have : (r : ℤ) * (c + 1) ≤ r * |T| := by gcongr
  linarith

end Last.Greedy
