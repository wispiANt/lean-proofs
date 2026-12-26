module

public import MCycles.Elim

@[expose] public section

/-!
# Lemma G: sums over patterns with loss at least two are constant up to a small error
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lin_card (k : ℕ) (n : ℕ) (hn : 1 ≤ n) : |(n : ℝ) - k| ≤ ((k : ℝ) + 1) * n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le]; constructor <;> nlinarith

theorem small_sig {R : Fn} {K : ℕ} (hK : Fintype.card ι + 2 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A →
      n ^ 2 * |R n A| ≤ c * ((n : ℝ) ^ Fintype.card ι * sig A)) : Good K R := by
  refine Good.small c hc fun n A hn hA => ?_
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have s := sig_nonneg A
  have e := ee_nonneg A
  have p : (n : ℝ) ^ (Fintype.card ι + 2) ≤ (n : ℝ) ^ K := pow_le_pow_right₀ n1 hK
  calc (n : ℝ) ^ 6 * |R n A| = n ^ 4 * (n ^ 2 * |R n A|) := by ring
    _ ≤ n ^ 4 * (c * ((n : ℝ) ^ Fintype.card ι * sig A)) :=
        mul_le_mul_of_nonneg_left (h n A hn hA) (by positivity)
    _ = c * (n : ℝ) ^ (Fintype.card ι + 2) * (n ^ 2 * sig A) := by ring
    _ ≤ c * (n : ℝ) ^ K * bud A := by unfold bud; gcongr; linarith

/-- The only edge can be the one between `x` and `u`. -/
theorem FS_edge {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) {x u : ι} (hxu : x ≠ u)
    (hx : x ∈ S) (hu : u ∈ S) (hS : ∀ w ∈ S, w = x ∨ w = u) :
    Good (Fintype.card ι + 3) (FS S H x u) := by
  have ind : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → FS S H x u n A =
      ∑ y : ι → Fin n, aH H A y * dE A (y x) (y u) := by
    intro n A hA
    refine sum_congr rfl fun y _ => ?_
    split_ifs with g
    · rfl
    · have : y x = y u := by
        by_contra ne
        apply g
        intro a ha b hb e
        rcases hS a ha with rfl | rfl <;> rcases hS b hb with rfl | rfl
        · rfl
        · exact absurd e ne
        · exact absurd e.symm ne
        · rfl
      rw [this, hA.dE_diag, mul_zero]
  have edge : ∀ p ∈ H, p = (x, u) ∨ p = (u, x) := by
    intro p hp
    obtain ⟨a, b, c, -⟩ := h p hp
    rcases p with ⟨i, j⟩
    rcases hS i a with rfl | rfl <;> rcases hS j b with rfl | rfl <;> simp_all
  have skew0 : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A →
      (n : ℝ) ^ 2 * ∑ y : ι → Fin n, A (y x) (y u) * dE A (y x) (y u) = 0 := by
    intro n A hA
    have := sum_two (V := Fin n) hxu (fun v w => A v w * dE A v w)
    rw [Fintype.card_fin] at this
    rw [this]
    have z : ∑ v, ∑ w, A v w * dE A v w = -∑ v, ∑ w, A v w * dE A v w := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun w _ => by rw [hA.skew v w, hA.dE_symm v w]; ring
    have z0 : ∑ v, ∑ w, A v w * dE A v w = 0 := by linarith
    rw [z0, mul_zero]
  by_cases e1 : (x, u) ∈ H
  · have : H = {(x, u)} := by
      ext p; rw [mem_singleton]
      refine ⟨fun hp => (edge p hp).resolve_right ?_, fun e => e ▸ e1⟩
      rintro rfl; exact (h _ e1).2.2.2 hp
    refine small_sig (ι := ι) (by omega) 0 le_rfl fun n A hn hA => ?_
    have q := skew0 n A hA
    rw [ind n A hA, this]
    simp only [aH, prod_singleton]
    have : |(n : ℝ) ^ 2 * ∑ y : ι → Fin n, A (y x) (y u) * dE A (y x) (y u)| = 0 := by rw [q, abs_zero]
    rw [abs_mul, abs_of_nonneg (by positivity)] at this
    rw [this]; simp
  by_cases e2 : (u, x) ∈ H
  · have : H = {(u, x)} := by
      ext p; rw [mem_singleton]
      refine ⟨fun hp => (edge p hp).resolve_left ?_, fun e => e ▸ e2⟩
      rintro rfl; exact (h _ e2).2.2.2 hp
    refine small_sig (ι := ι) (by omega) 0 le_rfl fun n A hn hA => ?_
    have q := skew0 n A hA
    rw [ind n A hA, this]
    simp only [aH, prod_singleton]
    have e : ∑ y : ι → Fin n, A (y u) (y x) * dE A (y x) (y u) =
        -∑ y : ι → Fin n, A (y x) (y u) * dE A (y x) (y u) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun y _ => by rw [hA.skew (y x) (y u)]; ring
    have : |(n : ℝ) ^ 2 * ∑ y : ι → Fin n, A (y x) (y u) * dE A (y x) (y u)| = 0 := by rw [q, abs_zero]
    rw [abs_mul, abs_of_nonneg (by positivity)] at this
    rw [e, abs_neg, this]; simp
  · have : H = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro p hp
      rcases edge p hp with rfl | rfl <;> contradiction
    refine small_sig (ι := ι) (by omega) 1 zero_le_one fun n A hn hA => ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have q := sum_two (V := Fin n) hxu (fun v w => dE A v w)
    rw [Fintype.card_fin, hA.sum_dE] at q
    rw [ind n A hA, this]
    simp only [aH, prod_empty, one_mul]
    have s := sig_nonneg A
    have e := ee_nonneg A
    have : |(n : ℝ) ^ 2 * ∑ y : ι → Fin n, dE A (y x) (y u)| = (n : ℝ) ^ Fintype.card ι * sig A := by
      rw [q, abs_of_nonneg (by positivity)]
    rw [abs_mul, abs_of_nonneg (by positivity)] at this
    rw [this]

theorem FS_good (S : Finset ι) : ∀ (H : Finset (ι × ι)) (x u : ι), Ori S H → x ∈ S → u ∈ S →
    x ≠ u → Lf S (fun v => dg H v + if v = x ∨ v = u then 1 else 0) ≤ 2 →
    Good (Fintype.card ι + 3) (FS S H x u) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro H x u h hx hu hxu hL
  by_cases c0 : ∃ w ∈ S, w ≠ x ∧ w ≠ u ∧ dg H w = 0
  · obtain ⟨w, hw, wx, wu, d0⟩ := c0
    have n0 : nb H w = ∅ := card_eq_zero.mp d0
    have g := ih (S.erase w) (erase_ssubset hw) H x u (h.erase n0) (mem_erase.mpr ⟨wx.symm, hx⟩)
      (mem_erase.mpr ⟨wu.symm, hu⟩) hxu
      ((Lf_mono (erase_subset _ _) fun v _ => le_rfl).trans hL)
    refine Good.div ((g.lin (fun n => (n : ℝ) - (S.erase w).card) ((S.erase w).card + 1)
      (by positivity) fun n hn => lin_card _ n hn).congr fun n A _ _ => ?_)
    exact (FS_zero A hw wx.symm wu.symm n0).symm
  by_cases c1 : ∃ w ∈ S, w ≠ x ∧ w ≠ u ∧ (dg H w = 1 ∨ dg H w = 2)
  · obtain ⟨w, hw, wx, wu, d⟩ := c1
    exact FS_small h hxu hw wx.symm wu.symm d
  push Not at c0 c1
  have big : ∀ w ∈ S, w ≠ x → w ≠ u → 3 ≤ dg H w := by
    intro w hw wx wu
    have a := c0 w hw wx wu
    have b := c1 w hw wx wu
    omega
  by_cases c2 : ∀ w ∈ S, w = x ∨ w = u
  · exact FS_edge h hxu hx hu c2
  exfalso
  push Not at c2
  obtain ⟨w, hw, wx, wu⟩ := c2
  set R := (S.erase x).erase u with hR
  have uSx : u ∈ S.erase x := mem_erase.mpr ⟨hxu.symm, hu⟩
  have cR : R.card + 2 = S.card := by
    have a := card_erase_add_one uSx
    rw [← hR] at a
    have b := card_erase_add_one hx
    omega
  have mR : ∀ z ∈ R, z ∈ S ∧ z ≠ x ∧ z ≠ u := by
    intro z hz; rw [hR, mem_erase, mem_erase] at hz; tauto
  set d := (fun v => dg H v + if v = x ∨ v = u then 1 else 0) with hd
  have dR : ∀ z ∈ R, 1 ≤ (d z - 1) / 2 := by
    intro z hz
    have := big z (mR z hz).1 (mR z hz).2.1 (mR z hz).2.2
    simp only [hd]; omega
  have split : Lf S d = (d x - 1) / 2 + ((d u - 1) / 2 + ∑ v ∈ R, (d v - 1) / 2) := by
    rw [Lf, ← add_sum_erase S _ hx, ← add_sum_erase _ _ uSx]
  have lR : R.card ≤ ∑ v ∈ R, (d v - 1) / 2 := by
    simpa using sum_le_sum dR
  have R2 : 2 ≤ R.card := by
    have a := big w hw wx wu
    have b := card_le_card (h.nb_sub w)
    have c := card_erase_add_one hw
    rw [dg] at a; omega
  have full : ∀ z ∈ R, nb H z = S.erase z := by
    intro z hz
    refine eq_of_subset_of_card_le (h.nb_sub z) ?_
    have a := big z (mR z hz).1 (mR z hz).2.1 (mR z hz).2.2
    have c := card_erase_add_one (mR z hz).1
    rw [dg] at a; omega
  have two : ∀ t ∈ S, t ∉ R → 2 ≤ dg H t := by
    intro t ht htR
    refine R2.trans (card_le_card fun z hz => ?_)
    rw [nb_comm, full z hz, mem_erase]
    exact ⟨fun e => htR (e ▸ hz), ht⟩
  have tx := two x hx (by simp [hR])
  have tu := two u hu (by simp [hR])
  have ex : d x = dg H x + 1 := by simp [hd]
  have eu : d u = dg H u + 1 := by simp [hd]
  omega

/-! ### The complete graph on four vertices -/

theorem K4_zero {S : Finset ι} {H : Finset (ι × ι)} (h : Ori S H) (c4 : S.card = 4)
    (hf : ∀ v ∈ S, nb H v = S.erase v) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsSgn A) :
    TS S H n A = 0 := by
  obtain ⟨a, t, hat, hS, ct⟩ := card_eq_succ.mp c4
  obtain ⟨b, c, d, bc, bd, cd, rfl⟩ := card_eq_three.mp ct
  simp only [mem_insert, mem_singleton, not_or] at hat
  have ab : a ≠ b := hat.1
  have ac : a ≠ c := hat.2.1
  have ad : a ≠ d := hat.2.2
  have mem : ∀ v, v ∈ S ↔ v = a ∨ v = b ∨ v = c ∨ v = d := by intro v; rw [← hS]; simp
  have aS : a ∈ S := (mem a).mpr (Or.inl rfl)
  have bS : b ∈ S := (mem b).mpr (by tauto)
  have cS : c ∈ S := (mem c).mpr (by tauto)
  have dS : d ∈ S := (mem d).mpr (by tauto)
  have nba : ∀ z, z ∈ nb H a ↔ z = b ∨ z = c ∨ z = d := by
    intro z; rw [hf a aS, mem_erase, mem]; constructor
    · tauto
    · rintro (rfl | rfl | rfl) <;> refine ⟨Ne.symm ‹_›, by tauto⟩
  have nbb : ∀ z, z ∈ nb H b ↔ z = a ∨ z = c ∨ z = d := by
    intro z; rw [hf b bS, mem_erase, mem]; constructor
    · tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨ab, by tauto⟩
      · exact ⟨bc.symm, by tauto⟩
      · exact ⟨bd.symm, by tauto⟩
  have nbc : ∀ z, z ∈ nb H c ↔ z = a ∨ z = b ∨ z = d := by
    intro z; rw [hf c cS, mem_erase, mem]; constructor
    · tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨ac, by tauto⟩
      · exact ⟨bc, by tauto⟩
      · exact ⟨cd.symm, by tauto⟩
  obtain ⟨e1, H1, s1, o1, n1, a1⟩ := pull h ((nba b).mpr (by tauto))
  have x1 : c ∈ nb H1 a := by simp [n1, nba, bc.symm]
  obtain ⟨e2, H2, s2, o2, n2, a2⟩ := pull o1 x1
  have x2 : d ∈ nb H2 a := by simp [n2, n1, nba, bd.symm, cd.symm]
  obtain ⟨e3, H3, s3, o3, n3, a3⟩ := pull o2 x2
  have x3 : c ∈ nb H3 b := by simp [n3, n2, n1, nbb, bd, bc, ab.symm, ac.symm]
  obtain ⟨e4, H4, s4, o4, n4, a4⟩ := pull o3 x3
  have x4 : d ∈ nb H4 b := by simp [n4, n3, n2, n1, nbb, bd, bc, ab.symm, ad.symm, cd.symm]
  obtain ⟨e5, H5, s5, o5, n5, a5⟩ := pull o4 x4
  have x5 : d ∈ nb H5 c := by
    simp [n5, n4, n3, n2, n1, nbc, bc.symm, ac.symm, ad.symm, cd, bd.symm]
  obtain ⟨e6, H6, s6, o6, n6, a6⟩ := pull o5 x5
  have H60 : H6 = ∅ := by
    have da : nb H6 a = ∅ := by
      ext z; simp [n6, n5, n4, n3, n2, n1, ac, ad, ab, nba]; tauto
    have db : nb H6 b = ∅ := by
      ext z; simp [n6, n5, n4, n3, n2, n1, bc, bd, ab.symm, nbb]; tauto
    have dc : nb H6 c = ∅ := by
      ext z; simp [n6, n5, n4, n3, n2, n1, bc.symm, cd, ac.symm, nbc]; tauto
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨p1, p2, p3, -⟩ := o6 p hp
    have q1 : p.2 ∈ nb H6 p.1 := mem_nb.mpr (Or.inl hp)
    have q2 : p.1 ∈ nb H6 p.2 := mem_nb.mpr (Or.inr hp)
    rcases (mem _).mp p1 with g | g | g | g
    · rw [g, da] at q1; simp at q1
    · rw [g, db] at q1; simp at q1
    · rw [g, dc] at q1; simp at q1
    · rcases (mem _).mp p2 with g' | g' | g' | g'
      · rw [g', da] at q2; simp at q2
      · rw [g', db] at q2; simp at q2
      · rw [g', dc] at q2; simp at q2
      · exact p3 (g.trans g'.symm)
  have form : ∀ y : ι → Fin n, aH H A y = e1 * e2 * e3 * e4 * e5 * e6 *
      (A (y b) (y a) * (A (y c) (y a) * A (y c) (y b)) * (A (y d) (y a) * A (y d) (y b)) *
        A (y d) (y c)) := by
    intro y
    rw [a1 _ A y hA, a2 _ A y hA, a3 _ A y hA, a4 _ A y hA, a5 _ A y hA, a6 _ A y hA, H60]
    simp only [aH, prod_empty]; ring
  -- exchange `a` and `b`
  have sw : TS S H n A = -TS S H n A := by
    conv_lhs => rw [TS, iS]
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin n))), TS, iS,
      ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    have val : ∀ i, (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin n))) y i =
        y (Equiv.swap a b i) := by intro i; simp [Equiv.arrowCongr]
    have inj : Set.InjOn ((Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin n))) y) S ↔
        Set.InjOn y S := by
      have ms : ∀ i, i ∈ S → Equiv.swap a b i ∈ S := by
        intro i hi
        rw [Equiv.swap_apply_def]; split_ifs <;> assumption
      constructor
      · intro h1 i hi j hj e
        refine (Equiv.swap a b).injective (h1 (ms i hi) (ms j hj) ?_)
        rw [val, val, Equiv.swap_apply_self, Equiv.swap_apply_self]; exact e
      · intro h1 i hi j hj e
        rw [val, val] at e
        exact (Equiv.swap a b).injective (h1 (ms i hi) (ms j hj) e)
    simp only [inj]
    split_ifs
    · rw [form, form]
      simp only [val, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm, Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm]
      rw [hA.skew (y b) (y a)]; ring
    · simp
  linarith

/-- **Lemma G.** -/
theorem TS_good (S : Finset ι) : ∀ (l : ℕ) (H : Finset (ι × ι)), 2 ≤ l → Ori S H →
    Lf S (dg H) ≤ l → Good (Fintype.card ι + l) (TS S H) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro l H hl h hL
  -- the products that arise from one step
  have step : ∀ (w x z : ι) (H' : Finset (ι × ι)), w ∈ S → Ori (S.erase w) H' → x ∈ S.erase w →
      z ∈ S.erase w → (∀ v ∈ S.erase w, dg H' v + (if v = x then 1 else 0) ≤ dg H v) →
      Good (Fintype.card ι + l + 1) (fun n A => iS (S.erase w) (fun y : ι → Fin n =>
        A (y x) (y z) * aH H' A y)) := by
    intro w x z H' hw o hx hz hd
    by_cases xz : x = z
    · subst xz
      refine Good.zero.congr fun n A _ hA => ?_
      have : ∀ y : ι → Fin n, A (y x) (y x) * aH H' A y = 0 * aH H' A y := fun y => by
        rw [hA.diag]
      simp only [this, zero_mul]; simp [iS]
    · obtain ⟨ε, H'', hε, o', d', q⟩ := push o hx hz xz
      have L := ih (S.erase w) (erase_ssubset hw) (l + 1) H'' (by omega) o'
        ((Lf_step (z := z) hw (d := dg H) fun v hv => ?_).trans (by omega))
      · refine (L.smul ε).congr fun n A _ hA => ?_
        rw [TS, ← iS_mul]
        exact iS_congr fun y inj => (q _ A y hA inj).symm
      · have a := d' v
        have b := hd v hv
        by_cases e1 : v = x <;> by_cases e2 : v = z <;> simp only [e1, e2, true_or, or_true,
          or_self, ite_true, ite_false] at a b ⊢ <;> omega
  by_cases c0 : ∃ w ∈ S, dg H w = 0
  · obtain ⟨w, hw, d0⟩ := c0
    have n0 : nb H w = ∅ := card_eq_zero.mp d0
    have g := ih (S.erase w) (erase_ssubset hw) l H hl (h.erase n0)
      ((Lf_mono (erase_subset _ _) fun v _ => le_rfl).trans hL)
    refine Good.div ((g.lin (fun n => (n : ℝ) - (S.erase w).card) ((S.erase w).card + 1)
      (by positivity) fun n hn => lin_card _ n hn).congr fun n A _ _ => ?_)
    exact (TS_zero A hw n0).symm
  by_cases c1 : ∃ w ∈ S, dg H w = 1
  · obtain ⟨w, hw, d1⟩ := c1
    obtain ⟨x, ε, H', hx, hε, o, n0, hd, q⟩ := pull_one h d1
    have xS := h.nb_sub w hx
    apply Good.div
    have g1 : Good (Fintype.card ι + l + 1) (fun n A => iS (S.erase w) (fun y : ι → Fin n =>
        aH H' A y * rs A (y x))) := by
      refine small_one (ι := ι) (by omega) 1 zero_le_one fun n A hn hA => ?_
      rw [one_mul, ← sum_rs_sq A x]
      refine mul_le_mul_of_nonneg_left (iS_abs_le (fun y _ => ?_) fun y => sq_nonneg _)
        (by positivity)
      rw [abs_mul]
      have a := aH_abs (S := S) (H := H') A hA y
      have b := hA.rs_abs_le_sq (y x)
      nlinarith [abs_nonneg (rs A (y x)), abs_nonneg (aH H' A y)]
    have g2 := Good.sum (K := Fintype.card ι + l + 1) (S.erase w)
      (fun z => fun n A => iS (S.erase w) (fun y : ι → Fin n => A (y x) (y z) * aH H' A y))
      (fun z hz => step w x z H' hw o xS hz fun v hv => (hd v hv).ge)
    refine ((g1.sub g2).smul ε).congr fun n A _ hA => ?_
    have e := elim_one (D := fun _ => 1) A hw (ne_of_mem_erase xS) n0 (fun _ _ => rfl)
      (fun y => q _ A y hA)
    simp only [mul_one] at e
    have pt : ∀ y : ι → Fin n, ε * aH H' A y * (rs A (y x) - ∑ z ∈ S.erase w, A (y x) (y z)) =
        ε * (aH H' A y * rs A (y x) + -1 * ∑ z ∈ S.erase w, A (y x) (y z) * aH H' A y) := by
      intro y; rw [← sum_mul]; ring
    rw [TS, e]
    simp only [pt, iS_mul, iS_add, iS_sum]; ring
  by_cases c2 : ∃ w ∈ S, dg H w = 2
  · obtain ⟨w, hw, d2⟩ := c2
    obtain ⟨x, u, ε, H', hx, hu, hxu, hε, o, n0, hd, q⟩ := pull_two h d2
    have xS := h.nb_sub w hx
    have uS := h.nb_sub w hu
    apply Good.div
    -- the constant part
    have g0 : Good (Fintype.card ι + l + 1) (TS (S.erase w) H') :=
      ih (S.erase w) (erase_ssubset hw) (l + 1) H' (by omega) o
        ((Lf_mono (erase_subset _ _) (d := dg H) fun v hv => by rw [hd v hv]; omega).trans (by omega))
    -- the part with `dE`
    have g1 : Good (Fintype.card ι + l + 1) (FS (S.erase w) H' x u) := by
      rcases Nat.lt_or_ge l 3 with l3 | l3
      · obtain rfl : l = 2 := by omega
        refine FS_good (S.erase w) H' x u o xS uS hxu ?_
        exact (Lf_mono (erase_subset _ _) fun v hv => (hd v hv).ge).trans hL
      · refine small_two (ι := ι) (by omega) 1 zero_le_one fun n A hn hA => ?_
        have b := iS_abs_le (S := S.erase w) (F := fun y : ι → Fin n =>
          aH H' A y * dE A (y x) (y u)) (G := fun y => dE A (y x) (y u) ^ 2) (fun y _ => by
            rw [abs_mul]
            have a := aH_abs (S := S) (H := H') A hA y
            have b := hA.dE_abs_le_sq (y x) (y u)
            nlinarith [abs_nonneg (dE A (y x) (y u)), abs_nonneg (aH H' A y)])
          fun y => sq_nonneg _
        refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
        rw [sum_dE_sq A hxu, one_mul]
        have s := sig_nonneg A
        gcongr
        unfold bud
        have : 0 ≤ (n : ℝ) ^ 2 * sig A := by positivity
        linarith
    have g2 := Good.sum (K := Fintype.card ι + l + 1) (S.erase w)
      (fun z => fun n A => iS (S.erase w) (fun y : ι → Fin n =>
        A (y x) (y z) * A (y u) (y z) * aH H' A y)) (fun z hz => by
      by_cases uz : u = z
      · subst uz
        refine Good.zero.congr fun n A _ hA => ?_
        have : ∀ y : ι → Fin n, A (y x) (y u) * A (y u) (y u) * aH H' A y = 0 * aH H' A y :=
          fun y => by rw [hA.diag]; ring
        simp only [this, zero_mul]; simp [iS]
      by_cases xz : x = z
      · subst xz
        refine Good.zero.congr fun n A _ hA => ?_
        have : ∀ y : ι → Fin n, A (y x) (y x) * A (y u) (y x) * aH H' A y = 0 * aH H' A y :=
          fun y => by rw [hA.diag]; ring
        simp only [this, zero_mul]; simp [iS]
      obtain ⟨ε1, H1, hε1, o1, d1, q1⟩ := push o uS hz uz
      obtain ⟨ε2, H2, hε2, o2, d2, q2⟩ := push o1 xS hz xz
      have L := ih (S.erase w) (erase_ssubset hw) (l + 1) H2 (by omega) o2
        ((Lf_step (z := z) hw (d := dg H) fun v hv => ?_).trans (by omega))
      · refine (L.smul (ε1 * ε2)).congr fun n A _ hA => ?_
        rw [TS, ← iS_mul]
        refine iS_congr fun y inj => ?_
        rw [mul_assoc, mul_assoc, q1 _ A y hA inj, mul_left_comm (A (y x) (y z)),
          q2 _ A y hA inj]
      · have a := d1 v
        have b := d2 v
        have c := hd v hv
        by_cases e2 : v = z
        · have e1 : v ≠ x := fun e => xz (e.symm.trans e2)
          have e3 : v ≠ u := fun e => uz (e.symm.trans e2)
          simp only [e1, e3, or_self, ite_false] at c
          simp only [e2, or_true, ite_true] at a b c ⊢; omega
        · by_cases e1 : v = x
          · have e3 : v ≠ u := fun e => hxu (e1.symm.trans e)
            simp only [e3, e2, or_self, ite_false] at a
            simp only [e1, true_or, ite_true] at a b c ⊢; omega
          · simp only [e1, e2, false_or, or_false, ite_false] at a b c ⊢; omega)
    refine (((g1.sub g0).sub g2).smul ε).congr fun n A _ hA => ?_
    have e := elim_two (D := fun _ => 1) A hA hw xS uS hxu n0 (fun _ _ => rfl)
      (fun y => q _ A y hA)
    simp only [mul_one] at e
    have pt : ∀ y : ι → Fin n, ε * aH H' A y * (-1 + dE A (y x) (y u) -
          ∑ z ∈ S.erase w, A (y x) (y z) * A (y u) (y z)) =
        ε * (aH H' A y * dE A (y x) (y u) + (-1 * aH H' A y +
          -1 * ∑ z ∈ S.erase w, A (y x) (y z) * A (y u) (y z) * aH H' A y)) := by
      intro y; rw [← sum_mul]; ring
    rw [show TS S H n A = iS S (fun y : ι → Fin n => aH H A y) from rfl, e]
    simp only [pt, iS_mul, iS_add, iS_sum, FS, TS]; ring
  push Not at c0 c1 c2
  have big : ∀ w ∈ S, 3 ≤ dg H w := by
    intro w hw
    have a := c0 w hw
    have b := c1 w hw
    have c := c2 w hw
    omega
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · -- no vertices left
    have H0 : H = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro p hp; simpa using (h p hp).1
    refine ⟨fun n => (n : ℝ) ^ Fintype.card ι, fun δ hδ => ⟨0, le_rfl, fun n A hn hA => ?_⟩⟩
    have b := bud_nonneg A
    have : TS ∅ H n A = (n : ℝ) ^ Fintype.card ι := by
      simp [TS, iS, aH, H0]
    rw [this, sub_self, abs_zero, mul_zero]; positivity
  have c4 : 4 ≤ S.card := by
    have a := big v hv
    have b := card_le_card (h.nb_sub v)
    have c := card_erase_add_one hv
    rw [dg] at a; omega
  have one : ∀ w ∈ S, 1 ≤ (dg H w - 1) / 2 := fun w hw => by have := big w hw; omega
  have LS : S.card ≤ Lf S (dg H) := by unfold Lf; simpa using sum_le_sum one
  rcases Nat.lt_or_ge l 5 with l5 | l5
  · have c5 : S.card = 4 := by omega
    refine Good.zero.congr fun n A _ hA => (K4_zero h c5 (fun w hw => ?_) A hA).symm
    refine eq_of_subset_of_card_le (h.nb_sub w) ?_
    have a := big w hw
    have c := card_erase_add_one hw
    rw [dg] at a; omega
  · refine Good.triv 1 zero_le_one fun n A hn hA => ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have b := iS_abs_le (S := S) (F := fun y : ι → Fin n => aH H A y) (G := fun _ => 1)
      (fun y _ => aH_abs (S := S) A hA y) (fun _ => zero_le_one)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one] at b
    push_cast at b
    calc (n : ℝ) ^ 5 * |TS S H n A| ≤ (n : ℝ) ^ 5 * (n : ℝ) ^ Fintype.card ι := by gcongr; exact b
      _ = (n : ℝ) ^ (Fintype.card ι + 5) := by ring
      _ ≤ (n : ℝ) ^ (Fintype.card ι + l) := pow_le_pow_right₀ n1 (by omega)
      _ = _ := (one_mul _).symm

end SavchenkoEight
