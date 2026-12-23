module

public import ArStar.Conf
public import ArStar.BranchMain
public import ArStar.Low

@[expose] public section

/-! Finite conditions which give the bound for a small odd `r`. -/

namespace ArStar

open Finset

/-- Data: common denominator, weight of a top arc, penalties, costs. -/
structure SD where
  D : ℕ
  wk : ℕ
  g : ℚ
  pd : List (ℕ × ℕ × ℕ)
  pn : List (ℕ × ℕ × ℕ)
  z0 : List ℚ
  z1 : List ℚ
  y : List ℕ := []

/-- Table lookup. -/
def look : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: l, a, e => if x.1 = a ∧ x.2.1 = e then x.2.2 else look l a e

/-- Weights. -/
def SD.w (d : SD) (k a : ℕ) : ℕ := if a < k then (d.D - d.y.getD a 0) * cf (2 * k + 1) a else d.wk

/-- Costs, evaluated. -/
def SD.zc (d : SD) (k u a : ℕ) : ℚ := zz k (ent d.z0) (ent d.z1) u a

/-- Weight factors of the low arcs. -/
def SD.c (d : SD) (a : ℕ) : ℚ := ((d.D - d.y.getD a 0 : ℕ) : ℚ) / d.D

/-- Conditions that do not depend on the family. -/
def SD.Ok (d : SD) (k : ℕ) : Prop :=
  0 < d.D ∧ 0 ≤ d.g ∧ (d.wk : ℚ) = d.g * (d.D * cf (2 * k + 1) k) ∧ (∀ x ∈ d.z1, 0 ≤ x) ∧
  (∀ u ∈ range (max d.z0.length d.z1.length), ent d.z1 u ≤ ent d.z0 u) ∧
  (∀ a ∈ Icc 2 (k - 1), ∀ e ∈ Icc a k, 2 * a + e ≤ 2 * k + 1 →
    (look d.pd a e * (2 * k + 1 - a - e + 1) : ℕ) ≤
      d.zc k (2 * k + 1 - a - e) a * (d.D * cf (2 * k + 1) a * cf (2 * k + 1 - a) e : ℕ) ∧
    (e < k → (look d.pd a e * (2 * k + 1 - a - e + 1) : ℕ) ≤
      d.zc k (2 * k + 1 - a - e) e * (d.D * cf (2 * k + 1) a * cf (2 * k + 1 - a) e : ℕ))) ∧
  (∀ a ∈ Icc 2 (k - 1), ∀ e ∈ Icc (2 * a) k,
    (look d.pn a e * (e - a + 1) : ℕ) ≤
      d.zc k (e - a) a * (d.D * cf (2 * k + 1) a * cf (2 * k + 1 - a) (2 * k + 1 - e) : ℕ)) ∧
  (∀ a ∈ Icc 2 (k - 1), d.y.getD a 0 ≤ d.D ∧ (d.y.getD a 0 : ℚ) ≤ d.D * d.zc k a a)

instance (d : SD) (k : ℕ) : Decidable (d.Ok k) := by unfold SD.Ok; infer_instance

/-- The search for the inequality in one cyclic order. -/
def SD.run (d : SD) (k tot fuel : ℕ) : Bool :=
  runs (2 * k + 1) k tot fuel (d.w k) (look d.pd) (look d.pn) (k * d.wk)

/-- Total cost when the family has at least `N` members. -/
def SD.ZF (d : SD) (k N : ℕ) : ℚ := ∑ u ∈ Icc 1 (2 * k),
  (ent d.z0 u * cf (2 * k + 1) u - (ent d.z0 u - ent d.z1 u) * shl k N u)

/-- Total cost without exclusions. -/
def SD.Zm (d : SD) (k : ℕ) : ℚ := ∑ u ∈ Icc 1 (2 * k), cf (2 * k + 1) u * ent d.z0 u

/-- Penalties for disjoint pairs. -/
def SD.lam (d : SD) (k a e : ℕ) : ℚ := (look d.pd a e : ℚ) / (d.D * (2 * k + 1))
/-- Penalties for nested pairs. -/
def SD.nu (d : SD) (k a e : ℕ) : ℚ := (look d.pn a e : ℚ) / (d.D * (2 * k + 1))

section
variable {d : SD} {k : ℕ}

lemma SD.Ok.z1_nonneg (h : d.Ok k) (u : ℕ) : 0 ≤ ent d.z1 u := ent_nonneg h.2.2.2.1 u

lemma SD.Ok.z_le (h : d.Ok k) (u : ℕ) : ent d.z1 u ≤ ent d.z0 u := by
  by_cases hu : u < max d.z0.length d.z1.length
  · exact h.2.2.2.2.1 u (mem_range.2 hu)
  · have h1 : ent d.z0 u = 0 := by
      unfold ent; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h2 : ent d.z1 u = 0 := by
      unfold ent; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]

lemma cost_eq {k a e u x D : ℕ} (hD : 0 < D) (h1 : a ≤ 2 * k + 1) (h2 : e ≤ 2 * k + 1 - a)
    (hu : u = 2 * k + 1 - a - e) {y : ℚ}
    (h : ((x * (u + 1) : ℕ) : ℚ) ≤ y * (D * cf (2 * k + 1) a * cf (2 * k + 1 - a) e : ℕ)) :
    (x : ℚ) / (D * (2 * k + 1)) * pr k a e ≤ y := by
  rw [cf_eq h1, cf_eq h2] at h
  have c1 : (0 : ℚ) < (2 * k + 1).choose a := by exact_mod_cast Nat.choose_pos h1
  have c2 : (0 : ℚ) < (2 * k + 1 - a).choose e := by exact_mod_cast Nat.choose_pos h2
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  unfold pr
  rw [← hu, div_mul_div_comm, div_le_iff₀ (by positivity)]
  push_cast at h
  have h3 : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h3]

lemma SD.Ok.hz1 (h : d.Ok k) : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      d.lam k a e * pr k a e ≤ zz k (ent d.z0) (ent d.z1) (2 * k + 1 - a - e) a ∧
      (e < k → d.lam k a e * pr k a e ≤ zz k (ent d.z0) (ent d.z1) (2 * k + 1 - a - e) e) := by
  intro a e h1 h2 h3 h4 h5
  obtain ⟨c1, c2⟩ := h.2.2.2.2.2.1 a (mem_Icc.2 ⟨h1, by omega⟩) e (mem_Icc.2 ⟨h3, h4⟩) h5
  exact ⟨cost_eq h.1 (by omega) (by omega) rfl c1, fun h' => cost_eq h.1 (by omega) (by omega) rfl (c2 h')⟩

lemma SD.Ok.hz2 (h : d.Ok k) : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k →
    d.nu k a e * pr k a (2 * k + 1 - e) ≤ zz k (ent d.z0) (ent d.z1) (e - a) a := by
  intro a e h1 h2 h3
  exact cost_eq h.1 (by omega) (by omega) (by omega)
    (h.2.2.2.2.2.2.1 a (mem_Icc.2 ⟨h1, by omega⟩) e (mem_Icc.2 ⟨h2, h3⟩))

lemma SD.lam_nonneg (a e : ℕ) : 0 ≤ d.lam k a e := by unfold SD.lam; positivity
lemma SD.nu_nonneg (a e : ℕ) : 0 ≤ d.nu k a e := by unfold SD.nu; positivity

lemma SD.c_nonneg (a : ℕ) : 0 ≤ d.c a := by unfold SD.c; positivity

lemma SD.Ok.hcr (h : d.Ok k) : ∀ a, 2 ≤ a → a < k → 1 ≤ d.c a + zz k (ent d.z0) (ent d.z1) a a := by
  intro a h1 h2
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.2 a (mem_Icc.2 ⟨h1, by omega⟩)
  have hD : (0 : ℚ) < d.D := by exact_mod_cast h.1
  have h5 : 1 - d.c a = (d.y.getD a 0 : ℚ) / d.D := by
    unfold SD.c; rw [Nat.cast_sub h3]; field_simp; ring
  have h6 : (d.y.getD a 0 : ℚ) / d.D ≤ d.zc k a a := by rw [div_le_iff₀ hD]; linarith
  unfold SD.zc at h6
  linarith

lemma SD.Ok.perCycle (h : d.Ok k) (hk : 3 ≤ k) {tot fuel : ℕ} (hr : d.run k tot fuel = true) :
    PerCycleW tot k d.g d.c (d.lam k) (d.nu k) := by
  have hwk : d.w k k = d.wk := by unfold SD.w; simp
  refine perCycle_of_runs (w := d.w k) (c := d.c) hk h.1 (fun a _ h2 => ?_) ?_ (by rw [hwk]; exact hr)
  · have hD : (0 : ℚ) < d.D := by exact_mod_cast h.1
    unfold SD.w SD.c; rw [ite_eq_left h2, cf_eq (by omega)]; push_cast; field_simp
  · rw [hwk, h.2.2.1, cf_eq (by omega)]

lemma zz_le (h : d.Ok k) (u a : ℕ) : zz k (ent d.z0) (ent d.z1) u a ≤ ent d.z0 u := by
  unfold zz; split_ifs
  · exact h.z_le u
  · exact le_rfl

variable {f : Finset (Fin (2 * k + 1)) → ℕ} {R : ℕ → Finset (Fin (2 * k + 1))}
  {v : Fin (2 * k + 1)} {b : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))} {T L1 L2 : Finset ℕ}

/-- Few bad sets: the count for every possible number of members avoiding `v`. -/
def SD.Near (d : SD) (k : ℕ) : Prop :=
  2 * d.Zm k ≤ (1 - d.g) * cf (2 * k) (k - 1) ∧
  ∀ a ∈ range (cf (2 * k) (k - 1) / 6 + 1), cf (2 * k) (k - 1) ≤ 6 * ksh (2 * k + 1) k a ∨
    2 * ksh (2 * k + 1) k a * d.Zm k <
      ((1 - d.g) * (ksh (2 * k + 1) k a - a) + 1) * cf (2 * k) (k - 1)

instance (d : SD) (k : ℕ) : Decidable (d.Near k) := by unfold SD.Near; infer_instance

lemma Conf.away_ksh (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) :
    ksh (2 * k + 1) k (away F v).card ≤ (badAt k F v).card ∧
      (badAt k F v).card = (away F v).card + b := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hF1 : ∀ S ∈ F, S.card = k := fun S hS => (C.hF S hS).1
  obtain ⟨𝒜, h1, h2, h3⟩ := under_bad hW hF1 C.hint v
  have e1 := card_star (by omega) hW hF1 v
  have e2 := card_split (F := F) v
  have e3 := C.hb
  exact ⟨ksh_le (by omega) k _ _ hW 𝒜 _ h2 h3 h1.ge, by omega⟩

theorem Conf.near_core (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot fuel : ℕ} (h : d.Ok k)
    (hr : d.run k tot fuel = true) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (hnr : 6 * (badAt k F v).card < (2 * k).choose (k - 1))
    (hnum : 2 * ((badAt k F v).card : ℚ) * d.Zm k <
      ((1 - d.g) * ((badAt k F v).card - (away F v).card) + 1) * (2 * k).choose (k - 1)) :
    L1.card + L2.card ≤ b + cZ (k + 1) := by
  obtain ⟨m, h1, h2⟩ := C.near_low hk h.2.1 SD.lam_nonneg SD.nu_nonneg (h.perCycle hk hr) SD.c_nonneg htot
    (ent d.z0) (fun u => (h.z1_nonneg u).trans (h.z_le u))
    (fun a a1 a2 => (h.hcr a a1 a2).trans (add_le_add le_rfl (zz_le h _ _)))
    (fun a e a1 a2 a3 a4 a5 => ((h.hz1 a e a1 a2 a3 a4 a5).1).trans (zz_le h _ _))
    (fun a e a1 a2 a3 => (h.hz2 a e a1 a2 a3).trans (zz_le h _ _)) hnr
  have hZ : ∑ u ∈ Icc 1 (2 * k), ((2 * k + 1).choose u : ℚ) * ent d.z0 u = d.Zm k := by
    unfold SD.Zm
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Icc] at hu; rw [cf_eq (by omega)]
  rw [hZ] at h2
  obtain ⟨-, c2⟩ := C.away_ksh hk
  have hBpos : (0 : ℚ) < (2 * k).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 2 * k)
  have c2' : ((badAt k F v).card : ℚ) = (away F v).card + b := by exact_mod_cast c2
  have h7 : ((badAt k F v).card : ℚ) - (away F v).card = b := by linarith
  rw [h7] at hnum
  have h4 : (m : ℚ) < b + 1 := by
    have h5 : 2 * ((badAt k F v).card : ℚ) / (2 * k).choose (k - 1) * d.Zm k < (1 - d.g) * b + 1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hBpos]; exact hnum
    linarith
  have h5 : m < b + 1 := by exact_mod_cast h4
  omega

/-- The same for every possible number of bad sets. -/
def SD.Near2 (d : SD) (k : ℕ) : Prop :=
  ∀ β ∈ range (cf (2 * k) (k - 1) / 6 + 1), ∀ a ∈ range (β + 1),
    cf (2 * k) (k - 1) ≤ 6 * β ∨ β < ksh (2 * k + 1) k a ∨
    2 * (β : ℚ) * d.Zm k < ((1 - d.g) * (β - a) + 1) * cf (2 * k) (k - 1)

instance (d : SD) (k : ℕ) : Decidable (d.Near2 k) := by unfold SD.Near2; infer_instance

theorem Conf.near_done2 (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot fuel : ℕ} (h : d.Ok k)
    (hr : d.run k tot fuel = true) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (hn : d.Near2 k) (hnr : 6 * (badAt k F v).card < (2 * k).choose (k - 1)) :
    L1.card + L2.card ≤ b + cZ (k + 1) := by
  refine C.near_core hk h hr htot hnr ?_
  obtain ⟨c1, c2⟩ := C.away_ksh hk
  unfold SD.Near2 at hn
  rw [cf_eq (by omega)] at hn
  rcases hn _ (mem_range.2 (by omega : (badAt k F v).card < _)) _
    (mem_range.2 (by omega : (away F v).card < _)) with h1 | h1 | h1
  · omega
  · omega
  · exact h1

theorem Conf.near_done (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot fuel : ℕ} (h : d.Ok k)
    (hr : d.run k tot fuel = true) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1)
    (hn : d.Near k)
    (hnr : 6 * (badAt k F v).card < (2 * k).choose (k - 1)) : L1.card + L2.card ≤ b + cZ (k + 1) := by
  refine C.near_core hk h hr htot hnr ?_
  obtain ⟨c1, c2⟩ := C.away_ksh hk
  obtain ⟨n1, n2⟩ := hn
  rw [cf_eq (by omega)] at n1 n2
  have h3 := (n2 (away F v).card (mem_range.2 (by omega))).resolve_left (by omega)
  have c1' : (ksh (2 * k + 1) k (away F v).card : ℚ) ≤ (badAt k F v).card := by exact_mod_cast c1
  generalize ((2 * k).choose (k - 1) : ℚ) = B at *
  generalize ((badAt k F v).card : ℚ) = β at *
  generalize ((away F v).card : ℚ) = a at *
  generalize (ksh (2 * k + 1) k (away F v).card : ℚ) = s at *
  have h6 := mul_le_mul_of_nonneg_left n1 (sub_nonneg.2 c1')
  nlinarith

/-- Far from a star the deficiency is at least `bmin`. -/
def Far (k bmin : ℕ) : Prop :=
  ∀ a ∈ range ((k + 1) * cf (2 * k) (k - 1) / (2 * k + 1) + 1),
    a + bmin ≤ ksh (2 * k + 1) k a ∨ 6 * (a + bmin) < cf (2 * k) (k - 1) + 6 ∨
    (k + 1) * (cf (2 * k) (k - 1) + a) < (2 * k + 1) * a + (k + 1) * ksh (2 * k + 1) k a

instance (k bmin : ℕ) : Decidable (Far k bmin) := by unfold Far; infer_instance

lemma Conf.far_min (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {bmin : ℕ} (h : Far k bmin)
    (hfr : (2 * k).choose (k - 1) ≤ 6 * (badAt k F v).card) : bmin ≤ b := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hF1 : ∀ S ∈ F, S.card = k := fun S hS => (C.hF S hS).1
  obtain ⟨c1, c2⟩ := C.away_ksh hk
  have e1 := card_star (by omega) hW hF1 v
  have e3 := C.hb
  have e4 := C.hv
  unfold Far at h
  rw [cf_eq (by omega)] at h
  have h5 : (2 * k + 1) * (away F v).card + (k + 1) * b ≤ (k + 1) * (2 * k).choose (k - 1) := by
    generalize (F.filter fun S => v ∈ S).card = s at *
    generalize (2 * k).choose (k - 1) = B at *
    generalize (badAt k F v).card = β at *
    generalize (away F v).card = a at *
    subst c2
    rw [← e1] at e3 ⊢
    nlinarith
  have h6 := h (away F v).card (mem_range.2 (by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]; nlinarith))
  by_contra hcon
  rcases h6 with h6 | h6 | h6
  · omega
  · omega
  · nlinarith

/-- Numerical condition for deficiencies from `b1` on; `b2` is where exclusions are no longer used. -/
def SD.FarOk (d : SD) (k b1 b2 : ℕ) (s : ℚ) : Prop :=
  d.g ≤ 1 ∧ d.Zm k < (1 - d.g) * b2 + s ∧
  ∀ b ∈ Ico b1 b2, d.ZF k (cf (2 * k) (k - 1) - b) < (1 - d.g) * b + s

instance (d : SD) (k b1 b2 : ℕ) (s : ℚ) : Decidable (d.FarOk k b1 b2 s) := by
  unfold SD.FarOk; infer_instance

theorem Conf.far_done (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {tot fuel : ℕ} (h : d.Ok k)
    (hr : d.run k tot fuel = true) (htot : 2 * k ≤ tot + L1.card ∨ 2 * k ≤ tot + 2 ∧ L1.card ≤ 1) {b1 b2 : ℕ} {s : ℚ}
    (hn : d.FarOk k b1 b2 s) (hb1 : b1 ≤ b) : (L2.card : ℚ) < b + s := by
  obtain ⟨n1, n2, n3⟩ := hn
  have key := fun N hN => C.far_low (N := N) hk h.2.1 SD.lam_nonneg SD.nu_nonneg (h.perCycle hk hr) SD.c_nonneg htot
    (ent d.z0) (ent d.z1) h.z1_nonneg h.z_le h.hcr h.hz1 h.hz2 hN
  have hZ : ∀ N, ∑ u ∈ Icc 1 (2 * k), (ent d.z0 u * (2 * k + 1).choose u -
      (ent d.z0 u - ent d.z1 u) * shl k N u) = d.ZF k N := by
    intro N
    unfold SD.ZF
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Icc] at hu; rw [cf_eq (by omega)]
  simp only [hZ] at key
  have e3 := C.hb
  rcases Nat.lt_or_ge b b2 with hb | hb
  · have h1 := n3 b (mem_Ico.2 ⟨hb1, hb⟩)
    rw [cf_eq (by omega)] at h1
    have := key ((2 * k).choose (k - 1) - b) (by omega)
    linarith
  · have h1 := key 0 (Nat.zero_le _)
    have h2 : d.ZF k 0 ≤ d.Zm k := by
      unfold SD.ZF SD.Zm
      refine sum_le_sum fun u _ => ?_
      have := mul_nonneg (sub_nonneg.2 (h.z_le u)) (Nat.cast_nonneg (α := ℚ) (shl k 0 u))
      linarith
    have h3 : (b2 : ℚ) ≤ b := by exact_mod_cast hb
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 n1)
    linarith

/-- Assembly: `d` for exactly one colour on the points, `d'` for at least two. -/
theorem odd_small {d d' : SD} {k tot tot' fuel fuel' bmin b2 b3 b4 : ℕ} (hk : 3 ≤ k)
    (h : d.Ok k) (hr : d.run k tot fuel = true) (ht : 2 * k ≤ tot + 1) (hn : d.Near k)
    (h' : d'.Ok k) (hr' : d'.run k tot' fuel' = true) (ht' : 2 * k ≤ tot' + 2) (hn' : d'.Near k)
    (hmin : Far k bmin) (hf1 : d.FarOk k bmin b2 2) (hf2 : d'.FarOk k bmin b3 1)
    (hf3 : d'.FarOk k (cf (2 * k - 2) (k - 2)) b4 (2 - 2 * k)) : Bound (2 * k + 1) := by
  classical
  refine bound_of_conf hk fun f R v b F T L1 L2 C => ?_
  have hc := two_le_cZ (m := k + 1) (by omega)
  have hL1 : 0 < L1.card := card_pos.2 ⟨_, C.h1' ⟨0, by omega⟩⟩
  rcases Nat.lt_or_ge (6 * (badAt k F v).card) ((2 * k).choose (k - 1)) with hnr | hfr
  · rcases Nat.lt_or_ge L1.card 2 with h1 | h1
    · exact C.near_done hk h hr (by omega) hn hnr
    · exact C.near_done hk h' hr' (by omega) hn' hnr
  · have hb := C.far_min hk hmin hfr
    rcases Nat.lt_or_ge L1.card 2 with h1 | h1
    · have h2 := C.far_done hk h hr (by omega) hf1 hb
      have h3 : L2.card < b + 2 := by exact_mod_cast h2
      omega
    · rcases Nat.lt_or_ge L1.card 3 with h4 | h4
      · have h2 := C.far_done hk h' hr' (by omega) hf2 hb
        have h3 : L2.card < b + 1 := by exact_mod_cast h2
        omega
      · obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.1 h4
        have hs : ∀ i ∈ L1, ∃ x : Fin (2 * k + 1), f {x} = i := by
          intro i hi
          obtain ⟨h1, h2⟩ := C.h1 i hi
          obtain ⟨x, hx⟩ := card_eq_one.1 h2
          exact ⟨x, by rw [← hx, (C.hR i h1).2.2.1]⟩
        obtain ⟨x, rfl⟩ := hs i hi
        obtain ⟨y, rfl⟩ := hs j hj
        obtain ⟨w, rfl⟩ := hs l hl
        have h5 := three_singles hk (Fintype.card_fin _) C.hf C.hF C.hint hij hil hjl
        have h6 := C.hb
        have h7 := C.far_done hk h' hr' (by omega) hf3 (by rw [cf_eq (by omega)]; omega)
        have h8 : L1.card ≤ 2 * k + 1 := by
          have : L1 ⊆ (univ : Finset (Fin (2 * k + 1))).image fun x => f {x} := by
            intro i hi
            obtain ⟨x, hx⟩ := hs i hi
            exact mem_image.2 ⟨x, mem_univ _, hx⟩
          exact (card_le_card this).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
        have h9 : (L2.card : ℚ) + 2 * k < b + 2 := by linarith
        have h10 : L2.card + 2 * k < b + 2 := by exact_mod_cast h9
        omega

end

section
variable {k : ℕ} {f : Finset (Fin (2 * k + 1)) → ℕ} {R : ℕ → Finset (Fin (2 * k + 1))}
  {v : Fin (2 * k + 1)} {b : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))} {T L1 L2 : Finset ℕ}

lemma Conf.disj12 (C : Conf k f R v b F T L1 L2) {i : ℕ} (h1 : i ∈ L1) (h2 : i ∈ L2) : False := by
  have := (C.h1 i h1).2; have := (C.h2 i h2).2.1; omega

/-- Two parts of a top representative have the same colour. -/
lemma Conf.split_top (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {S D : Finset (Fin (2 * k + 1))}
    (hS : S ∈ F) (h : D ⊆ S) (h1 : 0 < D.card) (h2 : D.card < k) : f D = f (S \ D) := by
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hne0 : ∀ D : Finset (Fin (2 * k + 1)), 0 < D.card → D ≠ ∅ := by rintro D h rfl; simp at h
  have hneu : ∀ D : Finset (Fin (2 * k + 1)), D.card ≤ k → D ≠ univ := by
    rintro D h rfl; rw [card_univ, hW] at h; omega
  obtain ⟨hSc, hs⟩ := C.hF S hS
  have h3 : (S \ D).card = k - D.card := by rw [card_sdiff_of_subset h]; omega
  have hu : D ∪ S \ D = S := union_sdiff_of_subset h
  refine C.hf.split (hne0 D h1) (hne0 _ (by omega)) disjoint_sdiff
    (by rw [hu]; exact hneu S (by omega)) ?_ ?_
  · rw [hu]; intro h'
    have := hs D (hne0 D h1) (hneu D (by omega)) h'.symm; omega
  · rw [hu]; intro h'
    have := hs _ (hne0 (S \ D) (by omega)) (hneu _ (by omega)) h'.symm; omega

/-- A pair whose points have different colours has one of these colours. -/
lemma Conf.mixed (C : Conf k f R v b F T L1 L2) (hk : 3 ≤ k) {x y : Fin (2 * k + 1)}
    (h : f {x} ≠ f {y}) : f {x, y} ∈ L1 := by
  have hxy : x ≠ y := by rintro rfl; exact h rfl
  have h1 := C.hf.tri {x} {y} (singleton_ne_empty x) (singleton_ne_empty y)
    (by rw [disjoint_singleton]; exact hxy)
    (by
      intro h'
      have := congrArg card h'
      rw [card_univ, Fintype.card_fin, card_union_of_disjoint (by rw [disjoint_singleton]; exact hxy),
        card_singleton, card_singleton] at this
      omega) h
  rw [show ({x, y} : Finset (Fin (2 * k + 1))) = {x} ∪ {y} from rfl]
  rcases h1 with h1 | h1 <;> rw [h1] <;> exact C.h1' _

end

end ArStar
