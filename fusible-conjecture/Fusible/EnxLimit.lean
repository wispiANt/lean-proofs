module
public import Fusible.FusBase
public import Fusible.EnxClosed
public import Fusible.GapA2

@[expose] public section

/-!
# ENX Corollary 2.17, limit direction (`EnxLimitDyadic`)

Erickson–Nivasch–Xu, "Fusible numbers and Peano Arithmetic" (arXiv 2003.14342):
a limit `z` (nonzero, not a successor) has `hmax z > e(z)`, so `z ∈ 2^-(hmax z - 1) ℤ`.

Proof (ENX Lemmas 2.11, 2.15, 2.16, reorganised):
* `limit_sub_grid` (Lemma 2.15): a limit `y ∈ 2^-q ℤ` has `y - 2^-q` fusible.
* `decomp` (a variant of Lemma 2.11): a left limit `z` is `x + 1`, or `x ~ y` with `y` a left limit
  (monotone subsequence of fusion pairs plus closedness, as in `EnxClosed.key`).
* `limit_grid` (Lemma 2.16), by well-founded induction: `z = x + 1` has a tree two levels above `x`;
  for `z = x ~ y` with `hmax x < hmax y` the plain fusion tree suffices; otherwise
  `(x + 2^-(k+1)) ~ (y - 2^-(k+2)) = z + 2^-(k+3)` sits in the gap above `z`, so `hmax z ≥ k + 2`.
-/

namespace FusibleNumber.EnxLimit

open FusibleNumber FusibleNumber.GapA2

/-- `u ∈ 2^-n ℤ`. -/
def Grid (u : ℚ) (n : ℕ) : Prop := ∃ U : ℤ, u = U / 2 ^ n

theorem gUp {u : ℚ} {n n' : ℕ} (h : Grid u n) (hn : n ≤ n') : Grid u n' := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U * 2 ^ (n' - n), ?_⟩
  have e : (2 : ℚ) ^ n' = 2 ^ n * 2 ^ (n' - n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp

theorem gAdd {u v : ℚ} {n : ℕ} (hu : Grid u n) (hv : Grid v n) : Grid (u + v) n := by
  obtain ⟨U, rfl⟩ := hu; obtain ⟨V, rfl⟩ := hv
  exact ⟨U + V, by push_cast; ring⟩

theorem gSub {u v : ℚ} {n : ℕ} (hu : Grid u n) (hv : Grid v n) : Grid (u - v) n := by
  obtain ⟨U, rfl⟩ := hu; obtain ⟨V, rfl⟩ := hv
  exact ⟨U - V, by push_cast; ring⟩

theorem gStep {u v : ℚ} {n : ℕ} (hu : Grid u n) (hv : Grid v n) (h : u < v) :
    u + 1 / 2 ^ n ≤ v := by
  obtain ⟨U, rfl⟩ := hu; obtain ⟨V, rfl⟩ := hv
  exact dy_step h

theorem gPow (q n : ℕ) (h : q ≤ n) : Grid (1 / 2 ^ q) n := gUp ⟨1, by simp⟩ h

theorem gOne (n : ℕ) : Grid 1 n := gUp ⟨1, by simp⟩ (Nat.zero_le n)

theorem gFuse {x y : ℚ} {n : ℕ} (hx : Grid x n) (hy : Grid y n) :
    Grid ((x + y + 1) / 2) (n + 1) := by
  obtain ⟨X, rfl⟩ := hx; obtain ⟨Y, rfl⟩ := hy
  refine ⟨X + Y + 2 ^ n, ?_⟩
  push_cast
  rw [pow_succ]
  field_simp

theorem nat_le_two_pow (q : ℕ) : (q : ℚ) + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    have : (1 : ℚ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

/-- `x + 1` has a tree two levels above any tree of `x`. -/
theorem fusH_add_one {x : ℚ} {k : ℕ} (h : FusH x k) : FusH (x + 1) (k + 2) := by
  induction h with
  | zero =>
    have h1 := FusH.fuse 0 0 0 0 FusH.zero FusH.zero (by simp)
    have h2 := FusH.fuse _ _ _ _ h1 h1 (by simp)
    convert h2 using 1 <;> norm_num
  | fuse a b i j ha hb hab iha ihb =>
    have hab' : |a + 1 - (b + 1)| < 1 := by
      rw [show a + 1 - (b + 1) = a - b by ring]; exact hab
    have := FusH.fuse _ _ _ _ iha ihb hab'
    convert this using 1
    · ring
    · rw [max_add_add_right]

/-- ENX Lemma 2.15 (grid form): a limit `y ∈ 2^-q ℤ` has `y - 2^-q` fusible. -/
theorem limit_sub_grid {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) {q : ℕ}
    (hyg : Grid y q) : IsFusible (y - 1 / 2 ^ q) := by
  have hns' : ∀ p, IsFusible p → p + 1 / 2 ^ (hmax p + 1) ≠ y :=
    fun p hp e => hns ⟨p, hp, by unfold gapOf; exact e.symm⟩
  have hq0 : (0 : ℚ) < 1 / 2 ^ q := by positivity
  by_contra hnot
  have htg : Grid (y - 1 / 2 ^ q) q := gSub hyg ⟨1, by simp⟩
  have ht0 : 0 ≤ y - 1 / 2 ^ q := by
    have := gStep (u := 0) (v := y) (n := q) ⟨0, by simp⟩ hyg hpos
    linarith
  obtain ⟨p, hp, hpt, hmaxp⟩ := exists_pred ht0
  have hpt' : p < y - 1 / 2 ^ q := lt_of_le_of_ne hpt (fun e => hnot (e ▸ hp))
  obtain ⟨hs, hgap⟩ := succ_eq hp
  have hts : y - 1 / 2 ^ q < p + 1 / 2 ^ (hmax p + 1) := by
    by_contra hc
    push Not at hc
    have := hmaxp _ hs hc
    have : (0 : ℚ) < 1 / 2 ^ (hmax p + 1) := by positivity
    linarith
  have hsy : p + 1 / 2 ^ (hmax p + 1) < y := by
    rcases lt_trichotomy (p + 1 / 2 ^ (hmax p + 1)) y with h | h | h
    · exact h
    · exact absurd h (hns' p hp)
    · exact absurd ⟨by linarith, h⟩ (hgap y hy)
  have hpg := fusH_hmax hp
  rcases le_total q (hmax p + 1) with hqd | hdq
  · have hpd : Grid p (hmax p + 1) := hpg.dyadic _ (by omega)
    have := gStep hpd (gUp htg hqd) hpt'
    linarith
  · have hpq : Grid p q := hpg.dyadic q (by omega)
    have := gStep htg (gAdd hpq (gPow _ q hdq)) hts
    linarith

/-- A limit is a left limit. -/
theorem leftLim_of_lim {z : ℚ} (hz : IsFusible z) (hpos : 0 < z) (hns : ¬ IsSucc z) :
    LeftLim (z : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  set q := N + hmax z
  have hf := limit_sub_grid hz hpos hns ((fusH_hmax hz).dyadic q (by omega))
  have h2 : ((N : ℚ) + 1) ≤ 2 ^ q := by
    have := nat_le_two_pow q
    have : (N : ℚ) ≤ q := by exact_mod_cast (Nat.le_add_right N (hmax z))
    linarith
  have h2' : ((N : ℝ) + 1) ≤ 2 ^ q := by exact_mod_cast h2
  have h3 : (1 : ℝ) / 2 ^ q ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) h2'
  have h4 : (0 : ℝ) < 1 / 2 ^ q := by positivity
  refine ⟨z - 1 / 2 ^ q, hf, ?_, ?_⟩ <;> push_cast <;> linarith

/-- A fusible left limit is a limit. -/
theorem lim_of_leftLim {y : ℚ} (hy : IsFusible y) (hll : LeftLim (y : ℝ)) :
    0 < y ∧ ¬ IsSucc y := by
  constructor
  · obtain ⟨q, hq, -, hlt⟩ := hll 1 one_pos
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq.nonneg
    exact_mod_cast (show (0 : ℝ) < y by linarith)
  · rintro ⟨p, hp, rfl⟩
    unfold gapOf at hll
    obtain ⟨q, hq, h1, h2⟩ := hll (1 / 2 ^ (hmax p + 1)) (by positivity)
    push_cast at h1 h2
    have a : (p : ℝ) < q := by linarith
    have b : (q : ℝ) < (p : ℝ) + 1 / 2 ^ (hmax p + 1) := by linarith
    have a' : p < q := by exact_mod_cast a
    have b'' : ((q : ℚ) : ℝ) < ((p + 1 / 2 ^ (hmax p + 1) : ℚ) : ℝ) := by push_cast; exact b
    have b' : q < p + 1 / 2 ^ (hmax p + 1) := Rat.cast_lt.mp b''
    exact gap hp q hq ⟨a', b'⟩

/-- Monotone bounded fusible sequences: the sup is attained (then eventually constant) or a left limit. -/
theorem sup_cases {u : ℕ → ℚ} {S : ℝ} (hS : S = ⨆ n, (u n : ℝ))
    (hbdd : BddAbove (Set.range fun n => (u n : ℝ))) (hu : ∀ n, IsFusible (u n))
    (hmono : ∀ m n, m ≤ n → (u m : ℝ) ≤ u n) :
    (∃ N, ∀ m, N ≤ m → (u m : ℝ) = S) ∨ LeftLim S := by
  subst hS
  by_cases hc : ∃ N, (u N : ℝ) = ⨆ n, (u n : ℝ)
  · obtain ⟨N, hN⟩ := hc
    left
    refine ⟨N, fun m hm => le_antisymm (le_ciSup hbdd m) ?_⟩
    rw [← hN]; exact hmono N m hm
  · push Not at hc
    right
    intro ε hε
    obtain ⟨n, hn⟩ :=
      exists_lt_of_lt_ciSup (show (⨆ n, (u n : ℝ)) - ε < ⨆ n, (u n : ℝ) by linarith)
    exact ⟨u n, hu n, hn, lt_of_le_of_ne (le_ciSup hbdd n) (hc n)⟩

theorem inF_of_cases {u : ℕ → ℚ} {S : ℝ} (hu : ∀ n, IsFusible (u n))
    (h : (∃ N, ∀ m, N ≤ m → (u m : ℝ) = S) ∨ LeftLim S) : InF S := by
  rcases h with ⟨N, hN⟩ | hL
  · exact ⟨u N, hu N, hN N le_rfl⟩
  · exact closed hL

/-- A variant of ENX Lemma 2.11: a fusible left limit `z` is `x + 1` or `x ~ y` with `y` a left limit. -/
theorem decomp {z : ℚ} (hll : LeftLim (z : ℝ)) :
    (∃ x, IsFusible x ∧ z = x + 1) ∨
    ∃ x y, IsFusible x ∧ IsFusible y ∧ |x - y| < 1 ∧ z = (x + y + 1) / 2 ∧ LeftLim (y : ℝ) := by
  set ℓ : ℝ := (z : ℝ) with hℓ
  have hpos : 0 < ℓ := by
    obtain ⟨q, hq, -, hlt⟩ := hll 1 one_pos
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq.nonneg
    linarith
  have hz : ∀ n : ℕ, ∃ a b : ℚ, IsFusible a ∧ IsFusible b ∧ a ≤ b ∧ |a - b| < 1 ∧
      ℓ - 1 / ((n : ℝ) + 1) < ((a : ℝ) + b + 1) / 2 ∧ ((a : ℝ) + b + 1) / 2 < ℓ := by
    intro n
    have hm1 := min_le_left (1 / ((n : ℝ) + 1)) ℓ
    have hm2 := min_le_right (1 / ((n : ℝ) + 1)) ℓ
    obtain ⟨q, hq, h1, h2⟩ := hll (min (1 / ((n : ℝ) + 1)) ℓ) (lt_min (by positivity) hpos)
    cases hq with
    | zero =>
      exfalso
      push_cast at h1
      linarith
    | fuse a b ha hb hab =>
      push_cast at h1 h2
      rcases le_total a b with h | h
      · exact ⟨a, b, ha, hb, h, hab, by linarith, h2⟩
      · refine ⟨b, a, hb, ha, h, by rwa [abs_sub_comm], by linarith, by linarith⟩
  choose a b ha hb hab hab1 hlo hhi using hz
  obtain ⟨g, hg⟩ := (isWF_fusible.isPWO.prod isWF_fusible.isPWO).exists_monotone_subseq
    (f := fun n => (a n, b n)) (fun n => ⟨ha n, hb n⟩)
  have hmono : ∀ m n, m ≤ n → (a (g m) : ℝ) ≤ a (g n) ∧ (b (g m) : ℝ) ≤ b (g n) := by
    intro m n hmn
    have := hg hmn
    simp only [Function.comp, Prod.mk_le_mk] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hAB : ∀ n, (a (g n) : ℝ) ≤ b (g n) := fun n => by exact_mod_cast hab (g n)
  have hBA : ∀ n, (b (g n) : ℝ) < a (g n) + 1 := fun n => by
    have := (abs_lt.mp (hab1 (g n))).1
    have : ((a (g n) - b (g n) : ℚ) : ℝ) > -1 := by exact_mod_cast this
    push_cast at this
    linarith
  have hBl : ∀ n, (b (g n) : ℝ) < ℓ := fun n => by
    have := hhi (g n); have := hBA n; linarith
  have hAl : ∀ n, (a (g n) : ℝ) < ℓ - 1 / 2 := fun n => by
    have := hhi (g n); have := hAB n; linarith
  have hbddA : BddAbove (Set.range fun n => (a (g n) : ℝ)) :=
    ⟨ℓ, by rintro _ ⟨n, rfl⟩; have := hAl n; linarith⟩
  have hbddB : BddAbove (Set.range fun n => (b (g n) : ℝ)) :=
    ⟨ℓ, by rintro _ ⟨n, rfl⟩; exact (hBl n).le⟩
  set X := ⨆ n, (a (g n) : ℝ) with hX
  set Y := ⨆ n, (b (g n) : ℝ) with hY
  have hAX : ∀ n, (a (g n) : ℝ) ≤ X := fun n => le_ciSup hbddA n
  have hBY : ∀ n, (b (g n) : ℝ) ≤ Y := fun n => le_ciSup hbddB n
  have hsum : ∀ m n, (a (g m) : ℝ) + b (g n) < 2 * ℓ - 1 := by
    intro m n
    have h1 := (hmono m (max m n) (le_max_left _ _)).1
    have h2 := (hmono n (max m n) (le_max_right _ _)).2
    have := hhi (g (max m n))
    linarith
  have hXY1 : X + Y ≤ 2 * ℓ - 1 := by
    have : X ≤ 2 * ℓ - 1 - Y := by
      apply ciSup_le
      intro m
      have : Y ≤ 2 * ℓ - 1 - a (g m) := by
        apply ciSup_le
        intro n
        have := hsum m n
        linarith
      linarith
    linarith
  have hXY2 : 2 * ℓ - 1 ≤ X + Y := by
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ℓ - (X + Y + 1) / 2 by linarith)
    have h1 := hlo (g n)
    have h2 : (n : ℝ) ≤ g n := by exact_mod_cast g.strictMono.id_le n
    have h3 : 1 / ((g n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have := hAX n
    have := hBY n
    linarith
  have hYX : Y ≤ X + 1 := ciSup_le fun n => by have := hBA n; have := hAX n; linarith
  have hXleY : X ≤ Y := ciSup_le fun n => by have := hAB n; have := hBY n; linarith
  have hcA := sup_cases (u := fun n => a (g n)) hX hbddA (fun n => ha (g n))
    (fun m n h => (hmono m n h).1)
  have hcB := sup_cases (u := fun n => b (g n)) hY hbddB (fun n => hb (g n))
    (fun m n h => (hmono m n h).2)
  obtain ⟨qx, hqx, ex⟩ := inF_of_cases (fun n => ha (g n)) hcA
  obtain ⟨qy, hqy, ey⟩ := inF_of_cases (fun n => hb (g n)) hcB
  have hone : LeftLim X ∨ LeftLim Y := by
    rcases hcA with ⟨NA, hNA⟩ | hLA
    · rcases hcB with ⟨NB, hNB⟩ | hLB
      · exfalso
        have h1 := hNA (max NA NB) (le_max_left _ _)
        have h2 := hNB (max NA NB) (le_max_right _ _)
        beta_reduce at h1 h2
        have := hhi (g (max NA NB))
        linarith
      · exact Or.inr hLB
    · exact Or.inl hLA
  rcases (show Y ≤ ℓ by linarith).lt_or_eq with hYl | hYl
  · right
    have habs : |qx - qy| < 1 := by
      rw [abs_lt]
      constructor
      · have : ((qx - qy : ℚ) : ℝ) > -1 := by push_cast; linarith
        exact_mod_cast this
      · have : ((qx - qy : ℚ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
    have hze : ((z : ℚ) : ℝ) = (((qx + qy + 1) / 2 : ℚ) : ℝ) := by push_cast; linarith
    have hze' : z = (qx + qy + 1) / 2 := Rat.cast_injective hze
    rcases hone with hLX | hLY
    · refine ⟨qy, qx, hqy, hqx, by rwa [abs_sub_comm], by rw [hze']; ring, ?_⟩
      rw [ex]; exact hLX
    · refine ⟨qx, qy, hqx, hqy, habs, hze', ?_⟩
      rw [ey]; exact hLY
  · left
    have hze : ((z : ℚ) : ℝ) = ((qx + 1 : ℚ) : ℝ) := by push_cast; linarith
    exact ⟨qx, hqx, Rat.cast_injective hze⟩

/-- ENX Lemma 2.16: a fusible left limit `z` lies in `2^-n ℤ` for some `n < hmax z`. -/
theorem limit_grid : ∀ z : ℚ, IsFusible z → LeftLim (z : ℝ) → ∃ n, n < hmax z ∧ Grid z n := by
  by_contra hc
  push Not at hc
  set S : Set ℚ := {z | IsFusible z ∧ LeftLim (z : ℝ) ∧ ∀ n, n < hmax z → ¬ Grid z n} with hS
  have hSwf : S.IsWF := isWF_fusible.mono (fun z hz => hz.1)
  obtain ⟨z0, hz0, hl0, hn0⟩ := hc
  have hne : S.Nonempty := ⟨z0, hz0, hl0, hn0⟩
  have hmin := hSwf.min_mem hne
  have hlow : ∀ v, v ∈ S → ¬ v < hSwf.min hne := fun v hv => hSwf.not_lt_min hne hv
  generalize hSwf.min hne = z at hmin hlow
  obtain ⟨hz, hll, hbad⟩ := hmin
  rcases decomp hll with ⟨x, hx, rfl⟩ | ⟨x, y, hx, hy, hxy, rfl, hlly⟩
  · -- z = x + 1
    have h1 := le_hmax (fusH_add_one (fusH_hmax hx))
    exact hbad (hmax x) (by omega) (gAdd ((fusH_hmax hx).dyadic_self) (gOne _))
  · -- z = x ~ y, y a left limit below z
    have hyz : y < (x + y + 1) / 2 := fuse_gt_right hxy
    have hIH : ∃ n, n < hmax y ∧ Grid y n := by
      by_contra hc2
      push Not at hc2
      exact hlow y ⟨hy, hlly, hc2⟩ hyz
    obtain ⟨n2, hn2, hyg⟩ := hIH
    obtain ⟨hypos, hyns⟩ := lim_of_leftLim hy hlly
    set k := hmax x with hk
    set H := hmax y with hH
    have hfz := le_hmax (FusH.fuse x y k H (fusH_hmax hx) (fusH_hmax hy) hxy)
    rcases lt_or_ge k H with hkH | hHk
    · -- plain fusion tree
      have gx : Grid x (H - 1) := (fusH_hmax hx).dyadic _ (by omega)
      have gy : Grid y (H - 1) := gUp hyg (by omega)
      have gz := gFuse gx gy
      rw [Nat.sub_add_cancel (by omega : 1 ≤ H)] at gz
      exact hbad H (by have := le_max_right k H; omega) gz
    · -- (x + 2^-(k+1)) ~ (y - 2^-(k+2)) = z + 2^-(k+3) lies in the gap above z
      have gx : Grid x k := (fusH_hmax hx).dyadic_self
      have gy : Grid y k := gUp hyg (by omega)
      have gz := gFuse gx gy
      apply hbad (k + 1) _ gz
      have hx' := (FusH.add (fusH_hmax hx)).isFusible
      have hy' := limit_sub_grid hy hypos hyns (gUp hyg (by omega : n2 ≤ k + 2))
      have hg := gran_fus (fusH_hmax hx) (fusH_hmax hy) hHk hxy
      have t1 : (1 : ℚ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ]; field_simp
      have t2 : (1 : ℚ) / 2 ^ (k + 2) = 1 / 2 ^ k / 4 := by
        rw [pow_add]; norm_num; field_simp
      have t3 : (1 : ℚ) / 2 ^ (k + 3) = 1 / 2 ^ k / 8 := by
        rw [pow_add]; norm_num; field_simp
      have tpos : (0 : ℚ) < 1 / 2 ^ k := by positivity
      have hxy' : |x + 1 / 2 ^ (k + 1) - (y - 1 / 2 ^ (k + 2))| < 1 := by
        rw [t1, t2]
        rw [abs_le] at hg
        rw [abs_lt]
        constructor <;> linarith [hg.1, hg.2]
      have hz' := IsFusible.fuse _ _ hx' hy' hxy'
      have e : (x + 1 / 2 ^ (k + 1) + (y - 1 / 2 ^ (k + 2)) + 1) / 2 =
          (x + y + 1) / 2 + 1 / 2 ^ (k + 3) := by
        rw [t1, t2, t3]; ring
      rw [e] at hz'
      by_contra hlt
      push Not at hlt
      have hp : (2 : ℚ) ^ (hmax ((x + y + 1) / 2) + 1) < 2 ^ (k + 3) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have := one_div_lt_one_div_of_lt (by positivity) hp
      have h8 : (0 : ℚ) < 1 / 2 ^ (k + 3) := by positivity
      exact gap hz _ hz' ⟨by linarith, by linarith⟩

/-- ENX Corollary 2.17, limit direction: the hypothesis `GapA2.EnxLimitDyadic`, proved. -/
theorem enxLimitDyadic : EnxLimitDyadic := by
  intro v hv hpos hns
  obtain ⟨n, hn, hg⟩ := limit_grid v hv (leftLim_of_lim hv hpos hns)
  exact gUp hg (by omega)

end FusibleNumber.EnxLimit
