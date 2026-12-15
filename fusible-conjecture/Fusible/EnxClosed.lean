module
public import Fusible.FusBase

@[expose] public section

/-!
ENX (Erickson–Nivasch–Xu) Lemma 2.4: F is closed, following the paper's proof
(least "missing limit", monotone subsequence of the fusion pairs), and the
consequence used downstream: every t ≥ 0 has a largest fusible number ≤ t.
-/

namespace FusibleNumber

/-- `x` is approached from below by fusible numbers. -/
def LeftLim (x : ℝ) : Prop := ∀ ε > 0, ∃ q : ℚ, IsFusible q ∧ x - ε < q ∧ (q : ℝ) < x

/-- `x` is (the cast of) a fusible number. -/
def InF (x : ℝ) : Prop := ∃ q : ℚ, IsFusible q ∧ (q : ℝ) = x

theorem sup_inF {f : ℕ → ℚ} (hf : ∀ n, IsFusible (f n))
    (hbdd : BddAbove (Set.range fun n => (f n : ℝ))) {ℓ : ℝ}
    (hmin : ∀ x : ℝ, x < ℓ → LeftLim x → InF x) (hS : (⨆ n, (f n : ℝ)) < ℓ) :
    InF (⨆ n, (f n : ℝ)) := by
  by_cases hc : ∃ n, (f n : ℝ) = ⨆ n, (f n : ℝ)
  · obtain ⟨n, hn⟩ := hc
    exact ⟨f n, hf n, hn⟩
  · push Not at hc
    apply hmin _ hS
    intro ε hε
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show (⨆ n, (f n : ℝ)) - ε < ⨆ n, (f n : ℝ) by linarith)
    exact ⟨f n, hf n, hn, lt_of_le_of_ne (le_ciSup hbdd n) (hc n)⟩

/-- The core step: a left limit all of whose smaller left limits are fusible is fusible. -/
theorem key {ℓ : ℝ} (hll : LeftLim ℓ) (hmin : ∀ x : ℝ, x < ℓ → LeftLim x → InF x) : InF ℓ := by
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
  have hXl : X ≤ ℓ - 1 / 2 := ciSup_le fun n => (hAl n).le
  have hYX : Y ≤ X + 1 := ciSup_le fun n => by have := hBA n; have := hAX n; linarith
  have hXleY : X ≤ Y := ciSup_le fun n => by have := hAB n; have := hBY n; linarith
  obtain ⟨qx, hqx, ex⟩ := sup_inF (fun n => ha (g n)) hbddA hmin (by linarith)
  rw [← hX] at ex
  rcases (show Y ≤ ℓ by linarith).lt_or_eq with hYl | hYl
  · obtain ⟨qy, hqy, ey⟩ := sup_inF (fun n => hb (g n)) hbddB hmin hYl
    rw [← hY] at ey
    have habs : |qx - qy| < 1 := by
      rw [abs_lt]
      constructor
      · have : ((qx - qy : ℚ) : ℝ) > -1 := by push_cast; linarith
        exact_mod_cast this
      · have : ((qx - qy : ℚ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
    exact ⟨(qx + qy + 1) / 2, IsFusible.fuse _ _ hqx hqy habs, by push_cast; linarith⟩
  · exact ⟨qx + 1, add_one hqx, by push_cast; linarith⟩

/-- ENX Lemma 2.4 (F is closed), in left-limit form. -/
theorem closed {x : ℝ} (hx : LeftLim x) : InF x := by
  by_contra hnot
  set M : Set ℝ := {x | LeftLim x ∧ ¬ InF x} with hM
  have hne : M.Nonempty := ⟨x, hx, hnot⟩
  have hbdd : BddBelow M := by
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨q, hq, -, hlt⟩ := hy.1 1 one_pos
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq.nonneg
    linarith
  set ℓ := sInf M with hℓ
  have hmin : ∀ y : ℝ, y < ℓ → LeftLim y → InF y := by
    intro y hy hly
    by_contra hc
    have := csInf_le hbdd ⟨hly, hc⟩
    linarith
  have hmem : ℓ ∈ M := by
    by_contra hc
    have hgt : ∀ y ∈ M, ℓ < y := fun y hy =>
      lt_of_le_of_ne (csInf_le hbdd hy) (fun e => hc (e ▸ hy))
    set G : Set ℚ := {q | IsFusible q ∧ ℓ < q} with hG
    have hGwf : G.IsWF := isWF_fusible.mono (fun q hq => hq.1)
    have hGne : G.Nonempty := by
      obtain ⟨q, hq, h1, -⟩ := hx (x - ℓ) (by linarith [hgt x ⟨hx, hnot⟩])
      exact ⟨q, hq, by linarith⟩
    obtain ⟨hgF, hgl⟩ := hGwf.min_mem hGne
    obtain ⟨y, hyM, hyg⟩ := exists_lt_of_csInf_lt hne hgl
    have hly := hgt y hyM
    obtain ⟨q, hq, h1, h2⟩ := hyM.1 (y - ℓ) (by linarith)
    have := hGwf.not_lt_min hGne ⟨hq, by linarith⟩
    exact this (by exact_mod_cast (show (q : ℝ) < hGwf.min hGne by linarith))
  exact hmem.2 (key hmem.1 hmin)

/-- Every t ≥ 0 has a largest fusible number ≤ t. -/
theorem exists_pred {t : ℚ} (ht : 0 ≤ t) :
    ∃ p, IsFusible p ∧ p ≤ t ∧ ∀ w, IsFusible w → w ≤ t → w ≤ p := by
  by_contra hno
  push Not at hno
  set S : Set ℝ := {r | ∃ q : ℚ, IsFusible q ∧ q ≤ t ∧ (q : ℝ) = r} with hS
  have hSne : S.Nonempty := ⟨0, 0, IsFusible.zero, ht, by simp⟩
  have hSbdd : BddAbove S := ⟨t, by rintro _ ⟨q, -, hq, rfl⟩; exact_mod_cast hq⟩
  set L := sSup S with hL
  have hLL : LeftLim L := by
    intro ε hε
    obtain ⟨_, ⟨q, hq, hqt, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne (show L - ε < L by linarith)
    obtain ⟨w, hw, hwt, hqw⟩ := hno q hq hqt
    have : (w : ℝ) ≤ L := le_csSup hSbdd ⟨w, hw, hwt, rfl⟩
    have : (q : ℝ) < w := by exact_mod_cast hqw
    exact ⟨q, hq, hlt, by linarith⟩
  obtain ⟨q0, hq0, e0⟩ := closed hLL
  have hq0t : q0 ≤ t := by
    have : L ≤ t := csSup_le hSne (by rintro _ ⟨q, -, hq, rfl⟩; exact_mod_cast hq)
    exact_mod_cast (show (q0 : ℝ) ≤ t by linarith)
  obtain ⟨w, hw, hwt, hlt⟩ := hno q0 hq0 hq0t
  have : (w : ℝ) ≤ L := le_csSup hSbdd ⟨w, hw, hwt, rfl⟩
  have : (q0 : ℝ) < w := by exact_mod_cast hlt
  linarith

end FusibleNumber
