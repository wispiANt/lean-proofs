module
public import Fusible.FusBase
public import Fusible.EnxClosed
public import Fusible.EnxRun

@[expose] public section

namespace FusibleNumber

/-- (x, y) consecutive fusibles, q in the n-th interval; partner of q. -/
def InIv (x y q : ℚ) (n : ℕ) : Prop :=
  IsFusible x ∧ IsFusible y ∧ x < y ∧ (∀ z, IsFusible z → z ∉ Set.Ioo x y) ∧
  q ∈ Set.Ico (y + 1 - (y - x) / 2 ^ n) (y + 1 - (y - x) / 2 ^ (n + 1))

def partner (x y q : ℚ) (n : ℕ) : ℚ := 2 * q - 1 - x - (2 - 1 / 2 ^ n) * (y - x)

/-- the induction statement P(q) -/
def Good (q : ℚ) : Prop :=
  ∀ x y n, InIv x y q n → IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1

/-- the parent-height bound (4) at q -/
def Bound4 (q : ℚ) : Prop :=
  ∀ x y n, InIv x y q n → IsFusible (partner x y q n) →
    ∀ a b, IsFusible a → IsFusible b → |a - b| < 1 → (a + b + 1) / 2 = q →
      hmax a ≤ hmax (partner x y q n) ∧ hmax b ≤ hmax (partner x y q n)

/-- Inversion of a height-indexed tree at a nonzero point. -/
theorem fusH_inv {q : ℚ} {k : ℕ} (h : FusH q k) (hq : q ≠ 0) :
    ∃ a b i j, FusH a i ∧ FusH b j ∧ |a - b| < 1 ∧ q = (a + b + 1) / 2 ∧ k = max i j + 1 := by
  cases h with
  | zero => exact absurd rfl hq
  | fuse a b i j ha hb hab => exact ⟨a, b, i, j, ha, hb, hab, rfl, rfl⟩

/-- `c = x + (2 - 2^-n) m` and the lower endpoint `x + 1 - d` of the partner range are fusible,
where `m = y - x` and `d = m / 2^n`. -/
theorem iv_facts {x y q : ℚ} {n : ℕ} (hiv : InIv x y q n) :
    ∃ c d : ℚ, c = x + (2 - 1 / 2 ^ n) * (y - x) ∧ d = (y - x) / 2 ^ n ∧
      IsFusible c ∧ IsFusible (x + 1 - d) ∧ 0 < d ∧ d ≤ y - x ∧ y - x ≤ 1 / 2 ∧ 0 ≤ x ∧
      c = x + 2 * (y - x) - d ∧ (y - x) / 2 ^ (n + 1) = d / 2 ∧
      y + 1 - d ≤ q ∧ q < y + 1 - d / 2 := by
  obtain ⟨hx, hy, hxy, hgap, hq1, hq2⟩ := hiv
  have hm := succ_unique hx hy hxy (fun w hw h => hgap w hw h)
  have hm' : y - x = 1 / 2 ^ (hmax x + 1) := by rw [hm]; ring
  have hp1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hmpos : 0 < y - x := by linarith
  have e1 : (y - x) / 2 ^ (n + 1) = (y - x) / 2 ^ n / 2 := by rw [pow_succ]; field_simp
  refine ⟨_, _, rfl, rfl, ?_, ?_, by positivity, div_le_self hmpos.le hp1, ?_, hx.nonneg,
    by ring, e1, hq1, by rw [← e1]; exact hq2⟩
  · have e : x + (2 - 1 / 2 ^ n) * (y - x) = x + (2 - 2 / 2 ^ (n + 1)) / 2 ^ (hmax x + 1) := by
      rw [hm', pow_succ]; field_simp; ring
    rw [e]; exact (run_pt hx (n + 1)).1
  · have e : (y - x) / 2 ^ n = 1 / 2 ^ (hmax x + 1 + n) := by rw [hm', pow_add]; field_simp; ring
    rw [e]; exact window hx _
  · rw [hm', pow_succ]
    have : (1 : ℚ) ≤ 2 ^ (hmax x) := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem membership {q x y : ℚ} {n : ℕ} (hq : IsFusible q) (hiv : InIv x y q n)
    (ih : ∀ v, IsFusible v → v < q → Good v) : IsFusible (partner x y q n) := by
  obtain ⟨c, d, hcd, hdd, hc, hw, hd0, hdm, hm2, hx0, hc', e1, hq1, hq2⟩ := iv_facts hiv
  obtain ⟨hx, hy, hxy, hgap, -⟩ := hiv
  have ht : partner x y q n = 2 * q - 1 - c := by rw [partner, hcd]; ring
  rw [ht]
  by_contra hnt
  obtain ⟨r, hr, hrt, hmaxr⟩ := exists_pred (t := 2 * q - 1 - c) (by linarith)
  have hwr := hmaxr _ hw (by linarith)
  have hrt' : r < 2 * q - 1 - c := lt_of_le_of_ne hrt (fun h => hnt (h ▸ hr))
  have hrc : |c - r| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hv := IsFusible.fuse c r hc hr hrc
  have hivv : InIv x y ((c + r + 1) / 2) n :=
    ⟨hx, hy, hxy, hgap, by rw [Set.mem_Ico, e1, ← hdd]; constructor <;> linarith⟩
  have hvq : (c + r + 1) / 2 < q := by linarith
  have hpv : partner x y ((c + r + 1) / 2) n = r := by rw [partner, hcd]; ring
  obtain ⟨-, hhv⟩ := ih _ hv hvq x y n hivv
  rw [hpv] at hhv
  obtain ⟨hs, -⟩ := succ_eq hr
  have hpos : (0 : ℚ) < 1 / 2 ^ (hmax r + 1) := by positivity
  have hts : 2 * q - 1 - c < r + 1 / 2 ^ (hmax r + 1) := by
    by_contra hcon
    push Not at hcon
    have := hmaxr _ hs hcon
    linarith
  apply gap hv q hq
  refine ⟨hvq, ?_⟩
  rw [hhv]
  have e : (1 : ℚ) / 2 ^ (hmax r + 1 + 1) = 1 / 2 ^ (hmax r + 1) / 2 := by
    rw [pow_succ (2 : ℚ) (hmax r + 1)]; field_simp
  rw [e]; linarith

theorem good_of_bound {q : ℚ} (hq : IsFusible q) (ih : ∀ v, IsFusible v → v < q → Good v)
    (h4 : Bound4 q) : Good q := by
  intro x y n hiv
  have hr := membership hq hiv ih
  refine ⟨hr, ?_⟩
  obtain ⟨c, d, hcd, hdd, hc, hw, hd0, hdm, hm2, hx0, hc', e1, hq1, hq2⟩ := iv_facts hiv
  have hxy := hiv.2.2.1
  apply le_antisymm
  · obtain ⟨a, b, i, j, ha, hb, hab, hqab, hk⟩ :=
      fusH_inv (fusH_hmax hq) (ne_of_gt (by linarith))
    obtain ⟨h1, h2⟩ := h4 x y n hiv hr a b ha.isFusible hb.isFusible hab hqab.symm
    rw [hk]
    exact Nat.succ_le_succ (max_le ((le_hmax ha).trans h1) ((le_hmax hb).trans h2))
  · have ht : partner x y q n = 2 * q - 1 - c := by rw [partner, hcd]; ring
    rw [ht] at hr ⊢
    have hcr : |c - (2 * q - 1 - c)| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hF := FusH.fuse c _ _ _ (fusH_hmax hc) (fusH_hmax hr) hcr
    have e : (c + (2 * q - 1 - c) + 1) / 2 = q := by ring
    rw [e] at hF
    exact (Nat.succ_le_succ (le_max_right _ _)).trans (le_hmax hF)

theorem conj_of_bound4 (H : ∀ q, IsFusible q → (∀ v, IsFusible v → v < q → Good v) → Bound4 q)
    (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) → IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  intro m ℓ hq hmem
  have key : ∀ s : {z : ℚ // IsFusible z}, Good s.1 := fun s =>
    wellFounded_lt.induction s (fun s ih =>
      good_of_bound s.2 (fun v hv hlt => ih ⟨v, hv⟩ hlt)
        (H s.1 s.2 (fun v hv hlt => ih ⟨v, hv⟩ hlt)))
  exact (key ⟨q, hq⟩ x y n ⟨fus_x, fus_y, lt, nmem_Ioo, hmem⟩).1

end FusibleNumber
