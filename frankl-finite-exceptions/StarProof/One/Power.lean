module

public import StarProof.LastStretch.Linear
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! The shadow bound in power form: if a family of `d`-sets has density `x` and all `e`-subsets of its
members lie in `H`, then `H` has density at least `x ^ α` whenever `(1 - d/n) ^ α ≤ 1 - e/n`, `0 < α ≤ 1`.
Direct induction on `n`. Cf. Chang, Liu and Liu, arXiv:2607.21589v2, Section 2. -/
open Finset
namespace One
open StarProofLastStretch

/-- four points of a concave power -/
theorem four {α a b c : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    (b+c)^α + a^α ≤ (a+c)^α + b^α := by
  have hg := (Real.concaveOn_rpow h0 h1).2
  rcases (add_nonneg (sub_nonneg.mpr hab) hc).eq_or_lt with h | h
  · have h2 : c = 0 := by linarith
    have h3 : a = b := by linarith
    rw [h2, h3]
  set L := b - a + c
  have e1 := hg (x := a) (y := b+c) (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (by linarith))
    (a := (b-a)/L) (b := c/L) (div_nonneg (by linarith) h.le) (div_nonneg hc h.le)
    (by rw [← add_div]; exact div_self h.ne')
  have e2 := hg (x := a) (y := b+c) (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (by linarith))
    (a := c/L) (b := (b-a)/L) (div_nonneg hc h.le) (div_nonneg (by linarith) h.le)
    (by rw [← add_div, add_comm]; exact div_self h.ne')
  simp only [smul_eq_mul] at e1 e2
  have f1 : (b-a)/L * a + c/L * (b+c) = a + c := by simp only [L] at h ⊢; field_simp; ring
  have f2 : c/L * a + (b-a)/L * (b+c) = b := by simp only [L] at h ⊢; field_simp; ring
  rw [f1] at e1; rw [f2] at e2
  have f3 : (b-a)/L + c/L = 1 := by rw [← add_div]; exact div_self h.ne'
  have : ((b-a)/L + c/L) * a^α + ((b-a)/L + c/L) * (b+c)^α ≤ (a+c)^α + b^α := by linarith
  rw [f3] at this; linarith

/-- the two-point inequality -/
theorem mix {α p q x y : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p^α ≤ q)
    (hx : 0 ≤ x) (hxy : x ≤ y) : ((1-p)*x + p*y)^α ≤ (1-q)*x^α + q*y^α := by
  have h := four (a := p*x) (b := p*y) (c := (1-p)*x) h0 h1 (by positivity) (by gcongr)
    (mul_nonneg (by linarith) hx)
  rw [show p*y+(1-p)*x = (1-p)*x+p*y by ring, show p*x+(1-p)*x = x by ring,
    Real.mul_rpow hp0 hx, Real.mul_rpow hp0 (hx.trans hxy)] at h
  have h2 := Real.rpow_le_rpow hx hxy h0
  nlinarith

open Classical in
/-- indicator -/
noncomputable def ch (D : Finset ℕ → Prop) (A : Finset ℕ) : ℝ := if D A then 1 else 0

variable {D H : Finset ℕ → Prop} {V : Finset ℕ} {d e : ℕ} {α : ℝ}

theorem ch_of {A : Finset ℕ} (h : D A) : ch D A = 1 := by simp [ch, h]
theorem ch_not {A : Finset ℕ} (h : ¬ D A) : ch D A = 0 := by simp [ch, h]
theorem ch_nonneg (A : Finset ℕ) : 0 ≤ ch D A := by unfold ch; split_ifs <;> norm_num
theorem ch_le (A : Finset ℕ) : ch D A ≤ 1 := by unfold ch; split_ifs <;> norm_num
theorem avg_ch_nonneg : 0 ≤ avg V d (ch D) := avg_nonneg fun A _ _ => ch_nonneg A
theorem avg_ch_le (h : d ≤ V.card) : avg V d (ch D) ≤ 1 := avg_le h fun A _ _ => ch_le A

/-- all `e`-subsets of members of `D` lie in `H` -/
def Sh (V : Finset ℕ) (d e : ℕ) (D H : Finset ℕ → Prop) : Prop :=
  ∀ A ⊆ V, A.card = d → D A → ∀ B ⊆ A, B.card = e → H B

theorem Sh.avoid {v : ℕ} (h : Sh V d e D H) : Sh (V.erase v) d e D H :=
  fun A hA => h A (hA.trans (erase_subset _ _))

theorem Sh.link {v : ℕ} (hv : v ∈ V) (h : Sh V (d+1) (e+1) D H) :
    Sh (V.erase v) d e (fun A => D (insert v A)) (fun A => H (insert v A)) := by
  intro A hA hc hD B hB hBc
  have hvA : v ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
  refine h _ (insert_subset hv (hA.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hvA, hc]) hD _
    (insert_subset_insert _ hB) (by rw [card_insert_of_notMem fun h => hvA (hB h), hBc])

theorem Sh.full (h : Sh V d e D H) (hed : e ≤ d) (hd : d ≤ V.card) (hh : e = 0 ∨ d = V.card)
    (hx : 0 < avg V d (ch D)) : avg V e (ch H) = 1 := by
  obtain ⟨A, hA, hc, hDA⟩ : ∃ A ⊆ V, A.card = d ∧ D A := by
    by_contra hn
    push Not at hn
    rw [avg_congr (g := fun _ => 0) fun A hA hc => ch_not (hn A hA hc), avg_const hd] at hx
    exact lt_irrefl _ hx
  rw [avg_congr (g := fun _ => 1), avg_const (hed.trans hd)]
  intro B hB hBc
  refine ch_of (h A hA hc hDA B ?_ hBc)
  rcases hh with h0 | h0
  · rw [card_eq_zero.mp (hBc.trans h0)]; exact empty_subset _
  · rw [eq_of_subset_of_card_le hA (by omega)]; exact hB

/-- a point whose degree is at most the average -/
theorem exists_low (hd : d + 1 ≤ V.card) (f : Finset ℕ → ℝ) :
    ∃ v ∈ V, avg (V.erase v) d (fun A => f (insert v A)) ≤ avg V (d+1) f := by
  have h := sum_deg hd f
  by_contra hn
  push Not at hn
  have hV : V.Nonempty := card_pos.mp (by omega)
  have := sum_lt_sum_of_nonempty hV hn
  rw [sum_const, nsmul_eq_mul] at this
  unfold deg at h
  simp only [Nat.add_sub_cancel] at h
  linarith

theorem ratio_avoid {n d e : ℝ} (hn : 1 < n) (hd : d ≤ n - 1) (h0 : 0 ≤ α) (h1 : α ≤ 1) (hd0 : 0 ≤ d)
    (h : (1 - d/n)^α ≤ 1 - e/n) : (1 - d/(n-1))^α ≤ 1 - e/(n-1) := by
  have hg' := (Real.concaveOn_rpow h0 h1).2
  have hg := hg' (x := 1 - d/(n-1)) (y := 1)
    (Set.mem_Ici.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; exact hd)) (Set.mem_Ici.mpr zero_le_one)
    (a := (n-1)/n) (b := 1/n) (div_nonneg (by linarith) (by linarith)) (by positivity)
    (by rw [← add_div]; rw [div_eq_one_iff_eq (by linarith)]; ring)
  simp only [smul_eq_mul, Real.one_rpow] at hg
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have e1 : (n-1)/n * (1 - d/(n-1)) + 1/n * 1 = 1 - d/n := by field_simp; ring
  rw [e1] at hg
  have h2 := hg.trans h
  have e2 : (1 : ℝ) - e/n = (n-1)/n * (1 - e/(n-1)) + 1/n*1 := by field_simp; ring
  rw [e2] at h2
  exact le_of_mul_le_mul_left (by linarith) (div_pos (by linarith : 0 < n-1) (by linarith))

theorem ratio_link {n d e : ℝ} (hn : 1 < n) (hd : d ≤ n) (h1 : α ≤ 1)
    (h : (1 - d/n)^α ≤ 1 - e/n) :
    (1 - (d-1)/(n-1))^α ≤ (n/(n-1))^α * (1 - e/n) ∧ (n/(n-1))^α * (1 - e/n) ≤ 1 - (e-1)/(n-1) := by
  have hn1 : 0 < n - 1 := by linarith
  have hc : 1 ≤ n/(n-1) := by rw [le_div_iff₀ hn1]; linarith
  have hp : 0 ≤ 1 - d/n := by rw [sub_nonneg, div_le_one (by linarith)]; exact hd
  have e1 : ∀ x : ℝ, 1 - (x-1)/(n-1) = n/(n-1) * (1 - x/n) := fun x => by
    have : n ≠ 0 := by linarith
    field_simp; ring
  rw [e1, e1, Real.mul_rpow (by linarith) hp]
  have h3 := (Real.rpow_nonneg hp α).trans h
  refine ⟨by gcongr, ?_⟩
  gcongr
  calc _ ≤ (n/(n-1))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hc h1
    _ = _ := Real.rpow_one _

/-- **shadow bound** -/
theorem power : ∀ (n : ℕ) (V : Finset ℕ), V.card = n → ∀ (d e : ℕ) (D H : Finset ℕ → Prop) (α : ℝ),
    0 < α → α ≤ 1 → e ≤ d → d ≤ n → (1 - (d:ℝ)/n)^α ≤ 1 - (e:ℝ)/n → Sh V d e D H →
    avg V d (ch D) ^ α ≤ avg V e (ch H) := by
  intro n
  induction n with
  | zero =>
    intro V hV d e D H α h0 h1 hed hd _ h
    rcases (avg_ch_nonneg (V := V) (d := d) (D := D)).eq_or_lt with hx | hx
    · rw [← hx, Real.zero_rpow h0.ne']; exact avg_ch_nonneg
    · rw [h.full hed (by omega) (by omega) hx]
      exact Real.rpow_le_one hx.le (avg_ch_le (by omega)) h0.le
  | succ n ih =>
    intro V hV d e D H α h0 h1 hed hd hpq h
    rcases (avg_ch_nonneg (V := V) (d := d) (D := D)).eq_or_lt with hx | hx
    · rw [← hx, Real.zero_rpow h0.ne']; exact avg_ch_nonneg
    by_cases hb : e = 0 ∨ d = V.card
    · rw [h.full hed (by omega) hb hx]
      exact Real.rpow_le_one hx.le (avg_ch_le (by omega)) h0.le
    push Not at hb
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e-1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d-1, by omega⟩
    obtain ⟨v, hv, hlow⟩ := exists_low (V := V) (d := d) (by omega) (ch D)
    have hc : (V.erase v).card = n := by rw [card_erase_of_mem hv]; omega
    have hn : (1:ℝ) < (n+1 : ℕ) := by exact_mod_cast (by omega : 1 < n+1)
    have hnn : ((n+1:ℕ):ℝ) - 1 = n := by push_cast; ring
    have hdn : ((d+1:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : d+1 ≤ n)
    have hdd : ((d+1:ℕ):ℝ) - 1 = d := by push_cast; ring
    have hee : ((e+1:ℕ):ℝ) - 1 = e := by push_cast; ring
    have r0 := ratio_avoid hn (by rw [hnn]; exact hdn) h0.le h1 (Nat.cast_nonneg _) hpq
    have r1 := (ratio_link hn (by linarith) h1 hpq)
    have r1 := r1.1.trans r1.2
    rw [hnn] at r0; rw [hnn, hdd, hee] at r1
    have i0 := ih _ hc (d+1) (e+1) D H α h0 h1 hed (by omega) r0 h.avoid
    have i1 := ih _ hc d e _ _ α h0 h1 (by omega) (by omega) r1 (h.link hv)
    have s1 := avg_split hv (by omega) (ch D) (a := d)
    have s2 := avg_split hv (by omega) (ch H) (a := e)
    set x := avg (V.erase v) d (fun A => ch D (insert v A)) with hxd
    set y := avg (V.erase v) (d+1) (ch D)
    have hx0 : 0 ≤ x := avg_nonneg fun A _ _ => ch_nonneg _
    rw [hV] at s1 s2
    have hq1 : (((e+1:ℕ):ℝ))/((n+1:ℕ):ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact_mod_cast (by omega : e+1 ≤ n+1)
    have hq0 : 0 ≤ (((e+1:ℕ):ℝ))/((n+1:ℕ):ℝ) := by positivity
    have hp1 : (((d+1:ℕ):ℝ))/((n+1:ℕ):ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; exact_mod_cast (by omega : d+1 < n+1)
    have hp0 : 0 ≤ (((d+1:ℕ):ℝ))/((n+1:ℕ):ℝ) := by positivity
    have e1 : ((d:ℝ)+1) = ((d+1:ℕ):ℝ) := by push_cast; ring
    have e2 : ((e:ℝ)+1) = ((e+1:ℕ):ℝ) := by push_cast; ring
    rw [e1] at s1; rw [e2] at s2
    have hxy : x ≤ y := by
      rw [s1] at hlow
      have : (1 - (((d+1:ℕ):ℝ))/((n+1:ℕ):ℝ)) * x ≤ (1 - (((d+1:ℕ):ℝ))/((n+1:ℕ):ℝ)) * y := by linarith
      exact le_of_mul_le_mul_left this (by linarith)
    have hm := mix h0.le h1 (by linarith) (by linarith) hpq hx0 hxy
    rw [s1, s2]
    have k1 : ((d+1:ℕ):ℝ)/((n+1:ℕ):ℝ)*x + (1-((d+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*y =
      (1-(1-((d+1:ℕ):ℝ)/((n+1:ℕ):ℝ)))*x + (1-((d+1:ℕ):ℝ)/((n+1:ℕ):ℝ))*y := by ring
    rw [k1]
    refine hm.trans ?_
    have j0 := mul_le_mul_of_nonneg_left i0 (sub_nonneg.mpr hq1)
    have j1 := mul_le_mul_of_nonneg_left i1 hq0
    change _ * x^α ≤ _ * avg (V.erase v) e (fun A => ch H (insert v A)) at j1
    linarith

/-- **equality**: density `1 - d/n` and shadow density at most `1 - e/n`, `1 ≤ e < d < n`, force a star. -/
theorem star_of_eq (he : 1 ≤ e) (hed : e < d) (hd : d < V.card) (h : Sh V d e D H)
    (hD : avg V d (ch D) = 1 - (d:ℝ)/V.card) (hH : avg V e (ch H) ≤ 1 - (e:ℝ)/V.card) :
    ∃ v ∈ V, ∀ A ⊆ V, A.card = d → (D A ↔ v ∉ A) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e-1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d-1, by omega⟩
  obtain ⟨v, hv, hlow⟩ := exists_low (V := V) (d := d) (by omega) (ch D)
  obtain ⟨n, hn⟩ : ∃ n, V.card = n + 1 := ⟨V.card - 1, by omega⟩
  have hc : (V.erase v).card = n := by rw [card_erase_of_mem hv]; omega
  have s1 := avg_split hv (by omega) (ch D) (a := d)
  have s2 := avg_split hv (by omega) (ch H) (a := e)
  have e1 : ((d:ℝ)+1) = ((d+1:ℕ):ℝ) := by push_cast; ring
  have e2 : ((e:ℝ)+1) = ((e+1:ℕ):ℝ) := by push_cast; ring
  rw [e1] at s1; rw [e2] at s2
  rw [hn] at s1 s2 hD hH
  set x := avg (V.erase v) d (fun A => ch D (insert v A)) with hxd
  set y := avg (V.erase v) (d+1) (ch D) with hyd
  have hx0 : 0 ≤ x := avg_nonneg fun A _ _ => ch_nonneg _
  have hN : (0:ℝ) < (n+1:ℕ) := by positivity
  set p : ℝ := 1 - ((d+1:ℕ):ℝ)/((n+1:ℕ):ℝ) with hp
  set q : ℝ := 1 - ((e+1:ℕ):ℝ)/((n+1:ℕ):ℝ) with hq
  have hp0 : 0 < p := by
    rw [hp, sub_pos, div_lt_one hN]; exact_mod_cast (by omega : d+1 < n+1)
  have hpq : p < q := by
    rw [hp, hq]; gcongr
  have hq1 : q < 1 := by rw [hq]; linarith [show 0 < ((e+1:ℕ):ℝ)/((n+1:ℕ):ℝ) by positivity]
  have s1' : (1-p)*x + p*y = p := by linear_combination s1.symm.trans hD + hp * x
  have hxy : x ≤ y := by
    rw [hD] at hlow
    by_contra hh; push Not at hh
    nlinarith
  have hy1 : y ≤ 1 := avg_ch_le (by omega)
  rcases hx0.eq_or_lt with hx | hx
  · -- `x = 0`, so `y = 1`
    have hy : y = 1 := by
      rw [← hx] at s1'
      have : p * (y - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    refine ⟨v, hv, fun A hA hAc => ⟨fun hDA hvA => ?_, fun hvA => ?_⟩⟩
    · have h1 : ∀ B ∈ (V.erase v).powersetCard d, 0 ≤ (fun A => ch D (insert v A)) B := fun B _ => ch_nonneg _
      have h2 : ∑ B ∈ (V.erase v).powersetCard d, (fun A => ch D (insert v A)) B = 0 := by
        have := hxd.symm.trans hx.symm
        unfold avg at this
        exact (div_eq_zero_iff.mp this).resolve_right (choose_pos' (by omega)).ne'
      have h3 := (sum_eq_zero_iff_of_nonneg h1).mp h2 (A.erase v)
        (mem_powersetCard.mpr ⟨erase_subset_erase _ hA, by rw [card_erase_of_mem hvA]; omega⟩)
      simp only [insert_erase hvA, ch_of hDA] at h3
      exact one_ne_zero h3
    · by_contra hDA
      have h1 : ∀ B ∈ (V.erase v).powersetCard (d+1), 0 ≤ (fun A => 1 - ch D A) B := fun B _ => by
        have := ch_le (D := D) B; simp only; linarith
      have h2 : ∑ B ∈ (V.erase v).powersetCard (d+1), (fun A => 1 - ch D A) B = 0 := by
        have : avg (V.erase v) (d+1) (fun A => 1 - ch D A) = 0 := by
          rw [avg_sub, avg_const (by omega), ← hyd, hy, sub_self]
        unfold avg at this
        exact (div_eq_zero_iff.mp this).resolve_right (choose_pos' (by omega)).ne'
      have h3 := (sum_eq_zero_iff_of_nonneg h1).mp h2 A
        (mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr ⟨fun e => hvA (e ▸ hz), hA hz⟩, hAc⟩)
      simp only [ch_not hDA] at h3
      norm_num at h3
  · -- strict improvement on the link
    exfalso
    have lp : Real.log p < 0 := Real.log_neg hp0 (hpq.trans hq1)
    have lq : Real.log q < 0 := Real.log_neg (hp0.trans hpq) hq1
    have lpq : Real.log p < Real.log q := Real.log_lt_log hp0 hpq
    set α := Real.log q / Real.log p with hα
    have a0 : 0 < α := div_pos_of_neg_of_neg lq lp
    have a1 : α < 1 := by rw [hα, div_lt_one_of_neg lp]; exact lpq
    have hpa : p^α = q := by
      rw [Real.rpow_def_of_pos hp0, hα, mul_div_cancel₀ _ lp.ne, Real.exp_log (hp0.trans hpq)]
    have hNn : (1:ℝ) < (n+1:ℕ) := by exact_mod_cast (by omega : 1 < n+1)
    have hnn : ((n+1:ℕ):ℝ) - 1 = n := by push_cast; ring
    have hn0 : (0:ℝ) < n := by linarith
    have hdn : ((d+1:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : d+1 ≤ n)
    have hdd : ((d+1:ℕ):ℝ) - 1 = d := by push_cast; ring
    have hee : ((e+1:ℕ):ℝ) - 1 = e := by push_cast; ring
    have r0 := ratio_avoid hNn (by rw [hnn]; exact hdn) a0.le a1.le (Nat.cast_nonneg _) hpa.le
    have r1 := (ratio_link hNn (by linarith) a1.le hpa.le)
    rw [hnn] at r0; rw [hnn, hdd, hee] at r1
    set p' : ℝ := 1 - (d:ℝ)/n with hp'
    set q' : ℝ := 1 - (e:ℝ)/n with hq'
    have hp'0 : 0 < p' := by rw [hp', sub_pos, div_lt_one hn0]; exact_mod_cast (by omega : d < n)
    have hp'1 : p' < 1 := by
      rw [hp', sub_lt_self_iff]; exact div_pos (by exact_mod_cast (by omega : 0 < d)) hn0
    have hlt : p'^α < q' := by
      refine r1.1.trans_lt ?_
      have e1 : q' = ((n+1:ℕ):ℝ)/n * q := by
        rw [hq', hq]; push_cast; field_simp; ring
      rw [e1]
      refine mul_lt_mul_of_pos_right ?_ (hp0.trans hpq)
      calc _ < (((n+1:ℕ):ℝ)/n)^(1:ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by rw [lt_div_iff₀ hn0]; linarith) a1
        _ = _ := Real.rpow_one _
    -- a smaller exponent
    obtain ⟨α', b0, b1, b2⟩ : ∃ α', 0 < α' ∧ α' < α ∧ p'^α' ≤ q' := by
      have hcont : Filter.Tendsto (fun s : ℝ => p'^s) (nhds α) (nhds (p'^α)) :=
        (Real.continuous_const_rpow hp'0.ne').continuousAt
      have h1 := hcont.eventually (gt_mem_nhds hlt)
      have h2 : ∀ᶠ s in nhdsWithin α (Set.Iio α), 0 < s ∧ s < α ∧ p'^s < q' := by
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds a0)]
          with s h1 h2 h3 using ⟨h3, h2, h1⟩
      obtain ⟨s, h3, h4, h5⟩ := h2.exists
      exact ⟨s, h3, h4, h5.le⟩
    have i0 := power n _ hc (d+1) (e+1) D H α a0 a1.le (by omega) (by omega) r0 h.avoid
    have i1 := power n _ hc d e _ _ α' b0 (by linarith) (by omega) (by omega) b2 (h.link hv)
    change x^α' ≤ avg (V.erase v) e (fun A => ch H (insert v A)) at i1
    have hx1 : x < 1 := by rw [hD] at hlow; linarith
    have hs : x^α < x^α' := Real.rpow_lt_rpow_of_exponent_gt hx hx1 b1
    have hm := mix a0.le a1.le hp0.le (by linarith) hpa.le hx.le hxy
    rw [s1', hpa] at hm
    have j0 := mul_le_mul_of_nonneg_left i0 (hp0.trans hpq).le
    have j1 := mul_lt_mul_of_pos_left (hs.trans_le i1) (sub_pos.mpr hq1)
    have s2' : avg V (e+1) (ch H) = (1-q) * avg (V.erase v) e (fun A => ch H (insert v A)) +
      q * avg (V.erase v) (e+1) (ch H) := by rw [s2, hq]; ring
    linarith

end One
