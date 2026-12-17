module
public import Spectrum.Interface
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Ordinal.Principal

@[expose] public section
namespace Spectrum
open Filter Topology Set Ordinal

private def U (k : ℕ) (x : ℝ) := ∃ q : ℚ, Fractions k q ∧ (q : ℝ) = x

private theorem extendU {k : ℕ} {x : ℝ} (n : ℕ) (h : U k x) :
    U (k+1) (x + 1 / n) := by
  obtain ⟨q, ⟨l, hl, he⟩, rfl⟩ := h
  exact ⟨1 / n + q, ⟨n::l, by simpa using hl, by simpa using he⟩, by push_cast; ring⟩

private theorem splitU {k : ℕ} {x : ℝ} (h : U (k+1) x) :
    ∃ n : ℕ, U k (x - 1 / n) := by
  obtain ⟨q, ⟨l, hl, he⟩, rfl⟩ := h
  subst q
  cases l with
  | nil => exact ⟨0, 0, ⟨[], by simp⟩, by simp⟩
  | cons n l =>
    refine ⟨n, _, ⟨l, by simpa using hl, rfl⟩, ?_⟩
    simp

private theorem gapU (k : ℕ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, U k y → x ≤ y ∧ U k x ∧
      (x ≠ y → 0 < k ∧ U (k-1) x) := by
  induction k generalizing x with
  | zero =>
    by_cases hx : x = 0
    · subst x
      filter_upwards with y hy
      have hy' : y = 0 := by
        obtain ⟨q, ⟨l, hl, he⟩, rfl⟩ := hy
        simp at hl
        simp [← he, hl]
      subst y
      exact ⟨le_rfl, hy, by simp⟩
    · filter_upwards [eventually_ne_nhds hx] with y hy h
      obtain ⟨q, ⟨l, hl, he⟩, rfl⟩ := h
      simp at hl
      exact (hy (by simp [← he, hl])).elim
  | succ k ih =>
    have ht : Tendsto (fun p : ℝ × ℕ => p.1 - 1 / (p.2 : ℝ))
        (𝓝 x ×ˢ atTop) (𝓝 x) := by
      simpa using (tendsto_fst (f := 𝓝 x) (g := atTop (α := ℕ))).sub
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_snd)
    obtain ⟨V, hv, N, hn, hs⟩ := mem_prod_iff.mp (ht.eventually (ih x))
    obtain ⟨m, hm⟩ := mem_atTop_sets.mp hn
    have small : ∀ᶠ y in 𝓝 x, ∀ n ∈ Iio m, U k (y - 1 / n) →
        x - 1 / n ≤ y - 1 / n ∧ U k (x - 1 / n) ∧
          (x - 1 / n ≠ y - 1 / n → 0 < k ∧ U (k-1) (x - 1 / n)) := by
      apply (eventually_all_finite (finite_Iio m)).mpr
      intro n _
      exact (tendsto_id.sub_const _).eventually (ih _)
    filter_upwards [hv, small] with y hy hy' hu
    obtain ⟨n, hn'⟩ := splitU hu
    rcases lt_or_ge n m with hn | hn
    · obtain ⟨le, u, d⟩ := hy' n hn hn'
      refine ⟨by linarith, by simpa using extendU n u, fun hne => ⟨by omega, ?_⟩⟩
      obtain ⟨hk, h'⟩ := d (by simpa using hne)
      simpa [Nat.sub_add_cancel hk] using extendU n h'
    · obtain ⟨le, u, _⟩ := hs (a := (y,n)) ⟨hy, hm n hn⟩ hn'
      exact ⟨le.trans (sub_le_self _ (by positivity)), by simpa using extendU 0 u,
        fun _ => ⟨by omega, u⟩⟩

private theorem gap (h : Budget) (hp : ∀ x ∈ values, 0 < x) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ values → x ≤ y ∧ ∃ q : ℚ, (q : ℝ) = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · filter_upwards [gt_mem_nhds hx] with y hy hv
    exact (not_lt.mpr (hp y hv).le hy).elim
  · exact Eventually.of_forall fun y hy => ⟨(hp y hy).le, 0, by simp⟩
  · obtain ⟨k, hk⟩ := h _ (half_pos hx)
    filter_upwards [lt_mem_nhds (half_lt_self hx), gapU k x] with y hy hg hv
    obtain ⟨le, ⟨q, _, eq⟩, _⟩ := hg (hk y hv (le_of_lt hy))
    exact ⟨le, q, eq⟩

theorem rationalClosure (h : Budget) (hp : ∀ x ∈ values, 0 < x) :
    closure values ⊆ range (fun q : ℚ => (q : ℝ)) := by
  intro x hx
  obtain ⟨y, hy, hg⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (gap h hp x)).exists
  exact (hg hy).2

theorem noInterval (h : Budget) (hp : ∀ x ∈ values, 0 < x) (a b : ℝ) (hab : a < b) :
    ¬ Ioo a b ⊆ closure values := by
  intro hs
  obtain ⟨x, hx, hax, hxb⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq⟩ := rationalClosure h hp (hs (show x ∈ Ioo a b from ⟨hax,hxb⟩))
  exact hx.ne_rat q hq.symm

theorem wellOrder (h : Budget) (hp : ∀ x ∈ values, 0 < x) :
    IsWellOrder values (· > ·) := by
  refine { wf := wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩ }
  rintro ⟨f,hf⟩
  let g : ℕ → ℝ := fun i => (f i).val
  have hg : StrictMono g := strictMono_nat_of_lt_succ hf
  obtain ⟨k,hk⟩ := h _ (hp _ (f 0).property)
  have b : BddAbove (range g) := by
    refine ⟨k, ?_⟩
    rintro _ ⟨i,rfl⟩
    have ub : ∀ j x, U j x → x ≤ j := by
      intro j
      induction j with
      | zero =>
        rintro _ ⟨q, ⟨l,hl,he⟩, rfl⟩
        simp at hl
        simp [← he, hl]
      | succ j ih =>
        intro x hu
        obtain ⟨n, hn⟩ := splitU hu
        have h1 : (1:ℝ) / n ≤ 1 := by
          cases n with
          | zero => simp
          | succ n => exact div_le_self (by norm_num) (by simp)
        push_cast
        linarith [ih _ hn]
    exact ub k _ (hk _ (f i).property (hg.monotone (Nat.zero_le i)))
  obtain ⟨i,hi⟩ := ((tendsto_atTop_ciSup hg.monotone b).eventually (gap h hp _)).exists
  exact (hg (Nat.lt_succ_self i)).not_ge ((le_ciSup b (i+1)).trans (hi (f i).property).1)

theorem isolatedLimit (h : Budget) (hp : ∀ x ∈ values, 0 < x) (hr : ∀ k, Rich k values) :
    ∃ x ∈ limits, ¬ AccPt x (Filter.principal limits) := by
  obtain ⟨f,b,_,hf,ht,x,hx,hpos⟩ := hr 1
  have hb : b*x ∈ limits := by
    apply accPt_iff_nhds.mpr
    intro V hv
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((ht.mul_const x).eventually hv)
    by_cases he : f n * x = b*x
    · exact ⟨_, ⟨hn (n+1) (by omega), hx _⟩,
        (lt_of_lt_of_eq (mul_lt_mul_of_pos_right (hf (Nat.lt_succ_self n)) hpos) he).ne⟩
    · exact ⟨_, ⟨hn n le_rfl, hx _⟩, he⟩
  have gl (z : ℝ) : ∀ᶠ y in 𝓝 z, y ∈ limits → z ≤ y := by
    filter_upwards [(gap h hp z).eventually_nhds] with y hy hyl
    by_contra! hlt
    obtain ⟨w, ⟨hwg,hw⟩, hwv⟩ := ((hy.and (gt_mem_nhds hlt)).and_frequently
      (mem_closure_iff_frequently.mp (mem_closure_iff_clusterPt.mpr (AccPt.clusterPt hyl)))).exists
    exact (not_lt_of_ge (hwg hwv).1 hw)
  let S := limits ∩ Iio (b*x+1)
  have hs : S.Nonempty := ⟨_, hb, show b*x < b*x+1 by linarith⟩
  have bs : BddAbove S := ⟨b*x+1, fun _ hy => le_of_lt hy.2⟩
  obtain ⟨z,hz,hg⟩ := ((mem_closure_iff_frequently.mp (csSup_mem_closure hs bs)).and_eventually
    (gl _)).exists
  have he := le_antisymm (le_csSup bs hz) (hg hz.1)
  have hm : sSup S ∈ S := he ▸ hz
  refine ⟨_, hm.1, ?_⟩
  intro ha
  have lt : sSup S < b*x+1 := by
    exact hm.2
  obtain ⟨y,⟨hy,hyl⟩,hne⟩ := accPt_iff_nhds.mp ha _ ((gl _).and (gt_mem_nhds lt))
  exact hne (le_antisymm (le_csSup bs ⟨hyl, hy.2⟩) (hy.1 hyl))

private theorem noEmbed (k : ℕ) {α : Type} (r : α → α → Prop) [IsWellOrder α r]
    (large : ω ^ (k+1) ≤ type r) (f : α → ℝ) (dec : ∀ a b, r a b → f b < f a)
    (mem : ∀ a, U k (f a)) (M : ℝ) (low : ∀ a, M ≤ f a) : False := by
  induction k using Nat.strong_induction_on generalizing α with
  | ind k ih =>
    let β := (ω ^ (k : ℕ) : Ordinal.{0}).ToType
    have hh : type (Prod.Lex (α := β) (β := ℕ) (· < ·) (· < ·)) ≤ type r := by
      rw [type_prod_lex, type_nat_lt, type_toType, ← pow_succ']
      exact large
    obtain ⟨e⟩ := type_le_iff'.mp hh
    let g (a : β) (i : ℕ) := f (e (a,i))
    have dg (a : β) : StrictAnti (g a) :=
      fun i j hij => dec _ _ (e.map_rel_iff.mpr (.right a hij))
    have bg (a : β) : BddBelow (range (g a)) := ⟨M, forall_mem_range.mpr fun _ => low _⟩
    let t (a : β) := ⨅ i, g a i
    have lt (a : β) (i : ℕ) : t a < g a i :=
      (ciInf_le (bg a) (i+1)).trans_lt (dg a (Nat.lt_succ_self i))
    have mt (a : β) : 0 < k ∧ U (k-1) (t a) := by
      obtain ⟨i, hi⟩ := ((tendsto_atTop_ciInf (dg a).antitone (bg a)).eventually
        (gapU k (t a))).exists
      exact (hi (mem _)).2.2 (lt a i).ne
    have hb : type (α := β) (· < ·) = ω ^ k := type_toType _
    have hne : Nonempty β := by
      by_contra! hem
      rw [type_eq_zero_iff_isEmpty.mpr hem] at hb
      exact (pow_ne_zero k omega0_pos.ne') hb.symm
    have hk := (mt (Classical.choice hne)).1
    refine ih (k-1) (by omega) (α := β) (· < ·) (by rw [hb, Nat.sub_add_cancel hk])
      t ?_ (fun a => (mt a).2) (fun a => le_ciInf fun i => low _)
    intro a b hab
    apply (lt b 0).trans_le
    exact le_ciInf fun i => (dec _ _ (e.map_rel_iff.mpr (.left i 0 hab))).le

set_option linter.concreteInstances false in
theorem upper (h : Budget) (hp : ∀ x ∈ values, 0 < x) [IsWellOrder values (· > ·)] :
    Ordinal.type (α := values) (· > ·) ≤ ω ^ ω := by
  by_contra! hlt
  rw [← type_toType (ω ^ ω)] at hlt
  obtain ⟨e⟩ := type_lt_iff.mp hlt
  obtain ⟨k,hk⟩ := h _ (hp _ e.top.property)
  refine noEmbed k (α := (ω ^ ω : Ordinal.{0}).ToType) (· < ·) ?_
    (fun i => (e i).val) (fun _ _ h => e.toRelEmbedding.map_rel_iff.mpr h)
    (fun i => hk _ (e i).property (le_of_lt (e.lt_top i))) e.top.val
    (fun i => le_of_lt (e.lt_top i))
  rw [type_toType]
  exact (Ordinal.le_iSup (fun n : ℕ => (ω : Ordinal.{0}) ^ n) (k+1)).trans_eq
    (iSup_pow_natCast omega0_pos)

end Spectrum
