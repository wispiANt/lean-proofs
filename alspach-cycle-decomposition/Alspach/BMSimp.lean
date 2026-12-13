module

public import Alspach.BMThm
public import Alspach.BMSimpLang

@[expose] public section

/-!
# Bryant-Maenhaut Theorems 4.1/4.2 (`h ≥ 2`) without the Simpson hypotheses

`BMThm.bm_thm_h2` assumes `BMDT.SimpsonLangford` and `BMDT.SimpsonHooked` (Simpson 1983 for all
defects). Its proof uses them only at defect 2 (Lemma 3.5, every order `x ≥ 1`), defect 3
(Lemma 3.6, `x ≥ 5`) and defect 5 (Lemma 3.7, `x ≥ 9`). Here:

* `lh_of_perfect`, `lh_of_hooked`: the bridge from `Langford.Perfect`/`Langford.Hooked`
  (a `Fills` partition of the position set) to BM's `IsLangford`/`IsHookedLangford`
  (`pos k := a (d + k)`; distinctness from `Fills.injOn`).
* `lh2`, `lh3`, `lh5`: the three defects, from `BMSimpLang` (defects 2, 3) and the Langford families
  `Langford.fam_P_5_*`, `Langford.fam_H_5_*` (defect 5).
* `bm_lemma_3_5'`, `bm_lemma_3_6'`, `bm_lemma_3_7'`, `lemma_4_3'`, `lemma_4_4'`, `lemma_4_5'`,
  `lemma_4_8'`, `bm_thm_h2'`: the BMLang / BM4 / BMThm proofs with the defect lemmas substituted
  (proof text otherwise unchanged). `bm_thm_h2'` keeps only `TorusHamNoncyclic`.
-/

namespace Alspach
namespace BMSimp

open Finset BMT BMDT BM4 BMThm

/-! ## Bridge -/

theorem ends_of_fills {d m : ℕ} {a : ℕ → ℕ} {P : Finset ℕ} (h : Langford.Fills d m a P) :
    (∀ k < m, a (d + k) ∈ P ∧ a (d + k) + d + k ∈ P) ∧
    (∀ k < m, ∀ l < m, a (d + k) = a (d + l) → k = l) ∧
    (∀ k < m, ∀ l < m, a (d + k) + d + k = a (d + l) + d + l → k = l) ∧
    (∀ k < m, ∀ l < m, a (d + k) ≠ a (d + l) + d + l) := by
  have hinj := h.injOn
  have mem : ∀ k < m, ∀ b : Bool,
      (d + k, b) ∈ (↑((Finset.Ico d (d + m)) ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)) :=
    fun k hk b => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩,
      Finset.mem_univ _⟩)
  refine ⟨fun k hk => ⟨(h.2 _).2 ⟨d + k, by omega, by omega, Or.inl rfl⟩,
    (h.2 _).2 ⟨d + k, by omega, by omega, Or.inr (by omega)⟩⟩, ?_, ?_, ?_⟩
  · intro k hk l hl e
    have := congrArg Prod.fst (hinj (mem k hk false) (mem l hl false)
      (by simp only [Langford.endPos]; simpa using e))
    simp only at this; omega
  · intro k hk l hl e
    have := congrArg Prod.fst (hinj (mem k hk true) (mem l hl true)
      (by simp only [Langford.endPos, if_true]; omega))
    simp only at this; omega
  · intro k hk l hl e
    have := congrArg Prod.snd (hinj (mem k hk false) (mem l hl true)
      (by simp only [Langford.endPos, if_true]; simp only [Bool.false_eq_true, if_false]; omega))
    simp at this

theorem lh_of_perfect {d m : ℕ} (h : Langford.Perfect d m) : ∃ pos, IsLangford m d pos := by
  obtain ⟨a, f⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := ends_of_fills f
  refine ⟨fun k => a (d + k), fun k hk => ?_, h1, h2, h3⟩
  have := h0 k hk
  simp only [Finset.mem_Icc] at this
  show 1 ≤ a (d + k) ∧ a (d + k) + d + k ≤ 2 * m
  omega

theorem lh_of_hooked {d m : ℕ} (h : Langford.Hooked d m) : ∃ pos, IsHookedLangford m d pos := by
  obtain ⟨a, f⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := ends_of_fills f
  refine ⟨fun k => a (d + k), fun k hk => ?_, h1, h2, h3⟩
  have := h0 k hk
  simp only [Finset.mem_erase, Finset.mem_Icc] at this
  show 1 ≤ a (d + k) ∧ a (d + k) + d + k ≤ 2 * m + 1 ∧ a (d + k) ≠ 2 * m ∧
    a (d + k) + d + k ≠ 2 * m
  omega

/-! ## Defects 2, 3, 5 -/

/-- Defect 2 (Lemma 3.5): every order `x ≥ 1`. -/
theorem lh2 {x : ℕ} (hx : 1 ≤ x) :
    (∃ pos, IsLangford x 2 pos) ∨ (∃ pos, IsHookedLangford x 2 pos) := by
  rcases (show x % 4 = 0 ∨ x % 4 = 3 ∨ x % 4 = 1 ∨ x % 4 = 2 by omega) with h | h | h | h
  · exact Or.inl (lh_of_perfect (Langford.fam2_P_2_0 x (by omega) h))
  · exact Or.inl (lh_of_perfect (Langford.fam2_P_2_3 x (by omega) h))
  · exact Or.inr (lh_of_hooked (Langford.fam2_H_2_1 x (by omega) h))
  · exact Or.inr (lh_of_hooked (Langford.fam2_H_2_2 x (by omega) h))

/-- Defect 3 (Lemma 3.6): every order `x ≥ 5`. -/
theorem lh3 {x : ℕ} (hx : 5 ≤ x) :
    (∃ pos, IsLangford x 3 pos) ∨ (∃ pos, IsHookedLangford x 3 pos) := by
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with h | h | h | h
  · exact Or.inl (lh_of_perfect (Langford.fam2_P_3_0 x hx h))
  · exact Or.inl (lh_of_perfect (Langford.fam2_P_3_1 x hx h))
  · exact Or.inr (lh_of_hooked (Langford.fam2_H_3_2 x hx h))
  · exact Or.inr (lh_of_hooked (Langford.fam2_H_3_3 x hx h))

/-- Defect 5 (Lemma 3.7): every order `x ≥ 9` (Langford families). -/
theorem lh5 {x : ℕ} (hx : 9 ≤ x) :
    (∃ pos, IsLangford x 5 pos) ∨ (∃ pos, IsHookedLangford x 5 pos) := by
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with h | h | h | h
  · exact Or.inl (lh_of_perfect (Langford.fam_P_5_0 x hx h))
  · exact Or.inl (lh_of_perfect (Langford.fam_P_5_1 x hx h))
  · exact Or.inr (lh_of_hooked (Langford.fam_H_5_2 x hx h))
  · exact Or.inr (lh_of_hooked (Langford.fam_H_5_3 x hx h))

section
variable {n : ℕ} [NeZero n]

/-! ## Lemmas 3.5-3.7 (BMLang, with `lh2`, `lh3`, `lh5`) -/

theorem bm_lemma_3_5' {x : ℕ} (hn : 6 * x + 4 < n) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 1 (3 * x + 2))) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact bm35_zero (by omega)
  rcases lh2 (x := x) hx with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 1) (t := 3 * x + 2) (dtp_langford (by norm_num) hx hp) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (gcd_eq_one_of (Nat.gcd_one_left _))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 1) (t := 3 * x + 1) (dtp_hooked (by norm_num) hx hp) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (gcd_eq_one_of (Nat.gcd_one_left _))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

theorem bm_lemma_3_6' {m x : ℕ} (hn : n = 6 * m + 3) (hxm : x + 1 ≤ m) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 3 (3 * x + 4))) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  by_cases hx4 : x ≤ 4
  · exact bm36_table hn hx4 hxm
  rcases lh3 (x := x) (by omega) with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 3 * x + 3) (t := 3 * x + 4) (dtp_langford (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [show 3 * x + 4 = 3 * x + 3 + 1 by ring]; exact BM31.gcd_succ _))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 3 * x + 2) (t := 3 * x + 4) (dtp_hooked (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_two_odd (by ring) (by omega))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

theorem bm_lemma_3_7' {x : ℕ} (hn3 : n % 3 = 0) (hxm : x + 2 ≤ n / 6) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (insert 3 (Finset.Icc 5 (3 * x + 5)))) (ts ++ [H1, H2]) ∧
      ts.length = n * x ∧ (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  by_cases hx8 : x ≤ 8
  · exact bm37_table hn3 hx8 hxm
  rcases lh5 (x := x) (by omega) with ⟨pos, hp⟩ | ⟨pos, hp⟩
  · exact dtp_pair (s := 3) (t := 3 * x + 5) (dtp_langford (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [Nat.gcd_rec, show (3 * x + 5) % 3 = 2 by omega]; norm_num))
      (by intro y hy; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)
  · exact dtp_pair (s := 3) (t := 3 * x + 4) (dtp_hooked (by norm_num) (by omega) hp)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (gcd_eq_one_of (by rw [Nat.gcd_rec, show (3 * x + 4) % 3 = 1 by omega]; norm_num))
      (by intro y hy; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢; omega)
      (by ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega)

/-! ## Lemmas 4.3-4.8 (BM4, with the primed Section 3 lemmas) -/

theorem lemma_4_3' {x : ℕ} (hn : 6 * x + 4 < n) :
    BMDec n (n * x) (2 + ((n - 1) / 2 - (3 * x + 2))) := by
  obtain ⟨ts, H1, H2, h, h1, h2, h3, h4⟩ := bm_lemma_3_5' hn
  refine from_head (by omega) (by omega) (by omega) h h1 h2 (by simp) ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h3
  · exact h4

theorem lemma_4_4' {m x : ℕ} (hn : n = 6 * m + 3)
    (hxm : x + 1 ≤ m) : BMDec n (n / 3 + n * x) (3 + ((n - 1) / 2 - (3 * x + 4))) := by
  obtain ⟨ts1, H, h1, l1, t1, k⟩ := bm_lemma_3_2 (n := n) (by omega) (by omega)
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_6' hn hxm
  have hh := head2 (S1 := {1, 2}) (S2 := Finset.Icc 3 (3 * x + 4)) (D := 3 * x + 4)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact k
  · exact k1
  · exact k2

theorem lemma_4_5' {x : ℕ} (h3 : n % 3 = 0)
    (h12 : 12 ≤ n) (hxm : x + 2 ≤ n / 6) :
    BMDec n (2 * n / 3 + n * x) (3 + ((n - 1) / 2 - (3 * x + 5))) := by
  obtain ⟨ts1, H, h1, l1, t1, k⟩ := bm_lemma_3_3 (n := n) h3 h12
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_7' h3 hxm
  have hh := head2 (S1 := {1, 2, 4}) (S2 := insert 3 (Finset.Icc 5 (3 * x + 5)))
    (D := 3 * x + 5)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact k
  · exact k1
  · exact k2

theorem lemma_4_8' {x : ℕ} (h6 : n % 6 = 0)
    (h12 : 12 ≤ n) (hxm : x + 2 ≤ n / 6) :
    BMDec n (n / 3 + n * x) (4 + ((n - 1) / 2 - (3 * x + 5))) := by
  obtain ⟨ts1, H, H', h1, l1, t1, k, k'⟩ := bm_lemma_3_4 (n := n) h6 h12
  obtain ⟨ts2, H1, H2, h2, l2, t2, k1, k2⟩ := bm_lemma_3_7' (by omega) hxm
  have hh := head2 (S1 := {1, 2, 4}) (S2 := insert 3 (Finset.Icc 5 (3 * x + 5)))
    (D := 3 * x + 5)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]; omega)
    (by rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hy hy'; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_Icc] at hs; omega) h1 h2
  refine from_head (by omega) (by omega) (by omega) hh (by simp [l1, l2]) (len3_append t1 t2)
    (by simp) ?_
  intro c hc
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact k
  · exact k'
  · exact k1
  · exact k2

end

/-! ## Theorems 4.1 + 4.2 for `h ≥ 2` -/

/-- **BM Theorems 4.1 and 4.2 for `h ≥ 2`, Simpson proved**: if `h ≥ 2` and
`3a + hn = n ⌊(n-1)/2⌋`, then `K_n` (odd `n`) / `K_n - F` (even `n`) decomposes into `a`
triangles and `h` Hamilton cycles. Only `TorusHamNoncyclic` remains assumed. -/
theorem bm_thm_h2' (hT : TorusHamNoncyclic)
    {n a h : ℕ} [NeZero n] (h2 : 2 ≤ h) (ha : 3 * a + h * n = n * ((n - 1) / 2)) :
    BMDec n a h := by
  obtain ⟨D, hQ, h3a⟩ := count ha
  have hD3 : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hD3 with hr | hr | hr
  · obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x := ⟨D / 3, by omega⟩
    have ea : a = n * x := by nlinarith
    have eh : h = 2 + ((n - 1) / 2 - (3 * x + 2)) := by omega
    rw [ea, eh]
    exact lemma_4_3' (by omega)
  · obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x + 1 := ⟨D / 3, by omega⟩
    have hn3 := three_dvd h3a (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have ea : a = n / 3 + n * x := by
      rw [show n / 3 = k by omega]; rw [hk] at h3a ⊢; nlinarith
    rcases Nat.even_or_odd n with ⟨r, hr2⟩ | ⟨r, hr2⟩
    · have eh : h = 4 + ((n - 1) / 2 - (3 * x + 5)) := by omega
      rw [ea, eh]
      exact lemma_4_8' (by omega) (by omega) (by omega)
    · have eh : h = 3 + ((n - 1) / 2 - (3 * x + 4)) := by omega
      rw [ea, eh]
      exact lemma_4_4' (m := n / 6) (by omega) (by omega)
  · obtain ⟨x, rfl⟩ : ∃ x, D = 3 * x + 2 := ⟨D / 3, by omega⟩
    have hn3 := three_dvd h3a (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have ea : a = 2 * n / 3 + n * x := by
      rw [show 2 * n / 3 = 2 * k by omega]; rw [hk] at h3a ⊢; nlinarith
    by_cases hx : x + 2 ≤ n / 6
    · have eh : h = 3 + ((n - 1) / 2 - (3 * x + 5)) := by omega
      rw [ea, eh]
      exact lemma_4_5' (by omega) (by omega) hx
    · have hodd : n % 2 = 1 := by omega
      have eh : h = 2 := by omega
      have hm : x + 1 = n / 6 := by omega
      have ea' : a = n * (n / 6 - 1) + 4 * (n / 6) + 2 := by
        rw [ea, ← hm, show x + 1 - 1 = x by omega]; omega
      rw [ea', eh]
      exact lemma_4_2 (m := n / 6) (by omega) (by omega) (torusHam_all hT)

end BMSimp
end Alspach
