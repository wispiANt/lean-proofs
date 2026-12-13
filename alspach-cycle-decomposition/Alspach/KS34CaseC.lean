module

public import Alspach.KS34CaseCSmall
public import Alspach.KS34CaseCT26a
public import Alspach.KS34CaseCT26b

@[expose] public section

/-!
# KS34: V Lemma 11, Case C (`S = {1, 2, 3, 4, 5, 7}`, V §7.2)

`caseC`: for `n ≥ 15`, `h ≥ 2`, `3t + 4q + h = ⌊(n-1)/2⌋ - 6`, `K_n - ⟨{1,2,3,4,5,7}⟩_n` (minus a perfect
matching for even `n`) has a `(3^{tn}, 4^{qn}, n^h)`-decomposition. Case C has no exception.
Dispatch on `t`: `t = 0` (`case0_C`); `t = 1 … 12` `KS34CaseCSmall` (C1, C2, C3, certified rows);
`t = 13 … 60` `KS34CaseCT26a/b` (Table 26); `t ≥ 61` `caseC_lang` (extended Langford).
`caseC_lemma11` is the same in the hypotheses of `Lemma11` (for KS34Main's dispatch on `S ∈ sets11`).
-/

namespace Alspach
namespace KS34

theorem caseC {n t q h : ℕ} [NeZero n] (hn : 15 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 6) :
    Dec n (comp n {1, 2, 3, 4, 5, 7}) (shape n t q h) := by
  rcases Nat.lt_or_ge t 61 with ht | ht
  · interval_cases t
    · exact case0_C hn h2 (by omega)
    · exact caseC_1 h2 hs
    · exact caseC_2 h2 hs
    · exact caseC_3 h2 hs
    · exact caseC_4 h2 hs
    · exact caseC_5 h2 hs
    · exact caseC_6 h2 hs
    · exact caseC_7 h2 hs
    · exact caseC_8 h2 hs
    · exact caseC_9 h2 hs
    · exact caseC_10 h2 hs
    · exact caseC_11 h2 hs
    · exact caseC_12 h2 hs
    · exact caseC_13 h2 hs
    · exact caseC_14 h2 hs
    · exact caseC_15 h2 hs
    · exact caseC_16 h2 hs
    · exact caseC_17 h2 hs
    · exact caseC_18 h2 hs
    · exact caseC_19 h2 hs
    · exact caseC_20 h2 hs
    · exact caseC_21 h2 hs
    · exact caseC_22 h2 hs
    · exact caseC_23 h2 hs
    · exact caseC_24 h2 hs
    · exact caseC_25 h2 hs
    · exact caseC_26 h2 hs
    · exact caseC_27 h2 hs
    · exact caseC_28 h2 hs
    · exact caseC_29 h2 hs
    · exact caseC_30 h2 hs
    · exact caseC_31 h2 hs
    · exact caseC_32 h2 hs
    · exact caseC_33 h2 hs
    · exact caseC_34 h2 hs
    · exact caseC_35 h2 hs
    · exact caseC_36 h2 hs
    · exact caseC_37 h2 hs
    · exact caseC_38 h2 hs
    · exact caseC_39 h2 hs
    · exact caseC_40 h2 hs
    · exact caseC_41 h2 hs
    · exact caseC_42 h2 hs
    · exact caseC_43 h2 hs
    · exact caseC_44 h2 hs
    · exact caseC_45 h2 hs
    · exact caseC_46 h2 hs
    · exact caseC_47 h2 hs
    · exact caseC_48 h2 hs
    · exact caseC_49 h2 hs
    · exact caseC_50 h2 hs
    · exact caseC_51 h2 hs
    · exact caseC_52 h2 hs
    · exact caseC_53 h2 hs
    · exact caseC_54 h2 hs
    · exact caseC_55 h2 hs
    · exact caseC_56 h2 hs
    · exact caseC_57 h2 hs
    · exact caseC_58 h2 hs
    · exact caseC_59 h2 hs
    · exact caseC_60 h2 hs
  · exact caseC_lang ht h2 hs

/-- Case C of `Lemma11`, in its hypotheses. -/
theorem caseC_lemma11 (n : ℕ) [NeZero n] (t q h : ℕ)
    (hS : ∀ s ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ), 2 * s + 1 ≤ n) (h2 : 2 ≤ h)
    (hs : 3 * t + 4 * q + h = (n - 1) / 2 - ({1, 2, 3, 4, 5, 7} : Finset ℕ).card) :
    Dec n (comp n {1, 2, 3, 4, 5, 7}) (shape n t q h) :=
  caseC (by have := hS 7 (by simp); omega) h2
    (by have hc : ({1, 2, 3, 4, 5, 7} : Finset ℕ).card = 6 := by decide
        omega)

end KS34
end Alspach
