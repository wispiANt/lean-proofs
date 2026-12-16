module

public import Duchi.Energy

@[expose] public section

/-! One lower bound per equality pattern. Each proof treats arbitrary distinct
integer positions using jump_cases. No assumption that all occupied positions
are consecutive is needed. Summing gives the five-letter gap polynomial. -/

noncomputable section
namespace Duchi
open Equiv Finset
variable {n : ℕ}
set_option maxHeartbeats 3000000

private lemma pattern (a b c d e : Fin n) (k : ℕ)
    (h : ∀ σ : Perm (Fin n), k ≤ raw ([a,b,c,d,e].map σ)) :
    (Fintype.card (Perm (Fin n)) : ℝ) * k ≤ shuffle [a,b,c,d,e] energy := by
  have q (σ : Perm (Fin n)) : (k:ℝ) ≤ energy ([a,b,c,d,e].map σ) := by
    unfold energy
    rw [List.map_map]
    exact Nat.cast_le.mpr (h (_ * σ))
  simpa only [shuffle,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun σ _ => q σ)

private lemma cost_aaaaa (a : Fin n) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (0:ℝ) ≤ shuffle [a, a, a, a, a] energy := by
  convert pattern a a a a a 0 ?_ using 1
  · norm_num
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have jaa := jump_cases (σ a).val (σ a).val
  omega

private lemma cost_aaaab (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (1:ℝ) ≤ shuffle [a, a, a, a, b] energy := by
  convert pattern a a a a b 1 ?_ using 1
  · norm_num
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  omega

private lemma cost_aaaba (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, a, b, a] energy := by
  convert pattern a a a b a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_aaabb (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (1:ℝ) ≤ shuffle [a, a, a, b, b] energy := by
  convert pattern a a a b b 1 ?_ using 1
  · norm_num
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_aaabc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, a, b, c] energy := by
  convert pattern a a a b c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  omega

private lemma cost_aabaa (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, b, a, a] energy := by
  convert pattern a a b a a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_aabab (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, a, b, a, b] energy := by
  convert pattern a a b a b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_aabac (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, a, b, a, c] energy := by
  convert pattern a a b a c 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_aabba (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, b, b, a] energy := by
  convert pattern a a b b a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_aabbb (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (1:ℝ) ≤ shuffle [a, a, b, b, b] energy := by
  convert pattern a a b b b 1 ?_ using 1
  · norm_num
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_aabbc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, b, b, c] energy := by
  convert pattern a a b b c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  omega

private lemma cost_aabca (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (6:ℝ) ≤ shuffle [a, a, b, c, a] energy := by
  convert pattern a a b c a 6 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_aabcb (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, a, b, c, b] energy := by
  convert pattern a a b c b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_aabcc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, a, b, c, c] energy := by
  convert pattern a a b c c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_aabcd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, a, b, c, d] energy := by
  convert pattern a a b c d 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  omega

private lemma cost_abaaa (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, a, a, a] energy := by
  convert pattern a b a a a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_abaab (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, a, a, b] energy := by
  convert pattern a b a a b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_abaac (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, a, a, c] energy := by
  convert pattern a b a a c 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_ababa (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, a, b, a] energy := by
  convert pattern a b a b a 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  omega

private lemma cost_ababb (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, a, b, b] energy := by
  convert pattern a b a b b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_ababc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, a, b, c] energy := by
  convert pattern a b a b c 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbc := jump_cases (σ b).val (σ c).val
  omega

private lemma cost_abaca (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, a, c, a] energy := by
  convert pattern a b a c a 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abacb (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, a, c, b] energy := by
  convert pattern a b a c b 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abacc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, a, c, c] energy := by
  convert pattern a b a c c 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_abacd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, a, c, d] energy := by
  convert pattern a b a c d 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  have jcd := jump_cases (σ c).val (σ d).val
  omega

private lemma cost_abbaa (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, b, a, a] energy := by
  convert pattern a b b a a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_abbab (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, b, a, b] energy := by
  convert pattern a b b a b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_abbac (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, b, a, c] energy := by
  convert pattern a b b a c 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_abbba (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, b, b, a] energy := by
  convert pattern a b b b a 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_abbbb (a b : Fin n)
    (hab : a ≠ b) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (1:ℝ) ≤ shuffle [a, b, b, b, b] energy := by
  convert pattern a b b b b 1 ?_ using 1
  · norm_num
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  omega

private lemma cost_abbbc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, b, b, c] energy := by
  convert pattern a b b b c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  omega

private lemma cost_abbca (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (6:ℝ) ≤ shuffle [a, b, b, c, a] energy := by
  convert pattern a b b c a 6 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abbcb (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, b, c, b] energy := by
  convert pattern a b b c b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abbcc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, b, c, c] energy := by
  convert pattern a b b c c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_abbcd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, b, c, d] energy := by
  convert pattern a b b c d 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  omega

private lemma cost_abcaa (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (6:ℝ) ≤ shuffle [a, b, c, a, a] energy := by
  convert pattern a b c a a 6 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jaa := jump_cases (σ a).val (σ a).val
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abcab (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, c, a, b] energy := by
  convert pattern a b c a b 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abcac (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, c, a, c] energy := by
  convert pattern a b c a c 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jac := jump_cases (σ a).val (σ c).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abcad (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, c, a, d] energy := by
  convert pattern a b c a d 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jad := jump_cases (σ a).val (σ d).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  omega

private lemma cost_abcba (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, c, b, a] energy := by
  convert pattern a b c b a 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jba := jump_cases (σ b).val (σ a).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abcbb (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, c, b, b] energy := by
  convert pattern a b c b b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbb := jump_cases (σ b).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abcbc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, c, b, c] energy := by
  convert pattern a b c b c 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abcbd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, c, b, d] energy := by
  convert pattern a b c b d 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jbd := jump_cases (σ b).val (σ d).val
  have jcb := jump_cases (σ c).val (σ b).val
  omega

private lemma cost_abcca (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (6:ℝ) ≤ shuffle [a, b, c, c, a] energy := by
  convert pattern a b c c a 6 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jca := jump_cases (σ c).val (σ a).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_abccb (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, c, c, b] energy := by
  convert pattern a b c c b 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcb := jump_cases (σ c).val (σ b).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_abccc (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (2:ℝ) ≤ shuffle [a, b, c, c, c] energy := by
  convert pattern a b c c c 2 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcc := jump_cases (σ c).val (σ c).val
  omega

private lemma cost_abccd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, c, c, d] energy := by
  convert pattern a b c c d 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcc := jump_cases (σ c).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  omega

private lemma cost_abcda (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (10:ℝ) ≤ shuffle [a, b, c, d, a] energy := by
  convert pattern a b c d a 10 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  have jda := jump_cases (σ d).val (σ a).val
  omega

private lemma cost_abcdb (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (7:ℝ) ≤ shuffle [a, b, c, d, b] energy := by
  convert pattern a b c d b 7 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  have jdb := jump_cases (σ d).val (σ b).val
  omega

private lemma cost_abcdc (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, c, d, c] energy := by
  convert pattern a b c d c 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  have jdc := jump_cases (σ d).val (σ c).val
  omega

private lemma cost_abcdd (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (3:ℝ) ≤ shuffle [a, b, c, d, d] energy := by
  convert pattern a b c d d 3 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  have jdd := jump_cases (σ d).val (σ d).val
  omega

private lemma cost_abcde (a b c d e : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (4:ℝ) ≤ shuffle [a, b, c, d, e] energy := by
  convert pattern a b c d e 4 ?_ using 1
  intro σ
  simp only [List.map_cons,List.map_nil,raw]
  have dab := Fin.val_injective.ne (σ.injective.ne hab)
  have dac := Fin.val_injective.ne (σ.injective.ne hac)
  have dad := Fin.val_injective.ne (σ.injective.ne had)
  have dae := Fin.val_injective.ne (σ.injective.ne hae)
  have dbc := Fin.val_injective.ne (σ.injective.ne hbc)
  have dbd := Fin.val_injective.ne (σ.injective.ne hbd)
  have dbe := Fin.val_injective.ne (σ.injective.ne hbe)
  have dcd := Fin.val_injective.ne (σ.injective.ne hcd)
  have dce := Fin.val_injective.ne (σ.injective.ne hce)
  have dde := Fin.val_injective.ne (σ.injective.ne hde)
  have jab := jump_cases (σ a).val (σ b).val
  have jbc := jump_cases (σ b).val (σ c).val
  have jcd := jump_cases (σ c).val (σ d).val
  have jde := jump_cases (σ d).val (σ e).val
  omega

lemma fiveSum (a b c d e : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (hn : 5 ≤ n) :
    4*(n:ℝ)^5 + n*(11*((n:ℝ)-5)^3+96*((n:ℝ)-5)^2+237*((n:ℝ)-5)+112) ≤ iid 5 (@energy n) := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ cp
  rw [count5 energy a b c d e hab hac had hae hbc hbd hbe hcd hce hde,Fintype.card_fin]
  have s1 : (Fintype.card (Perm (Fin n)) : ℝ) * 0 ≤ shuffle [a, a, a, a, a] energy := by
    linarith only [cost_aaaaa a ]
  have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ (n:ℝ) by positivity)
  have s2 : (Fintype.card (Perm (Fin n)) : ℝ) * 32 ≤ shuffle [a, a, a, a, b] energy +
      shuffle [a, a, a, b, a] energy +
      shuffle [a, a, a, b, b] energy +
      shuffle [a, a, b, a, a] energy +
      shuffle [a, a, b, a, b] energy +
      shuffle [a, a, b, b, a] energy +
      shuffle [a, a, b, b, b] energy +
      shuffle [a, b, a, a, a] energy +
      shuffle [a, b, a, a, b] energy +
      shuffle [a, b, a, b, a] energy +
      shuffle [a, b, a, b, b] energy +
      shuffle [a, b, b, a, a] energy +
      shuffle [a, b, b, a, b] energy +
      shuffle [a, b, b, b, a] energy +
      shuffle [a, b, b, b, b] energy := by
    linarith only [cost_aaaab a b hab,
      cost_aaaba a b hab,
      cost_aaabb a b hab,
      cost_aabaa a b hab,
      cost_aabab a b hab,
      cost_aabba a b hab,
      cost_aabbb a b hab,
      cost_abaaa a b hab,
      cost_abaab a b hab,
      cost_ababa a b hab,
      cost_ababb a b hab,
      cost_abbaa a b hab,
      cost_abbab a b hab,
      cost_abbba a b hab,
      cost_abbbb a b hab]
  have p2 : 0 ≤ (n:ℝ)-1 := by linarith
  have t2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ (n:ℝ)*(n-1) by positivity)
  have s3 : (Fintype.card (Perm (Fin n)) : ℝ) * 97 ≤ shuffle [a, a, a, b, c] energy +
      shuffle [a, a, b, a, c] energy +
      shuffle [a, a, b, b, c] energy +
      shuffle [a, a, b, c, a] energy +
      shuffle [a, a, b, c, b] energy +
      shuffle [a, a, b, c, c] energy +
      shuffle [a, b, a, a, c] energy +
      shuffle [a, b, a, b, c] energy +
      shuffle [a, b, a, c, a] energy +
      shuffle [a, b, a, c, b] energy +
      shuffle [a, b, a, c, c] energy +
      shuffle [a, b, b, a, c] energy +
      shuffle [a, b, b, b, c] energy +
      shuffle [a, b, b, c, a] energy +
      shuffle [a, b, b, c, b] energy +
      shuffle [a, b, b, c, c] energy +
      shuffle [a, b, c, a, a] energy +
      shuffle [a, b, c, a, b] energy +
      shuffle [a, b, c, a, c] energy +
      shuffle [a, b, c, b, a] energy +
      shuffle [a, b, c, b, b] energy +
      shuffle [a, b, c, b, c] energy +
      shuffle [a, b, c, c, a] energy +
      shuffle [a, b, c, c, b] energy +
      shuffle [a, b, c, c, c] energy := by
    linarith only [cost_aaabc a b c hab hac hbc,
      cost_aabac a b c hab hac hbc,
      cost_aabbc a b c hab hac hbc,
      cost_aabca a b c hab hac hbc,
      cost_aabcb a b c hab hac hbc,
      cost_aabcc a b c hab hac hbc,
      cost_abaac a b c hab hac hbc,
      cost_ababc a b c hab hac hbc,
      cost_abaca a b c hab hac hbc,
      cost_abacb a b c hab hac hbc,
      cost_abacc a b c hab hac hbc,
      cost_abbac a b c hab hac hbc,
      cost_abbbc a b c hab hac hbc,
      cost_abbca a b c hab hac hbc,
      cost_abbcb a b c hab hac hbc,
      cost_abbcc a b c hab hac hbc,
      cost_abcaa a b c hab hac hbc,
      cost_abcab a b c hab hac hbc,
      cost_abcac a b c hab hac hbc,
      cost_abcba a b c hab hac hbc,
      cost_abcbb a b c hab hac hbc,
      cost_abcbc a b c hab hac hbc,
      cost_abcca a b c hab hac hbc,
      cost_abccb a b c hab hac hbc,
      cost_abccc a b c hab hac hbc]
  have p3 : 0 ≤ (n:ℝ)-2 := by linarith
  have t3 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ (n:ℝ)*(n-1)*(n-2) by positivity)
  have s4 : (Fintype.card (Perm (Fin n)) : ℝ) * 51 ≤ shuffle [a, a, b, c, d] energy +
      shuffle [a, b, a, c, d] energy +
      shuffle [a, b, b, c, d] energy +
      shuffle [a, b, c, a, d] energy +
      shuffle [a, b, c, b, d] energy +
      shuffle [a, b, c, c, d] energy +
      shuffle [a, b, c, d, a] energy +
      shuffle [a, b, c, d, b] energy +
      shuffle [a, b, c, d, c] energy +
      shuffle [a, b, c, d, d] energy := by
    linarith only [cost_aabcd a b c d hab hac had hbc hbd hcd,
      cost_abacd a b c d hab hac had hbc hbd hcd,
      cost_abbcd a b c d hab hac had hbc hbd hcd,
      cost_abcad a b c d hab hac had hbc hbd hcd,
      cost_abcbd a b c d hab hac had hbc hbd hcd,
      cost_abccd a b c d hab hac had hbc hbd hcd,
      cost_abcda a b c d hab hac had hbc hbd hcd,
      cost_abcdb a b c d hab hac had hbc hbd hcd,
      cost_abcdc a b c d hab hac had hbc hbd hcd,
      cost_abcdd a b c d hab hac had hbc hbd hcd]
  have p4 : 0 ≤ (n:ℝ)-3 := by linarith
  have t4 := mul_le_mul_of_nonneg_left s4 (show 0 ≤ (n:ℝ)*(n-1)*(n-2)*(n-3) by positivity)
  have s5 : (Fintype.card (Perm (Fin n)) : ℝ) * 4 ≤ shuffle [a, b, c, d, e] energy := by
    linarith only [cost_abcde a b c d e hab hac had hae hbc hbd hbe hcd hce hde]
  have p5 : 0 ≤ (n:ℝ)-4 := by linarith
  have t5 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ (n:ℝ)*(n-1)*(n-2)*(n-3)*(n-4) by positivity)
  linarith only [t1,t2,t3,t4,t5]
end Duchi
