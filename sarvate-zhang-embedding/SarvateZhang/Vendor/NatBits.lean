module
/-
Adapted from github.com/jtraverso/counting-steiner-triple-systems,
commit 52fda83, RequestProject/NatBits.lean. Apache-2.0; see LICENSE and NOTICE.
Changes: local imports and extraction of the Steiner existence dependency closure.
-/

public import Mathlib

/-!
# Bits of natural numbers built by folding
-/

@[expose] public section

namespace STS

lemma testBit_foldl {α : Type*} (f : ℕ → α → ℕ) (P : α → ℕ → Bool)
    (hf : ∀ acc a i, (f acc a).testBit i = (acc.testBit i || P a i)) (l : List α) (init i : ℕ) :
    (l.foldl f init).testBit i = (init.testBit i || l.any (fun a => P a i)) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp [List.foldl, ih, hf, Bool.or_assoc]

end STS
