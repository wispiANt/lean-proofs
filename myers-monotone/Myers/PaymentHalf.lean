module

public import Myers.PaymentMirror
public import Myers.WordMirror

@[expose] public section

/-! Only one orientation of each root is needed when the charge
table is symmetric and has no row above the final pair threshold. -/
namespace Myers.Payment
open Word.Mirror

def representatives : List (List ℕ) := [
  [1,0,3,2], [1,3,0,2],
  [1,0,4,3,2], [1,3,0,4,2], [1,3,4,0,2], [1,4,0,3,2],
  [2,0,4,1,3], [2,0,4,3,1], [2,1,0,4,3], [2,1,4,0,3],
  [2,1,0,5,4,3], [2,1,5,0,4,3], [2,4,0,5,1,3], [2,4,5,0,1,3]]

theorem root_coverage : ∀ p ∈ roots, p ∈ representatives ∨
    ((∀ x ∈ p, x < p.length) ∧ p.Nodup ∧ p.map (pt p.length) ∈ representatives) := by
  decide +kernel

theorem symmetric_tables : ∀ h ∈ [4,5,6,7,9], Mirror.Closed (table h) ∧
    (large ((h+2).choose 2) (table h)).isEmpty = true := by
  unfold Mirror.Closed
  decide +kernel

theorem terminal_invariant {h : ℕ} (hh : h ∈ [4,5,6,7,9]) : Invariant (terminal h) := by
  intro q hq hd he
  obtain ⟨hc,hl⟩ := symmetric_tables h hh
  simp only [terminal, excludes, hl, Bool.true_or, Bool.true_and, decide_eq_true_eq,
    ← List.map_reverse] at he ⊢
  exact (Mirror.reflected_scores h hc hq.rev (List.nodup_reverse.mpr hd)).trans he

theorem subtree_invariant (h B d : ℕ) {K : Word.Check} (hK : Invariant K) :
    Invariant (subtree h B d K) := by
  induction d generalizing K with
  | zero => exact hK
  | succ d ih => exact ih (level_invariant _ _ _ _ hK)

theorem Group.half {h B : ℕ} (hh : h ∈ [4,5,6,7,9])
    (ht : Group representatives (subtree h B h (terminal h))) :
    Group roots (subtree h B h (terminal h)) := by
  constructor
  apply List.all_eq_true.mpr
  have hs := List.all_eq_true.mp ht.passed
  intro p hp
  rcases root_coverage p hp with hm | ⟨hb,hd,hm⟩
  · exact hs p hm
  · exact subtree_invariant h B h (terminal_invariant hh) p hb hd (hs _ hm)

end Myers.Payment
