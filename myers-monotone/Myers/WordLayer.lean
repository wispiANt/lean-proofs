module

public import Myers.PaymentSplit

@[expose] public section

/-! Split a large search by cutting at any complete level. A generated
child list is only a suggestion: the first hypothesis of each step
verifies coverage and the second one verifies the continuations. -/
namespace Myers.Word

private theorem each_mono {f g : ℕ → Bool} {n x : ℕ}
    (hm : ∀ y, f y = true → g y = true) (h : each f n x = true) :
    each g n x = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h ⊢
    exact ⟨hm _ h.1, ih h.2⟩

theorem visit_mono {f g : Check} (live : ℕ → Check) (slots : Slots)
    (hm : ∀ p, f p = true → g p = true) (n : ℕ) (q : List ℕ) (start : ℕ) (extra : List ℕ)
    (h : visit live f slots n q start extra = true) :
    visit live g slots n q start extra = true := by
  induction n generalizing q start extra with
  | zero =>
    simp only [visit, Bool.or_eq_true] at h ⊢
    exact h.imp_right (hm q)
  | succ n ih =>
    rw [visit, Bool.or_eq_true] at h ⊢
    apply Or.imp_right _ h
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    rintro ⟨hf,hc⟩
    refine ⟨hm q hf, fun s hs => ?_⟩
    have ht := hc s hs
    rw [Bool.or_eq_true] at ht ⊢
    exact ht.imp_right (each_mono (fun _ => ih _ _ _))

def listed (qs : List (List ℕ)) (p : List ℕ) := decide (p ∈ qs)

theorem layer {h t N B : ℕ} {qs : List (List ℕ)} {p : List ℕ} {K : Check}
    (h₁ : level h t N B (listed qs) p = true) (h₂ : qs.all K = true) :
    level h t N B K p = true := by
  apply visit_mono _ _ (f := finish (credit h (t+1)) (target h (t+1)) B (listed qs)) _ _ _ _ _ h₁
  intro q hq
  simp only [finish, listed, Bool.or_eq_true, decide_eq_true_eq] at hq ⊢
  exact hq.imp_right (List.all_eq_true.mp h₂ q)

end Myers.Word

namespace Myers.Payment

/-- Forward-indexed description of a subtree. For each concrete case this
unfolds to the same checker as subtree. -/
def run (h B : ℕ) : ℕ → ℕ → Word.Check
  | _, 0 => terminal h
  | t, d+1 => Word.level h t (Word.maxSize h (t+1)) B (run h B (t+1) d)

/-- A cut may group several small parent words. -/
theorem cut {h B t d : ℕ} {ps qs : List (List ℕ)}
    (hp : ps.all (Word.level h t (Word.maxSize h (t+1)) B (Word.listed qs)) = true)
    (hq : qs.all (run h B (t+1) d) = true) :
    ps.all (run h B t (d+1)) = true := by
  rw [List.all_eq_true] at hp ⊢
  exact fun p hmem => Word.layer (hp p hmem) hq

theorem join {ps qs : List (List ℕ)} {K : Word.Check}
    (hp : ps.all K = true) (hq : qs.all K = true) : (ps ++ qs).all K = true := by
  rw [List.all_append, hp, hq]; rfl

end Myers.Payment
