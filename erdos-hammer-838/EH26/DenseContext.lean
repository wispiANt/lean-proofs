module

public import EH26.DenseDiscard

/-! A path experiment can read arbitrary exterior branches at a
specified prefix. Its own continuation still has the original path
law. This works directly in the register-enriched tree. -/

@[expose] public section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
variable {X : Type}

def weighted (P : Process X) (f : Law X → X → Rat) :=
  P.trees.mean (fun T => T.mean (f T))

def Uniform (ts us : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (f : Law X → X → Rat) (b : Rat) :=
  (∀ x ∈ xs, ∀ T, Occurs (compile (ts++us) xs h).trees T →
    ∀ M, Occurs (compile (ts++us) xs h).trees M →
      (∀ y, Process.agrees ts x y ≠ true → (Occurs T y ↔ Occurs M y)) → f T x = f M x) ∧
  (∀ x, ∀ hx : x ∈ xs, ∀ T, Occurs (compile (ts++us) xs h).trees T →
    (empirical (pool ts xs x) (pool_pos ts hx)).mean (f T) ≤ b)

theorem descend {t : Test X} {ts us : List (Test X)} {xs ys : List X}
    {h : 0 < xs.length} {p : 0 < ys.length} {f : Law X → X → Rat} {b : Rat}
    (u : Uniform (t::ts) us xs h f b) (child : ∀ x ∈ ys, pool [t] xs x = ys)
    (sub : ys ⊆ xs) (attach : Law X → Law X)
    (made : ∀ T, Occurs (compile (ts++us) ys p).trees T →
      Occurs (compile (t::ts++us) xs h).trees (attach T))
    (ext : ∀ T M y, (Occurs T y ↔ Occurs M y) → (Occurs (attach T) y ↔ Occurs (attach M) y)) :
    Uniform ts us ys p (fun T => f (attach T)) b := by
  constructor
  · intro x hx T ht M hm eq
    apply u.1 x (sub hx) _ (made T ht) _ (made M hm)
    intro y hy
    apply ext
    by_cases e : y ∈ ys
    · have d := List.mem_filter.mp (show y ∈ pool [t] xs x by rw [child x hx]; exact e)
      exact eq y fun v => hy ((agree_append [t] ts x y).mpr ⟨d.2,v⟩)
    · exact ⟨fun a => False.elim (e (support ht a)),fun a => False.elim (e (support hm a))⟩
  · intro x hx T ht
    have w := u.2 x (sub hx) _ (made T ht)
    have e : pool (t::ts) xs x = pool ts ys x :=
      (pool_append [t] ts xs x).trans (by rw [child x hx])
    rw [empirical_mean,e] at w
    rw [empirical_mean]
    exact w

theorem picked (L : Law X) : ∃ x, Occurs L x := by
  have h := L.normal
  cases e : L.atoms with
  | nil => rw [e,sumOn] at h; contradiction
  | cons a as => exact ⟨a.1,a.2,by rw [e]; simp⟩

theorem no_prefix {us : List (Test X)} {xs : List X} {h : 0 < xs.length}
    {f : Law X → X → Rat} {b : Rat} (u : Uniform [] us xs h f b) :
    weighted (compile us xs h) f ≤ b := by
  obtain ⟨M,hm⟩ := picked (compile us xs h).trees
  have e : weighted (compile us xs h) f = (empirical xs h).mean (f M) := by
    rw [← compiled us,← Process.marginal]
    apply congr_mean
    intro T ht
    apply congr_mean
    intro x hx
    exact u.1 x (support ht hx) T ht M hm (by simp [Process.agrees])
  rw [e]
  have w := u.2 _ (List.getElem_mem h) _ hm
  rw [empirical_mean] at w ⊢
  rw [show pool [] xs xs[0] = xs from List.filter_eq_self.mpr (fun _ _ => rfl)] at w
  exact w

end EH26.Dense
