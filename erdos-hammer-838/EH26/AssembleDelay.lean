module

public import EH26.AssembleTime

/-! Inserting skips into a local refinement preserves its history
classes and all block partitions. Only active levels must be preserved. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt

theorem delayed {k m stop : Nat} {old level : Nat → Nat} {a : Code} {q p : Tree}
    (h : Refinement k m old a q) (tick : Fin m → Nat)
    (inside : ∀ i, tick i < stop)
    (inc : ∀ i j, i.val < j.val → tick i < tick j)
    (stage : ∀ i, level (tick i) = old i.val)
    (read : ∀ i, p (tick i) = q i.val)
    (live : ∀ t x, x ≤ a.last → 0 < p t x → ∃ i, tick i = t) :
    Refinement k stop level a p := by
  have same (x y : Nat) (hx : x ≤ a.last) (hy : y ≤ a.last) (t : Nat) (ne : p t x ≠ p t y) :
      ∃ i, tick i = t := by
    by_cases b : 0 < p t x
    · exact live _ _ hx b
    · exact live _ _ hy (by omega)
  refine ⟨h.legal,?_,?_,?_,?_,?_⟩
  · intro t x hx pos
    obtain ⟨i,rfl⟩ := live _ _ hx pos
    rw [stage]
    rw [read] at pos
    exact ⟨inside _,(h.finite _ _ hx pos).2⟩
  · intro t x y hx hy pos
    obtain ⟨i,rfl⟩ := live _ _ hx pos
    rw [read] at pos ⊢
    rw [h.active _ _ _ hx hy pos]
    constructor
    · intro b s lt
      by_cases e : p s x = p s y
      · exact e
      obtain ⟨j,rfl⟩ := same _ _ hx hy s e
      have ji : j.val < i.val := by
        rcases Nat.lt_trichotomy j.val i.val with l|l|l
        · exact l
        · cases Fin.ext l; omega
        · exact False.elim (Nat.lt_asymm lt (inc _ _ l))
      rw [read]
      exact b _ ji
    · intro b s lt
      have e := b _ (inc ⟨s,Nat.lt_trans lt i.isLt⟩ i lt)
      rw [read] at e
      exact e
  · intro t x y lt hy pos p'
    obtain ⟨i,rfl⟩ := live _ _ (by omega : x ≤ a.last) pos
    rw [read] at pos p' ⊢
    exact h.order _ _ _ lt hy pos p'
  · intro t x hx pos
    obtain ⟨i,rfl⟩ := live _ _ hx pos
    rw [read] at pos ⊢
    exact h.splits _ _ hx pos
  · intro x y le hy j
    have hx := Nat.le_trans le hy
    rw [h.partition _ _ le hy]
    constructor
    · intro b t lt
      by_cases e : p t x = p t y
      · exact e
      obtain ⟨i,rfl⟩ := same _ _ hx hy t e
      rw [stage] at lt
      rw [read]
      exact b _ lt
    · intro b t lt
      by_cases e : t < m
      · have z := b (tick ⟨t,e⟩) (by rw [stage]; exact lt)
        rw [read] at z
        exact z
      have no (w) (hw : w ≤ a.last) : q t w = 0 :=
        Nat.eq_zero_of_not_pos (fun pos => e (h.finite _ _ hw pos).1)
      rw [no _ hx,no _ hy]

end EH26.Geo.Words.Game.Translate
