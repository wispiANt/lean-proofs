module

public import Spanning.FiveSideArithmetic

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n} {X Y L : List (Fin n)}

/-- A single low vertex of a five-vertex source suffices to start the closure. -/
theorem five_side_low (hk : 11 ≤ k) (hi : k ≤ 13) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (_f : Floor k 5 T) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = k) :
    ∃ x ∈ X, indeg T x = k ∧ ∃ y ∈ Y, D y x ∧ 3 ≤ entries T Y y ∧ indeg T y = k+1 := by
  obtain ⟨x,hx,dx⟩ := low
  have big : 2*k-1 ≤ Y.length := by have := b.size; omega
  have sub : [x] ⊆ X := by simpa
  have singleton (z) (hz : z ∈ [x]) : indeg T z = k := by
    simp at hz
    rwa [hz]
  obtain ⟨z,hz,hit⟩ := block_hit_at (w := 2) (by omega) (by omega) d h m b
    (by omega) (by omega) big (by simp) sub (by simp) singleton (by
      intro h' u c r f j e counts
      exact small_side_arithmetic (.inr ⟨rfl,eq,hk,hi,by simp⟩) counts)
  exact ⟨z,sub hz,singleton z hz,hit⟩

theorem four_side_low (hk : 11 ≤ k) (hi : k ≤ 12) (hn : 3*k+4 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (eq : X.length = 4) (big : 2*k ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = k) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = k+1 := by
  apply block_hit (by omega) (by omega) d h m b (by omega) (by omega) big nl sub ll low
  intro h' u c r f j e counts
  exact small_side_arithmetic (.inl ⟨rfl,eq,hk,hi,ll⟩) counts

theorem eleven_hit (hn : 37 ≤ n) (d : Semicomplete D) (h : Strong D 21)
    (m : Minimum T D) (b : Bad 11 T X Y) (eq : X.length = 4) (big : 22 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 11) (_one : ∀ x ∈ L, entries T X x = 1) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 12 :=
  four_side_low (k := 11) (by decide) (by decide) hn d h m b eq big nl sub ll low

theorem twelve_hit (hn : 40 ≤ n) (d : Semicomplete D) (h : Strong D 23)
    (m : Minimum T D) (b : Bad 12 T X Y) (eq : X.length = 4) (big : 24 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 12) (_one : ∀ x ∈ L, entries T X x = 1) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 13 :=
  four_side_low (k := 12) (by decide) (by decide) hn d h m b eq big nl sub ll low

end Spanning
