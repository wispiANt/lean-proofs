module
public import FourHoles.Sharp.Piece
public import FourHoles.Sharp.TopView
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n m : Nat} {H L : Finset Point} {x : Span H} {y : Span L} {z a b : Point}
  {d : Drawing n} {e : Drawing m}

theorem middleSub : middle L x ⊆ L := fun _ h => (Finset.mem_filter.mp h).1

theorem middleBetween : Consecutive L (middle L x) := by
  intro a ha b hb p hp u v
  exact Finset.mem_filter.mpr ⟨hp,((Finset.mem_filter.mp ha).2.1.trans u),
    v.trans (Finset.mem_filter.mp hb).2.2⟩

theorem reverseOrder (h : Higher x y) (hz : z ∈ H) (sub : L ⊆ d.R ∪ d.B) (ha : a ∈ L) (hb : b ∈ L)
    (mid : a ∈ middle L x ∨ b ∈ middle L x) : precedes b a z ↔ a 0 < b 0 := by
  have side : ∀ p ∈ L, ∀ q ∈ L, p ∈ middle L x ∨ q ∈ middle L x →
      p 0 < q 0 → Turn p q z := by
    intro p hp q hq m l
    rcases m with m|m
    · obtain ⟨_,a,b⟩ := Finset.mem_filter.mp m
      exact h.2 p hp q hq l b (a.trans l) z hz
    · obtain ⟨_,a,b⟩ := Finset.mem_filter.mp m
      exact h.2 p hp q hq l (l.trans b) a z hz
  constructor
  · intro g
    rcases lt_trichotomy (a 0) (b 0) with l|l|l
    · exact l
    · exact False.elim (g.ne (d.strictX (sub hb) (sub ha) l.symm))
    exact False.elim (lt_asymm (side _ hb _ ha mid.symm l) g)
  · intro l
    unfold precedes
    rw [reverseArea,neg_lt_zero]
    exact side _ ha _ hb mid l

theorem middleLower (h : Higher x y) (eq : H ∪ L = d.R ∪ d.B) :
    LowerClosed (d.R ∪ d.B) (middle L x) := by
  intro a ha b hb p hp ap pb t
  rw [←eq] at hp
  rcases Finset.mem_union.mp hp with ph|pl
  · have f := h.2 a (middleSub ha) b (middleSub hb) (ap.trans pb)
      (ap.trans_le (x.bounds _ ph).2) ((x.bounds _ ph).1.trans_lt pb) p ph
    unfold Turn at t
    rw [swapLast,neg_pos] at t
    exact False.elim (lt_asymm f t)
  exact middleBetween _ ha _ hb p pl ap pb

theorem topClear (h : Higher x y) (hz : z ∈ H) (sub : L ⊆ d.R ∪ d.B)
    (u : Piece d e (middle L x)) {mode : Mode} (t : mode = .same ∨ mode = .different)
    {i j} (a : i < m) (b : j < m) (f : ¬covered e mode i j) : Clear L z (e.p j) (e.p i) := by
  intro p hp jp pi g
  have l := (reverseOrder h hz sub hp (middleSub (u.mem b)) (.inr (u.mem b))).mp jp
  have r := (reverseOrder h hz sub (middleSub (u.mem a)) hp (.inl (u.mem a))).mp pi
  obtain ⟨k,hk,rfl⟩ := (u.cov _).mp (middleBetween _ (u.mem a) _ (u.mem b) _ hp r l)
  have ik := (e.ordered a hk).mp r
  have kj := (e.ordered hk b).mp l
  have neg : ¬e.up i k j := by
    unfold Turn at g
    rw [rotate (e.p i) (e.p j) (e.p k),swapLast,neg_pos] at g
    exact not_lt.mpr (le_of_lt g)
  apply f
  refine ⟨k,hk,ik.ne',kj.ne,?_⟩
  rcases t with rfl|rfl <;> exact ⟨ik,kj,neg⟩

theorem middleTop (h : Higher x y) (hz : z ∈ H) (sub : L ⊆ d.R ∪ d.B)
    (u : Piece d e (middle L x)) {mode : Mode} (t : mode = .same ∨ mode = .different)
    {color : Prop} (pr : Profile L d.R z color)
    (fc : ∀ i, i < m → (forbiddenColor e mode i ↔ (e.p i ∈ d.R ↔ color))) : Top e mode := by
  have ord : ∀ i j, i < j → j < m → precedes (e.p j) (e.p i) z :=
    fun _ _ a b => (reverseOrder h hz sub (middleSub (u.mem (a.trans b))) (middleSub (u.mem b))
      (.inr (u.mem b))).mpr (e.sorted a b)
  have notFc : ∀ i, i < m → ¬forbiddenColor e mode i → (e.p i ∈ d.R ↔ ¬color) := by
    intro i hi
    rw [fc i hi]
    grind only
  constructor
  · intro i j a b p q
    by_contra f
    exact pr.pair ⟨_,middleSub (u.mem b),_,middleSub (u.mem (a.trans b)),ord i j a b,
      topClear h hz sub u t (a.trans b) b f,(fc j b).mp q,(fc i (a.trans b)).mp p⟩
  · intro i j k a b c p q r g
    by_contra f
    have hi := a.trans (b.trans c)
    have hj := b.trans c
    have neg : area (e.p k) (e.p j) (e.p i) < 0 := by
      rw [rotate (e.p i) (e.p k) (e.p j),swapLast,neg_lt_zero]
      exact g
    exact pr.triple (¬color) _ (middleSub (u.mem c)) _ (middleSub (u.mem hj)) _ (middleSub (u.mem hi))
      (ord j k b c) (ord i j a hj) (ord i k (a.trans b) c) neg
      (topClear h hz sub u t hj c (fun w => f (.inr w))) (topClear h hz sub u t hi hj (fun w => f (.inl w)))
      (notFc _ c r) (notFc _ hj q) (notFc _ hi p)

theorem middleBound (h : Higher x y) (eq : H ∪ L = d.R ∪ d.B) (s : Siblings H L)
    (lo : Bottom d) (hs : 7 ≤ H.card) (ls : 7 ≤ L.card) : (middle L x).card ≤ 9 := by
  by_contra big
  have isl : Island (d.R ∪ d.B) L := by
    rw [←eq,Finset.union_comm]; exact splitIsland s.ab (by omega)
  have sub := islandSlice d isl middleSub (middleBetween (x := x))
    (Finset.card_pos.mp (by omega))
  obtain ⟨e,u⟩ := piece d sub
  have base := u.bottom (middleLower h eq) lo
  obtain ⟨t,_,f⟩ := profiles s eq.symm d.disj d.avoids hs ls
  have pr := f x.lo x.left
  apply big
  by_cases b : t
  · apply Window.atMostNine base (m := .different) (.inr rfl)
    apply middleTop h x.left isl.1 u (.inr rfl) pr
    intro i hi
    simp [forbiddenColor,u.color _ hi,b]
  · apply Window.atMostNine base (m := .same) (.inl rfl)
    apply middleTop h x.left isl.1 u (.inl rfl) pr
    intro i hi
    simp [forbiddenColor,u.color _ hi,b]
end FourHoles.CornerGeometry
