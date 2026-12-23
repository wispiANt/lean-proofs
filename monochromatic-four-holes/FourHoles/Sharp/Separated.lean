module
public import FourHoles.Sharp.Boundary
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n m : Nat} (d : Drawing n) (e : Drawing m)

/-- A side profile without a distinguished low site. -/
structure Face (mode : Mode) : Prop where
  hy : distinctY d
  pair : ∀ a b, a < n → b < n → d.below a b → forbiddenColor d mode a → forbiddenColor d mode b →
    covered d mode a b
  cap : ∀ a b c, a < n → b < n → c < n → d.below a b → d.below b c →
    ¬forbiddenColor d mode a → ¬forbiddenColor d mode b → ¬forbiddenColor d mode c →
    ¬facing d mode a b c → covered d mode a b ∨ covered d mode b c

theorem lowerExists (lo : Bottom d) (side : Face d .first) (hn : 9 ≤ n) :
    ∃ j < n, d.below j 0 := by
  by_contra bad
  apply notFirst d lo _ hn
  refine ⟨.inr rfl,side.hy,side.pair,side.cap,?_,by intro h; cases h⟩
  intro i hi ne
  change i ≠ 0 at ne
  exact lt_of_le_of_ne (le_of_not_gt (fun h => bad ⟨i,hi,h⟩))
    (side.hy _ _ (by omega : 0 < n) hi ne.symm)

/-- Index maps into the untrimmed bottom drawing. Only the mixed record
    edges and the orientation of a rising suffix-record edge are needed. -/
structure Cross {s : Nat} (p : Drawing s) where
  left : Nat → Nat
  right : Nat → Nat
  leftMono : ∀ i j, i < j → j < m → left i < left j
  range : ∀ i j, i < m → j < n → left i < right j ∧ right j < s
  leftRed : ∀ i, i < m → (p.red (left i) ↔ e.red i)
  rightRed : ∀ i, i < n → (p.red (right i) ↔ d.red i)
  clear : ∀ i j, endRecord e i → startRecord d j → ¬ hidden p (left i) (right j)
  inheritClear : ∀ i k, i < k → k < m → ¬hidden e i k → ¬hidden p (left i) (left k)
  turn : ∀ i k j, i < k → k < m → j < n → e.below i k → ¬p.up (left i) (left k) (right j)

theorem mixedOfCross {s} (p : Drawing s) (bottom : Bottom p) (x : Cross d e p) :
    Mixed d e := by
  constructor
  · intro i j u v r t
    obtain ⟨ij,js⟩ := x.range i j u.1 v.1
    exact x.clear _ _ u v (bottom.pair _ _ ij js ((x.leftRed i u.1).mpr r) ((x.rightRed j v.1).mpr t))
  · intro i k j ik u v w c ri rk rj
    obtain ⟨kj,js⟩ := x.range k j v.1 w.1
    have g := bottom.cap _ _ _ (x.leftMono _ _ ik v.1) kj js
      (mt (x.leftRed i u.1).mp ri) (mt (x.leftRed k v.1).mp rk) (mt (x.rightRed j w.1).mp rj)
      (x.turn i k j ik v.1 w.1 (u.2 k ik v.1))
    exact g.elim (x.inheritClear i k ik v.1 c) (x.clear _ _ v w)

theorem separated (cert : CornerExclusion) (lo : Bottom d) (side : Face d .first)
    (base : Bottom e) (opp : Face e .corner) (mix : Mixed d e)
    (hn : 9 ≤ n) (hm : 22 ≤ m) : False := by
  have r := twoRecords d lo side.hy (by simpa [forbiddenColor] using side.pair)
    (by omega) (lowerExists d lo side hn)
  obtain ⟨low,blue⟩ := lastLowest d e opp.hy (by omega) mix r.1 r.2
  exact notLast e cert base ⟨.inl rfl,opp.hy,opp.pair,opp.cap,low,fun _ => blue⟩ hm

/-- Trimmed sizes for the balanced case. If E lost sites, D was the
    lower group of an overlap and its first site has minimum height. -/
theorem afterTrim (cert : CornerExclusion) (lo : Bottom d) (side : Face d .first)
    (base : Bottom e) (opp : Face e .corner) (mix : Mixed d e)
    (hn : 22 ≤ n + 10) (charge : m < 22 → ∀ i < n, i ≠ 0 → d.below 0 i) : False := by
  by_cases hm : 22 ≤ m
  · exact separated d e cert lo side base opp mix (by omega) hm
  obtain ⟨j,hj,t⟩ := lowerExists d lo side (by omega)
  have nz : j ≠ 0 := fun h => by subst j; exact lt_irrefl _ t
  exact lt_asymm t (charge (by omega) j hj nz)
end FourHoles.CornerGeometry
