module

public import EH26.FrameSymbols

/-! The anchored description produces genuine order checks for the
imported pivot verifier, with arbitrary repeated and common labels. -/

@[expose] public section
namespace EH26.Frame.Symbols
open Lean.Grind Std Erdos838.Group
variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
variable {A B V S : Type} {D : B → I → I → G} {H : Anchors D} {common : A → G}

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
/-- Any finite word embeds strictly into the interval. -/
theorem embed (H : Anchors D) (n : Nat) :
    ∃ f : Nat → I, (∀ i, i < n → H.Inside (f i)) ∧
      ∀ i j, i < j → j < n → f i < f j := by
  induction n with
  | zero => exact ⟨fun _ => H.l,by intros; omega,by intros; omega⟩
  | succ n ih =>
    obtain ⟨f,inside,inc⟩ := ih
    have step : ∃ y, H.Inside y ∧ ∀ i, i < n → f i < y := by
      by_cases empty : n = 0
      · obtain ⟨y,ly,yr⟩ := H.dense _ _ H.room
        exact ⟨y,⟨ly,yr⟩,by intros; omega⟩
      have last := inside (n-1) (by omega)
      obtain ⟨y,ly,yr⟩ := H.dense _ _ last.2
      refine ⟨y,⟨Preorder.lt_trans last.1 ly,yr⟩,?_⟩
      intro i hi
      by_cases eq : i = n-1
      · rwa [eq]
      exact Preorder.lt_trans (inc _ _ (by omega) (by omega)) ly
    obtain ⟨y,hy,all⟩ := step
    refine ⟨fun i => if i = n then y else f i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact hy
      · exact inside i (by omega)
    intro i j ij jn
    dsimp only
    rw [if_neg (by omega : i ≠ n)]
    split
    · exact all i (by omega)
    · exact inc i j ij (by omega)

noncomputable def reading (H : Anchors D) (common : A → G) (p q : I) (sign : V → S) :
    Reading (A ⊕ B) V S where
  above _ := above H common p q
  sign := sign

theorem orders (s : Symbols H common) {p q : I} (hp : H.Inside p) (hq : H.Inside q)
    (pq : p < q) (sign : V → S) (n : Nat) :
    OrderChecks (reading H common p q sign) n := by
  obtain ⟨f,inside,inc⟩ := embed H n
  let sizeAt := fun x : (A ⊕ B) × Nat => size H common x.1 (f x.2)
  have ord (i j : Nat) (hi : i < n) (hj : j < n) : i < j ↔ f i < f j := by
    refine ⟨fun ij => inc i j ij hj,?_⟩
    intro lt
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact h
    · subst i
      exact False.elim (Preorder.lt_irrefl _ lt)
    exact False.elim (Preorder.not_gt_of_lt lt (inc _ _ h hi))
  have iff (b : Bool) (x y : (A ⊕ B) × Nat) (hx : x.2 < n) (hy : y.2 < n) :
      (reading H common p q sign).beats b x y = true ↔
        Tiny (sizeAt y) (sizeAt x) ∨ (Comparable (sizeAt y) (sizeAt x) ∧ y.2 < x.2) :=
    s.above_iff hp hq pq (inside _ hx) (inside _ hy)
      ⟨ord _ _ hx hy,ord _ _ hy hx⟩ x.1 y.1
  constructor
  · intro b x hx
    rw [← Bool.not_eq_true,iff b x x hx hx]
    rintro (t|⟨_,e⟩)
    · exact t.asymm t
    exact Nat.lt_irrefl _ e
  · intro b x y hx hy
    rw [iff b x y hx hy,iff b y x hy hx]
    by_cases tie : Comparable (sizeAt y) (sizeAt x)
    · have e : y.1 = x.1 := s.labels (inside _ hy) (inside _ hx) _ _ tie
      rcases Nat.lt_trichotomy y.2 x.2 with lt | eq | gt
      · exact .inl (.inr ⟨tie,lt⟩)
      · exact .inr (.inl (Prod.ext e.symm eq.symm))
      · exact .inr (.inr (.inr ⟨tie.symm,gt⟩))
    exact (dichotomy tie).elim (fun h => .inl (.inl h)) (fun h => .inr (.inr (.inl h)))
  · intro b x y z hx hy hz
    rw [iff b x y hx hy,iff b y z hy hz,iff b x z hx hz]
    rintro (t|⟨t,t'⟩) (u|⟨u,u'⟩)
    · exact .inl (u.trans t)
    · exact .inl (t.left u.1)
    · exact .inl (u.right t.1)
    · exact .inr ⟨u.trans t,Nat.lt_trans u' t'⟩

end EH26.Frame.Symbols
