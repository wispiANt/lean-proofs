module

public import RainbowP5.EditBound

@[expose] public section

namespace RainbowP5
variable {n : Nat}

theorem distinctVertices (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_finRange,List.getElem_finRange] at eq
  have h := congrArg Fin.val eq
  exact Nat.ne_of_lt lt h

theorem allVertices (x : Fin n) : x ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨x.val,by simp,?_⟩
  rw [List.getElem_finRange]
  rfl

/-- Count each unordered edge once, using the lower-numbered endpoint. -/
noncomputable def unordered (p : Fin n → Fin n → Prop) :=
  square (List.finRange n) fun x y => flag (x.val < y.val ∧ p x y)

noncomputable def Graph.edges (G : Graph (Fin n)) (c : Color) := unordered (G.edge c)

noncomputable def editCount (G H : Graph (Fin n)) (c i : Color) :=
  unordered fun x y => ¬(G.edge c x y ↔ H.edge i x y)

theorem twice (p : Fin n → Fin n → Prop) (hs : ∀ x y, p x y ↔ p y x)
    (hl : ∀ x, ¬p x x) :
    square (List.finRange n) (fun x y => flag (p x y)) = 2*unordered p := by
  let f := fun x y : Fin n => flag (x.val < y.val ∧ p x y)
  have eq : (fun x y => flag (p x y)) = (fun x y => f x y + f y x) := by
    funext x y
    unfold f
    rw [← hs x y]
    by_cases e : x = y
    · subst y; simp [flag,hl]
    · have ne : x.val ≠ y.val := fun he => e (Fin.ext he)
      by_cases h : x.val < y.val
      · simp [flag_ne (show ¬False by simp),h,show ¬ y.val < x.val by omega]
      · simp [flag_ne (show ¬False by simp),h,show y.val < x.val by omega]
  rw [eq,square_add,Nat.two_mul]
  have flip : square (List.finRange n) f =
      square (List.finRange n) (fun x y => f y x) := exchange _ _ f
  rw [← flip]
  rfl

theorem Graph.twice_edges (G : Graph (Fin n)) (c : Color) :
    G.ordered (List.finRange n) c = 2*G.edges c :=
  twice _ (fun _ _ => ⟨G.symm,G.symm⟩) (fun _ h => G.loopless h rfl)

theorem twice_edits (G H : Graph (Fin n)) (c i : Color) :
    distance G H (List.finRange n) c i = 2*editCount G H c i := by
  apply twice
  · intro x y
    rw [show G.edge c x y ↔ G.edge c y x from ⟨G.symm,G.symm⟩,
      show H.edge i x y ↔ H.edge i y x from ⟨H.symm,H.symm⟩]
  · intro x h
    exact h ⟨fun e => (G.loopless e rfl).elim,fun e => (H.loopless e rfl).elim⟩

open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem castTwice (a : Nat) : ((2*a : Nat) : R) = 2*(a:R) := by grind

/-- The conjectured density, with s the nonnegative square root of two. -/
def tau (s : R) := 153-108*s

theorem finiteBounds (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (n : Nat) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ tau s*(n:R)^2 + 24*n) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c : R) + 24*n) := by
  have hr : (2*s)^2 = 8 := by grind
  have hr' : 0 ≤ 2*s := by grind
  have et : tau s = 153-54*(2*s) := by unfold tau; grind
  rw [et]
  constructor
  · intro G free
    simpa only [G.twice_edges,castTwice,List.length_finRange] using
      upper_of_positive pos _ hr hr' G free _ (distinctVertices n)
  · simpa only [Graph.twice_edges,castTwice,List.length_finRange] using
      lower _ hr hr' _ (distinctVertices n)

theorem finiteStability (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (hn : 0 < n)
    (G : Graph (Fin n)) (free : G.Free) (D : R) (hd : 0 ≤ D)
    (h : ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c:R) + D) :
    ∃ (c : Color) (m : Nat) (u : Fin n → Color),
      ((3+2*s)*(m:R) ≤ (n:R) ∧ (n:R) < (3+2*s)*((m:R)+1)) ∧
      (∀ i, groupSize (List.finRange n) u i = sizes n m i) ∧
      ∀ i, 2*(editCount G (figure u) (other c i) i : R) ≤
        36000000*(D+144*(n:R)) := by
  have hr : (2*s)^2 = 8 := by grind
  have hr' : 0 ≤ 2*s := by grind
  have et : tau s = 153-54*(2*s) := by unfold tau; grind
  rw [et] at h
  have result := editBoundOfPositive pos _ hr hr' G free _ (distinctVertices n)
    (by simpa) D hd (by simpa only [G.twice_edges,castTwice,List.length_finRange] using h)
  simpa only [twice_edits,castTwice,List.length_finRange] using result

end RainbowP5
