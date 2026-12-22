module

public import EH25.SweepDelete

/-! A local game at each repetition, with arbitrary public dependence of
strategies. Deleted positions are simulated privately. -/

@[expose] public section
namespace EH25.SweepCodes
open SweepOrder SweepRamsey
variable {A D U Z B C S X : Type} {m n : Nat} {r s : Raw A D U}

def put (f : Nat → X) (i : Nat) (a : X) : Nat → X := fun j => if j = i then a else f j

def Agree (e : Emb m n) (f g : Nat → X) := ∀ i, i < m → f (e.atPos i) = g i

theorem Agree.keep {e : Emb m n} {f g : Nat → X} (h : Agree e f g) {j : Nat}
    (hj : j < m) (a : X) : Agree e (put f (e.atPos j) a) (put g j a) := by
  intro i hi
  by_cases eq : i = j
  · simp [put,eq]
  · have ne : e.atPos i ≠ e.atPos j := fun p => eq (inj_pos e hi hj p)
    simp [put,eq,ne,h i hi]

theorem Agree.skip {e : Emb m n} {f g : Nat → X} (h : Agree e f g) {x : Event A}
    (p : down e x = none) (a : X) : Agree e (put f x.1 a) g := by
  intro i hi
  simp [put,down_miss p hi,h i hi]

/-- All operations of one repetition, with U its refinement label. The
dummy answer convention is included in the nonemptiness requirement. -/
structure Local (A U Z B C S : Type) where
  game : U → Game A Z B C S
  startC : U → C
  startS : U → S
  live : ∀ u a c, ∃ b, (game u).legal a c b

namespace Local
variable (g : Local A U Z B C S)

def many (r : Raw A D U) : Game (Event A) Z B (Nat → C) (Nat → S) where
  legal x c b := (g.game (r.label x.1)).legal x.2 (c x.1) b
  update x c b := put c x.1 ((g.game (r.label x.1)).update x.2 (c x.1) b)
  save x c h z b := put h x.1 ((g.game (r.label x.1)).save x.2 (c x.1) (h x.1) z b)

theorem delete_play {e : Emb m n} (p : Induced r s e)
    (goal goal' : (Nat → C) → (Nat → S) → Prop)
    (drop : ∀ c d h k, Agree e c d → Agree e h k → goal c h → goal' d k)
    (xs : List (Event A)) (c d : Nat → C) (h k : Nat → S)
    (ac : Agree e c d) (ah : Agree e h k)
    (win : (g.many r).play xs goal c h) :
    (g.many s).play (xs.filterMap (down e)) goal' d k := by
  induction xs generalizing c d h k with
  | nil => exact drop c d h k ac ah win
  | cons x xs ih =>
    obtain ⟨z,ok⟩ := win
    cases eq : down e x with
    | none =>
      rw [List.filterMap_cons_none eq]
      obtain ⟨b,hb⟩ := g.live (r.label x.1) x.2 (c x.1)
      exact ih _ _ _ _ (ac.skip eq _) (ah.skip eq _) (ok b hb)
    | some y =>
      obtain ⟨hy,rfl⟩ := (down_iff e x y).mp eq
      rw [List.filterMap_cons_some eq,Game.play]
      refine ⟨z,fun b hb => ?_⟩
      have same : (g.many r).legal (liftPos e y) c b := by
        simpa only [many,liftPos,p.label _ hy,ac _ hy] using hb
      have uc : Agree e ((g.many r).update (liftPos e y) c b) ((g.many s).update y d b) := by
        simp only [many,liftPos,p.label _ hy,ac _ hy]
        exact ac.keep hy _
      have uh : Agree e ((g.many r).save (liftPos e y) c h z b)
          ((g.many s).save y d k z b) := by
        simp only [many,liftPos,p.label _ hy,ac _ hy,ah _ hy]
        exact ah.keep hy _
      exact ih _ _ _ _ uc uh (ok b same)

end Local

/-- W is a common terminal witness and V a private witness for each
repetition. Local tests may inspect the entire internal slope table.
The pair test reads both records, witnesses, and all cross comparisons. -/
structure Tests (A D U C S W V : Type) where
  unary : Unary A D U → C → S → W → V → Prop
  binary : Edge A D → U → U → C → C → S → S → W → V → V → Prop

namespace Tests
variable {W V : Type} (t : Tests A D U C S W V)

def goal (n : Nat) (r : Raw A D U) (c : Nat → C) (h : Nat → S) :=
  ∃ (w : W) (v : Nat → V),
    (∀ i, i < n → t.unary (r.single i) (c i) (h i) w (v i)) ∧
    ∀ i j, i < j → j < n → t.binary (r.cross i j) (r.label i) (r.label j)
      (c i) (c j) (h i) (h j) w (v i) (v j)

theorem drop {e : Emb m n} (p : Induced r s e) (c d : Nat → C) (h k : Nat → S)
    (ac : Agree e c d) (ah : Agree e h k) (ok : t.goal n r c h) : t.goal m s d k := by
  obtain ⟨w,v,un,bi⟩ := ok
  have pair (i j) (hi : i < m) (hj : j < m) : r.pair (e.atPos i) (e.atPos j) = s.pair i j :=
    Prod.ext (funext fun a => p.chron (i,a.1) (j,a.2) hi hj)
      (funext fun a => p.sl (i,a.1) (j,a.2) hi hj)
  refine ⟨w,fun i => v (e.atPos i),?_,?_⟩
  · intro i hi
    simpa only [Raw.single,p.label i hi,pair i i hi hi,ac i hi,ah i hi] using
      un _ (e.inside i hi)
  · intro i j ij hj
    have hi := Nat.lt_trans ij hj
    simpa only [Raw.cross,pair i j hi hj,pair j i hj hi,p.label i hi,p.label j hj,
      ac i hi,ac j hj,ah i hi,ah j hj] using bi _ _ (e.inc i j ij hj) (e.inside j hj)

end Tests
end EH25.SweepCodes
