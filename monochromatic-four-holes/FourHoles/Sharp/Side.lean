module
public import FourHoles.Sharp.Vertical
@[expose] public section
namespace FourHoles.CornerGeometry
open Atom
variable {n i j k : Nat} (d : Drawing n) (m : Mode)
def lowIndex (m : Mode) (n : Nat) := if m = .corner then n-1 else 0
structure Side : Prop where
  mode : m = .corner ∨ m = .first
  hy : distinctY d
  pair : ∀ a b, a < n → b < n → d.below a b → forbiddenColor d m a → forbiddenColor d m b →
    covered d m a b
  cap : ∀ a b c, a < n → b < n → c < n → d.below a b → d.below b c →
    ¬forbiddenColor d m a → ¬forbiddenColor d m b → ¬forbiddenColor d m c →
    ¬facing d m a b c → covered d m a b ∨ covered d m b c
  low : ∀ a, a < n → a ≠ lowIndex m n → d.below (lowIndex m n) a
  blue : m = .corner → ¬ d.red (n-1)

def sidePair (n a b : Nat) : List Row :=
  let extra := neg (h a b) :: ((List.range n).filter fun c => c != a && c != b).map
    (fun c => pos (f a b c))
  let u := inv (lessY a b)
  let v := inv (color m a)
  let w := inv (color m b)
  [extra, if m = .corner then [u,v,w,pos (h a b)] else [v,w,u,pos (h a b)]]
def sideTriple (a b c : Nat) : Row :=
  [color m a,color m b,color m c,inv (lessY a b),inv (lessY b c),pos (h a b),
   pos (h b c),direction m a b c]

theorem sidePairSound (s : Side d m) (a : i < n) (b : j < n) (ab : i ≠ j) :
    AllValid d m (sidePair m n i j) := by
  have p := s.pair i j a b
  have hh := lessSound d m s.hy a b ab
  simp [sidePair,AllValid,interp]
  constructor
  · apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨k,kn,ki,kj,u⟩ := not_not.mp h
    refine ⟨pos (f i j k),List.mem_map.mpr ⟨k,?_,rfl⟩,(positive _ _ _).mpr u⟩
    simp [kn,ki,kj]
  · split <;> simp [interp,hh] <;> grind only

theorem sideTripleSound (s : Side d m) (a : i < n) (b : j < n) (c : k < n) (ab : i ≠ j)
    (ac : i ≠ k) (bc : j ≠ k) : Valid d m (sideTriple m i j k) := by
  have p := s.cap i j k a b c
  simp [sideTriple,interp,lessSound d m s.hy a b ab,lessSound d m s.hy b c bc,
    directionSound d m a b c ab ac bc]
  grind only

def extra (n : Nat) : List Nat → List Row
  | [6,a,b,c] => if a < b ∧ b < c ∧ c < n then yTriple a b c else []
  | [7,a,b,c] => if a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then yWitness m a b c else []
  | [8,a,b] => if a < n ∧ b < n ∧ a ≠ b then sidePair m n a b else []
  | [9,a,b,c] => if a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then [sideTriple m a b c] else []
  | [10] => if m = .corner then [[neg (r (n-1))]] else []
  | [11,a] => if a < n ∧ a ≠ lowIndex m n then [[lessY (lowIndex m n) a]] else []
  | _ => []

theorem extraSound (s : Side d m) (u) : AllValid d m (extra m n u) := by
  unfold extra
  split
  · split
    · exact ySound d m (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · exact witnessSound d m s.hy s.mode (by grind) (by grind) (by grind)
        (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · exact sidePairSound d m s (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · simp only [AllValid,List.mem_singleton,forall_eq]
      exact sideTripleSound d m s (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · simp [AllValid,interp,s.blue (by assumption)]
    · simp [AllValid]
  · split
    · rename_i a ha
      have l : lowIndex m n < n := by unfold lowIndex; split <;> omega
      simp [AllValid,lessSound d m s.hy l ha.1 ha.2.symm,s.low _ ha.1 ha.2]
    · simp [AllValid]
  · simp [AllValid]

def angled (n : Nat) (u : List Nat) := basic n u ++ extra m n u
theorem angledSound (lo : Bottom d) (s : Side d m) (u) : AllValid d m (angled m n u) := by
  intro row hr
  rcases List.mem_append.mp hr with l|r
  · exact basicSound d m lo u row l
  · exact extraSound d m s u row r
end FourHoles.CornerGeometry
