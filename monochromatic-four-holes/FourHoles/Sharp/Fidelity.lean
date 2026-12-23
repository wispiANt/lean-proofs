module
public import FourHoles.Sharp.Profile
public import FourHoles.Sharp.Blocks
@[expose] public section
namespace FourHoles.CornerGeometry
open Corner Atom
open scoped Classical
variable {n : Nat} (d : Drawing n) (m : Mode)

def symbol : List Nat → Atom
  | [0,i,j,k] => t i j k
  | [1,i,j,k] => e i j k
  | [2,i] => r i
  | [3,i,j,k,l] => w i j k l
  | [4,i,j] => x i j
  | [5,i,j] => y i j
  | [6,i,j] => h i j
  | [7,i,j,k] => f i j k
  | _ => r 0

def readLit (s : Store) (u : Nat) : Lit := (symbol (s.row (u / 2)),decide (u % 2 = 0))
noncomputable def assignment (s : Store) (i : Nat) : Bool := decide (interp d m (symbol (s.row i)))

theorem faithful (s : Store) (row : Clause) (ok : Valid d m (row.map (readLit s))) :
    Sat (assignment d m s) row := by
  obtain ⟨u,hu,hv⟩ := ok
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  refine ⟨i,hi,?_⟩
  simp [TrueLit,readLit] at hv
  simp [Holds,assignment,hv]

def basic (n : Nat) : List Nat → List Row
  | [0,i,j,k,l] => if i < j ∧ j < k ∧ k < l ∧ l < n then quartet i j k l else []
  | [1,i,j,k] => if i < j ∧ j < k ∧ k < n then triangles i j k else []
  | [2,i,j] => if i < j ∧ j < n then lowerPair i j else []
  | [3,i,j,k] => if i < j ∧ j < k ∧ k < n then [lowerTriple i j k] else []
  | _ => []

def twoSided (n : Nat) : List Nat → List Row
  | [4,i,j] => if i < j ∧ j < n then upperPair m i j else []
  | [5,i,j,k] => if i < j ∧ j < k ∧ k < n then [upperTriple m i j k] else []
  | _ => []

theorem basicSound (lo : Bottom d) (u) : AllValid d m (basic n u) := by
  unfold basic
  split
  · split
    · exact quartetSound d m (by grind) (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · exact triangleSound d m (by grind) (by grind) (by grind)
    · simp [AllValid]
  · split
    · exact lowerSound d m lo (by grind) (by grind)
    · simp [AllValid]
  · split
    · simp only [AllValid,List.mem_singleton,forall_eq]
      exact lowerCap d m lo (by grind) (by grind) (by grind)
    · simp [AllValid]
  · simp [AllValid]

theorem twoSound (hi : Top d m) (mode : m = .same ∨ m = .different) (u) :
    AllValid d m (twoSided m n u) := by
  unfold twoSided
  split
  · split
    · exact upperSound d m hi mode (by grind) (by grind)
    · simp [AllValid]
  · split
    · simp only [AllValid,List.mem_singleton,forall_eq]
      exact upperCup d m hi (by grind) (by grind) (by grind)
    · simp [AllValid]
  · simp [AllValid]

def checkRows (db s tags : Store) (schema : List Nat → List Row) (i : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (schema (tags.row (i+k))).contains ((db.row (i+k)).map (readLit s)) &&
    checkRows db s tags schema i k

theorem checked {db s tags : Store} {schema : List Nat → List Row}
    (sound : ∀ u, AllValid d m (schema u)) {i k : Nat}
    (ok : checkRows db s tags schema i k = true) (h : Prefix (assignment d m s) db i) :
    Prefix (assignment d m s) db (i+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [checkRows,Bool.and_eq_true,List.contains_iff_mem] at ok
    intro j hj
    by_cases e : j = i+k
    · subst j
      exact faithful d m s _ (sound _ _ ok.1)
    · exact ih ok.2 j (by omega)

def combined (n : Nat) (u : List Nat) := basic n u ++ twoSided m n u

theorem combinedSound (lo : Bottom d) (hi : Top d m) (mode : m = .same ∨ m = .different)
    (u) : AllValid d m (combined m n u) := by
  intro row hr
  rcases List.mem_append.mp hr with l|r
  · exact basicSound d m lo u row l
  · exact twoSound d m hi mode u row r
end FourHoles.CornerGeometry
