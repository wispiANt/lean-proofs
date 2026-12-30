module

public import Spanning.EulerLocalCount
public import Spanning.EulerUnion
public import Spanning.EulerBad
public import Spanning.EulerTarget

@[expose] public section
namespace Spanning.Euler
open Classical
variable {n k : Nat} {P X : List (Fin n)} {D : Digraph n}

def sites (n : Nat) := none :: (List.finRange n).map some

theorem sites_all (x : Option (Fin n)) : x ∈ sites n := by
  cases x <;> simp [sites]

theorem sites_nd (n : Nat) : (sites n).Nodup :=
  List.nodup_cons.mpr ⟨by simp,some_nodup (List.nodup_finRange n)⟩

noncomputable def base (D : Digraph n) (P : List (Fin n)) : List (Token n) → Nat :=
  charge Prod.fst (tokenHalf D P) (sites n) (fun _ => 1)

def Risk (D : Digraph n) (P : List (Fin n)) (k : Nat) (X : List (Fin n)) (s : List (Token n)) :=
  (∀ i ∈ X, tokenHalf D P (some i) ≤ k + X.length - 1) ∧
    (locked D X).length ≤ k-1 ∧ Fails D X k s

variable (sc : Semicomplete D) (np : P.Nodup)
    (inside : ∀ i j, D i j → D j i → i ∈ P ∧ j ∈ P)
    (degree : ∀ i ∈ P, 2*k-2 ≤ indeg D i ∧ 2*k ≤ weight D i)

include sc np inside in
theorem even_tokens : EvenAt Prod.fst (tokenHalf D P) (sites n) (tokens D P) := by
  intro i _
  have q := tokens_even sc np inside i
  have fe : (fun x : Token n => @decide (x.fst = i) (Classical.propDecidable _)) = atSite Prod.fst i := by
    funext x
    simp [atSite]
  unfold tokenHalf countAt
  rw [← fe]
  exact q

include sc np inside degree in
theorem risk_bound {d c : Nat} (sub : X ⊆ P) (nx : X.Nodup)
    (lo : 3 ≤ X.length) (hi : X.length ≤ k)
    (budget : d * top k X.length ≤ c * bottom k X.length) :
    d * binom (3*k) X.length *
      pairSum (tokens D P) (fun s => if Risk D P k X s then base D P s else 0)
      ≤ c * pairSum (tokens D P) (base D P) := by
  let W := (sites n).filter fun i => decide (i ∉ X.map some)
  have mw (i) : i ∈ W ↔ i ∉ X.map some := by simp [W,sites_all]
  by_cases valid : (∀ i ∈ X, tokenHalf D P (some i) ≤ k + X.length - 1) ∧
      (locked D X).length ≤ k-1
  case neg =>
    have no (s) : ¬ Risk D P k X s := fun r => valid ⟨r.1,r.2.1⟩
    simp [no,pairSum_const]
  obtain ⟨E,I,pm,si,_,ins,inc,ext⟩ := euler_partition sc np inside nx mw
  have eq : (fun s => if Risk D P k X s then base D P s else 0) =
      charge Prod.fst (tokenHalf D P) (sites n) (fun s => flag D X k (off Prod.fst W s)) := by
    funext s
    have iff' := fails_off (D := D) (k := k) (s := s) mw
    unfold Risk base charge flag
    split <;> split <;> (try split) <;> (try split) <;> grind
  rw [eq]
  have sf : Symmetric (flag D X k) := by
    intro s t p
    simp only [flag,fails_tokens_perm p]
  apply expose (a := 2^saving k X.length) (b := 2^loss k X.length) (M := k+X.length-1)
    sf pm (fun i => by rw [mw]; have := sites_all i; grind)
    (fun i hi out => (mw i).mp out hi) (fun x hx => (ins x hx).1)
    ((sites_nd n).filter _) (some_nodup nx) (even_tokens sc np inside)
    (fun _ _ => sites_all _) _ (Nat.pow_pos (by decide))
  · rw [List.length_map,Nat.mul_assoc d]
    exact budget
  · intro R pr
    obtain ⟨ne,ex⟩ := ext R pr
    exact local_count sc nx (fun i ix => (degree i (sub ix)).1) lo hi valid.2 si ins inc ne ex
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact valid.1 j hj

end Spanning.Euler
