module

public import InducedPlanar.PathWitness
public import InducedPlanar.Permutation

@[expose] public section

open SimpleGraph Replay Papers.arxiv_2604_25829

namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V}

def Recorded (G : SimpleGraph V) (ctx : Context) : Prop :=
  ∃ child, Listed (ctx.n+1) ctx.count ctx.targets child ∧ Represents G (ctx.n+1) child

def Resolved (G : SimpleGraph V) (ctx : Context) (g : Nat) : Prop :=
  Represents G (ctx.n+1) g → Recorded G ctx

private theorem consume_sound {ctx : Context} (hn : ctx.n < 20)
    (hf : G.IsInducedSubgraphFree (pathGraph 6)) {g w : Nat} (h : consume ctx g w ≠ 0) :
    w ≠ 0 ∧ Resolved G ctx g := by
  constructor
  · rintro rfl
    dsimp only [consume] at h
    split_ifs at h <;> contradiction
  intro hr
  dsimp only [consume] at h
  split_ifs at h with hw hp hi
  · exact (hf (path_sound hr hp)).elim
  · contradiction
  · simp only [Bool.and_eq_true] at hi
    obtain ⟨hidx,hiso⟩ := hi
    exact ⟨_,⟨_,of_decide_eq_true hidx,rfl⟩,iso_sound (by omega) hr hiso⟩
  · contradiction

/-- Specification of all cuts in one orientation, independent of witnesses,
permutations and the target table. -/
def Cuts (P : Nat → Prop) (n base v first d x y i : Nat) : List Nat → Prop
  | [] => True
  | a::as =>
    let last := bit a
    let l := x + last
    let r := y - last
    let k := i+1
    let test := fun z => P (split base v n l z)
    (2 ≤ k →
      (2*k ≤ d → test r) ∧
      (2*k ≤ d+1 → test (r+first) ∧ test (r+last)) ∧
      (2*k ≤ d+2 → test (r+last+first))) ∧
    Cuts P n base v first d l r k as

def Rotations (P : Nat → Prop) (n base v ns d : Nat) (xs : List Nat) : Nat → Prop
  | 0 => True
  | k+1 => match xs with
    | [] => False
    | a::as => Cuts P n base v (bit a) d 0 ns 0 xs ∧
        Rotations P n base v ns d (as ++ [a]) k

def AllSplits (P : Nat → Prop) (n g v : Nat) : List (List Nat) → Prop
  | [] => v = n
  | rim::rest =>
    let ns := row g v
    let xs := rim.filter fun a => ns &&& bit a != 0
    let base := g - (ns <<< (32*v)) - (deposit ns <<< v)
    rimOK n g v rim = true ∧ 3 ≤ xs.length ∧
      Rotations P n base v ns xs.length xs xs.length ∧ AllSplits P n g (v+1) rest

variable {ctx : Context}

private theorem cuts_sound (hn : ctx.n < 20) (hf : G.IsInducedSubgraphFree (pathGraph 6))
    (base v first d w x y i : Nat) (xs : List Nat)
    (h : cuts ctx base v first d w x y i xs ≠ 0) :
    w ≠ 0 ∧ Cuts (Resolved G ctx) ctx.n base v first d x y i xs := by
  induction xs generalizing w x y i with
  | nil => exact ⟨h,trivial⟩
  | cons a as ih =>
    rw [cuts] at h
    obtain ⟨hw,ht⟩ := ih _ _ _ _ h
    rw [Cuts]
    clear h ih
    have ok : ∀ g w, consume ctx g w ≠ 0 → w ≠ 0 ∧ Resolved G ctx g :=
      fun _ _ => consume_sound hn hf
    dsimp only at hw
    split_ifs at hw <;> grind only

private theorem rotations_sound (hn : ctx.n < 20) (hf : G.IsInducedSubgraphFree (pathGraph 6))
    (base v ns d w : Nat) (xs : List Nat) (k : Nat)
    (h : rotations ctx base v ns d w xs k ≠ 0) :
    w ≠ 0 ∧ Rotations (Resolved G ctx) ctx.n base v ns d xs k := by
  induction k generalizing xs w with
  | zero => exact ⟨h,trivial⟩
  | succ k ih =>
    cases xs with
    | nil => exact (h rfl).elim
    | cons a as =>
      rw [rotations] at h
      obtain ⟨hw,ht⟩ := ih _ _ h
      obtain ⟨hw',hc⟩ := cuts_sound hn hf _ _ _ _ _ _ _ _ _ hw
      exact ⟨hw',hc,ht⟩

private theorem vertices_sound (hn : ctx.n < 20) (hf : G.IsInducedSubgraphFree (pathGraph 6))
    (g v w : Nat) (rims : List (List Nat)) (h : vertices ctx g v w rims = true) :
    w ≠ 0 ∧ AllSplits (Resolved G ctx) ctx.n g v rims := by
  induction rims generalizing v w with
  | nil =>
    simp [vertices] at h
    exact ⟨by omega,h.1⟩
  | cons a as ih =>
    simp only [vertices,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hr,hl⟩,hs⟩ := h
    obtain ⟨hw,ht⟩ := ih _ _ hs
    obtain ⟨hw',hp⟩ := rotations_sound hn hf _ _ _ _ _ _ _ hw
    exact ⟨hw',hr,hl,hp,ht⟩

/-- Pure graph-theoretic obligation. A counterexample child must occur
among the complementary cyclic cuts of its contracted parent. -/
def CyclicCoverage : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {x y : V} (e : G.Adj x y)
    {n g rims}, 4 ≤ n → n < 20 → Nat.card V = n+1 →
    G.IsTopologicallyPlanar → G.IsVertexConnected 3 →
    G.IsInducedSubgraphFree (pathGraph 6) → Safe G x y →
    g < 2^(32*n) → Represents (G.map (merge e)) n g →
    ¬ AllSplits (fun t => ¬ Represents G (n+1) t) n g 0 rims

theorem splitCoverage_of_cyclic (hc : CyclicCoverage) : SplitCoverage := by
  intro V inst G x y e n g rims w count targets hl hn hcard hp h3 hf hs hbound hr h
  let ctx : Context := ⟨n,count,targets⟩
  have hall := (vertices_sound (ctx := ctx) hn hf g 0 w rims h).2
  by_contra hbad
  have hne : ¬ Recorded G ctx := hbad
  have eq : Resolved G ctx = (fun t => ¬ Represents G (n+1) t) := by
    funext t
    exact propext ⟨fun f r => hne (f r),fun f r => (f r).elim⟩
  rw [eq] at hall
  exact hc e hl hn hcard hp h3 hf hs hbound hr hall

end PlanarTuran
