module

public import Alspach.SofCheck

@[expose] public section

/-!
# S123H checker: V §6.2 (Lemma 9, `⟨{1,2,3}⟩_n` with one `k`-cycle and one Hamilton cycle)

Bryant–Horsley–Pettersson (arXiv:1204.3709) §6.2 builds decompositions of the strip
`J_n = J^{1,2,3}_n` (`edges .s3 n`) from pieces on four related graphs (V p. 47-51):

* `L_y = J_y + {y,y+1}, {y+1,y+2}` (`lGraph`): cycles, a path `A` (`k` edges, ends `y`, `y+1`) and a
  path `B` (`y-1` edges, ends `y+1`, `y+2`, avoiding `0, 1, 2`): `L_y → M, k⁺, (y-1)H` (`LSide`);
* `P_y = J_y - {0,1}, {1,2} + {y,y+1}, {y+1,y+2}` (`pGraph`): four paths (`PSide`);
* `Q_y = J_y - {0,1}, {1,2}` (`qGraph`): two paths (`QSide`);
* `R_y = J_y + {0,2}` (`rGraph`): one path (`RSide`).

`checkPieces` checks cycles plus paths against such an edge list, with soundness
`isPieceDecomp_of_checkPieces`. `HasJH n k M` is V's `J_n → M, k, nH` together with Lemma 84's
separation condition (no cycle contains both `i` and `i + n`, `i < 3`), which is what folding
`J_n → ⟨{1,2,3}⟩_n` needs. All data files `Alspach/S123HData*.lean` close by `decide +kernel`.
-/

namespace Alspach.JFW

open Finset

/-! ## The piece graphs, as edge lists -/

/-- `L_y`: the strip plus `{y,y+1}` and `{y+1,y+2}`. -/
def lGraph (y : ℕ) : List (Sym2 ℕ) := jList .s3 y ++ [s(y, y + 1), s(y + 1, y + 2)]

/-- `Q_y`: the strip without `{0,1}` and `{1,2}` (for `y ≥ 2` the first four listed edges are
`{0,1}, {1,3}, {0,3}, {1,2}`). -/
def qGraph (y : ℕ) : List (Sym2 ℕ) := s(1, 3) :: s(0, 3) :: (jList .s3 y).drop 4

/-- `P_y`: `Q_y` plus `{y,y+1}` and `{y+1,y+2}`. -/
def pGraph (y : ℕ) : List (Sym2 ℕ) := qGraph y ++ [s(y, y + 1), s(y + 1, y + 2)]

/-- `R_y`: the strip plus `{0,2}`. -/
def rGraph (y : ℕ) : List (Sym2 ℕ) := s(0, 2) :: jList .s3 y

/-! ## Decompositions into cycles and paths -/

/-- `cs` (cycles) and `ps` (paths) use every edge of the repeat-free list `L` exactly once. -/
structure IsPieceDecomp (L : List (Sym2 ℕ)) (cs ps : List (List ℕ)) : Prop where
  isCycle : ∀ c ∈ cs, IsCycleList c
  pathNodup : ∀ p ∈ ps, p.Nodup
  perm : (edgesOf cs ++ ps.flatMap pathEdges).Perm L
  nodup : L.Nodup

def checkPieces (L : List (Sym2 ℕ)) (cs ps : List (List ℕ)) : Bool :=
  cs.all (fun c => decide (IsCycleList c)) && ps.all (fun p => decide p.Nodup) &&
    decide (((edgesOf cs ++ ps.flatMap pathEdges).map nkey).Perm (L.map nkey)) &&
    decide ((L.map nkey).Nodup)

theorem isPieceDecomp_of_checkPieces {L : List (Sym2 ℕ)} {cs ps : List (List ℕ)}
    (h : checkPieces L cs ps = true) : IsPieceDecomp L cs ps := by
  simp only [checkPieces, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hp⟩, hperm⟩, hn⟩ := h
  exact ⟨hc, hp, perm_of_map_nkey hperm, hn.of_map _⟩

/-! ## Side conditions (V p. 47-51) -/

/-- The path `p` has ends `a` and `b` (in either order). -/
def Ends (p : List ℕ) (a b : ℕ) : Prop :=
  (p.head? = some a ∧ p.getLast? = some b) ∨ (p.head? = some b ∧ p.getLast? = some a)

instance (p : List ℕ) (a b : ℕ) : Decidable (Ends p a b) := by unfold Ends; infer_instance

/-- `L_y → M, k⁺, (y-1)H`: `A` has `k` edges and ends `y, y+1`; `B` has `y-1` edges, ends
`y+1, y+2` and avoids `0, 1, 2`. -/
def LSide (y k : ℕ) (A B : List ℕ) : Prop :=
  Ends A y (y + 1) ∧ A.length = k + 1 ∧ Ends B (y + 1) (y + 2) ∧ B.length = y ∧
    0 ∉ B ∧ 1 ∉ B ∧ 2 ∉ B

instance (y k : ℕ) (A B : List ℕ) : Decidable (LSide y k A B) := by unfold LSide; infer_instance

/-- `P_y → M, k'⁺, yH`: `A₁, A₂` vertex-disjoint with ends `{0,1,y,y+1}`, `A₁` from `0` to `y` or
`y+1`, `k'` edges in all, avoiding `2`; `B₁, B₂` vertex-disjoint with ends `{1,2,y+1,y+2}`, `B₁`
from `1` to `y+1` or `y+2`, `y` edges in all, avoiding `0`. -/
def PSide (y k : ℕ) (A₁ A₂ B₁ B₂ : List ℕ) : Prop :=
  ((Ends A₁ 0 y ∧ Ends A₂ 1 (y + 1)) ∨ (Ends A₁ 0 (y + 1) ∧ Ends A₂ 1 y)) ∧
    (∀ v ∈ A₁, v ∉ A₂) ∧ 2 ∉ A₁ ∧ 2 ∉ A₂ ∧ A₁.length + A₂.length = k + 2 ∧
    ((Ends B₁ 1 (y + 1) ∧ Ends B₂ 2 (y + 2)) ∨ (Ends B₁ 1 (y + 2) ∧ Ends B₂ 2 (y + 1))) ∧
    (∀ v ∈ B₁, v ∉ B₂) ∧ 0 ∉ B₁ ∧ 0 ∉ B₂ ∧ B₁.length + B₂.length = y + 2

instance (y k : ℕ) (A₁ A₂ B₁ B₂ : List ℕ) : Decidable (PSide y k A₁ A₂ B₁ B₂) := by
  unfold PSide; infer_instance

/-- `Q_y → M, k'⁺, (y+1)H`: `A` from `0` to `1` with `k'` edges avoiding `2, y, y+1, y+2`; `B`
from `1` to `2` with `y+1` edges, avoiding `0` and using `{y, y+2}`. -/
def QSide (y k : ℕ) (A B : List ℕ) : Prop :=
  Ends A 0 1 ∧ A.length = k + 1 ∧ 2 ∉ A ∧ y ∉ A ∧ y + 1 ∉ A ∧ y + 2 ∉ A ∧
    Ends B 1 2 ∧ B.length = y + 2 ∧ 0 ∉ B ∧ s(y, y + 2) ∈ pathEdges B

instance (y k : ℕ) (A B : List ℕ) : Decidable (QSide y k A B) := by unfold QSide; infer_instance

/-- `R_y → M, yH`: `A` from `0` to `2` with `y+1` edges, avoiding `1` and using `{y, y+2}`. -/
def RSide (y : ℕ) (A : List ℕ) : Prop :=
  Ends A 0 2 ∧ A.length = y + 2 ∧ 1 ∉ A ∧ s(y, y + 2) ∈ pathEdges A

instance (y : ℕ) (A : List ℕ) : Decidable (RSide y A) := by unfold RSide; infer_instance

/-! ## `J_n → M, k, nH` (V p. 49) with the separation condition of Lemma 84 -/

/-- The `k`-cycle has length `k`; the `n`-cycle `h` avoids `0, 1, 2` and uses `{n, n+2}`. -/
def HSide (n k : ℕ) (kc h : List ℕ) : Prop :=
  kc.length = k ∧ h.length = n ∧ 0 ∉ h ∧ 1 ∉ h ∧ 2 ∉ h ∧ s(n, n + 2) ∈ cycleEdges h

instance (n k : ℕ) (kc h : List ℕ) : Decidable (HSide n k kc h) := by
  unfold HSide; infer_instance

/-- No cycle contains both `i` and `i + n` for `i ∈ {0, 1, 2}` (so folding keeps them cycles). -/
def Sep (n : ℕ) (cs : List (List ℕ)) : Prop :=
  ∀ c ∈ cs, ¬ (0 ∈ c ∧ n ∈ c) ∧ ¬ (1 ∈ c ∧ n + 1 ∈ c) ∧ ¬ (2 ∈ c ∧ n + 2 ∈ c)

instance (n : ℕ) (cs : List (List ℕ)) : Decidable (Sep n cs) := by unfold Sep; infer_instance

/-- V's `J_n → M, k, nH` with Lemma 84's separation condition: small cycles `cs` with lengths a
reordering of `M`, a `k`-cycle and an `n`-cycle `h`, decomposing `J_n`. -/
def HasJH (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), ∃ kc h : List ℕ, IsDecomp (edges .s3 n) (cs ++ [kc, h]) ∧
    HSide n k kc h ∧ Sep n (cs ++ [kc, h]) ∧ (cs.map List.length).Perm M

/-- One certificate gives `HasJH`: the decomposition is re-checked by the kernel. -/
theorem hasJH_of_check {n k : ℕ} {M : List ℕ} (cs : List (List ℕ)) (kc h : List ℕ)
    (hc : checkCover (cs ++ [kc, h]) (jList .s3 n) = true)
    (hs : HSide n k kc h ∧ Sep n (cs ++ [kc, h])) (hl : cs.map List.length = M) : HasJH n k M :=
  ⟨cs, kc, h, isDecomp_strip hc, hs.1, hs.2, hl ▸ List.Perm.refl _⟩

end Alspach.JFW
