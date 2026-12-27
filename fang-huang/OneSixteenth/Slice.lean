module
public import OneSixteenth.Walk

@[expose] public section

/-! Reuse the logarithm bounds from one checked rotation across many lines.
Each slice includes both endpoints. The kernel recomputes all intermediate
steps and the exact list of integer bounds before use. -/
namespace FangHuang.Slice

structure Block where
  start : ℕ
  count : ℕ
  x : ℤ
  y : ℤ
  xf : ℤ
  yf : ℤ
  values : List ℕ

def traceOK (c s xf yf : ℤ) : List ℕ → ℤ → ℤ → Bool
  | [], x, y => decide (x = xf) && decide (y = yf)
  | L :: ls, x, y => fZ (rx c s x y) fun a => fZ (ry c s x y) fun b =>
    decide (logL (max x.natAbs a.natAbs + 5400000) = L) && traceOK c s xf yf ls a b

def valid (k : ℕ) (b : Block) : Bool :=
  decide (b.values.length = b.count) && traceOK (cosC k) (sinC k) b.xf b.yf b.values b.x b.y

def sweep (k : ℕ) (ds : List LineD) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, L :: ls => ds.all (lineOK k m L) && sweep k ds (m+1) ls

def pass (k : ℕ) (b : Block) (l : List LineD) : Bool :=
  sweep k (l.filter fun d => decide (d.1 < b.start + b.count ∧ b.start < d.2.1)) b.start b.values

theorem stitch (k : ℕ) (l ds : List LineD) (n : ℕ) (xf yf : ℤ)
    (ls : List ℕ) (m : ℕ) (x y : ℤ)
    (active : ∀ d ∈ l, d.1 < m + ls.length → m < d.2.1 → d ∈ ds)
    (hv : traceOK (cosC k) (sinC k) xf yf ls x y = true)
    (hp : sweep k ds m ls = true)
    (ht : walk (fun i z => l.all (lineOK k i z)) (cosC k) (sinC k) n (m+ls.length) xf yf = true) :
    walk (fun i z => l.all (lineOK k i z)) (cosC k) (sinC k) (ls.length+n) m x y = true := by
  induction ls generalizing m x y with
  | nil =>
    simp only [traceOK, Bool.and_eq_true, decide_eq_true_eq] at hv
    simpa [hv.1, hv.2] using ht
  | cons L ls ih =>
    simp only [traceOK, fZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [sweep, Bool.and_eq_true] at hp
    rw [List.length_cons, Nat.succ_add, walk]
    simp only [fZ_eq, fN_eq, hv.1, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro d hd
      by_cases h : m < d.1
      · simp [lineOK, h]
      by_cases h' : d.2.1 ≤ m
      · simp [lineOK, h']
      exact List.all_eq_true.mp hp.1 d (active d hd (by simp; omega) (by omega))
    · refine ih (m+1) _ _ ?_ hv.2 hp.2 ?_
      · intro d hd h h'
        exact active d hd (by rw [List.length_cons]; omega) (by omega)
      · rw [List.length_cons, show m + (ls.length + 1) = m + 1 + ls.length by omega] at ht
        exact ht

theorem join (k : ℕ) (b : Block) (l : List LineD) (n : ℕ)
    (hv : valid k b = true) (hp : pass k b l = true)
    (ht : walk (fun i z => l.all (lineOK k i z)) (cosC k) (sinC k) n
      (b.start+b.count) b.xf b.yf = true) :
    walk (fun i z => l.all (lineOK k i z)) (cosC k) (sinC k) (b.count+n) b.start b.x b.y = true := by
  rw [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [← hv.1] at ht ⊢
  unfold pass at hp
  refine stitch k l _ n b.xf b.yf b.values b.start b.x b.y ?_ hv.2 hp ht
  intro d hd h h'
  rw [List.mem_filter, decide_eq_true_eq, ← hv.1]
  exact ⟨hd, h, h'⟩

end FangHuang.Slice
