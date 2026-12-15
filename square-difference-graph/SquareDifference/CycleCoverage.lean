module

public import Mathlib
public import SquareDifference.SupportCount

@[expose] public section

/-!
# Every short square cycle is encoded

For the square-difference graph on `ℤ` and a vertex set `U` of diameter at most `B²`, every simple
cycle of length at most `g` inside `U` has its support in `supportFamily B U g` (the `hcyc` premise
of `select_delete`).

Route: rotate the cycle to the maximum `m` of its support (`Walk.rotate`), split off the two edges
at `m`, and decode the middle path `x₁ → … → x_{ℓ-1}` into signed square steps (`walk_steps`). The
endpoints are `m - a²` and `m - b²`, so the step sum is `a² - b²`, nonzero by simplicity.
-/

namespace Alweiss

open SimpleGraph

/-! ## Step 1: lists from successive differences -/

/-- Successive differences `[x₁ - x₀, x₂ - x₁, …]` of a list. -/
def diffs : List ℤ → List ℤ
  | x :: y :: t => (y - x) :: diffs (y :: t)
  | _ => []

/-- A nonempty list is the `scanl (+)` of its successive differences from its head; the steps sum
to last minus first and there is one fewer step than vertices. -/
theorem diffs_spec : ∀ (x : ℤ) (t : List ℤ),
    (diffs (x :: t)).scanl (· + ·) x = x :: t ∧
      (diffs (x :: t)).sum = (x :: t).getLast (List.cons_ne_nil x t) - x ∧
      (diffs (x :: t)).length = t.length
  | x, [] => by simp [diffs]
  | x, y :: t => by
    obtain ⟨h1, h2, h3⟩ := diffs_spec y t
    have e : x + (y - x) = y := by ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [diffs, List.scanl_cons, e, h1]
    · simp only [diffs, List.sum_cons, h2, List.getLast_cons_cons]
      ring
    · simp [diffs, h3]

/-- An edge inside `U` is a signed square step `±j²` with `1 ≤ j ≤ B`. -/
theorem sq_step {G : SimpleGraph ℤ} (hG : ∀ x y, G.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2)
    {B : ℕ} {U : Finset ℤ} (hU : ∀ x ∈ U, ∀ y ∈ U, (x - y).natAbs ≤ B ^ 2)
    {x y : ℤ} (hx : x ∈ U) (hy : y ∈ U) (h : G.Adj x y) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧ (y - x = (j : ℤ) ^ 2 ∨ y - x = -((j : ℤ) ^ 2)) := by
  obtain ⟨d, hd, hdx⟩ := (hG x y).mp h
  have hb : |y - x| ≤ (B : ℤ) ^ 2 := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hU y hy x hx
  have habs : |y - x| = (d.natAbs : ℤ) ^ 2 := by rw [abs_sub_comm, hdx, Int.natAbs_sq]
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_, (abs_eq (by positivity)).mp habs⟩
  have h0 : (0 : ℤ) ≤ (d.natAbs : ℤ) := by positivity
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := by positivity
  have hle : (d.natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 := by rw [← habs]; exact hb
  have : (d.natAbs : ℤ) ≤ (B : ℤ) := by nlinarith
  exact_mod_cast this

/-- A neighbour `x ≤ m` of `m` inside `U` is `m - a²` with `1 ≤ a ≤ B`. -/
theorem root_below {G : SimpleGraph ℤ} (hG : ∀ x y, G.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2)
    {B : ℕ} {U : Finset ℤ} (hU : ∀ x ∈ U, ∀ y ∈ U, (x - y).natAbs ≤ B ^ 2)
    {m x : ℤ} (hm : m ∈ U) (hx : x ∈ U) (hxm : x ≤ m) (h : G.Adj m x) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ x = m - (a : ℤ) ^ 2 := by
  obtain ⟨j, h1, hB, hj | hj⟩ := sq_step hG hU hm hx h
  · exfalso
    have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast h1
    nlinarith
  · exact ⟨j, h1, hB, by linarith⟩

/-- Step 1 for walks: a walk inside `U` is the `scanl (+)` of its signed square steps from its
start, with one step per edge and step sum equal to end minus start. -/
theorem walk_steps {G : SimpleGraph ℤ}
    (hG : ∀ x y, G.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2)
    {B : ℕ} {U : Finset ℤ} (hU : ∀ x ∈ U, ∀ y ∈ U, (x - y).natAbs ≤ B ^ 2) :
    ∀ {x y : ℤ} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ U) →
      ∃ ds : List ℤ, ds.length = p.length ∧
        (∀ z ∈ ds, ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧ (z = (j : ℤ) ^ 2 ∨ z = -((j : ℤ) ^ 2))) ∧
        ds.scanl (· + ·) x = p.support ∧ ds.sum = y - x := by
  intro x y p
  induction p with
  | nil => intro _; exact ⟨[], rfl, by simp, by simp, by simp⟩
  | @cons a w b h r ih =>
    intro hp
    obtain ⟨ds, hlen, hst, hsc, hsum⟩ := ih (fun z hz => hp z (by simp [hz]))
    have e : a + (w - a) = w := by ring
    refine ⟨(w - a) :: ds, by simp [hlen], ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact sq_step hG hU (hp a (by simp)) (hp w (by simp)) h
      · exact hst z hz
    · rw [Walk.support_cons, ← hsc]
      simp only [List.scanl_cons, e]
    · rw [List.sum_cons, hsum]
      ring

/-- Split off the last edge of a walk of positive length. -/
theorem split_last {G : SimpleGraph ℤ} :
    ∀ {a b : ℤ} (p : G.Walk a b), 0 < p.length →
      ∃ (y : ℤ) (q : G.Walk a y), G.Adj y b ∧ p.support = q.support ++ [b] ∧
        p.length = q.length + 1 := by
  intro a b p
  induction p with
  | nil => intro h; simp at h
  | @cons u v w h r ih =>
    intro _
    cases r with
    | nil => exact ⟨u, Walk.nil, h, by simp, by simp⟩
    | cons h' r' =>
      obtain ⟨y, q, hy, hs, hl⟩ := ih (by simp)
      refine ⟨y, Walk.cons h q, hy, ?_, ?_⟩
      · rw [Walk.support_cons h (Walk.cons h' r'), hs, Walk.support_cons h q, List.cons_append]
      · simp only [Walk.length_cons] at hl ⊢
        omega

/-- A walk of positive length with duplicate-free support has distinct ends. -/
theorem ne_of_support_nodup {G : SimpleGraph ℤ} {x y : ℤ} (q : G.Walk x y) (hl : 0 < q.length)
    (hnd : q.support.Nodup) : x ≠ y := by
  cases q with
  | nil => simp at hl
  | cons h r =>
    intro hxy
    subst hxy
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 r.end_mem_support

/-- Step 2, maximum-rooted case: a cycle at its maximum `m` inside `U` is encoded, and its
support has exactly `length` vertices. -/
theorem encode_at_max {G : SimpleGraph ℤ}
    (hG : ∀ x y, G.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2)
    {B : ℕ} {U : Finset ℤ} (hU : ∀ x ∈ U, ∀ y ∈ U, (x - y).natAbs ≤ B ^ 2)
    {m : ℤ} (c : G.Walk m m) (hc : c.IsCycle)
    (hmax : ∀ z ∈ c.support, z ≤ m) (hcU : ∀ z ∈ c.support, z ∈ U) :
    c.support.toFinset.card = c.length ∧ Encoded B U c.length c.support.toFinset := by
  have h3 := hc.three_le_length
  have hnd := hc.support_nodup
  cases c with
  | nil => simp at h3
  | @cons _ x _ h1 p =>
    have hp2 : 2 ≤ p.length := by rw [Walk.length_cons] at h3; omega
    obtain ⟨y, q, h2, hps, hpl⟩ := split_last p (by omega)
    have hsupp : (Walk.cons h1 p).support = m :: (q.support ++ [m]) := by
      rw [Walk.support_cons, hps]
    rw [hsupp, List.tail_cons] at hnd
    have hqnd : q.support.Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hnd
    have hxy : x ≠ y := ne_of_support_nodup q (by omega) hqnd
    have hin : ∀ z ∈ q.support, z ∈ (Walk.cons h1 p).support := by
      intro z hz; rw [hsupp]; simp [hz]
    have hmU : m ∈ U := hcU m (by simp)
    have hxU : x ∈ U := hcU x (hin x q.start_mem_support)
    have hyU : y ∈ U := hcU y (hin y q.end_mem_support)
    obtain ⟨a, ha1, haB, hxa⟩ :=
      root_below hG hU hmU hxU (hmax x (hin x q.start_mem_support)) h1
    obtain ⟨b, hb1, hbB, hyb⟩ :=
      root_below hG hU hmU hyU (hmax y (hin y q.end_mem_support)) h2.symm
    obtain ⟨ds, hdl, hst, hsc, hsum⟩ := walk_steps hG hU q (fun z hz => hcU z (hin z hz))
    have hfin : (Walk.cons h1 p).support.toFinset = (q.support ++ [m]).toFinset := by
      rw [hsupp, List.toFinset_cons]
      exact Finset.insert_eq_of_mem (by simp)
    refine ⟨?_, m, hmU, ds, ?_, hst, ?_, ?_, (a, b), ?_, ?_⟩
    · rw [hfin, List.toFinset_card_of_nodup hnd]
      simp [Walk.length_support, hpl]
    · rw [hdl, Walk.length_cons, hpl]; omega
    · rw [hsum]; exact sub_ne_zero.mpr hxy.symm
    · rw [hsum]; exact hU y hyU x hxU
    · rw [mem_rootPairs]
      refine ⟨⟨⟨ha1, haB⟩, ⟨hb1, hbB⟩⟩, ?_⟩
      rw [hsum]; linarith
    · show _ = insert m (ds.scanl (· + ·) (m - (a : ℤ) ^ 2)).toFinset
      rw [← hxa, hsc, hfin]
      ext z
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_singleton]
      tauto

/-- Transport: rotating a cycle to a support vertex keeps it a cycle, keeps its support and keeps
its length. -/
theorem rotate_transport {G : SimpleGraph ℤ} {v m : ℤ} (c : G.Walk v v) (hc : c.IsCycle)
    (hm : m ∈ c.support) :
    ∃ c' : G.Walk m m, c'.IsCycle ∧ (∀ z, z ∈ c'.support ↔ z ∈ c.support) ∧
      c'.length = c.length :=
  ⟨c.rotate m hm, hc.rotate _, fun _ => c.mem_support_rotate_iff m hm, by
    rw [← Walk.length_edges, ← Walk.length_edges]
    exact (c.rotate_edges m hm).perm.length_eq⟩

/-- Main result: the `hcyc` premise of `select_delete` for the square-difference graph and `supportFamily B U g`. -/
theorem cycle_coverage (G : SimpleGraph ℤ)
    (hG : ∀ x y, G.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2)
    (B g : ℕ) (U : Finset ℤ) (hU : ∀ x ∈ U, ∀ y ∈ U, (x - y).natAbs ≤ B ^ 2) :
    ∀ (v : ℤ) (c : G.Walk v v), c.IsCycle → c.length ≤ g →
      (∀ x ∈ c.support, x ∈ U) →
      c.support.toFinset ∈ supportFamily B U g := by
  intro v c hc hlen hcU
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ c.support, ∀ z ∈ c.support, z ≤ m :=
    ⟨c.support.toFinset.max' hne, List.mem_toFinset.mp (c.support.toFinset.max'_mem hne),
      fun z hz => c.support.toFinset.le_max' z (List.mem_toFinset.mpr hz)⟩
  obtain ⟨c', hc', hmem, hl⟩ := rotate_transport c hc hm
  have hS : c'.support.toFinset = c.support.toFinset := by
    ext z; simp only [List.mem_toFinset]; exact hmem z
  obtain ⟨hcard, hE⟩ := encode_at_max hG hU c' hc'
    (fun z hz => hmax z ((hmem z).mp hz)) (fun z hz => hcU z ((hmem z).mp hz))
  rw [mem_supportFamily, ← hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz; exact hcU z ((hmem z).mp (List.mem_toFinset.mp hz))
  · rw [hcard, hl]; exact hc.three_le_length
  · rw [hcard, hl]; exact hlen
  · rw [hcard]; exact hE

/-- The diameter hypothesis holds for the integer image of `range (B^2)`. -/
theorem range_diameter (B : ℕ) :
    ∀ x ∈ (Finset.range (B ^ 2)).image (fun i : ℕ => (i : ℤ)),
      ∀ y ∈ (Finset.range (B ^ 2)).image (fun i : ℕ => (i : ℤ)), (x - y).natAbs ≤ B ^ 2 := by
  intro x hx y hy
  simp only [Finset.mem_image, Finset.mem_range] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  generalize B ^ 2 = N at hi hj ⊢
  have h : ((((i : ℤ) - j).natAbs : ℕ) : ℤ) ≤ (N : ℤ) := by
    rw [← Int.abs_eq_natAbs, abs_le]
    constructor <;> omega
  exact_mod_cast h

end Alweiss
