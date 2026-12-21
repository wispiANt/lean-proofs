module

public import TreeSwitchZero.SieveCheck

@[expose] public section


/-! Partition the residual tree by the order of its own largest branch.
Every residual member occurs in some slice, and no uniqueness is required. -/
namespace TreeSwitchZero.Enumeration
open Shape

def band (n lo hi : ℕ) : List Shape :=
  (List.range' lo (hi+1-lo)).flatMap fun j =>
    (generate j j j).flatMap fun a =>
      ((generate (n-j) (n-j) j).filter fun b => decide (first b ≤ key a)).map (fork a)

theorem in_band {n lo hi : ℕ} {b : Shape} (hb : Sorted b) (hn : order b = n)
    (h : 1 < n) (hl : lo ≤ largest b) (hh : largest b ≤ hi) : b ∈ band n lo hi := by
  cases b with
  | tip => simp [order] at hn; omega
  | fork a c =>
    change lo ≤ order a at hl
    change order a ≤ hi at hh
    apply List.mem_flatMap.mpr
    refine ⟨order a,List.mem_range'_1.mpr (by omega),List.mem_flatMap.mpr
      ⟨a,mem_generate hb.1 le_rfl (largest_le a).le,List.mem_map.mpr
        ⟨c,List.mem_filter.mpr ⟨?_,decide_eq_true hb.2.2⟩,rfl⟩⟩⟩
    rw [order] at hn
    rw [show n - order a = order c by omega]
    exact mem_generate hb.2.1 le_rfl (Prod.Lex.toLex_le_toLex'.mp hb.2.2).1

def bandTest (m lo hi d : ℕ) : Bool :=
  joinAll 17 certify22 d (generate m m m) (band (22-m) lo hi)

def safeBand (m lo hi : ℕ) : Prop :=
  ∀ {a b : Shape}, a ∈ generate m m m → Sorted b → order b = 22-m →
    lo ≤ largest b → largest b ≤ hi →
    Passes 22 (model (fork a b)) → certify22 a b = true

theorem testedBand {m lo hi d : ℕ} (hs : m ≤ 11) (e : bandTest m lo hi d = true) :
    safeBand m lo hi := by
  intro a b ha hb hn hl hh hp
  exact join_ok e ha (in_band hb hn (by omega) hl hh)
    (score_dvd 22 _ hp 17 8 (by unfold Classification.Needed; decide))

theorem splitBand {m lo hi k : ℕ} (a : safeBand m lo k) (b : safeBand m (k+1) hi) :
    safeBand m lo hi := by
  intro x y hx hy hn hl hh hp
  rcases le_or_gt (largest y) k with le|lt
  · exact a hx hy hn hl le hp
  · exact b hx hy hn lt hh hp

end TreeSwitchZero.Enumeration
