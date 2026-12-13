module

public import Alspach.Multiplier

@[expose] public section

/-!
# The difference construction

A base cycle `c` on `ZMod n` whose edges lie in `⟨S⟩_n`, which uses every difference `s ∈ S`
(up to sign), and with `|c| = |S|`, generates the cyclic decomposition `orbit c` (its `n`
translates) of `⟨S⟩_n` into `n` cycles of length `|c|`: an `(m^n)`-decomposition.
-/

namespace Alspach

variable {n : ℕ} [NeZero n]

/-- The translate `c + i`. -/
def translate (c : List (ZMod n)) (i : ZMod n) : List (ZMod n) := c.map (· + i)

/-- The `n` translates `c + 0, ..., c + (n - 1)`. -/
def orbit (c : List (ZMod n)) : List (List (ZMod n)) :=
  (List.range n).map (fun i : ℕ => translate c (i : ZMod n))

theorem map_length_orbit (c : List (ZMod n)) :
    (orbit c).map List.length = List.replicate n c.length := by
  apply List.ext_getElem <;> simp [orbit, translate]

theorem circulant_translate {S : Finset ℕ} {e : Sym2 (ZMod n)} (he : e ∈ circulant n S)
    (i : ZMod n) : Sym2.map (· + i) e ∈ circulant n S := by
  obtain ⟨hd, x, s, hs, rfl⟩ := mem_circulant.1 he
  refine mem_circulant.2 ⟨(Sym2.isDiag_map (add_left_injective i)).not.2 hd, x + i, s, hs, ?_⟩
  rw [add_right_comm x i (s : ZMod n)]
  rfl

theorem nodup_of_card_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  rw [List.card_toFinset] at h
  rw [← (List.dedup_sublist l).eq_of_length h]
  exact List.nodup_dedup l

/-- The difference construction: the translates of a base cycle `c` decompose `⟨S⟩_n`. -/
theorem isDecomp_orbit {S : Finset ℕ} {c : List (ZMod n)} (hc : IsCycleList c)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s < n) (hlen : c.length = S.card)
    (hin : ∀ e ∈ cycleEdges c, e ∈ circulant n S)
    (hcov : ∀ s ∈ S, ∃ y : ZMod n, s(y, y + (s : ZMod n)) ∈ cycleEdges c) :
    IsDecomp (circulant n S) (orbit c) := by
  have hcyc : ∀ d ∈ orbit c, IsCycleList d := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
    exact hc.map (add_left_injective _)
  have hsub : ∀ e ∈ edgesOf (orbit c), e ∈ circulant n S := by
    intro e he
    obtain ⟨d, hd, hed⟩ := mem_edgesOf.1 he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
    rw [translate, cycleEdges_map] at hed
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hed
    exact circulant_translate (hin e0 he0) _
  have hcov' : ∀ e ∈ circulant n S, e ∈ edgesOf (orbit c) := by
    intro e he
    obtain ⟨_, x, s, hs, rfl⟩ := mem_circulant.1 he
    obtain ⟨y, hy⟩ := hcov s hs
    have hmem : translate c (((x - y).val : ℕ) : ZMod n) ∈ orbit c := by
      unfold orbit
      exact List.mem_map.2 ⟨(x - y).val, List.mem_range.2 (ZMod.val_lt (x - y)), rfl⟩
    refine mem_edgesOf.2 ⟨translate c (((x - y).val : ℕ) : ZMod n), hmem, ?_⟩
    rw [translate, cycleEdges_map, ZMod.natCast_zmod_val]
    refine List.mem_map.2 ⟨_, hy, ?_⟩
    have h1 : y + (x - y) = x := by ring
    have h2 : y + (s : ZMod n) + (x - y) = x + s := by ring
    show s(y + (x - y), y + (s : ZMod n) + (x - y)) = _
    rw [h1, h2]
  have hfs : (edgesOf (orbit c)).toFinset = circulant n S := by
    ext e
    rw [List.mem_toFinset]
    exact ⟨hsub e, hcov' e⟩
  have hnd : (edgesOf (orbit c)).Nodup := by
    apply nodup_of_card_toFinset
    rw [hfs, card_circulant hS, length_edgesOf, map_length_orbit, List.sum_replicate,
      smul_eq_mul, hlen]
  exact ⟨⟨hcyc, hnd, hsub⟩, hcov'⟩

end Alspach
