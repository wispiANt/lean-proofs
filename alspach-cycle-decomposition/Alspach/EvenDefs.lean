module

public import Alspach.Switch

@[expose] public section

/-!
# Even order: packings of `K_n - I` with their 1-factor (V §2, §5; Long §2)

For `n` even an `(M)`-packing of `K_n` is `{I, C₁, ..., C_t}` with `I` a perfect matching
(V Lemma 24, Long Lemma 2.1: an `(M)*`-packing). Here the 1-factor is a `Finset` of edges `F`
and the cycles are a list `P` packing `K_V - F`:

* `IsOneFactor F`: no loops, every vertex in exactly one edge of `F`.
* `IsEvenPacking F P`: `F` is a 1-factor and `P` is a cycle packing of `completeEdges V \ F`.
* `evenLeave F P`: the edges of `K_V` in neither `F` nor a cycle of `P` (Long §2's leave).
* `IsEvenDecomp F P`: an even packing with empty leave.
* `EvenEquivOn S F P F' P'`: V §5.1 for packings that contain a 1-factor. The 1-factors span,
  so they always meet `S`; a perfect matching is isomorphic only to a perfect matching, so it is
  paired with the other one, which must then have the same edges inside `S`. The cycles are
  paired as in `EquivOn`.

`mate F v` is the other end of `v`'s edge in `F`.
-/

namespace Alspach

variable {V : Type*} [DecidableEq V]

/-- `F` is a perfect matching (1-factor) of `K_V`. -/
def IsOneFactor (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧ ∀ v : V, ∃! e, e ∈ F ∧ v ∈ e

/-- V §5.1 with a 1-factor: the cycles are equivalent on `S` and the 1-factors have the same
edges with both ends in `S`. -/
def EvenEquivOn (S : Set V) (F : Finset (Sym2 V)) (P : List (List V)) (F' : Finset (Sym2 V))
    (P' : List (List V)) : Prop :=
  EquivOn S P P' ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (s(x, y) ∈ F ↔ s(x, y) ∈ F')

section Packing

variable [Fintype V]

/-- An even-order packing `{F, C₁, ..., C_t}` of `K_V`: `F` is a 1-factor and the cycles `P`
pack `K_V - F`. -/
structure IsEvenPacking (F : Finset (Sym2 V)) (P : List (List V)) : Prop where
  oneFactor : IsOneFactor F
  packing : IsPacking (completeEdges V \ F) P

/-- The leave of `{F} ∪ P`: edges of `K_V` in neither `F` nor a cycle of `P`. -/
def evenLeave (F : Finset (Sym2 V)) (P : List (List V)) : Finset (Sym2 V) :=
  leave (completeEdges V \ F) P

/-- `{F} ∪ P` decomposes `K_V`. -/
def IsEvenDecomp (F : Finset (Sym2 V)) (P : List (List V)) : Prop :=
  IsEvenPacking F P ∧ evenLeave F P = ∅

variable {F : Finset (Sym2 V)} {P : List (List V)}

theorem mem_evenLeave {e : Sym2 V} :
    e ∈ evenLeave F P ↔ ¬ e.IsDiag ∧ e ∉ F ∧ e ∉ edgesOf P := by
  rw [evenLeave, mem_leave, Finset.mem_sdiff, mem_completeEdges, and_assoc]

/-- The cycles of an even packing also pack `K_V`. -/
theorem IsEvenPacking.toIsPacking (h : IsEvenPacking F P) : IsPacking (completeEdges V) P :=
  ⟨h.packing.isCycle, h.packing.nodup,
    fun e he => Finset.sdiff_subset (h.packing.subset e he)⟩

/-- No cycle of an even packing uses an edge of its 1-factor. -/
theorem IsEvenPacking.not_mem_oneFactor (h : IsEvenPacking F P) {e : Sym2 V}
    (he : e ∈ edgesOf P) : e ∉ F :=
  (Finset.mem_sdiff.1 (h.packing.subset e he)).2

end Packing

/-! ## Mates in a 1-factor -/

section Mate

variable {F : Finset (Sym2 V)}

open Classical in
/-- The other end of `v`'s edge in `F` (`v` itself if there is none). -/
noncomputable def mate (F : Finset (Sym2 V)) (v : V) : V :=
  if h : ∃ w, s(v, w) ∈ F then h.choose else v

theorem IsOneFactor.mate_mem (hF : IsOneFactor F) (v : V) : s(v, mate F v) ∈ F := by
  obtain ⟨e, ⟨he, hv⟩, _⟩ := hF.2 v
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have h : ∃ w, s(v, w) ∈ F := ⟨w, he⟩
  unfold mate
  rw [dif_pos h]
  exact h.choose_spec

theorem IsOneFactor.unique (hF : IsOneFactor F) {v : V} {e e' : Sym2 V} (he : e ∈ F)
    (hv : v ∈ e) (he' : e' ∈ F) (hv' : v ∈ e') : e = e' :=
  (hF.2 v).unique ⟨he, hv⟩ ⟨he', hv'⟩

theorem IsOneFactor.eq_mate (hF : IsOneFactor F) {v w : V} (h : s(v, w) ∈ F) :
    w = mate F v :=
  Sym2.congr_right.1 (hF.unique h (Sym2.mem_mk_left v w) (hF.mate_mem v) (Sym2.mem_mk_left v _))

theorem IsOneFactor.mate_ne (hF : IsOneFactor F) (v : V) : mate F v ≠ v := by
  intro h
  have := hF.1 _ (hF.mate_mem v)
  rw [h, Sym2.mk_isDiag_iff] at this
  exact this rfl

end Mate

/-! ## The transposition `π = (α β)` on edges and 1-factors -/

section Swap

variable {F : Finset (Sym2 V)} {α β : V}

theorem sym2_swap_swap (α β : V) (e : Sym2 V) :
    Sym2.map (Equiv.swap α β) (Sym2.map (Equiv.swap α β) e) = e := by
  induction e using Sym2.ind with
  | h x y => simp [Sym2.map_mk, Equiv.swap_apply_self]

/-- `π` fixes an edge off `{α, β}`. -/
theorem swap_off {x y : V} (hx : x ≠ α ∧ x ≠ β) (hy : y ≠ α ∧ y ≠ β) :
    Sym2.map (Equiv.swap α β) s(x, y) = s(x, y) := by
  rw [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]

/-- `e ∈ π(F)` iff `π(e) ∈ F`. -/
theorem mem_image_swap {e : Sym2 V} :
    e ∈ F.image (Sym2.map (Equiv.swap α β)) ↔ Sym2.map (Equiv.swap α β) e ∈ F := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [sym2_swap_swap]
  · intro h
    exact ⟨_, h, sym2_swap_swap α β e⟩

/-- `π(F)` is a 1-factor when `F` is. -/
theorem IsOneFactor.image_swap (hF : IsOneFactor F) (α β : V) :
    IsOneFactor (F.image (Sym2.map (Equiv.swap α β))) := by
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · have := hF.1 _ (mem_image_swap.1 he)
    rwa [Sym2.isDiag_map (Equiv.injective _)] at this
  · obtain ⟨e₀, ⟨he₀, hv₀⟩, hu⟩ := hF.2 (Equiv.swap α β v)
    refine ⟨Sym2.map (Equiv.swap α β) e₀, ⟨mem_image_swap.2 (by rwa [sym2_swap_swap]), ?_⟩, ?_⟩
    · rw [Sym2.mem_map]
      exact ⟨_, hv₀, Equiv.swap_apply_self α β v⟩
    · rintro e ⟨he, hv⟩
      have h1 : Sym2.map (Equiv.swap α β) e = e₀ :=
        hu _ ⟨mem_image_swap.1 he, by rw [Sym2.mem_map]; exact ⟨v, hv, rfl⟩⟩
      rw [← h1, sym2_swap_swap]

/-- `π(F)` has the same edges as `F` off `{α, β}`. -/
theorem mem_image_swap_off {x y : V} (hx : x ≠ α ∧ x ≠ β) (hy : y ≠ α ∧ y ≠ β) :
    s(x, y) ∈ F.image (Sym2.map (Equiv.swap α β)) ↔ s(x, y) ∈ F := by
  rw [mem_image_swap, swap_off hx hy]

end Swap

/-! ## `EvenEquivOn` -/

section Equiv

variable {S : Set V} {F F' F'' : Finset (Sym2 V)} {P P' P'' : List (List V)}

theorem EvenEquivOn.refl : EvenEquivOn S F P F P :=
  ⟨EquivOn.refl, fun _ _ _ _ _ => Iff.rfl⟩

theorem EvenEquivOn.symm (h : EvenEquivOn S F P F' P') : EvenEquivOn S F' P' F P :=
  ⟨h.1.symm, fun x hx y hy hxy => (h.2 x hx y hy hxy).symm⟩

theorem EvenEquivOn.trans (h1 : EvenEquivOn S F P F' P') (h2 : EvenEquivOn S F' P' F'' P'') :
    EvenEquivOn S F P F'' P'' :=
  ⟨h1.1.trans h2.1, fun x hx y hy hxy => (h1.2 x hx y hy hxy).trans (h2.2 x hx y hy hxy)⟩

end Equiv

end Alspach
