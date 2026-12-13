module

public import Alspach.EvenDefs

@[expose] public section

/-!
# The inductive hypothesis of V's main induction (V §1, proof of Theorem 1)

V (Bryant-Horsley-Pettersson, arXiv:1204.3709) §1: for a list `M` of integers `≥ 3`, an
`(M)`-decomposition of `K_n` is a decomposition into cycles of lengths `M` when `n` is odd, and
into cycles of lengths `M` plus a perfect matching `I` when `n` is even. Theorem 1 (sufficiency)
says every `n`-admissible `M` has one. The proof of Theorem 1 is by induction on `n`, and
Sections 4-5 use the hypothesis "Theorem 1 holds for `K_m`" for `m ∈ {n-3, n-2, n-1}`.

* `MDecomp V M`: V's `(M)`-decomposition of `K_V`, any finite `V`. The perfect matching is a
  `Finset` of edges `F` with `IsOneFactor F` (EvenDefs); `F = ∅` when `|V|` is odd; the cycles
  decompose `K_V - F` (`IsDecomp`, Basic). Lengths match the input list in order, as in `Challenge.lean`.
* `Thm1 m`: "Theorem 1 holds for `K_m`": every `m`-admissible `M` (`IsAdmissible`, Lists) has an
  `(M)`-decomposition of `K_m`, on `Fin m`.
* `IndHyp n`: `Thm1 m` for every `m < n` (V: "assume Theorem 1 holds for complete graphs having
  fewer than `n` vertices").

Consumers: `IndHyp.mdecomp` gives an `(M)`-decomposition on any vertex type of size `m < n`;
`MDecomp.odd` / `MDecomp.even` unpack it; `MDecomp.of_odd` / `MDecomp.of_even` build one;
`MDecomp.congr` relabels; `MDecomp.of_perm` reorders the length list.
-/

namespace Alspach

/-- V §1: an `(M)`-decomposition of `K_V`: cycles of lengths `M` (in this order) decomposing
`K_V - F`, where `F` is empty if `|V|` is odd and a perfect matching if `|V|` is even. -/
def MDecomp (V : Type*) [DecidableEq V] [Fintype V] (M : List ℕ) : Prop :=
  ∃ (F : Finset (Sym2 V)) (cs : List (List V)),
    (Odd (Fintype.card V) → F = ∅) ∧ (Even (Fintype.card V) → IsOneFactor F) ∧
    IsDecomp (completeEdges V \ F) cs ∧ cs.map List.length = M

/-- V Theorem 1 (sufficiency) for `K_m`: every `m`-admissible list has an `(M)`-decomposition. -/
def Thm1 (m : ℕ) : Prop := ∀ M : List ℕ, IsAdmissible m M → MDecomp (Fin m) M

/-- The inductive hypothesis of V's proof of Theorem 1 at `n`: Theorem 1 holds for every
`K_m` with `m < n`. -/
def IndHyp (n : ℕ) : Prop := ∀ m < n, Thm1 m

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

/-- A 1-factor relabelled along a bijection is a 1-factor. -/
theorem IsOneFactor.image_equiv {F : Finset (Sym2 V)} (hF : IsOneFactor F) (f : V ≃ W) :
    IsOneFactor (F.image (Sym2.map f)) := by
  refine ⟨fun e he => ?_, fun w => ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    rw [Sym2.isDiag_map f.injective]
    exact hF.1 e0 he0
  · obtain ⟨e0, ⟨he0, hv0⟩, hu⟩ := hF.2 (f.symm w)
    refine ⟨Sym2.map f e0, ⟨Finset.mem_image_of_mem _ he0, ?_⟩, ?_⟩
    · rw [Sym2.mem_map]
      exact ⟨f.symm w, hv0, f.apply_symm_apply w⟩
    · rintro e ⟨he, hw⟩
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨v, hv, hfv⟩ := Sym2.mem_map.1 hw
      have h1 : f.symm w ∈ e1 := by rw [← hfv, f.symm_apply_apply]; exact hv
      rw [hu e1 ⟨he1, h1⟩]

/-- Relabel an `(M)`-decomposition along a bijection. -/
theorem MDecomp.congr {M : List ℕ} (h : MDecomp V M) (f : V ≃ W) : MDecomp W M := by
  obtain ⟨F, cs, hodd, heven, hD, hM⟩ := h
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr f
  refine ⟨F.image (Sym2.map f), cs.map (List.map f), fun ho => ?_, fun he => ?_, ?_, ?_⟩
  · rw [hodd (by rw [hc]; exact ho), Finset.image_empty]
  · exact (heven (by rw [hc]; exact he)).image_equiv f
  · have h1 := hD.map f.injective
    rwa [Finset.image_sdiff _ _ (Sym2.map.injective f.injective),
      completeEdges_image_equiv] at h1
  · rw [map_length_map, hM]

/-- Reorder the entries of a list along a permutation of its image. -/
theorem exists_perm_map_eq {α β : Type*} [DecidableEq α] (f : α → β) :
    ∀ (M : List β) (cs : List α), (cs.map f).Perm M → ∃ cs', cs.Perm cs' ∧ cs'.map f = M
  | [], cs, h => ⟨cs, List.Perm.refl _, List.perm_nil.1 h⟩
  | b :: M, cs, h => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (h.mem_iff.2 (List.mem_cons_self ..))
    have h1 : cs.Perm (c :: cs.erase c) := List.perm_cons_erase hc
    have h2 : (f c :: (cs.erase c).map f).Perm (f c :: M) := (h1.map f).symm.trans h
    obtain ⟨cs', hp, hm⟩ := exists_perm_map_eq f M (cs.erase c) h2.cons_inv
    exact ⟨c :: cs', h1.trans (hp.cons c), by rw [List.map_cons, hm]⟩

/-- A decomposition stays a decomposition when its cycles are reordered. -/
theorem IsDecomp.perm {E : Finset (Sym2 V)} {cs cs' : List (List V)} (h : IsDecomp E cs)
    (hp : cs.Perm cs') : IsDecomp E cs' := by
  have he : (edgesOf cs).Perm (edgesOf cs') := hp.flatMap_right cycleEdges
  exact ⟨⟨fun c hc => h.isCycle c (hp.mem_iff.2 hc), he.nodup_iff.1 h.nodup,
    fun e hx => h.subset e (he.mem_iff.2 hx)⟩, fun e hx => he.mem_iff.1 (h.cover e hx)⟩

/-- An `(M)`-decomposition is an `(M')`-decomposition for any reordering `M'` of `M`. -/
theorem MDecomp.of_perm {M M' : List ℕ} (h : MDecomp V M) (hp : M.Perm M') : MDecomp V M' := by
  obtain ⟨F, cs, h1, h2, hD, rfl⟩ := h
  obtain ⟨cs', hcs, hm⟩ := exists_perm_map_eq List.length M' cs hp
  exact ⟨F, cs', h1, h2, hD.perm hcs, hm⟩

/-- Odd order: an `(M)`-decomposition is a cycle decomposition of `K_V`. -/
theorem MDecomp.odd {M : List ℕ} (h : MDecomp V M) (ho : Odd (Fintype.card V)) :
    ∃ cs : List (List V), IsDecomp (completeEdges V) cs ∧ cs.map List.length = M := by
  obtain ⟨F, cs, h1, -, hD, hM⟩ := h
  rw [h1 ho, Finset.sdiff_empty] at hD
  exact ⟨cs, hD, hM⟩

/-- Even order: an `(M)`-decomposition is a 1-factor `F` and a cycle decomposition of `K_V - F`. -/
theorem MDecomp.even {M : List ℕ} (h : MDecomp V M) (he : Even (Fintype.card V)) :
    ∃ (F : Finset (Sym2 V)) (cs : List (List V)), IsOneFactor F ∧
      IsDecomp (completeEdges V \ F) cs ∧ cs.map List.length = M := by
  obtain ⟨F, cs, -, h2, hD, hM⟩ := h
  exact ⟨F, cs, h2 he, hD, hM⟩

theorem MDecomp.of_odd {M : List ℕ} {cs : List (List V)} (ho : Odd (Fintype.card V))
    (hD : IsDecomp (completeEdges V) cs) (hM : cs.map List.length = M) : MDecomp V M :=
  ⟨∅, cs, fun _ => rfl, fun he => absurd he (Nat.not_even_iff_odd.2 ho),
    by rwa [Finset.sdiff_empty], hM⟩

theorem MDecomp.of_even {M : List ℕ} {F : Finset (Sym2 V)} {cs : List (List V)}
    (he : Even (Fintype.card V)) (hF : IsOneFactor F) (hD : IsDecomp (completeEdges V \ F) cs)
    (hM : cs.map List.length = M) : MDecomp V M :=
  ⟨F, cs, fun ho => absurd he (Nat.not_even_iff_odd.2 ho), fun _ => hF, hD, hM⟩

/-- Use `Thm1 m` on any vertex type with `m` elements. -/
theorem Thm1.mdecomp {m : ℕ} {M : List ℕ} (h : Thm1 m) (hV : Fintype.card V = m)
    (hM : IsAdmissible m M) : MDecomp V M :=
  (h M hM).congr (Fintype.equivFinOfCardEq hV).symm

/-- Use the inductive hypothesis at `n` for `K_m`, `m < n`, on any vertex type of size `m`. -/
theorem IndHyp.mdecomp {n m : ℕ} {M : List ℕ} (h : IndHyp n) (hm : m < n)
    (hV : Fintype.card V = m) (hM : IsAdmissible m M) : MDecomp V M :=
  (h m hm).mdecomp hV hM

end Alspach
