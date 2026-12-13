module

public import Alspach.EvenEnc
public import Alspach.AsymOneDeg4

@[expose] public section

/-!
# Asym Lemmas 2.11 and 2.14, `U`-local, `n` even (V Lemmas 27 and 26 for even `n`)

V uses Lemmas 25-27 for even `n` on `(M)*`-packings `{I, C₁, …, C_t}` with `I` a 1-factor
(V §5, Lemma 44): here `IsEvenPacking F P` with leave `evenLeave F P`. The hypotheses are V's,
read on that leave; the conclusion `EvenDecLoc U F P m₁ m₂` is an `(M, m₁, m₂)*`-decomposition
`{F'} ∪ Q ∪ {D₁, D₂}` with `Q` of the lengths of `P`, `D₁`, `D₂` in `U`, and `{F', Q}` equivalent
to `{F, P}` off `U` (`EvenEquivOn Uᶜ`: the cycles as in `EquivOn`, and `F`, `F'` have the same
edges with both ends off `U`).

No proof is redone. `enc F P` (`EvenEnc`) packs `K_{V+∞}` with the same leave; the odd-form lemma
runs on it with `U` read as `some '' U` (so `∞ ∉ U`), and `evenDecLoc_of_enc` reads the result back.
-/

namespace Alspach

namespace EvEnc

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

/-- **Asym Lemma 2.11, V's `U`-local form (V Lemma 27), `n` even.** `{F} ∪ P` is an
`(M)*`-packing of `K_V` (`F` a 1-factor) whose leave `L` lies in `U`, has size `m₁ + m₂`
(`m₁, m₂ ≥ 3`), exactly one non-trivial component, exactly two vertices `u`, `v` of degree 4 and
every other vertex of degree 0 or 2; if `3 ∈ {m₁, m₂}`, some vertex of `U` has degree 0. Then
there is an `(M, m₁, m₂)*`-decomposition `{F'} ∪ Q ∪ {D₁, D₂}` of `K_V` equivalent to `{F} ∪ P`
off `U`, with `D₁`, `D₂` in `U`. -/
theorem even_2_11_local (U : Set V) (hP : IsEvenPacking F P)
    (hU : ∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U) {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (hcard : (evenLeave F P).card = m₁ + m₂) (hc : OneComp (evenLeave F P)) {u v : V}
    (huv : u ≠ v) (hu : deg (evenLeave F P) u = 4) (hv : deg (evenLeave F P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v → deg (evenLeave F P) w = 0 ∨ deg (evenLeave F P) w = 2)
    (hy : m₁ = 3 ∨ m₂ = 3 → ∃ y ∈ U, deg (evenLeave F P) y = 0) :
    EvenDecLoc U F P m₁ m₂ := by
  have hL := leave_enc hP
  refine evenDecLoc_of_enc U hP (asym_2_11_local (some '' U) (enc_packing hP) (leaveIn_enc hP hU)
    hm₁ hm₂ (by rw [hL, card_up]; exact hcard) (by rw [hL]; exact oneComp_up.2 hc)
    (u := some u) (v := some v) (fun h => huv (Option.some_injective V h))
    (by rw [hL, deg_up_some]; exact hu) (by rw [hL, deg_up_some]; exact hv) ?_ ?_)
  · intro w h1 h2
    rw [hL]
    cases w with
    | none => exact Or.inl (deg_up_none _)
    | some w =>
      rw [deg_up_some]
      exact h02 w (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  · intro h
    obtain ⟨y, hyU, hy0⟩ := hy h
    exact ⟨some y, ⟨y, hyU, rfl⟩, by rw [hL, deg_up_some]; exact hy0⟩

/-- **Asym Lemma 2.14, `U`-local (V Lemma 26), `n` even.** `m₁, m₂ ≥ max(3, k + 1)`; the leave
`L` of the even packing `{F} ∪ P` has `m₁ + m₂` edges, lies in `U`, has exactly one vertex `w` of
degree 4 and every other vertex of degree 0 or 2, exactly `k` non-trivial components, and if
`k = 1` and `L` is an odd 2-chain then `m₁`, `m₂` are both odd. Then there is an
`(M, m₁, m₂)*`-decomposition `{F'} ∪ Q ∪ {D₁, D₂}` with `D₁`, `D₂` in `U`, equivalent to
`{F} ∪ P` off `U`. -/
theorem even_2_14_local (U : Finset V) (hP : IsEvenPacking F P)
    (hU : ∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U) {k m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hk1 : k + 1 ≤ m₁) (hk2 : k + 1 ≤ m₂) (hcard : (evenLeave F P).card = m₁ + m₂) {w : V}
    (hw : deg (evenLeave F P) w = 4)
    (h02 : ∀ v, v ≠ w → deg (evenLeave F P) v = 0 ∨ deg (evenLeave F P) v = 2)
    (hk : NComp (evenLeave F P) k)
    (hodd : k = 1 → ∀ as, IsChain (evenLeave F P) as → ChainOdd as →
      m₁ % 2 = 1 ∧ m₂ % 2 = 1) :
    EvenDecLoc (↑U : Set V) F P m₁ m₂ := by
  have hL := leave_enc hP
  have hUc : ((U.image some : Finset (Option V)) : Set (Option V)) = some '' (↑U : Set V) :=
    Finset.coe_image
  have hU' : LeaveIn (↑(U.image some) : Set (Option V)) (enc F P) := by
    rw [hUc]
    exact leaveIn_enc hP (fun e he x hx => Finset.mem_coe.2 (hU e he x hx))
  have h := OD4.asym_2_14_local (U.image some) (enc_packing hP) hU' h1 h2 hk1 hk2
    (by rw [hL, card_up]; exact hcard) (w := some w) (by rw [hL, deg_up_some]; exact hw)
    (by
      intro v hv
      rw [hL]
      cases v with
      | none => exact Or.inl (deg_up_none _)
      | some v =>
        rw [deg_up_some]
        exact h02 v (fun h => hv (by rw [h])))
    (by rw [hL]; exact nComp_up.2 hk)
    (fun hk1' as hch hodd' => hodd hk1' as (isChain_of_up (by rwa [hL] at hch)) hodd')
  rw [hUc] at h
  unfold DecLoc at h
  exact evenDecLoc_of_enc (↑U) hP h

end EvEnc

end Alspach
