module

public import Alspach.NLSnl
public import Alspach.EvenEnc

@[expose] public section

/-!
# V Lemmas 39-41 (NotLasso) for `n` even, as V Lemma 44 calls them

For `n` even V works with `(M)*`-packings `{I, C₁, …, C_t}` of `K_V`, `I` a 1-factor
(`IsEvenPacking F P`, leave `evenLeave F P`). V Lemma 44 grows such a packing by repeated
V Lemma 41: an `(M, m)*`-packing equivalent to the old one on `V \ U` (`EvenGrowLoc`).

No proof is redone. `enc F P` (`EvenEnc`) packs `K_{V+∞}` with the same leave, and
`|V + ∞| = |V| + 1` is odd, so the odd-form `NL.lemma41` applies to it with `U` read as
`some '' U` (`∞ ∉ U`). `evenGrowLoc_of_enc` reads any odd `GrowLoc` of the encoding back:
the new `m`-cycle is chosen among the cycles inside `U` (a length count shows one has length `m`),
the other cycles are reordered to the lengths of `enc F P`, and `EvEnc.decode` turns the
triangles through `∞` into the new 1-factor.

* V Lemma 39 (`NL.egd_list`) is a statement about even graphs; it has no parity of `n`.
* V Lemma 40 (all four cases) concludes `NL.GrowLoc`; any of its forms for `enc F P` gives the
  even form through `evenGrowLoc_of_enc` (the hypotheses are read on `up (evenLeave F P)`).
* V Lemma 41, `n` even: `even_lemma41`.
-/

namespace Alspach

namespace EvNL

open Finset EvEnc

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

/-- V Lemma 41's conclusion for `n` even: an `(M, m)*`-packing `{F'} ∪ P'` of `K_V` (the lengths
of `P`, then `m`), equivalent to `{F} ∪ P` on `V \ U`, whose leave lies in `U`. -/
def EvenGrowLoc (U : Finset V) (F : Finset (Sym2 V)) (P : List (List V)) (m : ℕ) : Prop :=
  ∃ (F' : Finset (Sym2 V)) (P' : List (List V)), IsEvenPacking F' P' ∧
    P'.map List.length = P.map List.length ++ [m] ∧ EvenEquivOn (↑U : Set V)ᶜ F P F' P' ∧
    ∀ e ∈ evenLeave F' P', ∀ x ∈ e, x ∈ U

section Perm

variable {W : Type*} [DecidableEq W]

theorem isPacking_perm {E : Finset (Sym2 W)} {l l' : List (List W)} (h : l.Perm l')
    (hp : IsPacking E l) : IsPacking E l' :=
  ⟨fun c hc => hp.isCycle c (h.mem_iff.2 hc), (NL.edgesOf_perm h).nodup_iff.1 hp.nodup,
    fun e he => hp.subset e ((NL.edgesOf_perm h).mem_iff.2 he)⟩

theorem leave_perm {E : Finset (Sym2 W)} {l l' : List (List W)} (h : l.Perm l') :
    leave E l = leave E l' := by
  ext e
  rw [mem_leave, mem_leave, (NL.edgesOf_perm h).mem_iff]

end Perm

/-- Any odd `U`-local growth of the encoding `enc F P` (with `U` read as `some '' U`) decodes to
the even one. -/
theorem evenGrowLoc_of_enc (U : Finset V) (hP : IsEvenPacking F P) {m : ℕ}
    (h : NL.GrowLoc (U.image some) (enc F P) m) : EvenGrowLoc U F P m := by
  obtain ⟨P'', hpk, hlen, hE, hLI⟩ := h
  have hS : (none : Option V) ∈ (↑(U.image some) : Set (Option V))ᶜ := by simp
  -- a cycle of `P''` inside `U` of length `m`
  obtain ⟨Q, Q', hQ, hQ', h2⟩ := hE
  obtain ⟨Z1, hZ1, -⟩ := NL.exists_meeting_split ((↑(U.image some) : Set (Option V))ᶜ) (enc F P)
  obtain ⟨Z2, hZ2, hZ2m⟩ := NL.exists_meeting_split ((↑(U.image some) : Set (Option V))ᶜ) P''
  have hml : ((meeting (↑(U.image some) : Set (Option V))ᶜ (enc F P)).map List.length).Perm
      ((meeting (↑(U.image some) : Set (Option V))ᶜ P'').map List.length) := by
    have e1 := (hQ.map List.length).symm
    have e2 := hQ'.map List.length
    rw [NL.forall₂_lengths h2] at e1
    exact e1.trans e2
  have hcount : ((meeting (↑(U.image some) : Set (Option V))ᶜ P'').map List.length ++ Z2.map List.length).Perm
      ((meeting (↑(U.image some) : Set (Option V))ᶜ P'').map List.length ++ (Z1.map List.length ++ [m])) := by
    have a1 : (P''.map List.length).Perm
        ((meeting (↑(U.image some) : Set (Option V))ᶜ P'').map List.length ++ Z2.map List.length) := by
      rw [← List.map_append]; exact hZ2.map _
    have a2 : ((enc F P).map List.length).Perm
        ((meeting (↑(U.image some) : Set (Option V))ᶜ (enc F P)).map List.length ++ Z1.map List.length) := by
      rw [← List.map_append]; exact hZ1.map _
    refine a1.symm.trans ?_
    rw [hlen, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    exact a2.trans (hml.append_right _)
  have hZ := List.perm_append_left_iff _ |>.1 hcount
  have hmZ : m ∈ Z2.map List.length := hZ.symm.subset (by simp)
  obtain ⟨D, hDZ, hDlen⟩ := List.mem_map.1 hmZ
  obtain ⟨hD, hDS⟩ := hZ2m D hDZ
  have hDU : ∀ x ∈ D, x ∈ (↑(U.image some) : Set (Option V)) := by
    intro x hx
    by_contra hxU
    exact hDS ⟨x, hx, hxU⟩
  have hDn : none ∉ D := fun hn => by simpa using hDU none hn
  -- the other cycles, reordered to the lengths of `enc F P`
  have hPD : P''.Perm (D :: P''.erase D) := List.perm_cons_erase hD
  have hRlen : ((P''.erase D).map List.length).Perm ((enc F P).map List.length) := by
    have a := (hPD.map List.length).symm
    rw [hlen, List.map_cons, hDlen] at a
    exact (a.trans (List.perm_append_singleton m _)).cons_inv
  obtain ⟨R', hR'R, hR'len⟩ := NL.exists_perm_map_eq List.length hRlen
  have hPerm : (R' ++ [D]).Perm P'' :=
    ((hR'R.append_right [D]).trans (List.perm_append_singleton D _)).trans hPD.symm
  have hRX : IsPacking (completeEdges (Option V)) (R' ++ [D]) := isPacking_perm hPerm.symm hpk
  have hX : ∀ c ∈ [D], none ∉ c := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact hDn
  have hcov : ∀ a : V, s(none, some a) ∈ edgesOf (R' ++ [D]) := by
    intro a
    by_contra hne
    have hl : s(none, some a) ∈ leave (completeEdges (Option V)) P'' := by
      rw [← leave_perm hPerm, mem_leave]
      exact ⟨mem_completeEdges.2 (by simp), hne⟩
    simpa using hLI _ hl none (Sym2.mem_mk_left _ _)
  have hEq' : EquivOn (↑(U.image some) : Set (Option V))ᶜ (enc F P) R' := by
    refine ⟨Q, Q', hQ, hQ'.trans ?_, h2⟩
    have a := NL.meeting_perm (S := (↑(U.image some) : Set (Option V))ᶜ) hPerm.symm
    rw [meeting_append, Loc.meeting_compl_eq_nil (U := (↑(U.image some) : Set (Option V)))
      (R := [D]) (by intro c hc; rw [List.mem_singleton] at hc; subst hc; exact hDU),
      List.append_nil] at a
    exact a
  obtain ⟨P0, hF', hpack, hP0len, hEq, hleave⟩ := decode hP hRX hX hcov hEq' hS hR'len
  have hpre : some ⁻¹' (↑(U.image some) : Set (Option V))ᶜ = (↑U : Set V)ᶜ := by
    ext x
    simp
  rw [hpre] at hEq
  have hpD : (pull D).map some = D := map_pull' hDn
  have hpUl : ∀ x ∈ pull D, x ∈ U := by
    intro x hx
    have : some x ∈ D := by rw [← hpD]; exact some_mem_list.2 hx
    simpa using hDU _ this
  have hplen : (pull D).length = m := by
    have := congrArg List.length hpD
    rw [List.length_map] at this
    rw [this, hDlen]
  refine ⟨newF R', P0 ++ [pull D], ⟨hF', hpack⟩, ?_, ⟨?_, hEq.2⟩, ?_⟩
  · rw [List.map_append, hP0len]
    simp [hplen]
  · have a := Loc.equivOff_append (U := (↑U : Set V)) (Q := P) (Q' := P0) (R := [])
      (R' := [pull D]) hEq.1 (by simp)
      (by intro c hc; rw [List.mem_singleton] at hc; subst hc; exact fun x hx => hpUl x hx)
    rwa [List.append_nil] at a
  · intro e he x hx
    have a := (hleave e).1 he
    rw [leave_perm hPerm] at a
    simpa using hLI _ a (some x) (some_mem_map.2 hx)

/-- **V Lemma 41, `n` even.** `|U| ≥ 10`, `m ∈ {3, 4, 5}`, `{F} ∪ P` an `(M)*`-packing of `K_V`
(`F` a 1-factor) whose leave lies in `U` and has `|E(L)| ≥ |U| + m`. Then there is an
`(M, m)*`-packing of `K_V` equivalent to `{F} ∪ P` on `V \ U` whose leave lies in `U`. -/
theorem even_lemma41 (hn : Even (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card)
    (hP : IsEvenPacking F P) (hU : ∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U)
    {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 5) (hcard : U.card + m ≤ (evenLeave F P).card) :
    EvenGrowLoc U F P m := by
  have hcU : (U.image some).card = U.card :=
    Finset.card_image_of_injective _ (Option.some_injective V)
  have hUc : ((U.image some : Finset (Option V)) : Set (Option V)) = some '' (↑U : Set V) :=
    Finset.coe_image
  have hU' : LeaveIn (↑(U.image some) : Set (Option V)) (enc F P) := by
    rw [hUc]
    exact leaveIn_enc hP (fun e he x hx => Finset.mem_coe.2 (hU e he x hx))
  refine evenGrowLoc_of_enc U hP (NL.lemma41 ?_ (U.image some) (by rw [hcU]; exact hU10)
    (enc_packing hP) hU' hm ?_)
  · rw [Fintype.card_option]; exact hn.add_one
  · rw [leave_enc hP, card_up, hcU]; exact hcard

end EvNL

end Alspach
