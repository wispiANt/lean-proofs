module

public import Alspach.NLEgd
public import Alspach.AsymOneDeg4
public import Alspach.AsymTwoDeg4

@[expose] public section

/-!
# V Lemma 40 (SubgraphNotLasso): the frame, and cases (i), (ii), `n` odd

Bryant–Horsley–Pettersson (V), Lemma 40 (p. 20). `V` is the vertex set, `U ⊆ V`, `P` an
`(M)`-packing of `K_V` (here `n` odd: a list of cycles, `IsPacking (completeEdges V) P`) whose leave
`L` lies in `U` (`LeaveIn U P`). For a spanning even subgraph `G` of `L` (`G ⊆ L`, `L - G` even)
of one of four shapes, V finds an `(M, m)`-packing equivalent to `P` on `V \ U`.

* `GrowLoc U P m`: V's conclusion. An `(M, m)`-packing `P'` (lengths `P`'s then `m`), equivalent to
  `P` on `V \ U`, whose leave still lies in `U` (what O5 needs to apply Lemma 41 again).
* `grow_of_dec`: V's proof, second paragraph — from an `(M, M†, m, e - m)`-decomposition of `K_V`
  equivalent to `P ∪ A` on `V \ U`, remove cycles of lengths `M†` and `e - m` inside `U`.
* `extend_to`: V's proof, first paragraph — add a cycle decomposition `A` of `L - G` to `P`.
* `snl_i` (case (i), via V Lemma 26 = Asym 2.14 `OD4.asym_2_14_local`) and `snl_ii` (case (ii), via
  V Lemma 27 = Asym 2.11 `asym_2_11_local`).
* `leave_even`: for `n` odd the leave of any packing of `K_n` is even.
-/

namespace Alspach

namespace NL

open Finset

/-! ## List bookkeeping -/

section Lists

variable {α : Type*} [DecidableEq α]

theorem exists_split_of_perm (f : α → ℕ) (l1 : List ℕ) : ∀ (Z : List α) (l2 : List ℕ),
    (Z.map f).Perm (l1 ++ l2) →
      ∃ Z1 Z2, Z.Perm (Z1 ++ Z2) ∧ Z1.map f = l1 ∧ (Z2.map f).Perm l2 := by
  induction l1 with
  | nil => exact fun Z l2 h => ⟨[], Z, List.Perm.refl _, rfl, h⟩
  | cons a l1 ih =>
    intro Z l2 h
    have ha : a ∈ Z.map f := h.symm.subset (by simp)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    have hZ : Z.Perm (z :: Z.erase z) := List.perm_cons_erase hz
    have h2 : ((Z.erase z).map f).Perm (l1 ++ l2) := by
      have := (hZ.map f).symm.trans h
      simpa using this
    obtain ⟨Z1, Z2, hp, h1, h3⟩ := ih (Z.erase z) l2 h2
    exact ⟨z :: Z1, Z2, hZ.trans (List.Perm.cons z hp), by simp [h1], h3⟩

theorem exists_perm_map_eq (f : α → ℕ) {l : List ℕ} {R : List α} (h : (R.map f).Perm l) :
    ∃ R' : List α, R'.Perm R ∧ R'.map f = l := by
  obtain ⟨Z1, Z2, hp, h1, h3⟩ := exists_split_of_perm f l R [] (by simpa using h)
  have hZ2 : Z2 = [] := by
    have := h3.length_eq
    simpa using this
  subst hZ2
  exact ⟨Z1, by simpa using hp.symm, h1⟩

end Lists

variable {V : Type*} [DecidableEq V]

theorem forall₂_lengths {S : Set V} {X Y : List (List V)} (h : List.Forall₂ (CycAgreeOn S) X Y) :
    X.map List.length = Y.map List.length := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h.1, ih]

theorem meeting_perm {S : Set V} {l l' : List (List V)} (h : l.Perm l') :
    (meeting S l).Perm (meeting S l') := by
  unfold meeting
  exact h.filter _

theorem meeting_meeting {S : Set V} (l : List (List V)) : meeting S (meeting S l) = meeting S l := by
  unfold meeting
  rw [List.filter_filter]
  simp

theorem exists_meeting_split (S : Set V) (l : List (List V)) :
    ∃ Z, l.Perm (meeting S l ++ Z) ∧ ∀ c ∈ Z, c ∈ l ∧ ¬ ∃ x ∈ c, x ∈ S := by
  unfold meeting
  refine ⟨_, (List.filter_append_perm _ l).symm, ?_⟩
  intro c hc
  rw [List.mem_filter] at hc
  simpa using hc

theorem edgesOf_perm {l l' : List (List V)} (h : l.Perm l') : (edgesOf l).Perm (edgesOf l') :=
  h.flatMap_right _

variable [Fintype V]

/-! ## V's conclusion -/

/-- V Lemma 40/41's conclusion (`n` odd): an `(M, m)`-packing `P'` of `K_V` (the lengths of `P`,
then `m`), equivalent to `P` on `V \ U`, whose leave lies in `U`. -/
def GrowLoc (U : Finset V) (P : List (List V)) (m : ℕ) : Prop :=
  ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
    P'.map List.length = P.map List.length ++ [m] ∧ EquivOff (↑U : Set V) P P' ∧
    LeaveIn (↑U : Set V) P'

/-- V Lemma 40, proof, second paragraph: an `(M, M†, m, e - m)`-decomposition `Q ++ [D₁, D₂]` of
`K_V`, equivalent to `P ∪ A` on `V \ U` with `A`, `D₁`, `D₂` inside `U`, contains cycles of
lengths `M†` inside `U`; removing them and `D₂` leaves the required `(M, m)`-packing. -/
theorem grow_of_dec (U : Finset V) {P A Q : List (List V)} {D₁ D₂ : List V} {m : ℕ}
    (hA : ∀ c ∈ A, ∀ x ∈ c, x ∈ U)
    (hD : IsDecomp (completeEdges V) (Q ++ [D₁, D₂]))
    (hl : Q.map List.length = (P ++ A).map List.length) (h1 : D₁.length = m)
    (hD1 : ∀ x ∈ D₁, x ∈ U) (hD2 : ∀ x ∈ D₂, x ∈ U) (hE : EquivOff (↑U : Set V) (P ++ A) Q) :
    GrowLoc U P m := by
  have inU : ∀ c : List V, (¬ ∃ x ∈ c, x ∈ (↑U : Set V)ᶜ) → ∀ x ∈ c, x ∈ U := by
    intro c hc x hx
    by_contra hxU
    exact hc ⟨x, hx, by simp [hxU]⟩
  have hAm : meeting (↑U : Set V)ᶜ A = [] :=
    Loc.meeting_compl_eq_nil (fun c hc x hx => Finset.mem_coe.2 (hA c hc x hx))
  have hE' : EquivOn (↑U : Set V)ᶜ (P ++ A) Q := hE
  obtain ⟨X1, Y1, hX1, hY1, hF⟩ := hE'
  rw [meeting_append, hAm, List.append_nil] at hX1
  have hlen := forall₂_lengths hF
  obtain ⟨Z, hQZ, hZ⟩ := exists_meeting_split (↑U : Set V)ᶜ Q
  obtain ⟨PU, hPPU, -⟩ := exists_meeting_split (↑U : Set V)ᶜ P
  obtain ⟨Y, hY⟩ : ∃ Y, Y = meeting (↑U : Set V)ᶜ Q := ⟨_, rfl⟩
  rw [← hY] at hQZ hY1
  have e1 : ((Q.map List.length : List ℕ) : Multiset ℕ) =
      ((Y.map List.length : List ℕ) : Multiset ℕ) + ((Z.map List.length : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, ← List.map_append, Multiset.coe_eq_coe]
    exact hQZ.map _
  have e2 : ((P.map List.length : List ℕ) : Multiset ℕ) =
      (((meeting (↑U : Set V)ᶜ P).map List.length : List ℕ) : Multiset ℕ) +
        ((PU.map List.length : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_add, ← List.map_append, Multiset.coe_eq_coe]
    exact hPPU.map _
  have e3 : (((meeting (↑U : Set V)ᶜ P).map List.length : List ℕ) : Multiset ℕ) =
      ((Y.map List.length : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_eq_coe]
    exact (hX1.symm.map List.length).trans (by rw [hlen]; exact hY1.map List.length)
  have e4 : ((Q.map List.length : List ℕ) : Multiset ℕ) =
      ((P.map List.length : List ℕ) : Multiset ℕ) + ((A.map List.length : List ℕ) : Multiset ℕ) := by
    rw [hl, List.map_append, Multiset.coe_add]
  have hcount : ((Z.map List.length : List ℕ) : Multiset ℕ) =
      ((A.map List.length : List ℕ) : Multiset ℕ) + ((PU.map List.length : List ℕ) : Multiset ℕ) := by
    have h := e1.symm.trans e4
    rw [e2, e3, add_assoc] at h
    rw [add_comm]
    exact add_left_cancel h
  obtain ⟨Z1, Z2, hZ12, hZ1, hZ2⟩ := exists_split_of_perm List.length (A.map List.length) Z
    (PU.map List.length) (Multiset.coe_eq_coe.1 (by rw [hcount, Multiset.coe_add]))
  have hR : ((Y ++ Z2).map List.length).Perm (P.map List.length) := by
    rw [← Multiset.coe_eq_coe, List.map_append, ← Multiset.coe_add, e2, e3,
      Multiset.coe_eq_coe.2 hZ2]
  obtain ⟨R', hR'R, hR'l⟩ := exists_perm_map_eq List.length hR
  have hperm : ((R' ++ [D₁]) ++ (Z1 ++ [D₂])).Perm (Q ++ ([D₁] ++ [D₂])) := by
    rw [← Multiset.coe_eq_coe]
    have a1 : (R' : Multiset (List V)) = (Y : Multiset (List V)) + (Z2 : Multiset (List V)) := by
      rw [Multiset.coe_add, Multiset.coe_eq_coe]
      exact hR'R
    have a2 : (Q : Multiset (List V)) =
        (Y : Multiset (List V)) + (Z1 : Multiset (List V)) + (Z2 : Multiset (List V)) := by
      rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_eq_coe, List.append_assoc]
      exact hQZ.trans (List.Perm.append_left _ hZ12)
    simp only [← Multiset.coe_add]
    rw [a1, a2]
    abel
  have hfull : IsDecomp (completeEdges V) (Q ++ ([D₁] ++ [D₂])) := hD
  have hnd : (edgesOf ((R' ++ [D₁]) ++ (Z1 ++ [D₂]))).Nodup :=
    (edgesOf_perm hperm).nodup_iff.2 hfull.nodup
  have hmemfull : ∀ c, c ∈ (R' ++ [D₁]) ++ (Z1 ++ [D₂]) → c ∈ Q ++ ([D₁] ++ [D₂]) :=
    fun c hc => hperm.subset hc
  have hP' : IsPacking (completeEdges V) (R' ++ [D₁]) := by
    refine ⟨fun c hc => hfull.isCycle c (hmemfull c (List.mem_append_left (Z1 ++ [D₂]) hc)), ?_, ?_⟩
    · rw [edgesOf_append, List.nodup_append] at hnd
      exact hnd.1
    · intro e he
      exact hfull.subset e ((edgesOf_perm hperm).subset
        (by rw [edgesOf_append]; exact List.mem_append_left _ he))
  refine ⟨R' ++ [D₁], hP', by simp [hR'l, h1], ?_, ?_⟩
  · -- equivalent off `U`
    show EquivOn (↑U : Set V)ᶜ P (R' ++ [D₁])
    have hm1 : meeting (↑U : Set V)ᶜ (R' ++ [D₁]) = meeting (↑U : Set V)ᶜ R' := by
      rw [meeting_append, Loc.meeting_compl_eq_nil (R := [D₁])
        (fun c hc x hx => by
          rw [List.mem_singleton] at hc
          subst hc
          exact Finset.mem_coe.2 (hD1 x hx)), List.append_nil]
    have hm2 : meeting (↑U : Set V)ᶜ Z2 = [] := Loc.meeting_compl_eq_nil (fun c hc x hx => by
      have hcZ : c ∈ Z := hZ12.symm.subset (List.mem_append_right _ hc)
      exact Finset.mem_coe.2 (inU c (hZ c hcZ).2 x hx))
    refine ⟨X1, Y1, hX1, ?_, hF⟩
    rw [hm1]
    refine hY1.trans ?_
    have := meeting_perm (S := (↑U : Set V)ᶜ) hR'R
    rw [meeting_append, hY, meeting_meeting, ← hY, hm2, List.append_nil] at this
    exact this.symm
  · -- the leave lies in `U`
    intro e he x hx
    rw [mem_leave] at he
    have hc := hfull.cover e he.1
    have hc' := (edgesOf_perm hperm).symm.subset hc
    rw [edgesOf_append, List.mem_append] at hc'
    rcases hc' with hc' | hc'
    · exact absurd hc' he.2
    · obtain ⟨c, hcm, hce⟩ := mem_edgesOf.1 hc'
      have hxc := mem_of_mem_cycleEdges hce hx
      rcases List.mem_append.1 hcm with hcm | hcm
      · have hcZ : c ∈ Z := hZ12.symm.subset (List.mem_append_left _ hcm)
        exact Finset.mem_coe.2 (inU c (hZ c hcZ).2 x hxc)
      · rw [List.mem_singleton] at hcm
        subst hcm
        exact Finset.mem_coe.2 (hD2 x hxc)

/-! ## Adding the cycles of `L - G` -/

theorem add_cycles {P A : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hA : ∀ c ∈ A, IsCycleList c) (hAn : (edgesOf A).Nodup)
    (hsub : cycs A ⊆ leave (completeEdges V) P) :
    IsPacking (completeEdges V) (P ++ A) ∧
      leave (completeEdges V) (P ++ A) = leave (completeEdges V) P \ cycs A := by
  have hmemA : ∀ e, e ∈ edgesOf A → e ∈ leave (completeEdges V) P :=
    fun e he => hsub (List.mem_toFinset.2 he)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact hP.isCycle c h
    · exact hA c h
  · rw [edgesOf_append, List.nodup_append]
    refine ⟨hP.nodup, hAn, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (mem_leave.1 (hmemA a hb)).2 ha
  · intro e he
    rw [edgesOf_append, List.mem_append] at he
    rcases he with he | he
    · exact hP.subset e he
    · exact leave_subset (hmemA e he)
  · ext e
    simp only [mem_leave, Finset.mem_sdiff, edgesOf_append, List.mem_append, not_or, cycs,
      List.mem_toFinset]
    tauto

/-- V Lemma 40, proof, first paragraph: `L - G` is even, so it has a cycle decomposition `A`;
`P ∪ A` is a packing with leave `G`, equivalent to `P` on `V \ U` (`A` lies in `U`). -/
theorem extend_to (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {G : Finset (Sym2 V)} (hGL : G ⊆ leave (completeEdges V) P)
    (hev : ∀ v, Even (deg (leave (completeEdges V) P \ G) v)) :
    ∃ A : List (List V), (∀ c ∈ A, ∀ x ∈ c, x ∈ U) ∧ IsPacking (completeEdges V) (P ++ A) ∧
      leave (completeEdges V) (P ++ A) = G ∧ LeaveIn (↑U : Set V) (P ++ A) := by
  obtain ⟨A, hAc, hAn, hAL, -⟩ := egd_list ((noLoop_leave P).sdiff G) hev
  have hsub : cycs A ⊆ leave (completeEdges V) P := by
    rw [hAL]
    exact Finset.sdiff_subset
  obtain ⟨hPA, hl⟩ := add_cycles hP hAc hAn hsub
  have hlG : leave (completeEdges V) (P ++ A) = G := by
    rw [hl, hAL, Finset.sdiff_sdiff_eq_self hGL]
  refine ⟨A, ?_, hPA, hlG, ?_⟩
  · intro c hc x hx
    obtain ⟨e, he, hxe⟩ := exists_edge_of_mem (hAc c hc) hx
    have : e ∈ leave (completeEdges V) P := hsub (cyc_subset_cycs hc he)
    exact Finset.mem_coe.1 (hU e this x hxe)
  · intro e he x hx
    rw [hlG] at he
    exact hU e (hGL he) x hx

/-! ## Small facts -/

/-- A loopless edge set inside `U` with two vertices of degree 4, the rest of degree 0 or 2, and
at most `|U| + 1` edges has a vertex of `U` of degree 0. -/
theorem exists_isolated_U (U : Finset V) {G : Finset (Sym2 V)} (hG : NoLoop G)
    (hGU : ∀ e ∈ G, ∀ x ∈ e, x ∈ U) {u v : V} (huv : u ≠ v) (hu : deg G u = 4)
    (hv : deg G v = 4) (h02 : ∀ w, w ≠ u → w ≠ v → deg G w = 0 ∨ deg G w = 2)
    (hcard : G.card ≤ U.card + 1) : ∃ x ∈ U, deg G x = 0 := by
  by_contra hno
  push_neg at hno
  have hin : ∀ x, deg G x ≠ 0 → x ∈ U := by
    intro x h0
    obtain ⟨e, he, hxe⟩ := deg_pos_iff.1 (Nat.pos_of_ne_zero h0)
    exact hGU e he x hxe
  have hsum : ∑ x ∈ U, deg G x = 2 * G.card := by
    rw [← sum_deg G hG]
    refine Finset.sum_subset (Finset.subset_univ U) ?_
    intro x _ hx
    by_contra h0
    exact hx (hin x h0)
  have huU : u ∈ U := hin u (by omega)
  have hvU : v ∈ U := hin v (by omega)
  have hle : ∑ x ∈ U, (2 + (if x = u then 2 else 0) + (if x = v then 2 else 0)) ≤
      ∑ x ∈ U, deg G x := by
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hxu : x = u
    · subst hxu
      simp [huv, hu]
    by_cases hxv : x = v
    · subst hxv
      simp [Ne.symm huv, hv]
    rcases h02 x hxu hxv with h | h
    · exact absurd h (hno x hx)
    · simp [hxu, hxv, h]
  rw [hsum] at hle
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq', huU, hvU] at hle
  omega

/-- A chain with exactly one vertex of degree 4 is a 2-chain. -/
theorem chain_two {G : Finset (Sym2 V)} {w : V} (h02 : ∀ v, v ≠ w → deg G v = 0 ∨ deg G v = 2)
    {as : List ℕ} (hch : IsChain G as) : ∃ a b, as = [a, b] := by
  obtain ⟨A, x, hA, rfl, rfl⟩ := hch
  have hx : x.length ≤ 1 := by
    have h1 : x.toFinset ⊆ {w} := fun y hy => Finset.mem_singleton.2 (by
      have := (hA.deg_eq_four_iff y).2 (List.mem_toFinset.1 hy)
      by_contra hne
      rcases h02 y hne with h | h <;> omega)
    have := Finset.card_le_card h1
    rwa [List.toFinset_card_of_nodup hA.nodup_x, Finset.card_singleton] at this
  have hlen2 : A.length = 2 := by
    have := hA.length_x
    have := hA.two_le
    omega
  rcases A with _ | ⟨c, _ | ⟨d, _ | ⟨e, A⟩⟩⟩
  · simp only [List.length_nil] at hlen2; omega
  · simp only [List.length_cons, List.length_nil] at hlen2; omega
  · exact ⟨c.length, d.length, rfl⟩
  · simp only [List.length_cons] at hlen2; omega

/-! ## Case (i): V Lemma 26 (Asym 2.14) -/

/-- **V Lemma 40 (i)** (`n` odd). `G ⊆ L` with `L - G` even; `Δ(G) = 4` with exactly one vertex `w`
of degree 4 (the others 0 or 2); `G` has `k ≤ 2` non-trivial components; `|E(G)| ≥ m + 3`; and,
if `m` and `|E(G)| - m` are both even, `G` is not two odd cycles (V: "if `m = 4`"; for
`m ∈ {3, 4, 5}` this is V's condition, since two odd cycles have an even number of edges).
Then there is an `(M, m)`-packing equivalent to `P` on `V \ U`. -/
theorem snl_i (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {m : ℕ} (hm3 : 3 ≤ m)
    {G : Finset (Sym2 V)} (hGL : G ⊆ leave (completeEdges V) P)
    (hev : ∀ v, Even (deg (leave (completeEdges V) P \ G) v))
    {w : V} (hw : deg G w = 4) (h02 : ∀ v, v ≠ w → deg G v = 0 ∨ deg G v = 2)
    {k : ℕ} (hk : NComp G k) (hk2 : k ≤ 2) (hcard : m + 3 ≤ G.card)
    (hodd : m % 2 = 0 → (G.card - m) % 2 = 0 →
      ¬ ∃ a b, IsChain G [a, b] ∧ a % 2 = 1 ∧ b % 2 = 1) :
    GrowLoc U P m := by
  obtain ⟨A, hAU, hPA, hl, hUPA⟩ := extend_to U hP hU hGL hev
  have hodd' : k = 1 → ∀ as, IsChain (leave (completeEdges V) (P ++ A)) as → ChainOdd as →
      m % 2 = 1 ∧ (G.card - m) % 2 = 1 := by
    intro _ as hch hco
    rw [hl] at hch
    obtain ⟨a, b, rfl⟩ := chain_two h02 hch
    have hc : G.card = a + b := by rw [hch.card]; simp
    have ha : a % 2 = 1 := hco.1 a rfl
    have hb : b % 2 = 1 := hco.2 b (by simp)
    by_contra hne
    have hm : m % 2 = 0 := by omega
    exact hodd hm (by omega) ⟨a, b, hch, ha, hb⟩
  obtain ⟨Q, D₁, D₂, h1, h2, h3, -, h5, h6, h7⟩ := OD4.asym_2_14_local U hPA hUPA (k := k)
    (m₁ := m) (m₂ := G.card - m) hm3 (by omega) (by omega) (by omega) (by rw [hl]; omega)
    (w := w) (by rw [hl]; exact hw) (by rw [hl]; exact h02) (by rw [hl]; exact hk) hodd'
  exact grow_of_dec U hAU h1 h2 h3 (fun x hx => Finset.mem_coe.1 (h5 x hx))
    (fun x hx => Finset.mem_coe.1 (h6 x hx)) h7

/-! ## Case (ii): V Lemma 27 (Asym 2.11) -/

/-- **V Lemma 40 (ii)** (`n` odd). `G ⊆ L` with `L - G` even; `Δ(G) = 4` with exactly two vertices
`u`, `v` of degree 4 (the others 0 or 2); one non-trivial component; `|E(G)| ≥ m + 3`; some
vertex of `U` has degree 0 in `G` if `m = 3`. Here `3 ≤ m ≤ 5` and `|U| ≥ 10` (V:
`m ∈ {3, 4, 5}`). Then there is an `(M, m)`-packing equivalent to `P` on `V \ U`. -/
theorem snl_ii (U : Finset V) (hU10 : 10 ≤ U.card) {P : List (List V)}
    (hP : IsPacking (completeEdges V) P) (hU : LeaveIn (↑U : Set V) P) {m : ℕ} (hm3 : 3 ≤ m)
    (hm5 : m ≤ 5) {G : Finset (Sym2 V)} (hGL : G ⊆ leave (completeEdges V) P)
    (hev : ∀ v, Even (deg (leave (completeEdges V) P \ G) v))
    {u v : V} (huv : u ≠ v) (hu : deg G u = 4) (hv : deg G v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v → deg G w = 0 ∨ deg G w = 2) (hc : OneComp G)
    (hcard : m + 3 ≤ G.card) (hy : m = 3 → ∃ x ∈ U, deg G x = 0) :
    GrowLoc U P m := by
  obtain ⟨A, hAU, hPA, hl, hUPA⟩ := extend_to U hP hU hGL hev
  have hGU : ∀ e ∈ G, ∀ x ∈ e, x ∈ U := fun e he x hx => Finset.mem_coe.1 (hU e (hGL he) x hx)
  have hy' : m = 3 ∨ G.card - m = 3 →
      ∃ y ∈ (↑U : Set V), deg (leave (completeEdges V) (P ++ A)) y = 0 := by
    intro h
    rw [hl]
    by_cases h3 : m = 3
    · obtain ⟨x, hx, h0⟩ := hy h3
      exact ⟨x, Finset.mem_coe.2 hx, h0⟩
    · have he : G.card ≤ U.card + 1 := by omega
      obtain ⟨x, hx, h0⟩ := exists_isolated_U U (fun e he => noLoop_leave P e (hGL he)) hGU huv hu hv h02 he
      exact ⟨x, Finset.mem_coe.2 hx, h0⟩
  obtain ⟨Q, D₁, D₂, h1, h2, h3, -, h5, h6, h7⟩ := asym_2_11_local (↑U : Set V) hPA hUPA
    (m₁ := m) (m₂ := G.card - m) hm3 (by omega) (by rw [hl]; omega) (by rw [hl]; exact hc) huv
    (by rw [hl]; exact hu) (by rw [hl]; exact hv) (by rw [hl]; exact h02) hy'
  exact grow_of_dec U hAU h1 h2 h3 (fun x hx => Finset.mem_coe.1 (h5 x hx))
    (fun x hx => Finset.mem_coe.1 (h6 x hx)) h7

/-! ## Adding one cycle of the leave -/

/-- An `m`-cycle of `L` inside `U` can be added to `P` directly. -/
theorem grow_of_cycle (U : Finset V) {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hU : LeaveIn (↑U : Set V) P) {c : List V} (hc : IsCycleList c)
    (hsub : cyc c ⊆ leave (completeEdges V) P) (hcU : ∀ x ∈ c, x ∈ U) :
    GrowLoc U P c.length := by
  have hn : (edgesOf [c]).Nodup := by simpa [edgesOf] using nodup_cycleEdges hc
  have hs : cycs [c] ⊆ leave (completeEdges V) P := by
    rw [cycs_cons, cycs_nil, Finset.union_empty]
    exact hsub
  obtain ⟨hPc, hl⟩ := add_cycles hP (by simpa using hc) hn hs
  refine ⟨P ++ [c], hPc, by simp, ?_, ?_⟩
  · have := Loc.equivOff_append (U := (↑U : Set V)) (Q := P) (Q' := P) (R := []) (R' := [c])
      EquivOn.refl
      (by simp) (fun d hd x hx => by
        rw [List.mem_singleton] at hd
        subst hd
        exact Finset.mem_coe.2 (hcU x hx))
    simpa using this
  · intro e he x hx
    rw [hl] at he
    exact hU e (Finset.mem_sdiff.1 he).1 x hx

/-! ## `n` odd: the leave is even -/

theorem deg_complete (v : V) : deg (completeEdges V) v = Fintype.card V - 1 := by
  classical
  have h := SimpleGraph.card_incidenceFinset_eq_degree (⊤ : SimpleGraph V) v
  rw [SimpleGraph.complete_graph_degree] at h
  rw [← h]
  unfold deg
  congr 1
  ext e
  rw [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, mem_completeEdges_iff]
  exact Iff.rfl

/-- For `n = |V|` odd, every vertex has even degree in the leave of a packing of `K_n`. -/
theorem leave_even (hn : Odd (Fintype.card V)) {P : List (List V)}
    (hP : IsPacking (completeEdges V) P) (v : V) : Even (deg (leave (completeEdges V) P) v) := by
  have hK : completeEdges V = leave (completeEdges V) P ∪ cycs P := by
    ext e
    simp only [Finset.mem_union, mem_leave, cycs, List.mem_toFinset]
    constructor
    · intro he
      by_cases h : e ∈ edgesOf P
      · exact Or.inr h
      · exact Or.inl ⟨he, h⟩
    · rintro (⟨he, -⟩ | he)
      · exact he
      · exact hP.subset e he
  have hd : Disjoint (leave (completeEdges V) P) (cycs P) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (mem_leave.1 he).2 (List.mem_toFinset.1 he')
  have h1 := deg_union hd v
  rw [← hK, deg_complete, deg_cycs hP.isCycle hP.nodup] at h1
  obtain ⟨r, hr⟩ := hn
  exact ⟨deg (leave (completeEdges V) P) v / 2, by omega⟩

end NL

end Alspach
