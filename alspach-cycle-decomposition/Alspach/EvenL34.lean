module

public import Alspach.EvenL33
public import Alspach.LongL34

@[expose] public section

/-!
# Long Lemma 3.4 and Lemma 1.2, `n` even (packings `{F} ∪ P` with a 1-factor `F`)

The odd proof (`LongL34.lean`) carried over. The Thomason step (`L34.second_dec`: a leave that
is two cycles sharing at least two vertices has a second, distinct decomposition) and
`L34.shared_iff` are about the leave alone and are reused as they are. `iterE` repeats the
even Lemma 3.3 (`even_long_lemma_3_3_aux`) with the 1-factor carried along.
-/

namespace Alspach

section EvenL34

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace E34

open L34

/-- Apply the even Lemma 3.3 `k + 1` times, where `b₁ + 1 + k = a₂`. -/
theorem iterE {a₁ a₂ : ℕ} {Sh : V → Prop} : ∀ (k : ℕ) (F : Finset (Sym2 V))
    (P : List (List V)) (A₁ A₂ B₁ B₂ : List V),
    IsEvenPacking F P →
    IsDecomp (evenLeave F P) [A₁, A₂] →
    IsDecomp (evenLeave F P) [B₁, B₂] →
    A₁.length = a₁ → A₂.length = a₂ → B₁.length + 1 + k = a₂ →
    B₁.length + B₂.length = a₁ + a₂ → Dist A₁ A₂ B₁ B₂ →
    (∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁ ∧ a ∈ A₂ ↔ Sh (σ a))) →
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (D₁ D₂ : List V), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧ IsDecomp (evenLeave F' P') [D₁, D₂] ∧
      D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
      ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a)) := by
  intro k
  induction k with
  | zero =>
    intro F P A₁ A₂ B₁ B₂ hP hA hB _ _ hb hs _ hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    refine ⟨F, P, B₂, B₁, hP, rfl, L33.d2_comm hB, by omega, by omega, σ, fun a => ?_⟩
    rw [← hσ a, shared_iff hA hB a]
    exact and_comm
  | succ k ih =>
    intro F P A₁ A₂ B₁ B₂ hP hA hB h1 h2 hb hs hne hσ0
    obtain ⟨σ, hσ⟩ := hσ0
    obtain ⟨F', P', hP', hlen, hout⟩ := even_long_lemma_3_3_aux hP hA hB (by omega) hne
    rcases hout with ⟨D₁, D₂, hD, hd1, hd2, τ, hτ⟩ |
        ⟨A₁', A₂', B₁', B₂', hA', hB', ha1, ha2, hb1, hb2, hne', τ, hτ⟩
    · refine ⟨F', P', D₁, D₂, hP', hlen, hD, by omega, by omega, τ.trans σ, fun a => ?_⟩
      rw [Equiv.trans_apply, hτ a, hσ (τ a)]
    · obtain ⟨F'', P'', D₁, D₂, hP'', hlen', rest⟩ :=
        ih F' P' A₁' A₂' B₁' B₂' hP' hA' hB' (by omega) (by omega) (by omega) (by omega) hne'
          ⟨τ.trans σ, fun a => by rw [Equiv.trans_apply, hτ a, hσ (τ a)]⟩
      exact ⟨F'', P'', D₁, D₂, hP'', hlen'.trans hlen, rest⟩

end E34

open L34 E34 in
/-- **Long Lemma 3.4** (page 931), `n` even: the statement `EvenLongLemma34` of EvenLong.lean. -/
theorem even_long_lemma_3_4 : EvenLongLemma34 V := by
  intro F P A₁ A₂ hP hA hlt hk
  obtain ⟨B₁, B₂, hB, hne⟩ := second_dec hA hk
  have hsA := hA.sum_length
  have hsB := hB.sum_length
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsA hsB
  obtain ⟨C₁, C₂, hC, hneC, hle, hsC⟩ : ∃ C₁ C₂ : List V,
      IsDecomp (evenLeave F P) [C₁, C₂] ∧ Dist A₁ A₂ C₁ C₂ ∧
        C₁.length ≤ C₂.length ∧ C₁.length + C₂.length = A₁.length + A₂.length := by
    by_cases h : B₁.length ≤ B₂.length
    · exact ⟨B₁, B₂, hB, hne, h, by omega⟩
    · exact ⟨B₂, B₁, L33.d2_comm hB, fun hc => hne hc.symm, by omega, by omega⟩
  obtain ⟨F', P', D₁, D₂, hP', hlen, hD, h1, h2, σ, hσ⟩ :=
    iterE (a₁ := A₁.length) (a₂ := A₂.length) (Sh := fun x => x ∈ A₁ ∧ x ∈ A₂)
      (A₂.length - C₁.length - 1) F P A₁ A₂ C₁ C₂ hP hA hC rfl rfl (by omega) (by omega) hneC
      ⟨Equiv.refl V, fun _ => Iff.rfl⟩
  refine ⟨F', P', D₁, D₂, hP', hlen, hD, h1, h2, ?_⟩
  have hmap : A₁.toFinset ∩ A₂.toFinset = (D₁.toFinset ∩ D₂.toFinset).map σ.toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, Finset.mem_inter, Finset.mem_inter, List.mem_toFinset,
      List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, hσ]
    simp
  rw [hmap, Finset.card_map]

/-- **Long Lemma 1.2** (page 928), `n` even: from the even Lemma 3.4 by repetition
(`evenLongLemma12_of_evenLongLemma34`, EvenL32.lean). -/
theorem even_long_lemma_1_2 : EvenLongLemma12 V :=
  evenLongLemma12_of_evenLongLemma34 even_long_lemma_3_4

end EvenL34

end Alspach
