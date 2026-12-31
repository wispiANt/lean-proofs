module

public import AlonThree.Charging
public import Transversals.Decoding

@[expose] public section
namespace AlonThree
open ShortClauses ShortClauses.Frequencies Finset

/-- A single decoder for all units and a physical integer loss budget. -/
structure Tester (C R : Type) (active : R → C → Prop) (D loss x : ℕ) where
  Bit : Type
  clause : C → Fin D → Clause Bit
  decode : (Bit → Bool) → R
  honest : ∀ r, ∃ m, ∀ c, ¬active r c → ∀ d, Holds m (clause c d)
  reject : ∀ m c, active (decode m) c → ∃ F : Finset (Fin D),
    x + D ≤ F.card * loss ∧ ∀ d ∈ F, ¬Holds m (clause c d)

variable {C R : Type} {active : R → C → Prop} {D loss x Q M : ℕ}

theorem install_tester (K : Check C R active Q M) (hq : 0 < Q)
    (room : 2 * Q * M < D) (pay : 2 * Q * (x + D) ≤ D * loss) :
    Nonempty (Tester C R active D loss x) := by
  classical
  let _ := K.fiI
  have supportSize (c : C) : 2 * Q * (support (K.μ c)).card < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_le_univ _).trans K.count)) room
  obtain ⟨q, f, hf, pass, fail⟩ := install (D := Fin D) K.μ K.q K.mass K.pos
    (fun m => active (K.record m)) Q hq supportSize K.reject
  rw [Fintype.card_fin] at hf
  refine ⟨⟨K.B, q, K.record, ?_, ?_⟩⟩
  · intro r
    obtain ⟨m, hm⟩ := K.honest r
    exact ⟨m, fun c hc => pass m c (hm c hc)⟩
  · intro m c hc
    obtain ⟨F, hF, hfals⟩ := fail m c hc
    refine ⟨F, ?_, hfals⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * Q by omega)
    rw [← Nat.mul_assoc]
    exact pay.trans (Nat.mul_le_mul_right _ (hf.le.trans (Nat.mul_le_mul_left _ hF)))

set_option exponentiation.threshold 70000 in
/-- Explicit limits from the Bucić–Codex decoder. -/
theorem record_tester {S H J U : Type} [Fintype S] [Fintype C] [Fintype H]
    [Fintype J] [Fintype U] [DecidableEq C]
    (P : RecordData S C H J U) (hne : Nonempty (Record P))
    {n : ℕ} (hn : 2 ≤ n) (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n)
    (h : Fintype.card H ≤ n) (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n)
    (room : 2 * (Nat.log 2 (n^24)+2)^451 * n^69360 < D)
    (pay : 2 * (Nat.log 2 (n^24)+2)^451 * (x + D) ≤ D * loss) :
    Nonempty (Tester C (Record P) Record.active D loss x) := by
  obtain ⟨K⟩ := record_short P hne hn s c h j u
  exact install_tester K (Nat.pow_pos (by omega)) room pay

namespace Tester
variable (T : Tester C R active D loss x) {V : Type} [Fintype V]
    {G : SimpleGraph V} {s L : ℕ} (B : Block V G s L loss)

theorem requests (r : R) :
    ∃ (m : T.Bit → Bool) (request : C → Fin D → Fin 4),
      (∀ c d, request c d = 0 ↔ active r c) ∧
      ∀ c d (j : Fin 3), request c d = j.succ →
        m (T.clause c d j).1 = (T.clause c d j).2 := by
  classical
  obtain ⟨m, hm⟩ := T.honest r
  have aux (c : C) (d : Fin D) : ∃ k : Fin 4, (k = 0 ↔ active r c) ∧
      ∀ j : Fin 3, k = j.succ → m (T.clause c d j).1 = (T.clause c d j).2 := by
    by_cases h : active r c
    · exact ⟨0, by simp [h], fun j hj => (Fin.succ_ne_zero j hj.symm).elim⟩
    · obtain ⟨j, hj⟩ := hm c h d
      refine ⟨j.succ, by simp [h], fun i e => ?_⟩
      exact Fin.succ_injective _ e ▸ hj
  choose k hk using aux
  exact ⟨m, k, fun c d => (hk c d).1, fun c d => (hk c d).2⟩

theorem charge (c : C) (m : T.Bit → Bool) (sets : Fin D → Finset V)
    (hind : ∀ d, G.IsIndepSet (sets d)) (k exterior occupied : ℕ)
    (hk : D * s ≤ k) (hx : exterior ≤ x) (ho : occupied ≤ D)
    (hold : (∑ d, (sets d).card) + exterior ≤ k)
    (hlit : ∀ d (j : Fin 3), Reports B.color B.mark (sets d) j.succ →
      m (T.clause c d j).1 = (T.clause c d j).2)
    (ha : 0 < occupied → active (T.decode m) c)
    (ht : 0 < occupied → ∃ t : Fin 3, ∀ d, ∀ v ∈ sets d, B.mark v = some 0 → B.color v = t) :
    (∑ d, (sets d).card) + exterior + occupied ≤ k := by
  apply B.charge sets hind k x exterior occupied hk hx ho hold
  intro hp
  obtain ⟨F, hF, bad⟩ := T.reject m c (ha hp)
  obtain ⟨t, ht⟩ := ht hp
  exact ⟨F, hF, fun d hd => silent_false
    (truth := fun j => m (T.clause c d j).1 = (T.clause c d j).2)
    (fun j hj => bad d hd ⟨j, hj⟩) (hlit d) (no_report t (ht d))⟩

end Tester
end AlonThree
