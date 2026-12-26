module

public import CrossUniform.Reduction
public import CrossUniform.Reverse

@[expose] public section

namespace CrossUniform

def commonModel {n : ℕ} (k t : ℕ) (A B : Family n) : Prop :=
  ∃ (j : ℕ) (S : Finset (Fin n)), optimal n k t j ∧ S.card = t+2*j ∧
    A = model k t j S ∧ B = model k t j S

def sharp {n : ℕ} (k t : ℕ) (A B : Family n) : Prop :=
  A.card*B.card ≤ C n k t ^ 2 ∧ (A.card*B.card = C n k t ^ 2 → commonModel k t A B)

theorem shift_reduce {n k t : ℕ} (ht : 1 ≤ t) (hk : t ≤ k) (hn : 2*k < n+t)
    (hx : ¬(t = 1 ∧ n = 2*k))
    (done : ∀ A B : Family n, admissible k t A B → Shifted A → Shifted B → sharp k t A B)
    (A B : Family n) (h : admissible k t A B) : sharp k t A B := by
  apply shift_induction (sharp k t) _ _ h.1 h.2.1 h.2.2
  · exact fun _ _ ha hb hc => done _ _ ⟨ha,hb,hc⟩
  · intro D E _ _ hc i j hij hs
    unfold sharp at hs
    rw [shift_card,shift_card] at hs
    refine ⟨hs.1,fun he => ?_⟩
    obtain ⟨r,S,ho,hsz,hD,hE⟩ := hs.2 he
    obtain ⟨T,hts,h1,h2⟩ := reverse_shift ht hk hn hx ho hsz hij hD hE hc
    exact ⟨r,T,ho,hts,h1,h2⟩

theorem reduce_shifted
    (sizes : ∀ n k t : ℕ, 1 ≤ t → t < k → k ≤ n → 2*k < n+t → ¬(t = 1 ∧ n = 2*k) →
      ∀ j (S : Finset (Fin n)), optimal n k t j → S.card = t+2*j →
        (model k t j S).card = C n k t)
    (bound : ∀ n k t : ℕ, 1 ≤ t → t < k → k ≤ n → 2*k < n+t → ¬(t = 1 ∧ n = 2*k) →
      ∀ A B : Family n, admissible k t A B → Shifted A → Shifted B →
        A.Nonempty → B.Nonempty → A.card ≤ B.card → sharp k t A B) : TheoremOne := by
  apply reduce
  intro n k t ht hk hn hd hx A B
  have ordered (D E : Family n) (hc : admissible k t D E) (hD : Shifted D)
      (hE : Shifted E) (hle : D.card ≤ E.card) : sharp k t D E := by
    by_cases hp : 0 < D.card
    · exact bound n k t ht hk hn hd hx D E hc hD hE (Finset.card_pos.mp hp)
        (Finset.card_pos.mp (hp.trans_le hle)) hle
    · have hh := Nat.pow_pos (C_pos hk.le hn) (n := 2)
      unfold sharp
      rw [show D.card = 0 by omega,Nat.zero_mul]
      exact ⟨Nat.zero_le _,fun e => (hh.ne e).elim⟩
  have done (D E : Family n) (hc : admissible k t D E) (hD : Shifted D) (hE : Shifted E) :
      sharp k t D E := by
    rcases le_total D.card E.card with he | he
    · exact ordered D E hc hD hE he
    obtain ⟨hu,hv⟩ := ordered E D ⟨hc.2.1,hc.1,Cross.symm hc.2.2⟩ hE hD he
    unfold sharp
    rw [Nat.mul_comm]
    refine ⟨hu,fun e => ?_⟩
    obtain ⟨j,S,hs,hs',h1,h2⟩ := hv e
    exact ⟨j,S,hs,hs',h2,h1⟩
  have f := shift_reduce ht hk.le hd hx done A B
  refine ⟨fun h => (f h).1,fun ⟨h,e⟩ => (f h).2 e,?_⟩
  rintro ⟨j,S,ho,hs,rfl,rfl⟩
  exact ⟨model_admissible hs, by rw [sizes n k t ht hk hn hd hx j S ho hs,Nat.pow_two]⟩

end CrossUniform
