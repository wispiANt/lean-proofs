module

public import EF.Reversal
public import EF.Frequency

@[expose] public section

open Finset
namespace EF
variable {r n t : ℕ}

/-- Remaining uniform cross problem after shifts, free-coordinate
induction, and the independent three-family theorem. -/
def SmallCase : Prop :=
  ∀ r n t : ℕ, 4 ≤ r → 1 ≤ t → t ≤ n → ∀ G : Fin r → Family (n+1),
    UnionBound (n+1-t) G → (∀ i, (G i).Nonempty) → (∀ i, Downward (G i)) →
    (∀ i, Right (G i)) → M r (n+1) t ≤ (∏ i, (G i).card) →
    (∀ i, 3 * 2^(r-2) * freq (G i) < 1) → HasCover t G

theorem product_of_small (small : SmallCase) : ProductTheorem := by
  apply product_of_four
  intro r n t hr ht hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n
    · apply cover_from_shifted (by omega) ht hn
      intro H hu he hd hs hb
      exact (cover_or_small hr h (ih h) hu he hd hb).elim id (small r n t hr ht h H hu he hd hs hb)
    rw [show t = n+1 by omega]
    exact cover_zero _ _

theorem Reachable.constant {F : Family n} {G : Fin r → Family n}
    (h : Reachable (fun _ => F) G) : ∃ H, ∀ i, G i = H := by
  induction h with
  | refl => exact ⟨_,fun _ => rfl⟩
  | @next _ x y _ _ ih =>
    obtain ⟨H,he⟩ := ih
    exact ⟨shift x y H,fun i => by simp [he]⟩

theorem single_of_diagonal (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (diag : Diagonal r n t) (F : Family n) (hf : Cross t (fun _ : Fin r => F)) :
    F.card ≤ D r n t ∧ (F.card = D r n t ↔ ∃ a, r*a ≤ n-t ∧
      single (1 : ℕ) r n t a = D r n t ∧ Shape r t a F) := by
  let E := down (dual F)
  have hu : UnionBound (n-t) (fun _ : Fin r => E) := ((cross_iff hn _).mp hf).downward
  obtain ⟨G,hg,hs⟩ := shift_exists (fun _ : Fin r => E)
  obtain ⟨H,hH⟩ := hg.constant
  obtain ⟨hc,hd,he⟩ := hg.invariants hu (fun _ => down_closed _) (1 : ℕ)
  rw [show G = (fun _ => H) from funext hH] at hc
  simp only [hH,weight_one] at hc hd he hs
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨hle,heq⟩ := diag H (hd i) (hs i) hc
  have sub : dual F ⊆ E := down_contains _
  have le : F.card ≤ E.card := by simpa using card_le_card sub
  have hh := he i
  refine ⟨by omega,?_,?_⟩
  · intro eq
    have eF : dual F = E := eq_of_subset_of_card_le sub (by rw [card_dual];omega)
    obtain ⟨a,ha,hval,C,hC,he'⟩ := heq (by omega)
    have sum : n-C.card + (∑ _ : Fin r, a) = n-t := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    obtain ⟨V,hv,hball⟩ := hg.recover hr hu (fun _ => down_closed _) (by omega) sum
      (fun j => (hH j).trans he')
    refine ⟨a,ha,hval,V,hv.trans hC,?_⟩
    rw [← dual_dual F,eF,hball i,← dual_omissions,dual_dual]
  rintro ⟨a,_,hv,hsh⟩
  exact hsh.card.trans hv

theorem single_of_divisible (divisible : ∀ r n t, 4 ≤ r → 1 ≤ t → t ≤ n →
    r ∣ (n-t) → Diagonal r n t) : SingleTheorem := by
  intro r n t hr ht hn
  refine ⟨single_attainment (by omega) hn,?_⟩
  rcases hr.eq_or_lt with e|e
  · subst r;exact single_three ht hn
  exact single_of_diagonal hr ht hn
    (diagonal_of_divisible hr ht (fun m hm => divisible r m t e ht hm) hn)
end EF
