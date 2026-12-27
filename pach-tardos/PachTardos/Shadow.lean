module

public import PachTardos.Pivots
public import PachTardos.Variations

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {C L : Finset (Finset α)} {k : ℕ}

lemma shadow (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hd : ∀ E ∈ C, ∀ x ∈ E, E.erase x ∈ L) :
    weight w C / total w I (k+1) ≤ weight w L / total w I k := by
  have hr : R w I k C L = 0 := by
    refine sum_eq_zero fun E he => ?_
    apply mul_eq_zero_of_right
    exact sum_eq_zero fun x hx => if_pos (hd E he x hx)
  have ht := traffic hw hk hc hl
  rw [hr,sub_zero] at ht
  rw [ht]
  exact div_le_div_of_nonneg_right (sub_le_self _ (nonneg_losses hw hc hl).2)
    (total_pos hw hk.le).le

/-- All strict subsets of an upper family lie in M. -/
def below (C M : Finset (Finset α)) := ∀ E ∈ C, ∀ T : Finset α, T ⊂ E → T ∈ M

def layer (I : Finset α) (k : ℕ) (M : Finset (Finset α)) := I.powersetCard k ∩ M

variable {M : Finset (Finset α)}

lemma shadow_layers (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hd : below C M)
    (hm : ∀ E ∈ M, ∀ T : Finset α, T ⊆ E → T ∈ M) (j : ℕ) (hj : j ≤ k) :
    weight w C / total w I (k+1) ≤ weight w (layer I j M) / total w I j := by
  have step {k : ℕ} {C : Finset (Finset α)} (hk : k < I.card)
      (hc : C ⊆ I.powersetCard (k+1)) (hd : below C M) :
      weight w C / total w I (k+1) ≤ weight w (layer I k M) / total w I k := by
      apply shadow hw hk hc inter_subset_left
      intro E he x hx
      obtain ⟨hs,hc'⟩ := mem_powersetCard.mp (hc he)
      exact mem_inter.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hs,by rw [card_erase_of_mem hx,hc']; rfl⟩,
        hd E he _ (erase_ssubset hx)⟩
  induction k generalizing C with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    exact step hk hc hd
  | succ k ih =>
    have h := step hk hc hd
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact h
    · refine h.trans (ih (by omega) inter_subset_left ?_ (by omega))
      intro E he T ht
      exact hm E (mem_inter.mp he).2 T ht.1

lemma layers_weight (hw : ∀ i ∈ I, 1 ≤ w i)
    (hs : ∀ E ∈ M, E ⊆ I) (n : ℕ) :
    ∑ j ∈ range n, weight w (layer I j M) ≤ weight w M := by
  have h (j : ℕ) : layer I j M = M.filter (fun E => E.card = j) := by
    ext E
    simp only [layer,mem_inter,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs _ h.1,h.2⟩,h.1⟩⟩
  simp only [weight,h,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun E he => ?_
  by_cases hh : E.card ∈ range n
  · simp [hh]
  · simpa [hh] using (wt_pos hw (hs E he)).le

lemma shadow_prefix (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hd : below C M)
    (hm : ∀ E ∈ M, ∀ T : Finset α, T ⊆ E → T ∈ M) (hs : ∀ E ∈ M, E ⊆ I) :
    weight w C / total w I (k+1) * F w I (k+1) ≤ weight w M := by
  unfold F
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (layers_weight hw hs (k+1))
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (le_div_iff₀ (total_pos hw (hj'.trans hk.le))).mp
    (shadow_layers hw hk hc hd hm j hj')
end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {C P M : Finset (Finset α)} {k : ℕ} {B : ℝ}

/-- The selected rank consists of pivots. The two perturbations force
the large terminal rank ratio, without a full-chain construction. -/
theorem terminal_large (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hd : below C M)
    (hm : ∀ E ∈ M, ∀ T : Finset α, T ⊆ E → T ∈ M) (hs : ∀ E ∈ P, E ⊆ I)
    (hsub : M ⊆ P) (hp : C ⊆ P \ M) (hne : C.Nonempty)
    (hB : 1 < B) {s : ℝ}
    (ha : (1+B*(weight w C / (weight w P + B*weight w M)))*(1-s) ≤ 1)
    (hb : (1-weight w C / (weight w P + B*weight w M))*(1+B*s) ≤ 1) :
    (B^2-1)*F w I (k+1) ≤ total w I (k+1) := by
  have hms (E) (h : E ∈ M) := hs E (hsub h)
  have h1 := shadow_prefix hw hk hc hd hm hms
  have he := total_pos hw (show k+1 ≤ I.card from hk)
  have hpos : 0 < weight w C := sum_pos (fun E h =>
    wt_pos hw (mem_powersetCard.mp (hc h)).1) hne
  have hM : 0 ≤ weight w M :=
    sum_nonneg fun E h => (wt_pos hw (hms E h)).le
  have hP : weight w C + weight w M ≤ weight w P := by
    have hdis : Disjoint C M := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hp h)).2
    unfold weight
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (fun _ h => (mem_sdiff.mp (hp h)).1) hsub)
      (fun E h _ => (wt_pos hw (hs E h)).le)
  have hz : weight w C ≤ weight w P + B*weight w M := by nlinarith
  have hz' := hpos.trans_le hz
  have hf := terminal_fraction hB (div_pos hpos hz') ((div_le_one hz').mpr hz) ha hb
  refine terminal_ratio hB hf (div_pos hpos he) hz' ?_ ?_
  · rw [div_mul_cancel₀ _ hz'.ne',div_mul_cancel₀ _ he.ne']
  · rw [div_mul_cancel₀ _ he.ne']
    linarith only [hP,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+B by linarith)]
end PT.Rank
