module

public import Joined.SliceEntropy
public import Joined.Window.Defs

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window

def IsFiniteLaw {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ) : Prop :=
  (∀ X ∈ S, 0 ≤ p X) ∧ ∑ X ∈ S, p X = 1

noncomputable def cost {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ) : ℝ :=
  ∑ X ∈ S, p X * Real.log (p X * S.card)

noncomputable def restrictLaw {n k b : ℕ} (p : Row n → ℝ) (Y : Row n) : ℝ :=
  ∑ X ∈ slice n k, if Y ⊆ X then p X / k.choose b else 0

noncomputable def complementLaw {n k l : ℕ} (p : Row n → ℝ) (Y : Row n) : ℝ :=
  ∑ X ∈ slice n k, if Disjoint X Y then p X / (n-k).choose l else 0

end Window

namespace WindowCompare

open Window

private theorem sum_slice_completions {α : Type*} [DecidableEq α] {M Y : Finset α}
    (hY : Y ⊆ M) {k : ℕ} (h : Y.card ≤ k) (f : Finset α → ℝ) :
    (∑ Z ∈ (M \ Y).powersetCard (k - Y.card), f (Y ∪ Z)) =
      ∑ X ∈ (M.powersetCard k).filter (fun X => Y ⊆ X), f X := by
  refine sum_bij' (fun Z _ => Y ∪ Z) (fun X _ => X \ Y) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hZ
    have hd : Disjoint Y Z := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hsub hy)).2 hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hY (hsub.trans sdiff_subset), ?_⟩,
      subset_union_left⟩
    rw [card_union_of_disjoint hd, hcard, Nat.add_sub_of_le h]
  · intro X hX
    obtain ⟨hP,hYX⟩ := mem_filter.mp hX
    obtain ⟨hXM,hcard⟩ := mem_powersetCard.mp hP
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_sdiff.mpr ⟨hXM (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
      by rw [card_sdiff_of_subset hYX, hcard]⟩
  · intro Z hZ
    have hsub := (mem_powersetCard.mp hZ).1
    ext x
    by_cases hx : x ∈ Y
    · simp [hx, show x ∉ Z from fun h => (mem_sdiff.mp (hsub h)).2 hx]
    · simp [hx]
  · intro X hX
    exact (union_comm Y (X \ Y)).trans (sdiff_union_of_subset (mem_filter.mp hX).2)
  · intro Z _
    rfl

private theorem density_cost_eq {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (p : Ω → ℝ) :
    (𝔼 X ∈ S, entropyDensity (S.card * p X)) = cost S p := by
  have hd : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hS
  rw [expect_eq_sum_div_card, sum_div, cost]
  apply sum_congr rfl
  intro X _
  unfold entropyDensity
  rw [mul_assoc, mul_div_cancel_left₀ _ hd, mul_comm (S.card : ℝ) (p X)]

private theorem slice_as_smean (n k : ℕ) (f : Row n → ℝ) :
    (𝔼 X ∈ slice n k, f X) = smean univ k f := rfl

private theorem restriction_relative_density {n k b : ℕ} (hb : b ≤ k) (hk : k ≤ n)
    (p : Row n → ℝ) {Y : Row n} (hY : Y ∈ slice n b) :
    completionDensity univ k (fun X => (n.choose k : ℝ) * p X) Y =
      (n.choose b : ℝ) * restrictLaw (k := k) (b := b) p Y := by
  classical
  have hcard := (mem_powersetCard.mp hY).2
  have hsub : Y ⊆ (univ : Row n) := subset_univ _
  have hn : ((univ : Row n) \ Y).card = n - b := by
    rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin, hcard]
  rw [completionDensity, smean_eq, hcard, hn, ← mul_sum]
  rw [show ((univ : Row n) \ Y).powersetCard (k - b) =
      ((univ : Row n) \ Y).powersetCard (k - Y.card) by rw [hcard]]
  rw [sum_slice_completions hsub (by omega : Y.card ≤ k) p]
  unfold restrictLaw
  rw [← sum_filter, ← sum_div]
  have hq : 0 < (k.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have hr : 0 < ((n-b).choose (k-b) : ℝ) := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hk b))
  have he : (n.choose k : ℝ) * k.choose b = (n.choose b : ℝ) * (n-b).choose (k-b) := by
    exact_mod_cast (Nat.choose_mul (n := n) hb)
  change (n.choose k : ℝ) * (∑ X ∈ (slice n k).filter (fun X => Y ⊆ X), p X) /
      ((n-b).choose (k-b) : ℝ) =
    (n.choose b : ℝ) * ((∑ X ∈ (slice n k).filter (fun X => Y ⊆ X), p X) / k.choose b)
  field_simp
  linear_combination (∑ X ∈ (slice n k).filter (fun X => Y ⊆ X), p X) * he


theorem entropy_sampling_restrict (n k b : ℕ) (hb : b ≤ k) (hk : k ≤ n)
    (p : Row n → ℝ) (hp : IsFiniteLaw (slice n k) p) :
    cost (slice n b) (restrictLaw (k := k) (b := b) p) ≤
      (b : ℝ) / k * cost (slice n k) p := by
  let M : Row n := univ
  let f (X : Row n) := (n.choose k : ℝ) * p X
  have hkn : k ≤ M.card := by simpa [M] using hk
  have hbn : b ≤ M.card := hb.trans hkn
  have hchoose : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hf₀ (X : Row n) (hX : X ∈ M.powersetCard k) : 0 ≤ f X :=
    mul_nonneg (by positivity) (hp.1 X hX)
  have hf₁ : smean M k f = 1 := by
    rw [smean_eq, show M.card = n by simp [M]]
    change ((∑ X ∈ slice n k, (n.choose k : ℝ) * p X) / n.choose k) = _
    rw [← mul_sum, hp.2, mul_one, div_self hchoose]
  have heq (j : ℕ) : (slice n j).card = n.choose j := by simp [slice, card_powersetCard]
  have hop := completion_entropy_contract M k b hb hkn f hf₀ hf₁
  have h₁ : smean M k (fun X => entropyDensity (f X)) = cost (slice n k) p := by
    have hs : (slice n k).Nonempty := powersetCard_nonempty.mpr hkn
    rw [← slice_as_smean, ← density_cost_eq (slice n k) hs p, heq]
  have h₂ : smean M b (fun X => entropyDensity (completionDensity M k f X)) =
      cost (slice n b) (restrictLaw (k := k) (b := b) p) := by
    have hs : (slice n b).Nonempty := powersetCard_nonempty.mpr hbn
    rw [← density_cost_eq (slice n b) hs (restrictLaw (k := k) (b := b) p), heq, ← slice_as_smean]
    exact expect_congr rfl fun X hX => congrArg entropyDensity (restriction_relative_density hb hk p hX)
  rw [h₁, h₂] at hop
  exact hop

private theorem mem_slice_compl {n k : ℕ} {X : Row n} (hk : k ≤ n) :
    X ∈ slice n k ↔ Xᶜ ∈ slice n (n-k) := by
  simp only [slice, mem_powersetCard, subset_univ, true_and, card_compl, Fintype.card_fin]
  have hX : X.card ≤ n := by simpa using card_le_univ X
  omega

private theorem sum_complement_slice {n k : ℕ} (hk : k ≤ n) (f : Row n → ℝ) :
    (∑ X ∈ slice n (n-k), f Xᶜ) = ∑ X ∈ slice n k, f X := by
  classical
  refine sum_bij' (fun X _ => Xᶜ) (fun X _ => Xᶜ)
    (fun X hX => ?_) (fun X hX => (mem_slice_compl hk).mp hX) (by simp) (by simp) (by simp)
  have hh := (mem_slice_compl (k := n-k) (by omega)).mp hX
  simpa only [show n - (n-k) = k by omega] using hh


theorem entropy_sampling_complement (n k l : ℕ) (h : k + l ≤ n)
    (p : Row n → ℝ) (hp : IsFiniteLaw (slice n k) p) :
    cost (slice n l) (complementLaw (k := k) (l := l) p) ≤
      (l : ℝ) / (n-k : ℕ) * cost (slice n k) p := by
  classical
  have hk : k ≤ n := by omega
  let p' (X : Row n) := p Xᶜ
  have hp' : IsFiniteLaw (slice n (n-k)) p' := by
    refine ⟨fun X hX => hp.1 _ ?_, ?_⟩
    · have hh := (mem_slice_compl (k := n-k) (by omega)).mp hX
      simpa only [show n - (n-k) = k by omega] using hh
    · rw [show (∑ X ∈ slice n (n-k), p' X) = ∑ X ∈ slice n k, p X from
        sum_complement_slice hk p, hp.2]
  have hcost : cost (slice n (n-k)) p' = cost (slice n k) p := by
    unfold cost p'
    have hcard : (slice n (n-k)).card = (slice n k).card := by simp [slice, Nat.choose_symm hk]
    rw [hcard]
    exact sum_complement_slice hk (fun X => p X * Real.log (p X * (slice n k).card))
  have he (Y : Row n) :
      restrictLaw (k := n-k) (b := l) p' Y = complementLaw (k := k) (l := l) p Y := by
    unfold restrictLaw complementLaw p'
    rw [← sum_complement_slice hk (fun X => if Disjoint X Y then p X / (n-k).choose l else 0)]
    apply sum_congr rfl
    intro X _
    have he' : Disjoint Xᶜ Y ↔ Y ⊆ X := by
      rw [disjoint_left]
      constructor
      · intro h x hx
        by_contra hx'
        exact h (mem_compl.mpr hx') hx
      · intro h x hx hy
        exact (mem_compl.mp hx) (h hy)
    simp only [he']
  have hh := entropy_sampling_restrict n (n-k) l (by omega) (by omega) p' hp'
  rw [hcost, funext he] at hh
  exact hh

end WindowCompare
