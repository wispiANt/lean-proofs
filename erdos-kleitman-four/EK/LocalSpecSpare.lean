module

public import EK.LocalSpec
public import EMC.SwapAvg

@[expose] public section


open Finset EMC EMC.Spec EMC.Cert
noncomputable section
namespace EK.LocalSpec

variable {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ} {G : Finset α → ℝ}

def pairAvg (k : ℕ) (s : Finset α) (G : Finset α → ℝ) :=
  avg (layer k s) fun X => G X * K k s G X

omit [DecidableEq α] in
theorem avg_ge_one {β : Type*} {A : Finset β} {g : β → ℝ}
    (hn : ∀ x ∈ A, 0 ≤ g x) {i : β} (hi : i ∈ A) :
    g i / A.card ≤ avg A g :=
  div_le_div_of_nonneg_right (single_le_sum hn hi) (by positivity)

theorem spare_pair (hs : 2*k+1 ≤ s.card) (G : Finset α → ℝ) :
    avg (layer 1 s) (fun Z => pairAvg k (s \ Z) G) = pairAvg k s G := by
  unfold pairAvg K
  rw [avg_disj_comm s 1 k (fun Z X => G X * avg (layer k ((s \ Z) \ X)) G)]
  apply avg_congr
  intro X hx
  obtain ⟨h, c⟩ := mem_powersetCard.mp hx
  simp_rw [sdiff_right_comm s _ X]
  rw [avg_mul_left, avg_disj_marginal (s \ X) 1 k (by rw [card_sdiff_of_subset h,c]; omega)]

theorem disjoint_triple (hs : 3*k ≤ s.card)
    (hg : ∀ X ∈ layer k s, G X = 0 ∨ G X = 1) :
    avg (layer k s) G - 1/3 ≤ pairAvg k s G := by
  have ha : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h : avg (layer k s) (fun X => G X + 2 * (1-G X) * K k s G X -
        pairAvg k (s \ X) G) ≤ avg (layer k s) (fun _ => 1) := by
    apply avg_mono
    intro X hX
    obtain ⟨hx, cx⟩ := mem_powersetCard.mp hX
    have h2 : 2*k ≤ (s \ X).card := by rw [card_sdiff_of_subset hx,cx]; omega
    have hb : (layer k (s \ X)).Nonempty := powersetCard_nonempty.mpr (by omega)
    have h' : avg (layer k (s \ X)) (fun Y => G X + (1-G X)*G Y +
        (1-G X)*K k (s \ X) G Y - G Y * K k (s \ X) G Y) ≤
        avg (layer k (s \ X)) (fun _ => 1) := by
      apply avg_mono
      intro Y hY
      obtain ⟨hy, cy⟩ := mem_powersetCard.mp hY
      have hc : (layer k ((s \ X) \ Y)).Nonempty :=
        powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset hy,cy]; omega)
      have hu : avg (layer k ((s \ X) \ Y)) (fun Z => G X + (1-G X)*G Y +
          (1-G X)*G Z - G Y * G Z) ≤ avg (layer k ((s \ X) \ Y)) (fun _ => 1) := by
        apply avg_mono
        intro Z hZ
        obtain ⟨hz, cz⟩ := mem_powersetCard.mp hZ
        rcases hg X hX with e|e <;>
          rcases hg Y (mem_powersetCard.mpr ⟨hy.trans sdiff_subset,cy⟩) with u|u <;>
          rcases hg Z (mem_powersetCard.mpr ⟨(hz.trans sdiff_subset).trans sdiff_subset,cz⟩)
            with v|v <;> norm_num [e,u,v]
      rwa [avg_sub, avg_add, avg_const hc, avg_mul_left, avg_mul_left, avg_const hc] at hu
    unfold K at h'
    rw [avg_sub,avg_add,avg_add,avg_const hb,avg_mul_left,avg_mul_left,
      avg_disj_marginal (s \ X) k k (by omega),avg_const hb] at h'
    unfold pairAvg K
    linarith only [h']
  have hj : avg (layer k s) (fun X => pairAvg k (s \ X) G) = pairAvg k s G := by
    unfold pairAvg K
    rw [avg_disj_comm s k k (fun X Y => G Y * avg (layer k ((s \ X) \ Y)) G)]
    apply avg_congr
    intro Y hy
    obtain ⟨h,c⟩ := mem_powersetCard.mp hy
    simp_rw [sdiff_right_comm s _ Y]
    rw [avg_mul_left, avg_disj_marginal (s \ Y) k k (by rw [card_sdiff_of_subset h,c]; omega)]
  rw [avg_sub, hj, avg_add,avg_const ha] at h
  unfold pairAvg K at *
  simp only [mul_assoc,sub_mul,one_mul,avg_mul_left,avg_sub,
    avg_disj_marginal s k k (by omega)] at h
  linarith only [h]


theorem pair_nonneg [Fintype α] (hs : s ⊆ (univ : Finset α))
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) : 0 ≤ pairAvg k s G := by
  have h (X) (hx : X ∈ layer k univ) : 0 ≤ G X := by rcases hg X hx with e|e <;> simp [e]
  unfold pairAvg K avg
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun X hx => mul_nonneg (h X ?_) (div_nonneg ?_ (by positivity))
  · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hx).1.trans hs,(mem_powersetCard.mp hx).2⟩
  apply sum_nonneg
  intro Y hy
  exact h Y (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)

theorem spare [Fintype α] (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (i : α) :
    z k G - p₁ k - avg (layer k (univ \ {i})) G / (3*k+1) ≤ J k G := by
  let U := (univ : Finset α)
  have hc : U.card = 3*k+1 := by rw [show U = univ from rfl,card_univ,hn]
  have ha : (layer 1 U).Nonempty := powersetCard_nonempty.mpr (by omega)
  let f := fun Z => pairAvg k (U \ Z) G - avg (layer k (U \ Z)) G + 1/3
  have hf (Z) (hZ : Z ∈ layer 1 U) : 0 ≤ f Z := by
    obtain ⟨hs,cz⟩ := mem_powersetCard.mp hZ
    have h := disjoint_triple (G:=G) (s:=U \ Z) (k:=k)
      (by rw [card_sdiff_of_subset hs,cz]; omega) (fun X hx => hg X
        (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩))
    unfold f
    linarith
  have hi := avg_ge_one hf (i:={i}) (mem_powersetCard.mpr ⟨subset_univ _,card_singleton _⟩)
  unfold f at hi
  rw [avg_add,avg_sub,avg_const ha,spare_pair (by omega),avg_disj_marginal U 1 k (by omega),
    layer,card_powersetCard,Nat.choose_one_right,hc] at hi
  push_cast at hi
  have h0 := pair_nonneg (s:=U \ {i}) (subset_univ _) hg
  have hp : 0 < (3*(k:ℝ)+1) := by positivity
  change avg (layer k U) G - p₁ k - avg (layer k (U \ {i})) G / (3*k+1) ≤ pairAvg k U G
  unfold p₁
  rw [div_le_iff₀ hp] at hi
  field_simp
  linarith only [hi,h0]

end EK.LocalSpec
