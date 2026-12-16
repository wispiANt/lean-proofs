module

public import FT.Family
public import FT.ShadowOps
public import FT.NumericDefs

@[expose] public section

/-! Induction in all ambient spaces over the same field. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {C : Submodule K V} {i j : ι}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

def Bound (K : Type) [Field K] [Fintype K] (I : Finset ι) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] {l : ι → ℕ}
    (G : ∀ i, Finset (Gr K W (l i))),
    (∀ i ∈ I, 0 < l i ∧ l i < finrank K W) →
    (∀ i ∈ I, finrank K W ≤ I.card * (finrank K W - l i)) →
    Cross G I → (∏ i ∈ I, ratio (G i)) ≤ 1

lemma Bound.density (ih : Bound K S)
    (hr : ∀ i ∈ S, 0 < k i ∧ k i < n)
    (hd : ∀ i ∈ S, n ≤ S.card * (n - k i))
    (hc : Cross F S) :
    (∏ i ∈ S, dens (F i)) ≤ ∏ i ∈ S, (qnum q (k i) / qnum q n) := by
  have hh := ih F hr hd hc
  unfold ratio at hh
  rw [prod_div_distrib] at hh
  refine (div_le_one ?_).mp hh
  exact prod_pos fun t ht => div_pos (qnum_pos (field_gt_one K) (hr t ht).1)
    (qnum_pos (field_gt_one K) ((hr t ht).1.trans (hr t ht).2))

variable {l : ι → ℕ} {a : ℕ}

def dualFam (G : Finset (Gr K V a)) : Finset (Gr K (Dual K V) (n-a)) :=
  if h : a ≤ n then G.map (annGr h).toEmbedding else ∅

omit [Fintype K] in
lemma dualFam_eq (G : Finset (Gr K V a)) (ha : a ≤ n) :
    dualFam G = G.map (annGr ha).toEmbedding := dite_eq_left ha

lemma dens_dualFam (G : Finset (Gr K V a)) (ha : a ≤ n) : dens (dualFam G) = dens G := by
  rw [dualFam_eq G ha,dens,card_map,dens,Fintype.card_congr (annGr ha)]


lemma shadow_cross (hc : CrossIn F S C) (l : ι → ℕ) :
    CrossIn (fun i => shadow (l i) (F i)) S C := by
  intro f hf
  have ch (i) (hi : i ∈ S) : ∃ X ∈ F i, X.val ≤ f i := by
    obtain ⟨Y,hY,e⟩ := hf i hi
    rw [← e]
    exact (mem_shadow _ _).mp hY
  let g := fun i => if h : i ∈ S then (ch i h).choose.val else ⊤
  have hg : ChoiceOn F S g := by
    intro i hi
    exact ⟨_, (ch i hi).choose_spec.1, by simp [g,hi]⟩
  have he : S.inf g ≤ S.inf f := Finset.le_inf fun i hi => (Finset.inf_le (f := g) hi).trans
    (by simpa [g,hi] using (ch i hi).choose_spec.2)
  exact fun e => hc g hg (bot_unique ((inf_le_inf_left C he).trans e.le))

lemma dens_ratio (G : Finset (Gr K V a)) (ha : 0 < a) (hn : a ≤ n) :
    dens (dualFam G) = Numeric.density q n (n-a) * ratio G := by
  rw [dens_dualFam G hn,Numeric.density,Nat.sub_sub_self hn,ratio,mul_div_cancel₀ _]
  exact (div_pos (qnum_pos (field_gt_one K) ha)
    (qnum_pos (field_gt_one K) (ha.trans_le hn))).ne'
end FT
