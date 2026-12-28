module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic
public import Joined.InteriorBalance

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

def postPerm {A B : Type*} (e : Equiv.Perm B) (f : A ↪ B) : A ↪ B :=
  f.trans e.toEmbedding

def postPermEquiv {A B : Type*} (e : Equiv.Perm B) : Equiv.Perm (A ↪ B) where
  toFun := postPerm e
  invFun := postPerm e.symm
  left_inv f := by ext a; simp [postPerm]
  right_inv f := by ext a; simp [postPerm]

/-- The restriction of a uniform permutation to distinct marked labels
is a uniform embedding of those labels. -/
theorem permutation_expect_embedding {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A ↪ B) (g : (A ↪ B) → ℝ) :
    (𝔼 e : Equiv.Perm B, g (postPerm e f)) = 𝔼 f' : A ↪ B, g f' := by
  classical
  let F (q : A ↪ B) : ℝ := 𝔼 e : Equiv.Perm B, g (postPerm e q)
  have hconst (q : A ↪ B) : F q = F f := by
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f q f.injective q.injective
    have hq : postPerm e f = q := by ext a; exact he a
    rw [← hq]
    unfold F
    exact expect_equiv (Equiv.mulRight e) (by simp) (fun d _ => rfl)
  have hne : (univ : Finset (A ↪ B)).Nonempty := ⟨f,mem_univ f⟩
  change F f = _
  calc
    _ = 𝔼 q : A ↪ B, F q := by rw [expect_congr rfl (fun q _ => hconst q),expect_const hne]
    _ = 𝔼 e : Equiv.Perm B, 𝔼 q : A ↪ B, g (postPerm e q) := expect_comm _ _ _
    _ = _ := by
      have he (e : Equiv.Perm B) : (𝔼 q : A ↪ B, g (postPerm e q)) =
          𝔼 q : A ↪ B, g q := expect_equiv (postPermEquiv e) (by simp) (fun _ _ => rfl)
      simp only [he,expect_const (univ_nonempty : (univ : Finset (Equiv.Perm B)).Nonempty)]

def goodPlacementEquiv {B : Type*} [DecidableEq B] {b : ℕ}
    (blocks : Fin b → Finset B)
    (h : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    {f : (Fin b × Bool) ↪ B // ∀ i t, f (i,t) ∈ blocks i} ≃
    (∀ i, Bool ↪ (blocks i)) where
  toFun f i := ⟨fun t => ⟨f.1 (i,t),f.2 i t⟩, fun t s hts =>
    congrArg Prod.snd (f.1.injective (congrArg Subtype.val hts))⟩
  invFun f := ⟨⟨fun z => (f z.1 z.2).val, by
      rintro ⟨i,t⟩ ⟨j,s⟩ he
      by_cases hij : i = j
      · subst j
        exact Prod.ext rfl ((f i).injective (Subtype.ext he))
      · exfalso
        change (f i t).val = (f j s).val at he
        exact disjoint_left.mp (h hij) (f i t).property (he ▸ (f j s).property)⟩,
    fun i t => (f i t).property⟩
  left_inv f := by ext z; rfl
  right_inv f := by funext i; ext t; rfl

/-- Exact chance of placing each of the marked pairs together in its assigned
block, for uniformly relabeled distinct labels. -/
theorem permutation_pair_placement {B : Type*} [Fintype B] [DecidableEq B] {b : ℕ}
    (f : (Fin b × Bool) ↪ B) (blocks : Fin b → Finset B)
    (h : Pairwise fun i j => Disjoint (blocks i) (blocks j)) :
    (𝔼 e : Equiv.Perm B, if ∀ i t, e (f (i,t)) ∈ blocks i then (1 : ℝ) else 0) =
      ((∏ i, (blocks i).card.descFactorial 2 : ℕ) : ℝ) /
        (Fintype.card B).descFactorial (2*b) := by
  classical
  let p (q : (Fin b × Bool) ↪ B) := ∀ i t, q (i,t) ∈ blocks i
  let g (q : (Fin b × Bool) ↪ B) : ℝ := if p q then 1 else 0
  change (𝔼 e : Equiv.Perm B, g (postPerm e f)) = _
  rw [permutation_expect_embedding,expect_eq_sum_div_card,card_univ,Fintype.card_embedding_eq]
  have hcard : ((univ : Finset ((Fin b × Bool) ↪ B)).filter p).card =
      ∏ i, (blocks i).card.descFactorial 2 := by
    rw [← Fintype.card_coe]
    have he : ((univ : Finset ((Fin b × Bool) ↪ B)).filter p) ≃
        {q : (Fin b × Bool) ↪ B // p q} :=
      Equiv.subtypeEquivRight fun q => by simp
    rw [Fintype.card_congr (he.trans (goodPlacementEquiv blocks h)),Fintype.card_pi]
    exact prod_congr rfl fun i _ => by
      rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_bool]
  simp only [g,← sum_filter, sum_const, nsmul_eq_mul, mul_one,hcard,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm b 2]

/-- A uniform positive lower bound for the favorable pair placement
event, with dependence only on the number of active blocks. -/
theorem balanced_pair_placement_lower {m b : ℕ} (hb : 0 < b) (hm : 40*b ≤ m)
    (f : (Fin b × Bool) ↪ Fin m) :
    (1 / (6*(b : ℝ)^2))^b ≤
      (𝔼 e : Equiv.Perm (Fin m),
        if ∀ i t, e (f (i,t)) ∈ balancedBlock m b hb i then (1 : ℝ) else 0) := by
  rw [permutation_pair_placement f _ (balanced_blocks_disjoint m b hb)]
  simp only [Fintype.card_fin, balanced_block_card, Nat.cast_prod]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hmb : 2*b ≤ m := by omega
  have hD : 0 < (m.descFactorial (2*b) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hmb)
  have hD' : (m.descFactorial (2*b) : ℝ) ≤ ((m : ℝ)^2)^b := by
    rw [← pow_mul]
    exact_mod_cast m.descFactorial_le_pow (2*b)
  have hn (i : Fin b) :
      (m : ℝ)^2 / (6*(b : ℝ)^2) ≤ (balancedPart m b i).descFactorial 2 := by
    let d := balancedPart m b i
    have h := (balanced_part_approx m b i).2
    change m ≤ b*d+b at h
    have h₀ : 1 ≤ d := by
      by_contra! hn
      have hz : d = 0 := by omega
      rw [hz,mul_zero,zero_add] at h
      omega
    have hr : (m : ℝ) ≤ (b : ℝ)*d+b := by exact_mod_cast h
    have hm' : (40 : ℝ)*b ≤ m := by exact_mod_cast hm
    have h₁ : (m : ℝ)/(2*b) ≤ d := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hr,hm']
    have h₂ : (m : ℝ)/(3*b) ≤ (d : ℝ)-1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hr,hm']
    change _ ≤ (d.descFactorial 2 : ℝ)
    rw [Nat.cast_descFactorial_two]
    calc
      _ = ((m : ℝ)/(2*b)) * ((m : ℝ)/(3*b)) := by field_simp; ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hnonneg : 0 ≤ (m : ℝ)^2 / (6*(b : ℝ)^2) := by positivity
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ (1 / (6*(b : ℝ)^2))^b * ((m : ℝ)^2)^b :=
      mul_le_mul_of_nonneg_left hD' (by positivity)
    _ = ((m : ℝ)^2 / (6*(b : ℝ)^2))^b := by rw [← mul_pow]; congr 1; ring
    _ = ∏ _ : Fin b, (m : ℝ)^2 / (6*(b : ℝ)^2) := by simp only [prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hnonneg) (fun i _ => hn i)

end WindowSlices
