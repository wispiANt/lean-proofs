module

public import Rainbow.Scale

@[expose] public section

open Finset
namespace Rainbow
noncomputable section

lemma charge {A : Type*} (s : Finset A) (cost : A → ℚ)
    (b : ℕ → ℚ) (L : ℕ → Finset A) (r : ℕ → ℚ) (hr : ∀ i, 0 ≤ r i)
    (cap : ∀ i, ((L i).card : ℚ) * r i ≤ b i)
    (h : ∀ x ∈ s, ∃ i, x ∈ L i ∧ cost x ≤ r i) :
    ∃ u : Finset ℕ, ∑ x ∈ s, cost x ≤ ∑ i ∈ u, b i := by
  classical
  choose! f hf using h
  refine ⟨s.image f, ?_⟩
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) cost]
  apply sum_le_sum
  intro i _
  have sub : {x ∈ s | f x = i} ⊆ L i := by
    intro x hx
    obtain ⟨hs,rfl⟩ := mem_filter.mp hx
    exact (hf x hs).1
  calc
    _ ≤ ∑ _x ∈ s with f _x = i, r i := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hs,rfl⟩ := mem_filter.mp hx
      exact (hf x hs).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (hr i)).trans (cap i)

lemma truncate {A : Type*} [DecidableEq A] (s u : Finset A) (sub : u ⊆ s)
    (f : A → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (b : ℚ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : ∀ x ∈ u, f x ≤ b) (n : ℕ) (hn : n ≤ u.card) :
    ∏ x ∈ s, f x ≤ b^n := by
  rw [← prod_sdiff sub]
  calc
    _ ≤ 1 * ∏ _x ∈ u, b := mul_le_mul
      (prod_le_one₀ (fun x _ => (hf x).1) fun x _ => (hf x).2)
      (prod_le_prod₀ (fun x _ => (hf x).1) h) (prod_nonneg fun x _ => (hf x).1) zero_le_one
    _ ≤ _ := by rw [one_mul, prod_const]; exact pow_le_pow_of_le_one hb hb' hn

def bias (b : Bool) (p : ℚ) := if b then 1-p else p

lemma bias_ok {p : ℚ} (h : 0 ≤ p ∧ p ≤ 1/2) (b : Bool) :
    0 ≤ bias b p ∧ bias b p ≤ 1 := by
  unfold bias
  split <;> constructor <;> linarith

lemma collision_ok {p q : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    0 ≤ collision p q ∧ collision p q ≤ 1 := by
  unfold collision
  constructor
  · exact add_nonneg (mul_nonneg hp.1 hq.1)
      (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2))
  · nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2),
      mul_nonneg hq.1 (sub_nonneg.mpr hp.2)]

lemma same_side {p q r : ℚ} (hp : 0 ≤ p ∧ p ≤ 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (b : Bool) (h : r ≤ p ∨ r ≤ q) :
    collision (bias b p) (bias b q) ≤ 1-r := by
  cases b <;> norm_num [collision,bias] <;> rcases h with h|h <;>
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2),mul_nonneg hq.1 (sub_nonneg.mpr hp.2)]

lemma opposite {p q r : ℚ} (hp : 0 ≤ p ∧ p ≤ r) (hq : 0 ≤ q ∧ q ≤ r)
    (a b : Bool) (h : a ≠ b) : collision (bias a p) (bias b q) ≤ 2*r := by
  cases a <;> cases b <;> norm_num [collision,bias] at * <;> nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def probs (f : V → Bool) (p : Sym2 V → ℚ) (e : Sym2 V) :=
  bias (Sym2.lift ⟨fun x y => xor (f x) (f y), fun _ _ => Bool.xor_comm _ _⟩ e) (p e)

omit [Fintype V] [DecidableEq V] in
lemma probs_mk (f : V → Bool) (p : Sym2 V → ℚ) (x y : V) :
    probs f p s(x,y) = bias (xor (f x) (f y)) (p s(x,y)) := rfl

def defects (f : V → Bool) (i : ℕ) :=
  (missing G).filter fun z => f z.1 = f z.2 ∧ (witnesses G z.1 z.2).card ≤ K i ^ 2

structure Repairs (f : V → Bool) (p : Sym2 V → ℚ) (L : ℕ → Finset (V × V)) : Prop where
  coin : ∀ e, 0 ≤ p e ∧ p e ≤ 1/2
  few : ∀ i, (defects G f i).card ≤ K i ^ 9
  safe : ∀ i, (L i).card ≤ 8 * K i ^ 83
  fix : ∀ z ∈ missing G, f z.1 = f z.2 → ∃ i, z ∈ defects G f i ∧
    K i ≤ (witnesses G z.1 z.2).card ∧
    ∀ w ∈ witnesses G z.1 z.2, rate i ≤ p s(z.1,w) ∨ rate i ≤ p s(z.2,w)
  keep : ∀ z ∈ missing G, f z.1 ≠ f z.2 →
    (∃ w ∈ witnesses G z.1 z.2, p s(z.1,w) = 0 ∧ p s(z.2,w) = 0) ∨
    ∃ i, z ∈ L i ∧ ∃ u ⊆ witnesses G z.1 z.2, 512 ≤ u.card ∧
      ∀ w ∈ u, p s(z.1,w) ≤ rate i ∧ p s(z.2,w) ≤ rate i

lemma cap_bound (i a b : ℕ) (h : a+1 ≤ b) (c : ℕ) (hc : c ≤ 8 * K i ^ a) :
    (c:ℚ) * (1/(K i:ℚ)^b) ≤ 8/K i := by
  have hk : 0 < (K i:ℚ) := by exact_mod_cast K_pos i
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hk]
  have he := Nat.pow_le_pow_right (K_pos i) h
  rw [pow_succ] at he
  exact_mod_cast (Nat.mul_le_mul_right (K i) hc).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 he)

theorem repair {f : V → Bool} {p : Sym2 V → ℚ} {L : ℕ → Finset (V × V)}
    (h : Repairs G f p L) : TwoRainbow G := by
  let q := probs f p
  have hq (e) : 0 ≤ q e ∧ q e ≤ 1 := bias_ok (h.coin e) _
  apply by_loss G q hq
  let D := fun z : V × V => f z.1 = f z.2
  let S := missing G
  let C := fun z : V × V => loss G q z
  have valid (z : V × V) (w : V) := collision_ok (hq s(z.1,w)) (hq s(z.2,w))
  have bound (z) (hz : z ∈ S.filter D) : ∃ i, z ∈ defects G f i ∧ C z ≤ 1/(K i:ℚ)^12 := by
    obtain ⟨hm,hd⟩ := mem_filter.mp hz
    unfold D at hd
    obtain ⟨i,hi,hk,hw⟩ := h.fix z hm hd
    refine ⟨i,hi,le_trans ?_ (defect_estimate i)⟩
    apply truncate _ _ (Subset.refl _) _ (valid z) _ (by linarith [(rate_bounds i).2])
      (by linarith [(rate_bounds i).1]) _ _ hk
    intro w he
    unfold q
    rw [probs_mk, probs_mk]
    have hb : xor (f z.1) (f w) = xor (f z.2) (f w) := by rw [hd]
    rw [hb]
    exact same_side (h.coin _) (h.coin _) _ (hw w he)
  have bound' (z) (hz : z ∈ S.filter (fun z => ¬ D z ∧ 0 < C z)) :
      ∃ i, z ∈ L i ∧ C z ≤ 1/(K i:ℚ)^102 := by
    obtain ⟨hm,hd,hc⟩ := mem_filter.mp hz
    have diff (w : V) : xor (f z.1) (f w) ≠ xor (f z.2) (f w) := by
      unfold D at hd
      revert hd
      cases f z.1 <;> cases f z.2 <;> cases f w <;> decide
    rcases h.keep z hm hd with ⟨w,hw,ha,hb⟩ | ⟨i,hi,u,hu,hn,hr⟩
    · exfalso
      apply hc.ne'
      unfold C loss
      apply prod_eq_zero hw
      unfold q
      rw [probs_mk, probs_mk, ha,hb]
      have hdw := diff w
      revert hdw
      cases xor (f z.1) (f w) <;> cases xor (f z.2) (f w) <;> norm_num [collision,bias]
    · refine ⟨i,hi,le_trans ?_ (cross_estimate i)⟩
      apply truncate _ _ hu _ (valid z) _ (by linarith [(rate_bounds i).1])
        (by linarith [(rate_bounds i).2]) _ _ hn
      intro w hw
      unfold q
      rw [probs_mk, probs_mk]
      exact opposite ⟨(h.coin _).1,(hr w hw).1⟩ ⟨(h.coin _).1,(hr w hw).2⟩ _ _ (diff w)
  have hr (i a : ℕ) : 0 ≤ 1/(K i:ℚ)^a := div_nonneg (by norm_num) (by positivity)
  obtain ⟨u,hu⟩ := charge _ C (fun i => 8/K i) _ _ (fun i => hr i 12)
    (fun i => cap_bound i 9 12 (by decide) _ ((h.few i).trans (by omega))) bound
  obtain ⟨v,hv⟩ := charge _ C (fun i => 8/K i) _ _ (fun i => hr i 102)
    (fun i => cap_bound i 83 102 (by decide) _ (h.safe i)) bound'
  have hb (s : Finset ℕ) : ∑ i ∈ s, (8:ℚ)/K i < 1/2 := by
    exact budget s
  change ∑ z ∈ S, C z < 1
  rw [← sum_filter_add_sum_filter_not S D]
  have aux : ∑ z ∈ S with ¬D z, C z ≤ ∑ z ∈ S with ¬ D z ∧ 0 < C z, C z := by
    rw [← filter_filter]
    conv_lhs => rw [← sum_filter_add_sum_filter_not _ (fun z => 0 < C z)]
    exact add_le_of_nonpos_right (sum_nonpos fun z hz => le_of_not_gt (mem_filter.mp hz).2)
  exact (add_le_add hu (aux.trans hv)).trans_lt (by linarith [hb u,hb v])
