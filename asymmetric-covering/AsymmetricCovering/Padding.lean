module
public import AsymmetricCovering.Iteration
public import AsymmetricCovering.SuffixJoin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forget the first-label restriction, then ignore the last few coordinates. -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Finset
noncomputable section
variable {n k L Q : ℕ} {u : ℝ}

def Seen (n L : ℕ) (u : ℝ) :=
  ∃ f : Word n → Fin L, u * 2^n ≤ ∑ x, ((upLabels f x).card:ℝ)

theorem forget (h : Attains Q n L u) : Seen n (Q*L) u := by
  obtain ⟨f,hf⟩ := h
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin Q × Fin L) = Q*L by simp)
  refine ⟨e ∘ f,hf.trans (sum_le_sum fun x _ => Nat.cast_le.mpr ?_)⟩
  have he : upLabels (e ∘ f) x = (upLabels f x).image e := by
    simp [upLabels,image_image,Function.comp_def]
  rw [he,card_image_of_injective _ e.injective]
  exact card_filter_le _ _

def splitEq (n k : ℕ) : Word n × Word k ≃ Word (n+k) :=
  Equiv.ofBijective joinWord ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨join_surj n k,by simp [Word,pow_add]⟩)

theorem join_insert (x : Word n) (y : Word k) (i : Fin n) :
    joinWord (insert i x,y) =
      insert (finSumFinEquiv (Sum.inl i)) (joinWord (x,y)) := by
  have h : (insert i x).disjSum y = insert (Sum.inl i) (x.disjSum y) := by
    ext j
    cases j <;> simp
  simp only [joinWord,h,map_insert,Equiv.coe_toEmbedding]

theorem pad (h : Seen n L u) (k : ℕ) : Seen (n+k) L u := by
  obtain ⟨f,hf⟩ := h
  let e := splitEq n k
  let g := fun x => f (e.symm x).1
  have hg (x : Word n) (y : Word k) : upLabels f x ⊆ upLabels g (e (x,y)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨finSumFinEquiv (Sum.inl i),?_,?_⟩
    · apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      change finSumFinEquiv (Sum.inl i) ∉ joinWord (x,y)
      simpa [joinWord] using (mem_sdiff.mp hi).2
    · change g (insert (finSumFinEquiv (Sum.inl i)) (joinWord (x,y))) = f (insert i x)
      rw [← join_insert]
      exact congrArg (fun a => f a.1) (e.symm_apply_apply (insert i x,y))
  refine ⟨g,?_⟩
  rw [← Equiv.sum_comp e (fun x => ((upLabels g x).card:ℝ)),Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : Word n, ∑ _y : Word k, ((upLabels f x).card:ℝ) := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_finset,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat,← mul_sum,pow_add]
      rw [mul_comm (2^k : ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => Nat.cast_le.mpr (card_le_card (hg x y))

def LabelBound (η : ℝ) :=
  ∀ᶠ t : ℕ in Filter.atTop, ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ (1+η)*t/2 ∧
    Seen t L ((1-3*η)*t/2)

theorem round {η : ℝ} {d l : ℕ} (he : 0 < η) (hu : η < 1/4)
    (hq : 3 ≤ Q) (hq' : 1 ≤ η * (Q - 1 : ℝ)) (hd : 0 < d) (hl : 0 < l)
    (h : Invariant Q d l η) (hst : (Q-1:ℝ)*l ≤ d) : LabelBound η := by
  have hsize : (Q:ℝ)*l ≤ (1+η)*d := by
    nlinarith [mul_le_mul_of_nonneg_left hst he.le,
      mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) l)]
  have hQ : 0 < Q := by omega
  have ht : ∀ᶠ t : ℕ in Filter.atTop, 2*d ≤ η*(t:ℝ) := by
    have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Filter.eventually_ge_atTop (2*d/η))
    exact hg.mono fun t h => by rw [mul_comm η]; exact (div_le_iff₀ he).mp h
  filter_upwards [ht,Filter.eventually_ge_atTop (2*d)] with t ht ht'
  let b := t / (2*d)
  have hb : 0 < b := Nat.div_pos ht' (by omega)
  have h1 : 2*d*b ≤ t := Nat.mul_div_le _ _
  have h2 : t < 2*d*b + 2*d := by
    have hm := Nat.mod_add_div t (2*d)
    have hl := Nat.mod_lt t (by omega : 0 < 2*d)
    unfold b
    omega
  refine ⟨Q*(l*b),by positivity,?_,?_⟩
  · have h1' : 2*(d:ℝ)*b ≤ t := by exact_mod_cast h1
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hsize (show (0:ℝ) ≤ b by positivity),
      mul_le_mul_of_nonneg_left h1' (show 0 ≤ 1+η by positivity)]
  have hp := pad (forget (h b hb)) (t-2*d*b)
  rw [Nat.add_sub_of_le h1] at hp
  obtain ⟨f,hf⟩ := hp
  refine ⟨f,le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hf⟩
  have h2' : (t:ℝ) < 2*d*(b:ℝ) + 2*d := by exact_mod_cast h2
  nlinarith [mul_nonneg he.le (show (0:ℝ) ≤ l*b by positivity),
    mul_lt_mul_of_pos_left h2' (show 0 < 1-2*η by linarith),
    mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) d)]


def Compression : Prop :=
  ∀ f : ℕ, 2 ≤ f → ∀ η : ℝ, 0 < η → η < 1/4 →
    ∃ (J K : ℕ) (α : ℝ), 0 < J ∧ 0 < K ∧ 0 < α ∧
      (K:ℝ) ≤ (1-α)*J ∧ Step (2^f) J K η α

theorem all_lengths (hc : Compression) (η : ℝ) (he : 0 < η) (hu : η < 1/4) :
    LabelBound η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / η + 2)
  let f := k+2
  have hf : 2 ≤ f := by omega
  have hQ : 3 ≤ 2^f := by have := Nat.lt_two_pow_self (n := f); omega
  have hk' : (k:ℝ) < ↑(2^f : ℕ) := by
    exact_mod_cast (show k < 2^f by have := Nat.lt_two_pow_self (n := f); omega)
  have ht : 1 ≤ η * (↑(2^f : ℕ) - 1 : ℝ) := by
    rw [mul_comm,← div_le_iff₀ he]
    linarith
  obtain ⟨J,K,α,hj,hK,hα,hc',hstep⟩ := hc f hf η he hu
  obtain ⟨d,l,hd,hl,h,hst⟩ := stop hQ he hu hj hK hα hc' hstep
  exact round he hu hQ ht hd hl h hst

end
end AsymmetricCovering.Labeling
