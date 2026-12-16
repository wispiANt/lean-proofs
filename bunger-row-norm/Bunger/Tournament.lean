module

public import Bunger.Saturation

@[expose] public section

open Matrix Finset
noncomputable section
namespace Bunger
variable {I : Type} [Fintype I] [DecidableEq I]

def Signed (r : I → ℝ) := ∀ i, |r i| = 1

def switch (A : Matrix I I ℝ) (r c : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ r i * A i j * c j

omit [DecidableEq I] in
lemma switch_apply (A : Matrix I I ℝ) {r c : I → ℝ} (hr : Signed r)
    (x : I → ℝ) (i : I) :
    |(switch A r c *ᵥ x) i| = |(A *ᵥ (c*x)) i| := by
  have e : (switch A r c *ᵥ x) i = r i * (A *ᵥ (c*x)) i := by
    simp only [switch,mulVec,dotProduct,of_apply,Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e,abs_mul,hr,one_mul]

omit [DecidableEq I] in
lemma unswitch (A : Matrix I I ℝ) {r c : I → ℝ} (hr : Signed r) (hc : Signed c)
    (h : Gain (switch A r c)) : Gain A := by
  obtain ⟨x,hx,he⟩ := h
  have e (i) : |(c*x) i| = |x i| := by rw [Pi.mul_apply,abs_mul,hc,one_mul]
  refine ⟨c*x,fun hz ↦ hx (funext fun i ↦ abs_eq_zero.mp ?_),fun i hi ↦ ?_⟩
  · rw [← e,hz,Pi.zero_apply,abs_zero]
  rw [e,← switch_apply A hr]
  exact he i (fun h0 ↦ hi (by simp [h0]))

omit [Fintype I] in
lemma normalize (A : Matrix I I ℝ) (o : I) (hd : ∀ i, A i i = 0)
    (ha : ∀ i j, i ≠ j → A i j ^ 2 = 1) :
    ∃ r c, Signed r ∧ Signed c ∧
      let B := switch A r c
      (∀ i, B i i = 0) ∧ (∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1) ∧
      ∀ i, i ≠ o → B o i = 1 ∧ B i o = -1 := by
  let r := fun i ↦ if i = o then 1 else -A i o
  let c := fun i ↦ if i = o then 1 else A o i
  have hs (i j) (h : i ≠ j) : |A i j| = 1 := by
    rcases sq_eq_one_iff.mp (ha i j h) with e|e <;> simp [e]
  have hr : Signed r := by intro i; unfold r; split <;> simp only [abs_one,abs_neg]; exact hs _ _ (by assumption)
  have hc : Signed c := by
    intro i
    unfold c
    split
    · exact abs_one
    next h => exact hs o i (Ne.symm h)
  refine ⟨r,c,hr,hc,fun i ↦ by simp [switch,hd],fun i j hij ↦ ?_,fun i hi ↦ ?_⟩
  · apply sq_eq_one_iff.mp
    rw [← sq_abs]
    simp [switch,abs_mul,hr _,hc _,hs i j hij]
  simp [switch,r,c,hi,← sq,ha i o hi,ha o i (Ne.symm hi)]

lemma skew (B : Matrix I I ℝ) (o : I) (hd : ∀ i, B i i = 0)
    (ha : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1)
    (ho : ∀ i, i ≠ o → B o i = 1 ∧ B i o = -1) (hg : ¬Gain B) :
    ∀ i j, B i j = -B j i := by
  intro i j
  by_cases hi : i = o
  · subst i
    by_cases hj : j = o
    · simp [hj,hd]
    simp [(ho j hj).1,(ho j hj).2]
  by_cases hj : j = o
  · subst j
    simp [(ho i hi).1,(ho i hi).2]
  by_cases hij : i = j
  · simp [hij,hd]
  by_contra he
  have hji : B j i = B i j := by
    rcases ha i j hij with a|a <;> rcases ha j i (Ne.symm hij) with b|b <;> simp [a,b] at he ⊢
  apply hg
  let x : I → ℝ := Pi.single o (-B i j) + Pi.single i 1 + Pi.single j 1
  refine ⟨x,fun e ↦ ?_,fun k hk ↦ ?_⟩
  · simpa [x,Pi.single_apply,hi,hij,Ne.symm hi,Ne.symm hij] using congrFun e i
  have hk' : k = o ∨ k = i ∨ k = j := by
    by_contra! h
    exact hk (by simp [x,h.1,h.2.1,h.2.2])
  rcases hk' with rfl|rfl|rfl <;>
    simp [x,mulVec_add,mulVec_single,hd,hi,hj,hij,Ne.symm hi,Ne.symm hj,Ne.symm hij,
      (ho _ hi).1,(ho _ hi).2,(ho _ hj).1,(ho _ hj).2,hji] <;>
    rcases ha _ _ hij with a|a <;> norm_num [a]

lemma transitive (B : Matrix I I ℝ) (o : I) (hd : ∀ i, B i i = 0)
    (ha : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1)
    (ho : ∀ i, i ≠ o → B o i = 1 ∧ B i o = -1) (hg : ¬Gain B)
    (hs : ∀ i j, B i j = -B j i) :
    ∀ i j k, B i j = 1 → B j k = 1 → B i k = 1 := by
  intro i j k a b
  have hi : i ≠ j := by rintro rfl; linarith [hd i]
  have hj : j ≠ k := by rintro rfl; linarith [hd j]
  have hk : i ≠ k := by rintro rfl; linarith [hs i j]
  rcases ha i k hk with c|c
  · exact c
  have io : i ≠ o := by rintro rfl; linarith [(ho k (Ne.symm hk)).1]
  have jo : j ≠ o := by rintro rfl; linarith [(ho i hi).2]
  have ko : k ≠ o := by rintro rfl; linarith [(ho j hj).2]
  have a' : B j i = -1 := by linarith [hs i j]
  have b' : B k j = -1 := by linarith [hs j k]
  have c' : B k i = 1 := by linarith [hs i k]
  exfalso
  apply hg
  let x : I → ℝ := Pi.single o 2 + Pi.single i 1 + Pi.single j 1 + Pi.single k 1
  refine ⟨x,fun e ↦ ?_,fun l hl ↦ ?_⟩
  · simpa [x,io,hi,hk] using congrFun e i
  have hl' : l = o ∨ l = i ∨ l = j ∨ l = k := by
    by_contra! h
    exact hl (by simp [x,h.1,h.2.1,h.2.2.1,h.2.2.2])
  rcases hl' with rfl|rfl|rfl|rfl <;>
    norm_num [x,mulVec_add,mulVec_single,hd,hi,hj,hk,io,jo,ko,Ne.symm hi,Ne.symm hj,
      Ne.symm hk,Ne.symm io,Ne.symm jo,Ne.symm ko,a,b,c,a',b',c',
      (ho _ io).1,(ho _ io).2,(ho _ jo).1,(ho _ jo).2,(ho _ ko).1,(ho _ ko).2]

def staircase {n : ℕ} (i j : Fin n) : ℝ := if i < j then 1 else if i = j then 0 else -1

lemma order_signs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hd : ∀ i, B i i = 0)
    (ha : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1)
    (hs : ∀ i j, B i j = -B j i)
    (ht : ∀ i j k, B i j = 1 → B j k = 1 → B i k = 1) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, B i j = staircase (e i) (e j) := by
  let S := fun i ↦ univ.filter fun j ↦ B j i = 1
  have hn (i) : i ∉ S i := by simp [S,hd]
  let f : Fin n → Fin n := fun i ↦ ⟨(S i).card,by simpa using card_lt_univ_of_notMem (hn i)⟩
  have lt (i j) (h : B i j = 1) : f i < f j := by
    change (S i).card < (S j).card
    apply card_lt_card
    have sub : S i ⊆ S j := fun k hk ↦ mem_filter.mpr
      ⟨mem_univ _,ht k i j (mem_filter.mp hk).2 h⟩
    exact (ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hn i⟩
  have rev (i j) (h : B i j = -1) : f j < f i := lt j i (by linarith [hs i j])
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    rcases ha i j h with a|a
    · exact (lt i j a).ne e
    exact (rev i j a).ne e.symm
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),fun i j ↦ ?_⟩
  change B i j = staircase (f i) (f j)
  by_cases h : i = j
  · simp [staircase,h,hd]
  rcases ha i j h with a|a
  · simp [staircase,lt i j a,a]
  simp [staircase,(rev i j a).not_gt,(rev i j a).ne',a]

end Bunger
