module

public import Dispersion

@[expose] public section

open scoped BigOperators
open Finset
namespace Dispersion
noncomputable section
variable {n m r : ℕ}

def flipAt (x y : Fin n) (i : Fin r) (a : Row n r) : Row n r :=
  fun j => if j = i then Equiv.swap x y (a j) else a j

lemma flip_twice (x y : Fin n) (i : Fin r) (a : Row n r) :
    flipAt x y i (flipAt x y i a) = a := by
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

lemma flip_out (x y : Fin n) (i : Fin r) (a : Row n r)
    (v : Fin n) (hx : v ≠ x) (hy : v ≠ y) :
    hits (flipAt x y i a) v = hits a v := by
  apply sum_congr rfl
  intro j _
  have e : Equiv.swap x y (a j) = v ↔ a j = v := by
    conv => lhs; rhs; rw [← Equiv.swap_apply_of_ne_of_ne hx hy]
    exact (Equiv.swap x y).injective.eq_iff
  simp only [flipAt]; split <;> simp [e]

lemma marked (x y : Fin n) (hne : x ≠ y) (w : Row n r → ℚ)
    (hw : ∀ i a, w (flipAt x y i a) = w a) :
    (∑ a, if hits a y = 1 then w a else 0) =
      ∑ a, if hits a y = 0 then (hits a x : ℚ) * w a else 0 := by
  classical
  have expand (a : Row n r) (v : Fin n) (k : ℕ) :
      (if hits a y = k then (hits a v : ℚ) * w a else 0) =
      ∑ i, if a i = v ∧ hits a y = k then w a else 0 := by
    by_cases h : hits a y = k
    · simp only [h, ↓reduceIte, and_true]
      unfold hits
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> simp
    · simp [h]
  have left (a : Row n r) :
      (if hits a y = 1 then w a else 0) =
      ∑ i, if a i = y ∧ hits a y = 1 then w a else 0 := by
    rw [← expand]
    split <;> simp_all only [Nat.cast_one, one_mul]
  simp_rw [left, expand _ x 0]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun a i =>
    if a i = x ∧ hits a y = 0 then w a else 0)]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (show Row n r ≃ Row n r from ⟨flipAt x y i, flipAt x y i, flip_twice x y i, flip_twice x y i⟩)
  intro a
  change _ = if flipAt x y i a i = x ∧ hits (flipAt x y i a) y = 0 then
    w (flipAt x y i a) else 0
  rw [hw]
  have he : flipAt x y i a i = x ↔ a i = y := by
    simp only [flipAt, ↓reduceIte]
    simpa using (Equiv.swap x y).injective.eq_iff (a := a i) (b := y)
  simp only [he]
  by_cases h : a i = y
  · have hc : hits a y = hits (flipAt x y i a) y + 1 := by
      unfold hits
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
        (fun j => if flipAt x y i a j = y then 1 else 0) (mem_univ i)]
      simp only [flipAt, h, ↓reduceIte, Equiv.swap_apply_right, hne, add_zero]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    simp [h, hc]
  · simp [h]


lemma prodAvg {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℚ) :
    (𝔼 z, g z) = 𝔼 a, 𝔼 b, g (a,b) := by
  rw [← univ_product_univ, expect_product]

lemma firstAvg {α : Type} [Fintype α] [DecidableEq α] (k : ℕ)
    (g : (Fin (k+1) → α) → ℚ) :
    (𝔼 a, g a) = 𝔼 v, 𝔼 b : Fin k → α, g (Fin.cons v b) := by
  let e := Fin.consEquiv (n := k) (fun _ => α)
  rw [← Fintype.expect_equiv e (fun z => g (e z)) g (fun _ => rfl), prodAvg]
  rfl

def fixed (s : Finset (Fin n)) (v : Fin n) : ℕ := if v ∈ s then 1 else 0

def score (s : Finset (Fin n)) (a : Row n r) :=
  singles fun v => fixed s v + hits a v

def trial (s : Finset (Fin n)) (r : ℕ) (f : ℕ → ℚ) :=
  𝔼 a : Row n r, f (score s a)

def happy (a : Row n m) := univ.filter fun v => hits a v = 1

lemma happy_card (a : Row n m) : (happy a).card = singles (hits a) := by
  simp [happy, singles, sum_boole]

lemma total (a : Row n m) : ∑ v, hits a v = m := by
  unfold hits
  rw [sum_comm]
  simp

lemma single_le (a : Row n m) : singles (hits a) ≤ m := by
  apply le_trans _ (total a).le
  apply sum_le_sum
  intro v _
  split <;> omega

def stays (a : Row n m) (i : Fin m) := hits a (a i) = 1
instance (a : Row n m) : DecidablePred (stays a) := fun _ => Nat.decEq _ _

lemma staying (a : Row n m) (v : Fin n) :
    (∑ i : {i // stays a i}, if a i = v then 1 else 0) = fixed (happy a) v := by
  rw [← sum_subtype (univ.filter (stays a)) (by simp) (fun i => if a i = v then 1 else 0), sum_filter]
  have e : (∑ i, if stays a i then (if a i = v then 1 else 0) else 0) =
      if hits a v = 1 then hits a v else 0 := by
    rw [show (if hits a v = 1 then hits a v else 0) = ∑ i, if hits a v = 1 then (if a i = v then 1 else 0) else 0 by split <;> simp_all [hits]]
    apply sum_congr rfl
    intro i _
    by_cases h : a i = v <;> simp [stays, h]
  rw [e]
  simp [fixed, happy]
  split <;> simp_all

lemma split_step (a d : Row n m) (v : Fin n) :
    hits (step a d) v = fixed (happy a) v +
      ∑ i : {i // ¬ stays a i}, if d i = v then 1 else 0 := by
  unfold hits
  rw [← Fintype.sum_subtype_add_sum_subtype (stays a), ← staying]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp [step, show hits a (a i) = 1 from i.property]
  · apply sum_congr rfl
    intro i _
    simp [step, show hits a (a i) ≠ 1 from i.property]

lemma moving (a : Row n m) :
    Fintype.card {i // ¬ stays a i} = unhappy a := by
  have e := congrArg (fun g : Fin n → ℕ => ∑ v, g v) (funext (staying a))
  rw [sum_comm] at e
  simp [fixed, happy_card] at e
  rw [Fintype.card_subtype_compl, Fintype.card_fin, e]
  rfl


lemma bridge [NeZero n] (a : Row n m) (f : ℕ → ℚ) :
    (𝔼 d, f (singles (hits (step a d)))) = trial (happy a) (unhappy a) f := by
  classical
  let p := stays a
  let b := Fintype.equivFinOfCardEq (moving a)
  let e := ((Equiv.sumCompl p).symm.arrowCongr (Equiv.refl (Fin n))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (b.arrowCongr (Equiv.refl (Fin n)))))
  let g := fun z : ({i // p i} → Fin n) × Row n (unhappy a) => f (score (happy a) z.2)
  rw [Fintype.expect_equiv e _ g, prodAvg]
  · simp [g, trial]
  intro d
  change f _ = f (singles fun v => fixed (happy a) v + hits (fun i => d (b.symm i)) v)
  congr 2
  funext v
  rw [split_step]
  congr 1
  apply Fintype.sum_equiv b
  intro i
  simp

lemma relabel (s t : Finset (Fin n)) (hc : s.card = t.card) (r : ℕ) (f : ℕ → ℚ) :
    trial s r f = trial t r f := by
  classical
  let a : s ≃ t := Fintype.equivOfCardEq (by simp [hc])
  let b : {v // v ∉ s} ≃ {v // v ∉ t} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
                              simp [hc])
  let e := (Equiv.sumCompl (· ∈ s)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ t)))
  have em (v : Fin n) : fixed s v = fixed t (e v) := by
    obtain ⟨i,rfl⟩ := (Equiv.sumCompl (· ∈ s)).surjective v
    cases i with
    | inl i => simp [e, fixed, Equiv.sumCompl, i.property, (a i).property]
    | inr i => simp [e, fixed, Equiv.sumCompl, i.property, (b i).property]
  apply Fintype.expect_equiv ((Equiv.refl (Fin r)).arrowCongr e)
  intro d
  congr 1
  apply Fintype.sum_equiv e
  intro v
  change (if fixed s v + hits d v = 1 then 1 else 0) =
    if fixed t (e v) + hits (e ∘ d) (e v) = 1 then 1 else 0
  simp [em, hits]


end
end Dispersion
