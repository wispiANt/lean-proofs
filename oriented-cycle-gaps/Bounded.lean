module

public import Model

@[expose] public section

namespace YK3.Transfer
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {T : Type} [Fintype T] [Nonempty T]

private lemma rotate_ne (hk : 3 ≤ k) (i : Fin k) :
    finRotate k i ≠ i ∧ finRotate k (finRotate k i) ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    have a := coe_finRotate i
    have b := coe_finRotate (finRotate _ i)
    split at a <;> split at b <;> simp only [ne_eq, Fin.ext_iff, Fin.val_last, Nat.succ_eq_add_one] at * <;> omega

private def replacePair (i j : Fin k) (s : Fin k → T) (p : T × T) (l : Fin k) :=
  if l = i then p.1 else if l = j then p.2 else s l

private lemma swap_bound {i j : Fin k} (hij : j ≠ i) (F : (Fin k → T) → ℝ) (D : ℝ)
    (h : ∀ s, |∑ p, F (replacePair i j s p)| ≤ D * Fintype.card (T × T)) :
    |avg F| ≤ D := by
  let swap (p : (Fin k → T) × (T × T)) := (replacePair i j p.1 p.2, (p.1 i, p.1 j))
  have inv : Function.Involutive swap := by
    rintro ⟨s, x, y⟩
    apply Prod.ext
    · funext v
      by_cases hi : v = i <;> by_cases hj : v = j <;> simp_all [swap,replacePair]
    · simp [swap,replacePair,hij]
  have eq := Equiv.sum_comp (Equiv.mk swap swap inv inv)
    (fun p : (Fin k → T) × (T × T) => F p.1)
  change (∑ p : (Fin k → T) × (T × T), F (replacePair i j p.1 p.2)) = _ at eq
  rw [← univ_product_univ, sum_product, sum_product] at eq
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at eq
  have H := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun s _ => h s)
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (T × T)),
    sum_const,card_univ,nsmul_eq_mul] at H
  rw [avg,abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (Fin k → T))]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card (T × T))
  linarith only [H]

private lemma prod_bound {B : ℝ} (hB : 0 ≤ B) (d : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ B) (S : Finset (Fin k)) :
    0 ≤ ∏ i ∈ S, d i ∧ ∏ i ∈ S, d i ≤ B^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact ⟨mul_nonneg (hd i).1 ih.1,mul_le_mul (hd i).2 ih.2 ih.1 hB⟩

private lemma single_bound (hk : 3 ≤ k) {B η : ℝ} (hB : 0 ≤ B)
    (i : Fin k) (d : T × T → ℝ) (hd : Cut.Bound d η)
    (w : Fin k → T × T → ℝ) (hw : ∀ l z, 0 ≤ w l z ∧ w l z ≤ B) :
    |avg (fun s : Fin k → T => d (edge s i) * ∏ l ∈ univ.erase i, w l (edge s l))| ≤
      B^(k-1) * η := by
  let j := finRotate k i
  have hj : j ≠ i := (rotate_ne hk i).1
  have h2 : finRotate k j ≠ i := (rotate_ne hk i).2
  have h3 : finRotate k j ≠ j := (rotate_ne hk j).1
  have hm : j ∈ univ.erase i := mem_erase.mpr ⟨hj,mem_univ _⟩
  let S := (univ.erase i).erase j
  apply swap_bound hj
  intro s
  let u (x : T) := ∏ l ∈ S, w l (edge (replacePair i j s (x,x)) l)
  let v (y : T) := w j (y, s (finRotate k j))
  have hu (x : T) : 0 ≤ u x ∧ u x ≤ B^S.card :=
    prod_bound hB _ (fun l => hw l (edge (replacePair i j s (x,x)) l)) S
  have hv (y : T) : 0 ≤ v y ∧ v y ≤ B := hw _ _
  have he : B^S.card * B = B^(k-1) := by
    rw [← pow_succ]
    congr 1
    unfold S
    rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  rw [← he]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hd.product u v (by positivity) hB hu hv)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  let t := replacePair i j s (x,y)
  have ei : edge t i = (x,y) := by
    change (t i,t j) = _
    simp [t,replacePair,hj]
  have ej : edge t j = (y,s (finRotate k j)) := by
    simp only [edge,t,replacePair,ite_eq_right hj,↓reduceIte,ite_eq_right h2,ite_eq_right h3]
  have er : (∏ l ∈ S, w l (edge t l)) = u x := by
    apply prod_congr rfl
    intro l hl
    have hl1 := (mem_erase.mp hl).1
    have hl2 : finRotate k l ≠ j :=
      fun e => (mem_erase.mp (mem_erase.mp hl).2).1 ((finRotate k).injective e)
    simp only [edge,t,replacePair,ite_eq_right hl1,ite_eq_right hl2]
  change d (edge t i) * (∏ l ∈ univ.erase i, w l (edge t l)) = u x * (v y * d (x,y))
  rw [← mul_prod_erase _ _ hm,ei,ej,er]
  unfold v
  linarith


/-- Counting lemma for the bounded separation and equalization steps. -/
theorem counting_bounded (hk : 3 ≤ k) (B : ℝ) : Counting k (.bounded B) := by
  intro T _ _ η _ v f g good hf hg cut _
  obtain ⟨h1,hv⟩ := (show 1 ≤ B ∧ ∀ i z, v i z ≤ B from good)
  let w (S : Finset (Fin k)) (i : Fin k) := if i ∈ S then f i else g i
  let W (S : Finset (Fin k)) (s : Fin k → T) := ∏ i, w S i (edge s i)
  have hw (S : Finset (Fin k)) (i : Fin k) (z) : 0 ≤ w S i z ∧ w S i z ≤ B := by
    unfold w
    split
    · exact ⟨(hf i z).1,(hf i z).2.trans (hv i z)⟩
    exact ⟨(hg i z).1,(hg i z).2.trans h1⟩
  have H (S : Finset (Fin k)) :
      |avg (W S) - avg (W ∅)| ≤ S.card * (B^(k-1) * η) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have h := single_bound hk (zero_le_one.trans h1) i _ (cut i) (w S) (hw S)
      have he : (fun t => W (insert i S) t - W S t) = fun t =>
          (f i (edge t i) - g i (edge t i)) *
            ∏ l ∈ univ.erase i, w S l (edge t l) := by
        funext t
        have eq : (∏ l ∈ univ.erase i, w (insert i S) l (edge t l)) =
            ∏ l ∈ univ.erase i, w S l (edge t l) := by
          apply prod_congr rfl
          intro l hl
          simp [w,(mem_erase.mp hl).1]
        unfold W
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun l => w S l (edge t l))
          (mem_univ i),eq,← sub_mul]
        simp [w,hi]
      refine (abs_sub_le _ (avg (W S)) _).trans ?_
      rw [← avg_sub,he,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm
        ((S.card : ℝ) * _)]
      exact add_le_add h ih
  simpa [W,w,Regime.factor,mul_assoc] using H univ

end
end YK3.Transfer
