module
public import ExtentGap.Low

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {n m : ℕ}

theorem quadratic_cubic {q : Bits n → Bool} (hq : Quadratic q) : Cubic q := by
  intro a b c d x
  rw [diff,hq _ _ _ _,hq _ _ _ _]
  rfl

theorem cubic_product {q l : Bits n → Bool} (hq : Quadratic q) (hl : AffineBit l) :
    Cubic (fun x => q x && l x) := by
  intro a
  have hd : AffineBit (diff a q) := second_zero_affine (hq a)
  have ht : Quadratic (fun y => q (add y a)) := by
    apply quadratic_on hq (L := fun x => add x a)
    intro x y z
    funext i
    simp [add,Bool.xor_comm,Bool.xor_left_comm]
  have he : diff a (fun x => q x && l x) =
      xorF (fun x => diff a q x && l x)
        (fun x => if l origin ^^ l a then q (add x a) else false) := by
    funext x
    simp only [xorF,diff]
    rw [hl.step]
    cases q x <;> cases q (add x a) <;> cases l x <;> cases l origin <;> cases l a <;> rfl
  rw [he]
  apply quadratic_xor (hd.product hl)
  split
  · exact ht
  · intro _ _ _ _; rfl

def cut (X : ι → Bits (n+1)) (i : ι) : Bits n := Fin.tail (X i)

theorem cut_balanced {X : ι → Bits (n+1)} (hx : balanced X) : balanced (cut X) := by
  intro f
  exact hx ⟨_,cubic_comp (L := fun x : Bits (n+1) => Fin.tail x)
    (fun _ _ _ => rfl) f.2⟩

theorem column_test {X : ι → Bits (n+1)} (hx : balanced X)
    {q : Bits n → Bool} (hq : Quadratic q) :
    ∏ i, phase (q (cut X i) && X i 0) = 1 := by
  have h := quadratic_on hq (L := fun x : Bits (n+1) => Fin.tail x) (fun _ _ _ => rfl)
  exact hx ⟨_,cubic_product h (l := fun x => x 0) (fun _ _ _ => rfl)⟩

theorem column_unique {X Y : ι → Bits (n+1)} (hx : balanced X) (hy : balanced Y)
    {I : Finset ι} (hs : Shattered (cut X) I)
    (hc : cut X = cut Y) (h : ∀ i ∉ I, X i 0 = Y i 0) : X = Y := by
  funext i
  apply funext
  intro j
  cases j using Fin.cases with
  | succ j => exact congrFun (congrFun hc i) j
  | zero =>
    by_cases hi : i ∈ I
    swap
    · exact h i hi
    obtain ⟨q,hq,he⟩ := hs (fun j => decide (j = i))
    have hh := (column_test hx hq).trans (column_test hy hq).symm
    rw [← hc] at hh
    have hh' : ∏ j, (phase (q (cut X j) && X j 0) * phase (q (cut X j) && Y j 0)) = 1 := by
      rw [prod_mul_distrib,← hh,column_test hx hq,one_mul]
    rw [prod_eq_single i] at hh'
    · simp only [he i hi,decide_true,Bool.true_and] at hh'
      revert hh'
      cases X i 0 <;> cases Y i 0 <;> norm_num [phase,sign]
    · intro j _ hji
      by_cases hj : j ∈ I
      · simp [he j hj,hji,phase,sign]
      · rw [h j hj]
        cases q (cut X j) && Y j 0 <;> simp [phase,sign]
    · simp

theorem high_count (X : ι → Bits n) (hm : Fintype.card ι = 2*m)
    (hl : ¬ Low m X) :
    (univ.filter (fun Y : ι → Bits (n+1) => balanced Y ∧ cut Y = X)).card ≤ 2^m := by
  unfold Low at hl
  push Not at hl
  obtain ⟨I,hs,hi⟩ := hl
  let f := fun Y : ι → Bits (n+1) => fun i : (Iᶜ : Finset ι) => Y i 0
  apply le_trans (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_)
  · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro Y hY Z hZ h
    obtain ⟨hy,hy'⟩ := (mem_filter.mp hY).2
    obtain ⟨hz,hz'⟩ := (mem_filter.mp hZ).2
    exact column_unique hy hz (hy'.symm ▸ hs) (hy'.trans hz'.symm)
      fun i hi => congrFun h ⟨i,mem_compl.mpr hi⟩

end ExtentGap
