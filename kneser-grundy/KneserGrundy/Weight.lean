module

public import KneserGrundy.Shifts
public import KneserGrundy.Distribution
public import KneserGrundy.Finite

@[expose] public section
namespace KneserGrundy
open Finset

variable {N r d : ℕ}

def height (s : Finset (Fin N)) := s.sup fun i => i.val+1

theorem height_le {s : Finset (Fin N)} {i : ℕ} :
    height s ≤ i ↔ ∀ a ∈ s, a.val < i := by
  simp only [height, Finset.sup_le_iff,Nat.lt_iff_add_one_le]

theorem below_height {s : Finset (Fin N)} {i : Fin N} (h : i ∈ s) : i.val < height s :=
  height_le.mp le_rfl i h

def weight (N d i j : ℕ) := if i+j ≤ N then (N-i-j).choose d else 0

theorem weight_left (N d j : ℕ) : Antitone (fun i => weight N d i j) := by
  intro i i' hi
  simp only [weight]
  split_ifs <;> first | exact Nat.choose_le_choose _ (by omega) | omega

theorem weight_symm (N d i j : ℕ) : weight N d i j = weight N d j i := by
  simp only [weight,Nat.sub_sub,add_comm i j]

def score (N d : ℕ) (L R : Finset (Finset (Fin N))) :=
  ∑ s ∈ L, ∑ t ∈ R, weight N d (height s) (height t)

theorem score_symm (L R : Finset (Finset (Fin N))) :
    score N d L R = score N d R L := by
  unfold score
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => weight_symm ..

theorem sum_antitone_le {L I : Finset (Finset (Fin N))}
    (hc : ∀ j, #(I.filter fun a => height a ≤ j) ≤ #(L.filter fun a => height a ≤ j))
    (f : ℕ → ℕ) (hf : Antitone f) (hz : f (N+1) = 0) :
    ∑ a ∈ I, f (height a) ≤ ∑ a ∈ L, f (height a) := by
  let w := fun i => f i - f (i+1)
  have he (a : Finset (Fin N)) (m : ℕ) :
      (∑ i ∈ range m, if height a ≤ i then w i else 0) = f (height a) - f (max m (height a)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih]
      split
      next h =>
        rw [max_eq_left h,max_eq_left (show height a ≤ m+1 by omega)]
        unfold w
        have := hf h
        have hnext : f (m+1) ≤ f m := hf (Nat.le_succ m)
        omega
      next h =>
        rw [max_eq_right (by omega : m ≤ height a),max_eq_right (by omega : m+1 ≤ height a)]
        simp
  have hs (T : Finset (Finset (Fin N))) :
      ∑ a ∈ T, f (height a) =
        ∑ i ∈ range (N+1), #(T.filter fun a => height a ≤ i) * w i := by
    calc
      _ = ∑ a ∈ T, ∑ i ∈ range (N+1), if height a ≤ i then w i else 0 := by
        apply sum_congr rfl
        intro a _
        have ht : height a ≤ N := height_le.mpr (fun i _ => i.isLt)
        rw [he,max_eq_left (by omega : height a ≤ N+1),hz,Nat.sub_zero]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← sum_filter,sum_const,smul_eq_mul]
  rw [hs,hs]
  exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hc i))

theorem score_le {L I : Finset (Finset (Fin N))} (R : Finset (Finset (Fin N)))
    (hc : ∀ j, #(I.filter fun a => height a ≤ j) ≤ #(L.filter fun a => height a ≤ j)) :
    score N d I R ≤ score N d L R := by
  unfold score
  rw [sum_comm, sum_comm (s := L)]
  apply sum_le_sum
  intro a _
  exact sum_antitone_le hc _ (weight_left N d (height a)) (by simp [weight]; omega)

theorem below_eq (m : ℕ) (f : ℕ → ℕ) :
    Finite.below f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [Finite.below]
  | succ m ih => rw [Finite.below,ih,sum_range_succ]

theorem subsum {I : Finset (Finset (Fin N))} {t k : ℕ}
    (hist : ∀ j, #(I.filter fun a => height a = j) = Finite.hist t r k j)
    (f : ℕ → ℕ) (m : ℕ) :
    Finite.below (fun i => Finite.hist t r k (r+i) * f (r+i)) m ≤ ∑ a ∈ I, f (height a) := by
  rw [below_eq]
  calc
    _ = ∑ i ∈ range m, ∑ a ∈ I, if height a = r+i then f (height a) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,← hist]
      exact (by
        rw [← smul_eq_mul,← sum_const]
        exact sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2.symm)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      by_cases h : ∃ i ∈ range m, height a = r+i
      · obtain ⟨i,hi,he⟩ := h
        rw [sum_eq_single_of_mem i hi,ite_eq_left he]
        intro j _ hji
        exact ite_eq_right (by omega)
      · push Not at h
        rw [sum_eq_zero (fun i hi => ite_eq_right (h i hi))]
        omega

theorem common_le_score {n t k l : ℕ} {I J : Finset (Finset (Fin (n-1)))}
    (hn : 3*r ≤ n)
    (hi : ∀ j, #(I.filter fun a => height a = j) = Finite.hist t r k j)
    (hj : ∀ j, #(J.filter fun a => height a = j) = Finite.hist (n-1) r l j) :
    Finite.common n r t k l ≤ score (n-1) (n-3*r) I J := by
  unfold score
  refine le_trans ?_ (subsum hi (fun v => ∑ a ∈ J, weight (n-1) (n-3*r) v (height a)) r)
  unfold Finite.common
  rw [below_eq,below_eq]
  apply sum_le_sum
  intro i hi'
  replace hi' := mem_range.mp hi'
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (subsum hj (weight (n-1) (n-3*r) (r+i)) (r-i))
  rw [below_eq,below_eq]
  apply sum_le_sum
  intro j hj'
  replace hj' := mem_range.mp hj'
  simp only [weight,ite_eq_left (show r+i+(r+j) ≤ n-1 by omega),
    show n-1-(r+i)-(r+j) = n-1-2*r-i-j by omega]
  exact le_rfl

end KneserGrundy
