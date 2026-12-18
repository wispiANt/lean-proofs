module

public import Bourin.Bounds

@[expose] public section

/-! Cao's staircase lower bound. A stride k interleaves k copies in
joint eigenvalue order. -/
noncomputable section
namespace Bourin
namespace Stair
open Matrix Complex Finset
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 1200000
variable {n : ℕ}

def shift (n k : ℕ) : Mat n :=
  Matrix.of fun i j => if i.val + k = j.val then 1 else 0

lemma shift_frame (n k : ℕ) : Frame (shift n k) := by
  apply frame_of_gram (s := fun i => if k ≤ i.val then 1 else 0)
  · ext i j : 1
    rw [Matrix.mul_apply]
    by_cases h : k ≤ i.val
    · let l : Fin n := ⟨i.val-k,by omega⟩
      rw [sum_eq_single l]
      · have e : l.val+k = i.val := Nat.sub_add_cancel h
        simp [shift,e,D,diagonal_apply,h,Fin.ext_iff]
      · intro r _ ne
        have z : r.val+k ≠ i.val := by
          have : r.val ≠ l.val := fun w => ne (Fin.ext w)
          unfold l at this
          simp at this
          omega
        simp [shift,z]
      · simp
    · have u : ∀ l : Fin n, l.val+k ≠ i.val := by intro l; omega
      simp [shift,u,D,diagonal_apply,h]
  · intro i
    split <;> norm_num

lemma shift_bound {U : Mat n} (f : Frame U) (k : ℕ) :
    ky k U ≤ k ∧ ky k Uᴴ ≤ k := by
  have o : Frame (1 : Mat n) := frame_one (by simp)
  have x : Expansion U U 1 (fun _ => 1) := ⟨f,o,fun _ => zero_le_one,by simp [D]⟩
  have y : Expansion Uᴴ 1 U (fun _ => 1) := ⟨o,f,fun _ => zero_le_one,by simp [D]⟩
  constructor
  · simpa using (show ky k U ≤ _ from csSup_le ⟨_,scores_zero U k⟩ (x.upper k 1 zero_le_one))
  · simpa using (show ky k Uᴴ ≤ _ from csSup_le ⟨_,scores_zero Uᴴ k⟩ (y.upper k 1 zero_le_one))

def A (k : ℕ) (t : ℝ) (i : Fin n) := t ^ (i.val/k/2)
def B (k : ℕ) (t : ℝ) (i : Fin n) := t ^ ((i.val/k+1)/2)
def H (n k : ℕ) (t : ℝ) :=
  shift n k * D (fun i => (t ^ (i.val/k))⁻¹)

lemma source_eq (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
    source (A k t) (B k t) (H n k t + (H n k t)ᴴ) =
      shift n k + t⁻¹ • (shift n k)ᴴ := by
  have p : (fun i : Fin n => A k t i * B k t i) = (fun i => t ^ (i.val/k)) := by
    funext i
    unfold A B
    rw [← pow_add,show i.val/k/2+(i.val/k+1)/2 = i.val/k by omega]
  unfold source
  rw [p,Matrix.add_mul]
  congr 1
  · ext i j : 1
    simp [H,ht.ne']
  · ext i j : 1
    by_cases h : j.val+k = i.val
    · have u : i.val/k = j.val/k+1 := by rw [← h,Nat.add_div_right _ hk]
      simp [H,shift,h,u,pow_succ,Complex.real_smul]
      field_simp [ofReal_ne_zero.mpr ht.ne']
    · simp [H,shift,h]

lemma right (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
    ky k (source (A k t) (B k t) (H n k t + (H n k t)ᴴ)) ≤ k + t⁻¹ * k := by
  rw [source_eq k hk t ht]
  have u := shift_bound (shift_frame n k) k
  exact (ky_add _ _ _).trans (add_le_add u.1 ((ky_scale _ _ (inv_nonneg.mpr ht.le)).trans
    (mul_le_mul_of_nonneg_left u.2 (inv_nonneg.mpr ht.le))))

def pick (k r i j : ℕ) := i%k = j ∧ i/k%2 = r
instance (k r i j : ℕ) : Decidable (pick k r i j) := by unfold pick; infer_instance

lemma count (k m r j : ℕ) (hk : 0 < k) (hr : r < 2) (c : ℂ) :
    ∑ i ∈ range (2*m*k), (if pick k r i j then c else 0) =
      if j < k then (m : ℂ)*c else 0 := by
  have block (a : ℕ) :
      ∑ i ∈ range k, (if pick k r (a*k+i) j then c else 0) =
        if j < k ∧ a%2 = r then c else 0 := by
    rw [sum_congr rfl (g := fun i => if i = j ∧ a%2 = r then c else 0) (by
      intro i hi
      have h := mem_range.mp hi
      simp [pick,Nat.add_comm (a*k),Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt h,
        Nat.mod_eq_of_lt h])]
    by_cases e : a%2 = r <;> simp [e]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)*k = (2*m*k+k)+k by ring,sum_range_add,
      show 2*m*k+k = (2*m+1)*k by ring,block,
      show (2*m+1)*k = 2*m*k+k by ring,sum_range_add,ih,block]
    have a : 2*m%2 = 0 := by omega
    have b : (2*m+1)%2 = 1 := by omega
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;>
      by_cases e : j < k <;> simp [a,b,e,add_mul]

def indicator (n k r : ℕ) (c : ℝ) : Mat n :=
  Matrix.of fun i j => if pick k r i.val j.val then (c : ℂ) else 0

lemma admissible (k m r : ℕ) (hk : 0 < k) (hr : r < 2)
    (c : ℝ) (hc : m*c^2 = 1) :
    let R := indicator (2*m*k) k r c
    Frame R ∧ total R ≤ k := by
  let R := indicator (2*m*k) k r c
  let s := fun i : Fin (2*m*k) => if i.val < k then (1 : ℝ) else 0
  have g : Rᴴ * R = D s := by
    ext i j : 1
    rw [Matrix.mul_apply]
    by_cases e : i = j
    · subst j
      have h := count k m r i.val hk hr ((c : ℂ)^2)
      rw [← Fin.sum_univ_eq_sum_range] at h
      have z : (m : ℂ)*(c : ℂ)^2 = 1 := by exact_mod_cast hc
      rw [z] at h
      simp [D,s,R,indicator,apply_ite (starRingEnd ℂ),← sq,h]
      split <;> simp
    · rw [show D s i j = 0 from diagonal_apply_ne _ e]
      apply sum_eq_zero
      intro l _
      by_cases h : pick k r l.val i.val
      · have z : ¬ pick k r l.val j.val := fun u => e (Fin.ext (h.1.symm.trans u.1))
        simp [R,indicator,z]
      · simp [R,indicator,h]
  refine ⟨frame_of_gram g (by intro i; unfold s; split <;> norm_num),?_⟩
  have u : ∀ i, mass R i = s i := by
    intro i
    apply ofReal_injective
    rw [← gram,g]; simp [D]
  change (∑ i, mass R i) ≤ _
  simp_rw [u]
  unfold s
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0)]
  simp
  exact (card_le_card (show _ ⊆ range k from fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans (card_range _).le

def term (R S X : Mat n) (i j : Fin n) :=
  ∑ l, (conj (R i l) * X i j * S j l).re

lemma by_edges (R S X : Mat n) : test R S X = ∑ i, ∑ j, term R S X i j := by
  unfold term test
  simp only [Matrix.mul_apply,conjTranspose_apply,star_def,sum_mul,re_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, ∑ i, ∑ l, (conj (R i l) * X i j * S j l).re :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

lemma edge (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) (c : ℝ) (i j : Fin n) :
    let R := indicator n k 0 c
    let S := indicator n k 1 c
    let X := middle (A k t) (B k t) (H n k t)
    let Y := middle (A k t) (B k t) (H n k t)ᴴ
    term R S X i j + term R S Y j i = if i.val+k = j.val then c^2 else 0 := by
  dsimp only
  by_cases h : i.val+k = j.val
  · rw [ite_eq_left h]
    have q : j.val/k = i.val/k+1 := by rw [← h,Nat.add_div_right _ hk]
    have r : j.val%k = i.val%k := by rw [← h,Nat.add_mod_right]
    let l : Fin n := ⟨i.val%k,lt_of_le_of_lt (Nat.mod_le _ _) i.isLt⟩
    unfold term
    rw [← sum_add_distrib,sum_eq_single l]
    · have eq : l.val = i.val%k := rfl
      by_cases e : i.val/k%2 = 0
      · have a : (i.val/k+1)%2 = 1 := by omega
        have x : middle (A k t) (B k t) (H n k t) i j = 1 := by
          simp only [middle,dr,dl,H,shift,of_apply,ite_eq_left h,one_mul,A,B,
            ← ofReal_mul]
          rw [q]
          have z : i.val/k/2+(i.val/k+1+1)/2 = i.val/k+1 := by omega
          have u := congrArg (fun p : ℕ => t^p) z
          rw [pow_add t (i.val/k/2)] at u
          rw [← u]
          field_simp
          simp
        simp [indicator,pick,eq,r,q,e,a,x,sq]
      · have a : (i.val/k+1)%2 = 0 := by omega
        have b : i.val/k%2 = 1 := by omega
        have x : middle (A k t) (B k t) (H n k t)ᴴ j i = 1 := by
          simp only [middle,dr,dl,H,conjTranspose_apply,shift,of_apply,ite_eq_left h,
            one_mul,A,B,star_def,conj_ofReal,← ofReal_mul]
          rw [q]
          have z : (i.val/k+1)/2+(i.val/k+1)/2 = i.val/k+1 := by omega
          have u := congrArg (fun p : ℕ => t^p) z
          rw [pow_add t ((i.val/k+1)/2)] at u
          rw [← u]
          field_simp
          simp
        simp [indicator,pick,eq,r,q,b,a,x,sq]
    · intro p _ ne
      have v : i.val%k ≠ p.val := fun h => ne (Fin.ext h.symm)
      simp [indicator,pick,r,v]
    · simp
  · simp [term,middle,H,shift,h]

lemma edge_sum (k m : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    ((2*m*k-k : ℕ) : ℝ) * c^2 = test (indicator (2*m*k) k 0 c)
      (indicator (2*m*k) k 1 c) (middle (A k t) (B k t)
      (H (2*m*k) k t + (H (2*m*k) k t)ᴴ)) := by
  rw [middle,Matrix.mul_add,Matrix.add_mul,test_add,by_edges,by_edges,sum_comm
    (f := fun i j => term _ _ (_ * (H (2*m*k) k t)ᴴ * _) i j),← sum_add_distrib]
  have he := @edge (2*m*k) k hk t ht c
  unfold middle at he
  simp_rw [← sum_add_distrib,he]
  have row (i : Fin (2*m*k)) :
      (∑ j : Fin (2*m*k), if i.val+k = j.val then c^2 else 0) =
      if i.val < 2*m*k-k then c^2 else 0 := by
    split
    · rename_i e
      let p : Fin (2*m*k) := ⟨i.val+k,by omega⟩
      rw [sum_eq_single p]
      · simp [p]
      · exact fun j _ ne => ite_eq_right (fun h => ne (Fin.ext h.symm))
      · simp
    · apply sum_eq_zero
      intro j _
      exact ite_eq_right (by omega)
  simp_rw [row]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2*m*k-k then c^2 else 0),
    ← sum_filter,show (range (2*m*k)).filter (fun i => i < 2*m*k-k) = range (2*m*k-k) by
      ext; simp; omega]
  simp

lemma lower (k m : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) (c : ℝ)
    (hc : m*c^2 = 1) :
    ((2*m*k-k : ℕ) : ℝ) * c^2 ≤ ky k (middle (A k t) (B k t)
      (H (2*m*k) k t + (H (2*m*k) k t)ᴴ)) := by
  obtain ⟨f,u⟩ := admissible k m 0 hk (by decide) c hc
  obtain ⟨g,v⟩ := admissible k m 1 hk (by decide) c hc
  rw [edge_sum k m hk t ht c]
  exact test_le f g u v _

end Stair

open Stair
open Matrix
open scoped Matrix
set_option maxHeartbeats 800000

/-- No smaller universal constant works, even for one fixed positive
Ky Fan index and Hermitian middle factors. -/
theorem sharp_hermitian (k : ℕ) (hk : 0 < k) (C : ℝ)
    (bound : ∀ n : ℕ, ∀ A B Z : Mat n, MonotonePair A B → Zᴴ = Z →
      ky k (A*Z*B) ≤ C * ky k (Z*(A*B))) : 2 ≤ C := by
  by_contra! h
  let d := max C 0
  have hd : d < 2 := max_lt h (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 ((1+d)/(2-d)))
  have p : (1 : ℝ) < m := (le_max_left ..).trans_lt hm
  have t : (0 : ℝ) < m := by linarith
  have u : (1+d) < (m : ℝ)*(2-d) :=
    (div_lt_iff₀ (by linarith : 0 < 2-d)).mp ((le_max_right ..).trans_lt hm)
  let n := 2*m*k
  let a : Fin n → ℝ := A k m
  let b : Fin n → ℝ := B k m
  let Z := H n k m + (H n k m)ᴴ
  have pair : MonotonePair (D a) (D b) := by
    refine ⟨1,a,b,by simp,by simp,?_,?_,?_,?_,by simp,by simp⟩
    · intro i j e
      exact pow_le_pow_right₀ p.le (Nat.div_le_div_right (Nat.div_le_div_right e))
    · intro i j e
      exact pow_le_pow_right₀ p.le (Nat.div_le_div_right (Nat.add_le_add_right
        (Nat.div_le_div_right e) _))
    · intro i; unfold a A; positivity
    · intro i; unfold b B; positivity
  have l := bound n _ _ Z pair (by simp [Z,add_comm])
  have eq : D a * D b = D (fun i => a i*b i) := by simp [D,diagonal_mul_diagonal]
  rw [eq] at l
  have upper := (l.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (ky_nonneg _ _))).trans
    (mul_le_mul_of_nonneg_left (right (n := n) k hk m t) (le_max_right _ _))
  have q : (Real.sqrt (m : ℝ))⁻¹ ^ 2 = (m : ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt t.le]
  have low := lower k m hk m t (Real.sqrt (m : ℝ))⁻¹ (by rw [q,mul_inv_cancel₀ t.ne'])
  rw [q] at low
  have z := low.trans upper
  have hm' : 1 ≤ m := by exact_mod_cast p.le
  have e : k ≤ 2*m*k := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.cast_sub e] at z
  push_cast at z
  change _ ≤ d * _ at z
  field_simp at z
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  nlinarith [mul_lt_mul_of_pos_right u kp]

theorem sharp (k : ℕ) (hk : 0 < k) (C : ℝ)
    (bound : ∀ n : ℕ, ∀ A B Z : Mat n, MonotonePair A B → Z * Zᴴ = Zᴴ * Z →
      ky k (A*Z*B) ≤ C * ky k (Z*(A*B))) : 2 ≤ C :=
  sharp_hermitian k hk C fun n A B Z h e => bound n A B Z h (by rw [e])

/-- The optimal constant over all dimensions, for each fixed positive k. -/
theorem optimal (k : ℕ) (hk : 0 < k) :
    IsLeast {C : ℝ | ∀ n : ℕ, ∀ A B Z : Mat n, MonotonePair A B → Z * Zᴴ = Zᴴ * Z →
      ky k (A*Z*B) ≤ C * ky k (Z*(A*B))} 2 :=
  ⟨fun _ _ _ _ h e => (bourin h e).1 k, fun C => sharp k hk C⟩
