module
public import FangHuang.Comparison

@[expose] public section
namespace FangHuang
open Finset
variable {n : ℕ}

def edges (A B : Finset (Vertex n)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if hammingDist x y = 1 then 1 else 0

theorem neighbor_toggle (x y : Vertex n) (i : Fin n) (hi : x i ≠ y i)
    (he : hammingDist x y = 1) : y = toggle i x := by
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  have hij : i = j := mem_singleton.mp (hj ▸ (mem_filter.mpr ⟨mem_univ i, hi⟩ :
    i ∈ univ.filter (fun l => x l ≠ y l)))
  subst j
  funext l
  by_cases h : l = i
  · subst l
    cases hx : x i <;> cases hy : y i <;> simp_all [toggle]
  · have heq : x l = y l := by
      by_contra hh
      have : l ∈ univ.filter (fun l => x l ≠ y l) := mem_filter.mpr ⟨mem_univ l,hh⟩
      rw [hj] at this
      exact h (mem_singleton.mp this)
    simp [toggle,h,heq]

theorem cross (A B : Finset (Vertex n)) (i : Fin n)
    (sep : ∀ x ∈ A, ∀ y ∈ B, x i ≠ y i) : edges A B ≤ A.card := by
  unfold edges
  calc
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, if y = toggle i x then 1 else 0 := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      split
      · next h => simp [neighbor_toggle x y i (sep x hx y hy) h]
      · exact Nat.zero_le _
    _ ≤ ∑ _x ∈ A, 1 := by
      apply sum_le_sum
      intro x _
      rw [sum_ite_eq']
      split <;> decide
    _ = _ := by simp

theorem secant (k x y a b : ℕ) (hy : y ≤ x) (lo : 2^k ≤ x+y) (hi : x+y ≤ 2^(k+1))
    (ha : ∀ j, x ≤ 2^j → a + min x (2^j-x) ≤ j*x)
    (hb : ∀ j, y ≤ 2^j → b + min y (2^j-y) ≤ j*y) :
    a+b+2*y + min (x+y) (2^(k+1)-(x+y)) ≤ (k+1)*(x+y) := by
  rw [pow_succ] at hi ⊢
  rw [Nat.add_mul,one_mul,Nat.mul_add]
  have h := hb k (by omega)
  by_cases hx : x ≤ 2^k
  · have := ha k hx
    omega
  · have h' := ha (k+1) (by rw [pow_succ]; omega)
    rw [pow_succ,Nat.add_mul,one_mul] at h'
    omega

theorem edge_bound (F : Finset (Vertex n)) :
    ∀ k : ℕ, F.card ≤ 2^k → edges F F + min F.card (2^k-F.card) ≤ k*F.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.card ≤ 1
    · have hz : edges F F = 0 := by
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        simp [card_le_one.mp h x hx y hy]
      intro k hk
      rw [hz]
      cases k with
      | zero => rw [pow_zero, Nat.zero_mul]; omega
      | succ k => rw [Nat.succ_mul]; omega
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    let A := F.filter (fun z => z i = x i)
    let B := F.filter (fun z => ¬z i = x i)
    have ax : x ∈ A := mem_filter.mpr ⟨hx,rfl⟩
    have by' : y ∈ B := mem_filter.mpr ⟨hy,Ne.symm hi⟩
    have a := ih A ⟨filter_subset _ _, fun e => hi ((mem_filter.mp (e hy)).2.symm)⟩
    have b := ih B ⟨filter_subset _ _, fun e => (mem_filter.mp (e hx)).2 rfl⟩
    have sep : ∀ u ∈ A, ∀ v ∈ B, u i ≠ v i :=
      fun u hu v hv h => (mem_filter.mp hv).2 (h.symm.trans (mem_filter.mp hu).2)
    have ha := cross A B i sep
    have hb := cross B A i (fun u hu v hv => Ne.symm (sep v hv u hu))
    have comm : edges B A = edges A B := by
      unfold edges
      rw [sum_comm]
      simp_rw [hammingDist_comm]
    have hd : Disjoint A B := disjoint_filter_filter_not _ _ _
    have hu : A ∪ B = F := filter_union_filter_not_eq _ _
    have hc : F.card = A.card+B.card := hu ▸ card_union_of_disjoint hd
    have he : edges F F = edges A A + edges B B + edges A B + edges B A := by
      rw [← hu]
      simp only [edges,sum_union hd,sum_add_distrib]
      omega
    intro k
    induction k with
    | zero => simp; omega
    | succ k ihk =>
      intro hk
      by_cases hlow : F.card ≤ 2^k
      · have := ihk hlow
        rw [Nat.succ_mul]
        omega
      rw [hc] at hk hlow ⊢
      rcases le_total A.card B.card with le | le
      · have := secant k B.card A.card _ _ le (by omega) (by omega) b a
        rw [add_comm B.card A.card] at this
        omega
      · have := secant k A.card B.card _ _ le (by omega) hk a b
        omega
#print axioms edge_bound

theorem cube_edges (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    (n-Q.card)*C.card ≤ edges C C := by
  let f := fun (x : Vertex n) (i : Fin n) => toggle i x
  rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rw [← card_filter]
  have hinj : Function.Injective (f x) := by
    intro i j h
    by_contra hij
    have := congrFun h i
    cases hi : x i <;> simp [f,toggle,hij,hi] at this
  have sub : Qᶜ.image (f x) ⊆ C.filter (fun y => hammingDist x y = 1) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    apply mem_filter.mpr
    constructor
    · apply (hc _).mpr
      intro j
      have hji : j.val ≠ i := fun h => (mem_compl.mp hi) (h ▸ j.property)
      simp [f,toggle,hji,(hc x).mp hx j]
    · have he : univ.filter (fun j => x j ≠ f x i j) = {i} := by
        ext j
        by_cases h : j = i
        · subst j; simp [f,toggle]
        · simp [f,toggle,h]
      rw [hammingDist,he,card_singleton]
  simpa [card_image_of_injective _ hinj,card_compl] using card_le_card sub

theorem cap_two_formula (F : Finset (Vertex n)) :
    cost (fun d => (↑(min d 2) : ℝ)) F =
      (F.card : ℝ) * (F.card * 2) - F.card * 2 - edges F F := by
  have h (x y : Vertex n) : (↑(min (hammingDist x y) 2) : ℝ) =
      2 - (if x = y then 2 else 0) - ↑(if hammingDist x y = 1 then 1 else 0 : ℕ) := by
    simp only [← hammingDist_eq_zero]
    generalize hammingDist x y = d
    by_cases hd : d ≤ 1
    · interval_cases d <;> norm_num
    · norm_num [min_eq_right (show 2 ≤ d by omega), show d ≠ 0 by omega, show d ≠ 1 by omega]
  have diag : (∑ x ∈ F, ∑ y ∈ F, if x = y then (2 : ℝ) else 0) = F.card * (2 : ℝ) := by
    conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [hx]
  simp only [cost,h,sum_sub_distrib,diag,sum_const,nsmul_eq_mul,edges,Nat.cast_sum]

theorem cap_two (F C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i)
    (hf : F.card = 2^(n-Q.card)) :
    cost (fun d => (↑(min d 2) : ℝ)) C ≤ cost (fun d => (↑(min d 2) : ℝ)) F := by
  have eq := (cube_card C Q b hc).trans hf.symm
  have h := edge_bound F (n-Q.card) hf.le
  have l := cube_edges C Q b hc
  rw [eq] at l
  rw [cap_two_formula,cap_two_formula,eq]
  exact sub_le_sub_left (Nat.cast_le.mpr (by omega : edges F F ≤ edges C C)) _
#print axioms cap_two
end FangHuang
