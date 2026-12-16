module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OrdinaryDiversity.SliceWeights
public import OrdinaryDiversity.ShadowStepGram

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k m : ℕ} {f : ℕ → Vec α k} {v : Vec α k}

noncomputable def point (k : ℕ) (i : α) : Vec α k := ({i} : Finset α).containsVec k

theorem contains_count (S : Finset α) (hs : #S ≤ k) :
    ∑ A : Rank α k, S.containsVec k A = ((Fintype.card α-#S).choose (k-#S) : ℝ) := by
  have eq : #{A : Rank α k | S ⊆ A.val} = (Fintype.card α-#S).choose (k-#S) := by
    rw [← card_univ (α := α),← card_filter_powersetCard_subset _ _ _ (subset_univ _) hs]
    apply card_bij (fun A _ => A.val)
    · intro A h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,A.property⟩,(mem_filter.mp h).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    intro A h
    obtain ⟨ha,g⟩ := mem_filter.mp h
    exact ⟨⟨A,(mem_powersetCard.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩
  simp_rw [containsVec_apply]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq]

theorem choose_one (hk : 1 ≤ k) (hm : k ≤ m) :
    ((m-1).choose (k-1) : ℝ) = (k:ℝ)/m * m.choose k := by
  have h := Nat.add_one_mul_choose_eq (m-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.sub_add_cancel hk] at h
  have hs : (m:ℝ)*((m-1).choose (k-1)) = (m.choose k:ℝ)*k := by exact_mod_cast h
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  field_simp
  linarith

theorem point_sum (hm : Fintype.card α = m) (hk : 1 ≤ k) (hn : k ≤ m) (i : α) :
    ∑ A : Rank α k, point k i A = (k:ℝ)/m*m.choose k := by
  unfold point
  rw [contains_count _ (by simpa),hm,card_singleton,choose_one hk hn]

theorem point_gram (hm : Fintype.card α = m) (hk : 2 ≤ k) (hn : k ≤ m) (i j : α) :
    point k i ⬝ᵥ point k j =
      (if i = j then (k:ℝ)/m else (k:ℝ)/m*(k-1)/(m-1))*m.choose k := by
  change ∑ A : Rank α k, (({i} : Finset α).containsVec k * ({j} : Finset α).containsVec k) A = _
  rw [containsVec_mul,singleton_union,contains_count _ (card_le_two.trans hk),hm]
  split
  · next e => subst j; simp [choose_one (by omega : 1 ≤ k) hn]
  · next e =>
      rw [card_pair e,show m-2 = m-1-1 by omega,
        show k-2 = k-1-1 by omega,choose_one (by omega) (by omega),choose_one (by omega) hn]
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
      ring

omit [Fintype α] in
theorem point_mem (k : ℕ) (i : α) : point k i ∈ space α k 1 :=
  Submodule.subset_span ⟨⟨{i},card_singleton _⟩,rfl⟩

theorem point_component {b : ℝ} {h : α → ℝ} (hm : Fintype.card α = m)
    (hk : 2 ≤ k) (hn : k ≤ m)
    (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hv : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1))
    (i : α) :
    f 1 ⬝ᵥ point k i = (k:ℝ)/m*(1-(k:ℝ)/m)*h i*m.choose k := by
  have he : v ⬝ᵥ point k i = f 0 ⬝ᵥ point k i + f 1 ⬝ᵥ point k i := by
    rw [← hs,sum_dotProduct]
    calc
      _ = ∑ j ∈ range 2, f j ⬝ᵥ point k i := by
        symm
        apply sum_subset (range_mono (by omega))
        intro j hj h'
        rw [mem_range] at hj h'
        exact (hf j (by omega)).2 _ (by omega : 1 < j) _ (point_mem k i)
      _ = _ := by simp [sum_range_succ]
  have cp : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have he' : (1 : Vec α k) ⬝ᵥ point k i = (k:ℝ)/m*m.choose k := by
    simp [dotProduct,point_sum hm (by omega : 1 ≤ k) hn]
  rw [hh,choose_one (by omega) hn,zero_level hf hs (by omega),hv,hm,
    mul_div_cancel_right₀ _ cp.ne',smul_dotProduct,smul_eq_mul,he'] at he
  linarith only [he]

theorem first_level {b : ℝ} {h : α → ℝ} (hm : Fintype.card α = m)
    (hk : 2 ≤ k) (hn : k ≤ m)
    (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hv : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1))
    (hh0 : ∑ i, h i = 0) :
    f 1 = (1-1/(m:ℝ)) • ∑ i, h i • point k i := by
  let z := ∑ i, h i • point k i
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 < (m:ℝ) := by linarith
  have hp' : 0 < (m:ℝ)-1 := by linarith
  have hz (i : α) :
      z ⬝ᵥ point k i = (k:ℝ)/m*(1-((k:ℝ)-1)/(m-1))*h i*m.choose k := by
    unfold z
    rw [sum_dotProduct]
    let C := (k:ℝ)/m*(k-1)/(m-1)
    calc
      _ = ∑ j, (h j*(C*m.choose k) + if j = i then h j*(((k:ℝ)/m-C)*m.choose k) else 0) := by
        apply sum_congr rfl
        intro j _
        rw [smul_dotProduct,smul_eq_mul,point_gram hm hk hn]
        split <;> unfold C <;> ring
      _ = _ := by
        rw [sum_add_distrib,← sum_mul,hh0]
        simp only [zero_mul,zero_add,sum_ite_eq',mem_univ,ite_true]
        unfold C
        ring
  let d := f 1 - (1-1/(m:ℝ)) • z
  have hd (i : α) : d ⬝ᵥ point k i = 0 := by
    unfold d
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,hz,point_component hm hk hn hf hs hv hh]
    field_simp
    ring
  have inSpace : d ∈ space α k 1 := by
    exact (space α k 1).sub_mem (hf 1 (by omega)).1
      ((space α k 1).smul_mem _ ((space α k 1).sum_mem fun i _ =>
        (space α k 1).smul_mem _ (point_mem k i)))
  have orth (y : Vec α k) (hy : y ∈ space α k 1) : d ⬝ᵥ y = 0 := by
    unfold space at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T,rfl⟩ := hy
      obtain ⟨i,e⟩ := card_eq_one.mp T.property
      change d ⬝ᵥ T.val.containsVec k = 0
      rw [e]
      exact hd i
    | zero => simp
    | add x y _ _ a b => rw [dotProduct_add,a,b,add_zero]
    | smul c x _ a => rw [dotProduct_smul,a,smul_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (orth d inSpace))

theorem weight_one {b : ℝ} {h : α → ℝ} (hm : Fintype.card α = m)
    (hk : 2 ≤ k) (hn : k ≤ m)
    (hf : ∀ i ≤ k, Level i (f i)) (hs : ∑ i ∈ range (k+1), f i = v)
    (hv : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1))
    (hh0 : ∑ i, h i = 0) :
    weight f 1 = (1-1/(m:ℝ))*((k:ℝ)/m)*(1-(k:ℝ)/m)*∑ i, (h i)^2 := by
  have cp : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold weight
  rw [hm,div_eq_iff cp.ne']
  calc
    _ = f 1 ⬝ᵥ ((1-1/(m:ℝ)) • ∑ i, h i • point k i) := by rw [first_level hm hk hn hf hs hv hh hh0]
    _ = _ := by
      rw [dotProduct_smul,dotProduct_sum,smul_eq_mul,mul_sum,mul_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [dotProduct_smul,smul_eq_mul,point_component hm hk hn hf hs hv hh]
      ring

theorem point_gram_avg (hm : Fintype.card α = m) (hk : 2 ≤ k) (hn : k ≤ m) (i j : α) :
    ShadowStep.pair univ (fun _ => 1/(m.choose k:ℝ)) (point k i) (point k j) =
      if i = j then (k:ℝ)/m else (k:ℝ)/m*((m:ℝ)*((k:ℝ)/m)-1)/(m-1) := by
  have cp : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold ShadowStep.pair
  rw [← mul_sum,← dotProduct,point_gram hm hk hn,mul_div_cancel₀ _ mp.ne']
  field_simp

end FranklWang.Slice
