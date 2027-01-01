module
public import ExtentGap.Basic

noncomputable section
public section
open Classical Finset
namespace ExtentGap
namespace Sparse

variable {ι : Type} [Fintype ι] {k j m r : ℕ}

theorem fiber_cost (g : Bits k → Bits j)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (S : Finset (ι → Bits k)) (Y : ι → Bits j) :
    (S.filter fun X => g ∘ X = Y).card ≤ 2^((k-j)*Fintype.card ι) := by
  let A := fun i => univ.filter fun x => g x = Y i
  have h : (S.filter fun X => g ∘ X = Y) ⊆ Fintype.piFinset A := by
    intro X hX
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hX).2 i⟩
  apply (card_le_card h).trans
  rw [Fintype.card_piFinset]
  apply (prod_le_prod (fun i _ => hf (Y i))).trans
  rw [prod_const,card_univ,pow_mul]

theorem proj_cost (g : Bits k → Bits j)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (hr : 0 < r) (hm : m ≤ r^2) (S : Finset (ι → Bits k))
    (hS : ∀ X ∈ S, qr (g ∘ X) ≤ m/100) :
    S.card ≤ 2^((k-j)*Fintype.card ι + (Fintype.card ι + 4*r*Fintype.card ι + j*(m/100))) := by
  rw [pow_add]
  apply by_image S (fun X => g ∘ X) _ (fun Y _ => fiber_cost g hf S Y)
  apply low_image _ _ hr ((Nat.div_le_self m 100).trans hm)
  intro Y hY
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  exact hS X hX

theorem rest_cost (ht : Fintype.card ι = 2*m) (hr : 0 < r) (hm : m ≤ r^2)
    (S : Finset (ι → Bits k)) (hS : ∀ X ∈ S, balanced X) (R : Finset ι)
    (hR : ∀ X ∈ S, ∀ Y ∈ S, ∀ i ∈ R, X i = Y i) :
    S.card ≤ 2^(k*(m-R.card/2)+4*(m-R.card/2)+8*r*(m-R.card/2)+k) := by
  let V := fun X : ι → Bits k => fun i : (Rᶜ : Finset ι) => X i
  have he : Set.InjOn V S := by
    intro X hX Y hY h
    funext i
    by_cases hi : i ∈ R
    · exact hR X hX Y hY i hi
    · exact congrFun h ⟨i,mem_compl.mpr hi⟩
  rw [← card_image_of_injOn he]
  apply same_bound _ _ _ hr ((Nat.sub_le _ _).trans hm)
  · intro U hU W hW
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hW
    funext f
    have hc (Z : ι → Bits k) (hZ : Z ∈ S) :
        (∏ i ∈ R, phase (f.1 (X i))) * character (V Z) f = 1 := by
      have e : (∏ i ∈ R, phase (f.1 (X i))) = ∏ i ∈ R, phase (f.1 (Z i)) :=
        prod_congr rfl fun i hi => by rw [hR X hX Z hZ i hi]
      rw [e]
      have h := prod_mul_prod_compl R (fun i => phase (f.1 (Z i)))
      rw [prod_subtype Rᶜ (p := fun i => i ∈ Rᶜ) (fun _ => Iff.rfl)] at h
      exact h.trans (hS Z hZ f)
    apply mul_left_cancel₀ _ ((hc X hX).trans (hc Y hY).symm)
    apply prod_ne_zero_iff.mpr
    intro i _
    cases f.1 (X i) <;> norm_num [phase,sign]
  · rw [Fintype.card_coe,card_compl,ht]
    omega

theorem exponent {n : ℕ} (hr : 0 < r) (hm' : k ≤ m) (hk : 10^20*r ≤ k)
    (hj : 3*k ≤ 4*j) (hj' : j ≤ k) (hn : m ≤ 4*n) (hn' : n ≤ 2*m) :
    (k*(m-n/2)+4*(m-n/2)+8*r*(m-n/2)+k) +
      ((k-j)*n + (n + 4*r*n + j*(m/100))) ≤ k*m-2*m := by
  have h₁ := Nat.mul_le_mul_left k (show 2*(m-n/2)+n ≤ 2*m+1 by omega)
  have h₂ := Nat.mul_le_mul_right n (show 4*(k-j) ≤ k by omega)
  have h₃ := Nat.mul_le_mul_left k hn
  have h₄ := Nat.mul_le_mul_left k (show 100*(m/100) ≤ m by omega)
  have h₅ := Nat.mul_le_mul_right (m/100) hj'
  have h₆ := Nat.mul_le_mul_right m (show 1000*r ≤ k by omega)
  have h₇ := Nat.mul_le_mul_right m (show 1 ≤ r by omega)
  have h₈ := Nat.mul_le_mul_left r hn'
  have h₉ := Nat.mul_le_mul_left r (Nat.sub_le m (n/2))
  apply Nat.le_sub_of_add_le
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hm',hn',Nat.sub_le m (n/2)]

end Sparse

theorem sparse_bound {ι : Type} [Fintype ι] {k j m r : ℕ}
    (g : Bits k → Bits j) (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^(k-j))
    (ht : Fintype.card ι = 2*m) (hr : 0 < r) (hm : m ≤ r^2) (hm' : k ≤ m)
    (hk : 10^20*r ≤ k) (hj : 3*k ≤ 4*j) (hj' : j ≤ k) :
    (univ.filter (fun X : ι → Bits k => balanced X ∧ SparseRows m (g ∘ X))).card ≤ 2^(k*m) := by
  let T := univ.filter fun R : Finset ι => m ≤ 4*R.card
  let A := fun R : Finset ι => univ.filter fun X : ι → Bits k =>
    balanced X ∧ 100 * dim ((squares (g ∘ X)).map (project R)) ≤ m
  have ha (R : Finset ι) (hR : R ∈ T) : (A R).card ≤ 2^(k*m-2*m) := by
    let F := fun X : ι → Bits k => fun i : R => X i
    have hL : ∀ X ∈ (A R).image F, qr (g ∘ X) ≤ m/100 := by
      intro X hX
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
      apply (qr_rows (g ∘ Y) R).trans
      have h := (mem_filter.mp hY).2.2
      omega
    have hF (Y) (_ : Y ∈ (A R).image F) : ((A R).filter fun X => F X = Y).card ≤
        2^(k*(m-R.card/2)+4*(m-R.card/2)+8*r*(m-R.card/2)+k) := by
      apply Sparse.rest_cost ht hr hm _ _ R
      · intro X hX Z hZ i hi
        exact congrFun ((mem_filter.mp hX).2.trans (mem_filter.mp hZ).2.symm) ⟨i,hi⟩
      · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1
    apply (by_image (A R) F (Sparse.proj_cost g hf hr hm _ hL) hF).trans
    rw [Fintype.card_coe, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact Sparse.exponent hr hm' hk hj hj' (mem_filter.mp hR).2 ((card_le_univ R).trans_eq ht)
  have hsub : (univ.filter (fun X : ι → Bits k => balanced X ∧ SparseRows m (g ∘ X))) ⊆
      T.biUnion A := by
    intro X hX
    obtain ⟨hb,R,hR,hq⟩ := (mem_filter.mp hX).2
    exact mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩,mem_filter.mpr ⟨mem_univ _,hb,hq⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum ha).trans
  rw [sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (card_le_univ T)).trans
  rw [Fintype.card_finset,ht,← pow_add,Nat.add_sub_of_le (Nat.mul_le_mul_right m (by omega : 2 ≤ k))]

end ExtentGap
