module
public import CrossMany.Bad
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC
open ThreeWise (bin count bin_pos degree)
namespace CrossMany
variable {m k : ℕ} {c : ℝ}

theorem thin_of_shift {X : PointSet m} {i j : Fin m} (hi : i ∈ X) (hij : i < j)
    (hj : j ∉ X) (h : Thin c (insert j (X.erase i))) : Thin c X := by
  intro s hs sm
  specialize h s hs sm
  by_cases u : i ∈ suffix m s
  · have v : j ∈ suffix m s := mem_suffix.mpr (by have := mem_suffix.mp u; omega)
    have e := shift_count hi u v
    rw [Unequal.shift,ite_eq_right hj] at e
    rwa [e] at h
  have sub : X ∩ suffix m s ⊆ insert j (X.erase i) ∩ suffix m s := by
    intro x hx
    obtain ⟨e,f⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,e⟩),f⟩
  exact lt_of_le_of_lt (by exact_mod_cast card_le_card sub) h

theorem full_degree (p : Fin m) (k : ℕ) :
    m * degree (layer k univ) p = (m.choose k)*k := by
  let E : Family m := layer k univ
  have le (i j : Fin m) : degree E i ≤ degree E j := by
    apply Unequal.degree_le
    intro X hx hi
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hk := (mem_powersetCard.mp hx).2
    unfold Unequal.shift
    split
    · exact hk
    next h =>
      rw [card_insert_of_notMem (by simp [h]),card_erase_of_mem hi]
      have := card_pos.mpr (show X.Nonempty from ⟨i,hi⟩)
      omega
  have eq : ∑ i, degree E i = ∑ X ∈ E, X.card := by
    unfold degree
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  rw [sum_congr rfl (fun i _ => le_antisymm (le i p) (le p i)),sum_const,card_fin,
    smul_eq_mul,sum_const_nat (m := k) (fun X hx => (mem_powersetCard.mp hx).2)] at eq
  simpa only [E,layer,card_powersetCard,card_fin] using eq

open scoped Classical in
def safe (c : ℝ) (Y : PointSet m) : ℝ := if Thin c Yᶜ then 1 else 0

theorem ballot (hm : 0 < m) (B : PointSet m) (bk : 0 < Bᶜ.card) {K : ℝ} (hk : 0 < K)
    (he : c = (1+1/K^2)*((Bᶜ.card:ℝ)/m)) :
    (Fintype.card (Pm m):ℝ) / (K^2+1) ≤ ∑ σ : Pm m, safe c (im σ B) := by
  classical
  have imc (σ : Pm m) : (im σ B)ᶜ = im σ Bᶜ := by ext; simp
  let k := Bᶜ.card
  let E : Family m := (layer k univ).filter fun X => ¬ Thin c X
  have u (σ : Pm m) : safe c (im σ B) = 1-hit E (im σ Bᶜ) := by
    simp only [safe,imc,hit,E,mem_filter,layer,mem_powersetCard,subset_univ,card_im,k,
      and_self,true_and]
    split_ifs <;> norm_num
  simp_rw [u]
  rw [miss_sum E (show Bᶜ.card = k from rfl)]
  have b := bin_pos (show k ≤ m from card_finset_fin_le _)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub : E ⊆ layer k univ := filter_subset _ _
  have eq : count E k = E.card := by rw [count,inter_eq_right.mpr sub]
  rw [holeFraction,eq,div_le_div_iff₀ (by positivity) b]
  have z : k ≠ 0 := Nat.ne_of_gt bk
  let p : Fin m := ⟨m-1,by omega⟩
  have hr : Right E := by
    intro X hx i hi j hij hj
    obtain ⟨l,t⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
      fun h => t (thin_of_shift hi hij hj h)⟩
    rw [card_insert_of_notMem (by simp [hj]),card_erase_of_mem hi]
    have := (mem_powersetCard.mp l).2
    omega
  have d := rate_degree hr (p := p) (by intro i; change i.val ≤ m-1; omega)
    (c := c) (fun X hx => (mem_filter.mp hx).2)
  have f : (m:ℝ)*degree E p ≤ bin m k*k := by
    unfold bin
    exact_mod_cast (Nat.mul_le_mul_left m (card_le_card (filter_subset_filter _ sub))).trans_eq
      (full_degree p k)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have kp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero z
  have v := (mul_le_mul_of_nonneg_left d mp.le).trans f
  rw [he] at v
  change (m:ℝ)*(( (1+1/K^2)*(k/m))*E.card) ≤ _ at v
  field_simp at v
  nlinarith
end CrossMany
