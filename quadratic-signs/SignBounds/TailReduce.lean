module
public import SignBounds.TailCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ}

theorem sum_support {A : Finset (Cube n)} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hA : A = univ.filter (fun x => 0 < f x)) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ x ∈ A, g (f x) = ∑ x, g (f x) := by
  apply sum_subset (subset_univ A)
  intro x _ hx
  simp [hA] at hx
  rw [le_antisymm hx (hf x),hg]

theorem normalized {A : Finset (Cube n)} {f : Cube n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hA : A = univ.filter (fun x => 0 < f x))
    {p m d : ℝ} (hp : p = A.card / (Fintype.card (Cube n):ℝ))
    (hm : m = avg f) (hf2 : avg (fun x => f x^2) = 1)
    (hpl : 1/8 ≤ p) (hd : d ≤ 3/20) (hm2 : m^2 = (1-d)*p) :
    let F := fun x => f x*p/m
    (∀ x ∈ A, 0 ≤ F x) ∧ ∑ x ∈ A, F x = A.card ∧ (1-d)*(∑ x ∈ A, F x^2) = A.card := by
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := by
    have h0 : 0 ≤ m := hm.symm ▸ (show 0 ≤ avg f from
      div_nonneg (sum_nonneg fun x _ => hf x) (by positivity))
    have h1 := mul_pos (show 0 < 1-d by linarith) hp0
    nlinarith
  have hN : (0:ℝ) < Fintype.card (Cube n) := by positivity
  have hcard := (eq_div_iff hN.ne').mp hp
  have hm' := (eq_div_iff hN.ne').mp hm
  have hf2' := (div_eq_iff hN.ne').mp hf2
  refine ⟨fun x _ => div_nonneg (mul_nonneg (hf x) hp0.le) hm0.le,?_,?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_support hf hA (fun y => y) rfl, ← hm', ← hcard]
    field_simp
  · simp only [mul_pow, div_eq_mul_inv, ← sum_mul]
    rw [sum_support hf hA (fun y => y^2) (by norm_num),hf2', ← hcard]
    field_simp
    linarith only [hm2]

theorem normalized_excess {A : Finset (Cube n)} {f : Cube n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (anti x) = f x)
    (hA : A = univ.filter (fun x => 0 < f x))
    {p : ℝ} (hp : p = A.card / (Fintype.card (Cube n):ℝ))
    (ha : 0 < A.card) (e : Fin 4 ↪ Fin n) (u v : Cube 3) (huv : u ≠ v) :
    ∑ x ∈ A, max (K A (headSet e) x-1) 0 ≤ A.card*(4*(1-
      occup (model e f u)/(8*p)-occup (model e f v)/(8*p))) := by
  refine le_of_le_of_eq (cell_excess e A u v huv) ?_
  rw [occ_model hf he hA,occ_model hf he hA,hp,
    show (Fintype.card (Cube 3):ℝ) = 8 by norm_num [Cube]]
  field_simp

theorem closed_reduce : Reduction n := by
  intro f A p m d hn hf he hA hp hm hf2 hpl hpu hd hd' hm2 hpar hcond
  have ha : 0 < A.card := by
    by_contra! h
    have h0 : A.card = 0 := by omega
    rw [h0,Nat.cast_zero,zero_div] at hp
    linarith
  have hocc : occup f = p := by
    rw [hp]
    simp [occup,avg,nz_eq hf hA]
  obtain ⟨H,hH,hmax⟩ := top_set (row f) (show 4 ≤ n by omega)
  obtain ⟨j,hj,hj'⟩ := exists_max_image Hᶜ (row f) (card_pos.mp (by
    rw [card_compl,hH,Fintype.card_fin]; omega))
  have hj0 := mem_compl.mp hj
  let s := ∑ i ∈ Hᶜ, row f i
  let t := row f j
  have hs : 0 ≤ s := sum_nonneg (fun i _ => mass2_nonneg (diff i f))
  have ht : 0 ≤ t := mass2_nonneg (diff j f)
  obtain ⟨hst,hy,hY,hw⟩ := hcond H j hH hj0 (hmax j hj0)
    (fun i hi => hj' i (mem_compl.mpr hi))
  obtain ⟨a,ha'⟩ := enumerate (k := 3) hH
  obtain ⟨b,hb'⟩ := enumerate (k := 4) (show (insert j H).card = 5 by
    rw [card_insert_of_notMem hj0,hH])
  have hsa : ∑ i ∈ (headSet a)ᶜ, row f i = s := by rw [ha']
  have hsb : ∑ i ∈ (headSet b)ᶜ, row f i = s-t := by
    rw [hb',compl_insert,sum_erase_eq_sub hj]
  obtain ⟨C,hC⟩ := make_cells a (by norm_num [Cube]) f hf he hocc hm.symm hf2 hsa
  obtain ⟨E,hE⟩ := make_cells b (by norm_num [Cube]) f hf he hocc hm.symm hf2 hsb
  apply exclude_cells C E (by norm_num [Cube]) (by norm_num [Cube]) hpl hpu hd hd' hm2 hs ht hst
  · unfold Cells.first
    rw [hC]
    conv_rhs => rw [hp]
    exact count_four hf he hA hpar a C.i
  · unfold Cells.first Cells.next
    rw [hE]
    conv_rhs => rw [hp]
    exact count_five hf he hA hpar b E.i E.j E.distinct
  · have hc := normalized_excess hf he hA hp ha a C.i C.j C.distinct
    rw [ha'] at hc
    obtain ⟨h0,h1,h2⟩ := normalized hf hA hp hm hf2 hpl hd' hm2
    unfold Cells.first Cells.next
    rw [hC]
    exact variance A _ (K A H) _ ha hs ht hd (by linarith) h0 h1 h2
      (fun x _ => K_bounds A H hH x) hc hy hY hw

end QuadraticSigns.Tail
