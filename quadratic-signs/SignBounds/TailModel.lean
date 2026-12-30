module
public import SignBounds.TailCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n k : ℕ} (e : Fin (k+1) ↪ Fin n)

def headSet : Finset (Fin n) := univ.map e
def model (f : Cube n → ℝ) (c : Cube k) (x : Cube n) := f (put e (rep c) x)
def row (f : Cube n → ℝ) (i : Fin n) := avg (fun x => diff i f x ^ 2)

theorem avg_sum {ι : Type} (s : Finset ι) (g : ι → Cube n → ℝ) :
    (∑ i ∈ s, avg (g i)) = avg (fun x => ∑ i ∈ s, g i x) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem model_avg (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) :
    ∑ c, avg (model e f c) = Fintype.card (Cube k)*avg f := by
  unfold model
  simp_rw [cell_avg e f hf, ← mul_sum]
  rw [avg_sum]
  simp [mark,ite_mul]

theorem flip_put (z : Cube (k+1)) (x : Cube n) (i : Fin n) :
    put e z (flip i x) = if i ∈ headSet e then put e z x else flip i (put e z x) := by
  funext j
  by_cases hj : ∃ l, e l = j
  · obtain ⟨l,rfl⟩ := hj
    by_cases hi : i ∈ headSet e
    · simp [hi,put_head]
    · have hne : e l ≠ i := fun h => hi (mem_map.mpr ⟨l,mem_univ _,h⟩)
      simp [hi,flip,put_head,hne]
  · have hj' : j ∉ headSet e := by simpa [headSet] using hj
    by_cases hi : i ∈ headSet e
    · have hne : j ≠ i := by rintro rfl; contradiction
      rw [put_tail _ _ _ hj, ite_eq_left_iff.mpr (by intro h; contradiction), put_tail _ _ _ hj]
      simp [flip,hne]
    · simp only [hi,ite_false,flip,put_tail _ _ _ hj]

theorem model_row (f : Cube n → ℝ) (c : Cube k) (i : Fin n) :
    row (model e f c) i = if i ∈ headSet e then 0 else
      avg (model e (fun x => diff i f x^2) c) := by
  by_cases hi : i ∈ headSet e
  · simp [row,diff,model,flip_put,hi,avg_const]
  · simp [row,diff,model,flip_put,hi]; rfl

theorem model_energy (f : Cube n → ℝ) (hf : ∀ x, f (anti x) = f x) :
    ∑ c, energy (model e f c) = Fintype.card (Cube k)*(∑ i ∈ (headSet e)ᶜ, row f i) := by
  have he (i) (x) : diff i f (anti x)^2 = diff i f x^2 := by
    have he' : flip i (anti x) = anti (flip i x) := by
      funext j
      by_cases h : j = i <;> simp [anti,flip,h]
    simp [diff,he',hf]
  change ∑ c, ∑ i, row (model e f c) i = _
  rw [sum_comm]
  simp_rw [model_row,sum_ite_irrel,sum_const_zero,
    model_avg e (fun x => diff _ f x^2) (he _)]
  rw [mul_sum]
  rw [show (headSet e)ᶜ = univ.filter (fun i => i ∉ headSet e) by ext; simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ headSet e <;> simp [hi,row]

theorem choose_two {ι : Type} [Fintype ι] (f : ι → ℝ) (h : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧ f j ≤ f i ∧ ∀ k, k ≠ i → f k ≤ f j := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset ι) f
    (card_pos.mp (by rw [card_univ]; omega))
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ.erase i) f
    (card_pos.mp (by rw [card_erase_of_mem (mem_univ i),card_univ]; omega))
  exact ⟨i,j,Ne.symm (mem_erase.mp hj).1,hi _ (mem_univ _),
    fun k hk => hmax _ (mem_erase.mpr ⟨hk,mem_univ _⟩)⟩

theorem make_cells (hk : 2 ≤ Fintype.card (Cube k)) (f : Cube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (anti x) = f x)
    {p m s : ℝ} (hp : occup f = p) (hm : avg f = m)
    (hw : mass2 f = 1) (hs : ∑ i ∈ (headSet e)ᶜ, row f i = s) :
    ∃ C : Cells (Cube k) n p m s, C.g = model e f := by
  obtain ⟨i,j,hij,hTop,hRest⟩ := choose_two (fun k => occup (model e f k)) hk
  refine ⟨⟨model e f,i,j,hij,fun _ _ => hf _,hTop,hRest,?_,?_,?_,?_⟩,rfl⟩
  · rw [← hp]
    exact model_avg e (fun x => nz (f x)) (by intro x; rw [he])
  · rw [← hm]
    exact model_avg e f he
  · have h := model_avg e (fun x => f x^2) (by intro x; rw [he])
    unfold mass2 at hw
    rw [hw,mul_one] at h
    exact h
  · rw [model_energy e f he,hs]

end QuadraticSigns.Tail
