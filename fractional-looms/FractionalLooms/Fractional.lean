module
public import FractionalLooms.Tiles

@[expose] public section
namespace Loom
open Finset

-- Each cell occurs once or twice across the fifteen sampled edges.
private theorem sample {F : Family Cell} (e : Fin 15 → Finset Cell)
    (he : ∀ n, e n ∈ F)
    (hc : ∀ x, (univ.filter fun n => x ∈ e n).card ∈ ({1,2} : Finset ℕ)) :
    Support F ∧ Lower F (15/2) := by
  simp only [mem_insert, mem_singleton] at hc
  constructor
  · intro x
    have hx := hc x
    obtain ⟨n, hn⟩ := card_pos.mp (show 0 < (univ.filter fun n => x ∈ e n).card by omega)
    exact ⟨_, he n, (mem_filter.mp hn).2⟩
  intro w hw cover
  have h : (15 : ℝ) ≤ ∑ x, 2 * w x := by
    calc
      _ = ∑ _ : Fin 15, (1 : ℝ) := by simp
      _ ≤ ∑ n, ∑ x ∈ e n, w x := sum_le_sum fun n _ => cover _ (he n)
      _ = ∑ n, ∑ x, if x ∈ e n then w x else 0 := by simp
      _ = ∑ x, ∑ n, if x ∈ e n then w x else 0 := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hw x)
        rcases hc x with hx | hx <;> norm_num [hx]
  rw [← mul_sum] at h
  linarith

-- Rotate three matchings, one for each group of five links.
private def trio (n : Fin 15) : Finset T :=
  let p := n.val % 5
  let k := n.val / 5
  let q := 5*k
  {⟨q+(p+1)%5, by omega⟩, ⟨q+(p+ (if k=2 then 2 else 3))%5, by omega⟩, ⟨15+p+5*(k%2), by omega⟩}

private theorem trio_ok : ∀ n, (∀ p, ∃ i ∈ trio n, p ∈ pts i) ∧ (∑ i ∈ trio n, size i) = 8 := by decide +kernel

private theorem packedA : Support A ∧ Lower A (15/2) := by
  refine sample (fun n => fill (trio n)) (fun n =>
    ⟨_, (trio_ok n).1, (trio_ok n).2, rfl⟩) ?_
  intro x
  simp only [mem_fill]
  exact (show ∀ i : T, (univ.filter fun n => i ∈ trio n).card ∈ ({1,2} : Finset ℕ)
    by decide +kernel) x.1

-- At each point use three synchronized choices, repeating the first private cell.
private def center (n : Fin 15) : P := ⟨n.val % 5, by omega⟩
private def pickCell (n : Fin 15) (i : T) : Cell :=
  ⟨i, ⟨n.val / 5 % size i, Nat.mod_lt _ (by unfold size; split <;> decide)⟩⟩

private theorem packedB : Support B ∧ Lower B (15/2) := by
  refine sample (fun n => (star (center n)).image (pickCell n)) ?_ ?_
  · intro n
    refine ⟨center n, ?_, ?_⟩
    · rw [image_image, show Sigma.fst ∘ pickCell n = id from rfl, image_id]
    · exact (card_image_of_injective _ (Function.LeftInverse.injective
        (g := Sigma.fst) (fun _ => rfl))).trans (card_star _)
  rintro ⟨i,a⟩
  have H : ∀ i : T, ∀ b : Fin 3, b.val < size i →
      (univ.filter fun n => center n ∈ pts i ∧ n.val / 5 % size i = b.val).card ∈
        ({1,2} : Finset ℕ) := by decide +kernel
  have ha : a.val < 3 := by
    have := a.isLt
    unfold size at this
    split at this <;> omega
  have eq (n : Fin 15) : (⟨i,a⟩ : Cell) ∈ (star (center n)).image (pickCell n) ↔
      center n ∈ pts i ∧ n.val / 5 % size i = a.val := by
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      have hij : j = i := congrArg Sigma.fst h
      subst j
      exact ⟨(mem_filter.mp hj).2, congrArg (fun x : Cell => x.2.val) h⟩
    · rintro ⟨h,k⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩, congrArg (Sigma.mk i) (Fin.ext k)⟩
  simp only [eq]
  exact H i ⟨a.val,ha⟩ a.isLt

theorem supportA : Support A := packedA.1
theorem supportB : Support B := packedB.1
theorem lowerA : Lower A (15/2) := packedA.2
theorem lowerB : Lower B (15/2) := packedB.2

private theorem countFilled (s : Finset T) :
    ((fill s).filter fun x => x.1.val < 15).card =
    (s.filter fun i => i.val < 15).card * 3 := by
  have h : ((fill s).filter fun x => x.1.val < 15) = fill (s.filter fun i => i.val < 15) := by
    ext
    simp
  rw [h, card_fill]
  calc
    _ = ∑ _i ∈ s.filter (fun i => i.val < 15), 3 :=
      sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2
    _ = _ := by simp

theorem common : ∃ w : Cell → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 15/2 ∧ Exact (A ∪ B) w := by
  let w : Cell → ℝ := fun x => if x.1.val < 15 then 1/6 else 0
  have mass (e : Finset Cell) :
      (∑ x ∈ e, w x) = ((e.filter fun x => x.1.val < 15).card : ℝ) * (1/6) := by
    unfold w
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine ⟨w, fun x => ?_, ?_, ?_⟩
  · unfold w
    split <;> norm_num
  · have h : (univ : Finset Cell) = fill univ := by ext; simp
    have hn : (univ.filter fun i : T => i.val < 15).card = 15 := by decide +kernel
    rw [mass, h, countFilled, hn]
    norm_num
  intro e he
  have h : (e.filter fun x => x.1.val < 15).card = 6 := by
    rcases he with ⟨s,hs,hc,rfl⟩ | ⟨p,hp,hc⟩
    · rw [countFilled, link_count hs hc]
    · have inj : Set.InjOn (Sigma.fst : Cell → T) (e : Set Cell) := card_image_iff.mp (by rw [hp, hc, card_star])
      have hn : ∀ p, ((star p).filter fun i => i.val < 15).card = 6 := by decide +kernel
      have hh := hn p
      rw [← hp, filter_image, card_image_iff.mpr (inj.mono (filter_subset _ _))] at hh
      exact hh
  rw [mass, h]
  norm_num
end Loom
