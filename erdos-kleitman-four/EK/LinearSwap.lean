module

public import EK.LinearPair

@[expose] public section


/-! The conditioning formulas adapt the upstream uniform Swap module to a residual ground set of size 3k. -/
open Finset EMC
noncomputable section
namespace EK.Linear
variable {α : Type*} [LinearOrder α] [Fintype α] {k : ℕ} {i j : α}

theorem swap_card (hn : Fintype.card α = 4*k+1) (hij : i < j)
    {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j})) :
    ((univ \ {i,j}) \ A).card = 3*k := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  rw [card_sdiff_of_subset hs, hc, card_sdiff_of_subset (subset_univ _),
    card_univ, hn, card_pair hij.ne]
  omega

theorem swap_sdiff (hij : i < j)
    {A : Finset α} (hA : A ∈ layer (k-1) (univ \ {i,j})) :
    univ \ insert i A = insert j ((univ \ {i,j}) \ A) ∧
    univ \ insert j A = insert i ((univ \ {i,j}) \ A) := by
  have hs := (mem_powersetCard.mp hA).1
  simp only [subset_iff, mem_sdiff, mem_univ, mem_insert, mem_singleton] at hs
  constructor <;> ext x <;> simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton] <;> grind

omit [Fintype α] in
/-- Split the pair by the position of the distinguished point. The first two terms
coincide by row symmetry. The last term is the case where neither row uses it. -/
theorem swap_pair_insert (hk : 1 ≤ k) (s : Finset α) (x : α) (hx : x ∉ s)
    (hs : s.card = 3*k) (w : Finset α → ℝ) :
    (avg (layer k (insert x s)) fun B =>
      avg (layer k (insert x s \ B)) fun C => w B * w C) =
    2 * ((k:ℝ)/(3*k+1)) * (avg (layer (k-1) s) fun B =>
      w (insert x B) * avg (layer k (s \ B)) w) +
    (((k:ℝ)+1) / (3*(k:ℝ)+1)) * (avg (layer k s) fun B => w B * avg (layer k (s \ B)) w) := by
  have h₁ :
      (avg (layer (k-1) s) fun B =>
        avg (layer k (insert x s \ insert x B)) fun C => w (insert x B) * w C) =
      (avg (layer (k-1) s) fun B => w (insert x B) * avg (layer k (s \ B)) w) := by
    simp_rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, avg_mul_left]
  have h₂ :
      (avg (layer k s) fun B =>
        avg (layer k (insert x s \ B)) fun C => w B * w C) =
      (avg (layer k s) fun B =>
        ((k:ℝ)/(2*k+1)) * (avg (layer (k-1) (s \ B)) fun C => w (insert x C) * w B) +
        (1-(k:ℝ)/(2*k+1)) * (w B * avg (layer k (s \ B)) w)) := by
    refine avg_congr fun B hB => ?_
    obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
    have hxb : x ∉ B := fun h => hx (hb h)
    have he : insert x s \ B = insert x (s \ B) := by
      ext z
      simp only [mem_sdiff, mem_insert]
      grind
    have hcard : (s \ B).card = 2*k := by rw [card_sdiff_of_subset hb]; omega
    rw [he, avg_insert _ _ (by simp [hx]) k hk, hcard, avg_mul_left (layer k _)]
    rw [avg_mul_left, avg_mul_right, mul_comm (w B)]
    push_cast
    rfl
  rw [avg_insert s x hx k hk, hs, h₁, h₂, avg_add, avg_mul_left, avg_mul_left,
    avg_disj_comm s k (k-1) (fun B C => w (insert x C) * w B)]
  simp_rw [avg_mul_left]
  push_cast
  field_simp
  ring

end EK.Linear
