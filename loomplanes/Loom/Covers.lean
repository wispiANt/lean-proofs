module
public import Loom.Defs
public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}

theorem cover_cost [Fintype V] {H : Family V} {b : ℝ} (h : Lower H b)
    (s : Finset V) (hit : ∀ e ∈ H, (e ∩ s).Nonempty) : b ≤ s.card := by
  have h' := h (fun v => if v ∈ s then 1 else 0)
    (by intro v; split <;> norm_num) (by
      intro e he
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨x,hx⟩ := hit e he
      exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr (mem_inter.mp hx)⟩)
  simpa [← sum_filter] using h'

theorem large_of_lower [Fintype V] {H : Family V} {b : ℝ} (h : Lower H b)
    (hb : (r : ℝ)-1 < b) (s : Finset V) (hs : s.card < r) :
    ∃ e ∈ H, Disjoint e s := by
  by_contra! hn
  have hc := cover_cost h s (fun e he => not_disjoint_iff_nonempty_inter.mp (hn e he))
  have : (s.card : ℝ) + 1 ≤ r := by exact_mod_cast hs
  linarith

theorem rank_one (hm : 2 ≤ m) : IsGreatest (values 1 m) 1 := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have ab : a ≠ b := by simp [a,b]
  constructor
  · refine ⟨1, fun _ => {{0}}, ?_, ?_⟩
    · simp [System]
    · intro i y _ hy
      simpa using hy {0} (by simp)
  · rintro c ⟨n,H,hs,h⟩
    by_cases hc : c ≤ 0
    · linarith
    obtain ⟨f,hf,_⟩ := large_of_lower (r := 1) (h b) (by push_cast; linarith) ∅ (by simp)
    simpa [hs.1 b f hf] using cover_cost (h a) f (fun e he => hs.2 a b ab e he f hf)

theorem load_sum (H : Family V) (w : Finset V → ℝ) (s : Finset V) :
    ∑ v ∈ s, load H w v = ∑ e ∈ H, w e * (s ∩ e).card := by
  unfold load
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2

theorem cover_load {H : Family V} {w : Finset V → ℝ} (hw : ∀ e ∈ H, 0 ≤ w e)
    (s : Finset V) (hit : ∀ e ∈ H, (s ∩ e).Nonempty) :
    ∑ e ∈ H, w e ≤ ∑ v ∈ s, load H w v := by
  rw [load_sum]
  exact sum_le_sum fun e he => le_mul_of_one_le_right (hw e he)
    (by exact_mod_cast card_pos.mpr (hit e he))

theorem load_floor {H : Family V} {w : Finset V → ℝ} (hw : ∀ e ∈ H, 0 ≤ w e)
    (cap : ∀ v, load H w v ≤ 1) {s : Finset V} (hit : ∀ e ∈ H, (s ∩ e).Nonempty)
    (size : s.card = r) {v : V} (hv : v ∈ s) :
    (∑ e ∈ H, w e) - ((r : ℝ)-1) ≤ load H w v := by
  have a := cover_load hw s hit
  rw [← add_sum_erase _ _ hv] at a
  have b := sum_le_sum (s := s.erase v) (fun x _ => cap x)
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hv, size, Nat.cast_sub
    (by have := card_pos.mpr (show s.Nonempty from ⟨v,hv⟩); omega), Nat.cast_one] at b
  linarith
end Loom
