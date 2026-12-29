module

public import Myers.Mixed

@[expose] public section

/-! Refine the proof of Myers.mixed to keep the active-term slack
explicit for the directional charge bound. -/
namespace Myers.Payment
open Finset
set_option linter.all false
section mixed
variable {α : Type*} [LinearOrder α] (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [Std.Irrefl red] [IsTrans α blue] [Std.Irrefl blue]


def diff (V : Finset α) (s h : ℕ) (v : α) (i : ℕ) : ℕ :=
  let E := up blue V i
  if v ∈ E then
    G s (ch red s E v + ch blue s E v) (h-i) -
      G s (ch red s V v + ch blue s E v) (h-i)
  else 0

def gain (V : Finset α) (s h : ℕ) (v : α) := ∑ i ∈ range (h+1), diff red blue V s h v i

theorem mixed_gain (s h : ℕ) (V : Finset α)
    (hlt : ∀ x v : α, x < v → red x v ∨ blue x v)
    (hs : ∀ W ⊆ V, ∀ r, ∑ v ∈ W, (R s r - (ch red s W v + ch blue s W v)) ≤ s ^ 2 * w (s + 2) r) :
    ∑ v ∈ V, (Hodd s (ch red s V v) (ch blue (s + 1) V v) h + gain red blue V s h v) ≤ s * (s + 1) * w (2 * s + 3) h := by
  let E := up blue V
  let y : ℕ → α → ℕ := fun i v => if v ∈ E i then ch blue s (E i) v else 0
  have hsplit : ∀ v ∈ V, Hodd s (ch red s V v) (ch blue (s+1) V v) h ≤
      ∑ i ∈ range (h+1), G s (ch red s V v + y i v) (h - i) := fun v hv => by
    refine split s _ _ h (fun i => y i v) ?_
    rw [ch_succ blue (le_max_left (#V) (h+1)) s hv]
    exact sum_le_sum_of_subset (range_mono (le_max_right _ _))
  have hgain : ∀ v ∈ V, Hodd s (ch red s V v) (ch blue (s+1) V v) h +
      gain red blue V s h v ≤
      ∑ i ∈ range (h+1), (G s (ch red s V v + y i v) (h-i) + diff red blue V s h v i) := by
    intro v hv
    rw [sum_add_distrib]
    exact Nat.add_le_add_right (hsplit v hv) _
  refine (sum_le_sum hgain).trans ?_
  rw [sum_comm]
  -- active and inactive terms
  have h1 : ∀ i ∈ range (h+1), ∑ v ∈ V, (G s (ch red s V v + y i v) (h - i) + diff red blue V s h v i) ≤
      s ^ 2 * w (2*s+2) (h - i) + ∑ v ∈ V, if deg blue V v ≤ i then G s (ch red s V v) (h - i) else 0 := by
    intro i _
    rw [← sum_filter_add_sum_filter_not V (fun v => v ∈ E i)]
    refine Nat.add_le_add ?_ (le_of_eq ?_)
    · have hE : {v ∈ V | v ∈ E i} = E i := by ext; simp [E, up]
      rw [hE]
      calc ∑ v ∈ E i, (G s (ch red s V v + y i v) (h - i) + diff red blue V s h v i)
          ≤ ∑ v ∈ E i, G s (ch red s (E i) v + ch blue s (E i) v) (h - i) := sum_le_sum fun v hv => by
            have he : v ∈ up blue V i := hv
            have hi := G_anti s (Nat.add_le_add_right
              (ch_mono red (show E i ⊆ V from filter_subset _ _) s v)
              (ch blue s (E i) v)) (h-i)
            simp only [diff, y, if_pos he, if_pos hv, E] at *
            omega
        _ = P^[s] (fun r => ∑ v ∈ E i, (R s r - (ch red s (E i) v + ch blue s (E i) v))) (h - i) := by
            rw [Pit_sum]; rfl
        _ ≤ P^[s] (fun r => s ^ 2 * w (s+2) r) (h - i) := Pit_mono (hs _ (filter_subset _ _)) s _
        _ = _ := by rw [Pit_smul, Pit_w, show s + (s+2) = 2*s+2 by ring]
    · rw [← sum_filter]
      have hf : {v ∈ V | v ∉ E i} = {v ∈ V | deg blue V v ≤ i} := by
        ext v; simp only [mem_filter, E, up]; constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;> simp_all
      rw [hf]
      refine sum_congr rfl fun v hv => ?_
      have : v ∉ E i := by rw [← hf] at hv; exact (mem_filter.1 hv).2
      simp [y, diff, show v ∉ up blue V i from this, this]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, P_flip, ← w_succ, sum_comm]
  have h2 : ∑ v ∈ V, ∑ i ∈ range (h+1), (if deg blue V v ≤ i then G s (ch red s V v) (h - i) else 0) ≤ s * w (2*s+3) h := by
    rw [show 2*s+3 = s+s+3 by ring]
    refine le_trans (sum_le_sum fun v hv => ?_) (index_up red (deg blue V) V ?_ s s h)
    · rw [← sum_filter, tail_sum, Function.iterate_succ_apply']
      refine D_mono (fun i _ => P_mono (fun r => ?_) i) _
      exact Pit_mono (fun j => by have := bd_ge red s V hv j; omega) s r
    · intro W hW v _
      calc #{x ∈ W | x < v} ≤ #({x ∈ W | blue x v} ∪ {x ∈ W | red x v}) := card_le_card fun x hx => by
            rw [mem_filter] at hx; rw [mem_union, mem_filter, mem_filter]
            exact (hlt x v hx.2).elim (fun h => Or.inr ⟨hx.1, h⟩) (fun h => Or.inl ⟨hx.1, h⟩)
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (card_le_card (filter_subset_filter _ hW)) _
  calc _ ≤ s^2 * w (2*s+3) h + s * w (2*s+3) h := Nat.add_le_add_left h2 _
    _ = _ := by ring
end mixed
end Myers.Payment
