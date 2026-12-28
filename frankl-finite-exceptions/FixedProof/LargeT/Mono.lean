module

public import FixedProof.LargeT.Near
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

open Finset
namespace LargeT
variable {n d m j : ℕ}

/-- closed under moving a label from below `m` to `m` or above -/
def Out (n m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ x ∈ A, x < m → ∀ y, m ≤ y → y < n → y ∉ A → insert y (A.erase x) ∈ F

theorem out_count (hm : m ≤ n) (hj : j + 1 ≤ d) (_hd : d - (j + 1) ≤ n - m) {F : Finset (Finset ℕ)} (hF : Out n m F) :
    ((layer n d m (j+1)).filter fun A => A ∈ F).card * ((j + 1) * (n - m - (d - (j + 1)))) ≤
      ((layer n d m j).filter fun A => A ∈ F).card * ((m - j) * (d - j)) := by
  classical
  refine card_mul_le_card_mul (fun A A' : Finset ℕ => ∃ x ∈ A, x < m ∧ ∃ y ∉ A, m ≤ y ∧ y < n ∧ A' = insert y (A.erase x)) ?_ ?_
  · intro A hA
    obtain ⟨hA, hAF⟩ := mem_filter.mp hA
    obtain ⟨h1, h2⟩ := mem_layer.mp hA
    obtain ⟨hs, hc⟩ := mem_Cn.mp h1
    have h3 := sz_add hm A
    rw [sz_top h1, h2] at h3
    have e1 : (A ∩ range m).card = j + 1 := h2
    have e2 : (Ico m n \ (A ∩ Ico m n)).card = n - m - (d - (j + 1)) := by
      rw [card_sdiff_of_subset inter_subset_right, Nat.card_Ico]; omega
    rw [← e2, ← e1, ← card_product]
    refine card_le_card_of_injOn (fun p => insert p.2 (A.erase p.1)) (fun p hp => ?_) fun p hp p' hp' he => ?_
    · obtain ⟨g1, g2⟩ := mem_product.mp hp
      obtain ⟨g1, g3⟩ := mem_inter.mp g1
      obtain ⟨g4, g5⟩ := mem_sdiff.mp g2
      have g3 := mem_range.mp g3
      have g6 := mem_Ico.mp g4
      have g7 : p.2 ∉ A := fun h => g5 (mem_inter.mpr ⟨h, g4⟩)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_layer.mpr ⟨mem_Cn.mpr ⟨?_, ?_⟩, ?_⟩, hF A hAF _ g1 g3 _ g6.1 g6.2 g7⟩,
        p.1, g1, g3, p.2, g7, g6.1, g6.2, rfl⟩
      · exact insert_subset (mem_range.mpr g6.2) ((erase_subset _ _).trans hs)
      · rw [card_insert_of_notMem (fun h => g7 (mem_of_mem_erase h)), card_erase_of_mem g1, hc]
        have : 0 < A.card := card_pos.mpr ⟨_, g1⟩
        omega
      · unfold sz
        rw [insert_inter_of_notMem (by simp [g6.1]), erase_inter, card_erase_of_mem (mem_inter.mpr ⟨g1, mem_range.mpr g3⟩), e1]
        rfl
    · obtain ⟨g1, g2⟩ := mem_product.mp hp
      obtain ⟨g1', g2'⟩ := mem_product.mp hp'
      obtain ⟨g1, g3⟩ := mem_inter.mp g1
      obtain ⟨g1', g3'⟩ := mem_inter.mp g1'
      obtain ⟨g4, g5⟩ := mem_sdiff.mp g2
      obtain ⟨g4', g5'⟩ := mem_sdiff.mp g2'
      have g7 : p.2 ∉ A := fun h => g5 (mem_inter.mpr ⟨h, g4⟩)
      have g7' : p'.2 ∉ A := fun h => g5' (mem_inter.mpr ⟨h, g4'⟩)
      dsimp only at he
      have k2 : p.2 = p'.2 := by
        have : p.2 ∈ insert p'.2 (A.erase p'.1) := he ▸ mem_insert_self _ _
        rcases mem_insert.mp this with h | h
        · exact h
        · exact absurd (mem_of_mem_erase h) g7
      have k1 : p.1 = p'.1 := by
        by_contra hne
        have h4 : p.1 ∈ insert p'.2 (A.erase p'.1) := mem_insert_of_mem (mem_erase.mpr ⟨hne, g1⟩)
        rw [← he] at h4
        rcases mem_insert.mp h4 with h | h
        · exact g7 (h ▸ g1)
        · exact (mem_erase.mp h).1 rfl
      exact Prod.ext k1 k2
  · intro A' hA'
    obtain ⟨hA', _⟩ := mem_filter.mp hA'
    obtain ⟨h1, h2⟩ := mem_layer.mp hA'
    have h3 := sz_add hm A'
    rw [sz_top h1, h2] at h3
    have e1 : (range m \ (A' ∩ range m)).card = m - j := by
      rw [card_sdiff_of_subset inter_subset_right, card_range]; congr 1
    have e2 : (A' ∩ Ico m n).card = d - j := by omega
    rw [← e1, ← e2, ← card_product]
    refine le_trans (card_le_card fun A hA => ?_) (card_image_le (f := fun p : ℕ × ℕ => insert p.1 (A'.erase p.2)))
    obtain ⟨-, x, hx, hxm, y, hy, hym, hyn, rfl⟩ := mem_filter.mp hA
    refine mem_image.mpr ⟨(x, y), mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr hxm, fun h => ?_⟩,
      mem_inter.mpr ⟨mem_insert_self _ _, mem_Ico.mpr ⟨hym, hyn⟩⟩⟩, ?_⟩
    · rcases mem_insert.mp (mem_inter.mp h).1 with h | h
      · dsimp only at h; omega
      · exact (mem_erase.mp h).1 rfl
    · dsimp only
      rw [erase_insert (fun h => hy (mem_of_mem_erase h)), insert_erase hx]

/-- shares decrease -/
theorem share_mono (hm : m ≤ n) (hj : j + 1 ≤ d) (hjm : j ≤ m) (hd : d - (j + 1) < n - m) {F : Finset (Finset ℕ)}
    (hF : Out n m F) (hL : (0:ℝ) < (layer n d m j).card) :
    (((layer n d m (j+1)).filter fun A => A ∈ F).card : ℝ) * (layer n d m j).card ≤
      ((layer n d m j).filter fun A => A ∈ F).card * (layer n d m (j+1)).card := by
  have h1 := out_count hm hj hd.le hF
  have h1 : (((layer n d m (j+1)).filter fun A => A ∈ F).card : ℝ) * ((j + 1) * (n - m - d + j + 1)) ≤
      ((layer n d m j).filter fun A => A ∈ F).card * ((m - j) * (d - j)) := by
    have e1 : ((n - m - (d - (j+1)) : ℕ) : ℝ) = n - m - d + j + 1 := by
      rw [Nat.cast_sub hd.le, Nat.cast_sub hm, Nat.cast_sub hj]; push_cast; ring
    have e2 : ((m - j : ℕ) : ℝ) = m - j := Nat.cast_sub hjm
    have e3 : ((d - j : ℕ) : ℝ) = d - j := Nat.cast_sub (by omega)
    rw [← e1, ← e2, ← e3]; exact_mod_cast h1
  have h2 := layer_rec hm hj hjm hd.le
  have hp : (0:ℝ) < (j + 1) * (n - m - d + j + 1) := by
    have : ((d - (j+1) : ℕ) : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_sub hj, Nat.cast_sub hm] at this; push_cast at this
    exact mul_pos (by positivity) (by linarith)
  refine le_of_mul_le_mul_right ?_ hp
  calc _ = (((layer n d m (j+1)).filter fun A => A ∈ F).card * ((j + 1) * ((n:ℝ) - m - d + j + 1))) * (layer n d m j).card := by ring
    _ ≤ (((layer n d m j).filter fun A => A ∈ F).card * (((m:ℝ) - j) * (d - j))) * (layer n d m j).card :=
        mul_le_mul_of_nonneg_right h1 hL.le
    _ = ((layer n d m j).filter fun A => A ∈ F).card * ((layer n d m j).card * (((m:ℝ) - j) * (d - j))) := by ring
    _ = _ := by rw [← h2]; ring

end LargeT
