module

public import Mathlib.Data.Fin.Rev
public import Joined.One31.PartFin
public import Joined.Window.Defs

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

theorem card_slice_through {n k : ℕ} (hk : 0 < k) (y : Fin n) :
    ((slice n k).filter (fun X => y ∈ X)).card = (n-1).choose (k-1) := by
  classical
  have he : ((slice n k).filter (fun X => y ∈ X)).card =
      ((univ.erase y).powersetCard (k-1)).card := by
    refine card_nbij' (fun X => X.erase y) (fun X => insert y X) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨hxs, hy⟩ := mem_filter.mp hX
      refine mem_powersetCard.mpr ⟨?_, by
        rw [card_erase_of_mem hy, (mem_powersetCard.mp hxs).2]⟩
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
    · intro X hX
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
      have hy : y ∉ X := fun hy => (mem_erase.mp (hsub hy)).1 rfl
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_insert_of_notMem hy, hcard]; omega⟩, mem_insert_self _ _⟩
    · intro X hX
      exact insert_erase ((mem_filter.mp hX).2)
    · intro X hX
      have hy : y ∉ X := fun hy => (mem_erase.mp ((mem_powersetCard.mp hX).1 hy)).1 rfl
      exact erase_insert hy
  rw [he, card_powersetCard, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]

private theorem missing_density_eq {n k : ℕ} (hk : k ≤ n) (D : Family n)
    (hD : D ⊆ slice n k) :
    density (slice n k) (· ∉ D) = 1 - (D.card : ℝ) / n.choose k := by
  classical
  have hh := card_filter_add_card_filter_not (s := slice n k) (p := fun X => X ∈ D)
  rw [filter_mem_eq_inter, inter_eq_right.mpr hD] at hh
  have hcard : (slice n k).card = n.choose k := by simp [slice, card_powersetCard]
  have hpos : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [density, hcard, show ((slice n k).filter (· ∉ D)).card = n.choose k - D.card by omega,
    Nat.cast_sub (by omega)]
  field_simp

private theorem link_density_eq {n k : ℕ} (hk : 0 < k) (D : Family n)
    (hD : D ⊆ slice n k) (y : Fin n) :
    density ((slice n k).filter (fun X => y ∈ X)) (· ∈ D) =
      ((D.filter fun X => y ∈ X).card : ℝ) / (n-1).choose (k-1) := by
  classical
  have he : ((slice n k).filter (fun X => y ∈ X)).filter (· ∈ D) =
      D.filter (fun X => y ∈ X) := by
    ext X
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hD h.1,h.2⟩,h.1⟩⟩
  rw [density, he, card_slice_through hk]

/-- The nondegenerate one-part case of §2.16, using the partition theorem
of first45 in the opposite label order. -/
private theorem repair_partition_one_part_nonzero {h k : ℕ} (hh : 2 ≤ h) (hk : 0 < k)
    (a₀ : ℝ) (D : Family (h*k)) (hD : D ⊆ slice (h*k) k)
    (hshift : ∀ X ∈ D, ∀ x ∈ X, ∀ y ∉ X, x < y → insert y (X.erase x) ∈ D)
    (hb : density (slice (h*k) k) (· ∉ D) ≤ min 0.0577 (a₀/6))
    (hlinks : ∀ y : Fin (h*k), a₀ ≤ density ((slice (h*k) k).filter (fun X => y ∈ X)) (· ∈ D)) :
    ∃ X : Fin h → Row (h*k), (∀ i, X i ∈ D) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ univ.biUnion X = univ := by
  classical
  let N := h*k
  let e : Equiv.Perm (Fin N) := Fin.revPerm
  let r := e.finsetCongr
  let R := D.map r.toEmbedding
  have hkN : k ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hN : 0 < N := by omega
  have hc (X : Row N) (hx : X ∈ R) : X.card = k := by
    obtain ⟨Y, hY, rfl⟩ := mem_map.mp hx
    change (Y.map e.toEmbedding).card = k
    rw [card_map, (mem_powersetCard.mp (hD hY)).2]
  have hmem (X : Row N) : r X ∈ R ↔ X ∈ D := by
    change r X ∈ D.map r.toEmbedding ↔ X ∈ D
    simp
  have hr (X : Row N) : r (r X) = X := by
    have he : e.trans e = Equiv.refl _ := by apply Equiv.ext; exact Fin.rev_rev
    have h₁ : r.trans r = Equiv.refl _ := by
      simp only [r, Equiv.finsetCongr_trans, he, Equiv.finsetCongr_refl]
    exact congrArg (fun f : Equiv.Perm (Row N) => f X) h₁
  have hmap (x : Fin N) (X : Row N) : x ∈ r X ↔ e x ∈ X := by
    change x ∈ X.map e.toEmbedding ↔ e x ∈ X
    rw [mem_map_equiv]
    rfl
  have hleft (X : Row N) (hX : X ∈ R) (y : Fin N) (hy : y ∈ X)
      (x : Fin N) (hxy : x < y) (hx : x ∉ X) : insert x (X.erase y) ∈ R := by
    have hB : r X ∈ D := (hmem _).mp (by rw [hr]; exact hX)
    have hey : e y ∈ r X := (hmap _ _).mpr (by simpa [e, Fin.revPerm] using hy)
    have hex : e x ∉ r X := fun h => hx (by simpa [e, Fin.revPerm] using (hmap _ _).mp h)
    have hexy : e y < e x := Fin.rev_lt_rev.mpr hxy
    have hC := hshift _ hB _ hey _ hex hexy
    have hh : r (insert x (X.erase y)) = insert (e x) ((r X).erase (e y)) := by
      change (insert x (X.erase y)).map e.toEmbedding = _
      rw [map_insert, map_erase]
      rfl
    have hrr : r (r (insert x (X.erase y))) ∈ R :=
      (hmem _).mpr (by rw [hh]; exact hC)
    simpa only [hr] using hrr
  have hmissing : 1 - (R.card : ℝ) / N.choose k = density (slice N k) (· ∉ D) := by
    rw [missing_density_eq hkN D hD]
    simp [R]
  have hH : 1 - (R.card : ℝ) / N.choose k ≤ 0.0577 + 0.23/((h:ℝ)-1) := by
    rw [hmissing]
    refine (hb.trans (min_le_left _ _)).trans ?_
    have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hn : 0 ≤ 0.23 / ((h : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  let z : Fin N := ⟨N-1, by omega⟩
  have hz (x : Fin N) : x.val + 1 = N ↔ x = z := by
    constructor
    · intro h
      exact Fin.ext (by dsimp [z]; omega)
    · rintro rfl
      dsimp [z]
      omega
  have hcard : (R.filter fun A => ∃ x ∈ A, x.val + 1 = N).card =
      (D.filter fun A => e z ∈ A).card := by
    change ((D.map r.toEmbedding).filter _).card = _
    rw [filter_map, card_map]
    congr 1
    ext X
    simp [hz, hmap]
  have hK : 6 * (1 - (R.card : ℝ) / N.choose k) ≤
      ((R.filter fun A => ∃ x ∈ A, x.val + 1 = N).card : ℝ) / (N-1).choose (k-1) := by
    rw [hmissing, hcard, ← link_density_eq hk D hD]
    have hl := hlinks (e z)
    have hb' := hb.trans (min_le_right _ _)
    linarith
  obtain ⟨X, hX, hdis, hunion⟩ := One31.partition_fin (N := N) rfl hh hk R hc hleft hH hK
  refine ⟨fun i => r (X i), fun i => (hmem _).mp (by rw [hr]; exact hX i), ?_, ?_⟩
  · intro i j hij
    exact (disjoint_map e.toEmbedding).mpr (hdis i j hij)
  · ext x
    simp only [mem_univ, iff_true, mem_biUnion, true_and]
    have hx : e x ∈ univ.biUnion X := by rw [hunion]; exact mem_univ _
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact ⟨i, (hmap _ _).mpr hi⟩

/-- The one-part assertion of §2.16, with the empty rank and one-row
partitions included. -/
theorem repair_partition_one_part {h k : ℕ} (hh : 0 < h)
    (a₀ : ℝ) (D : Family (h*k)) (hD : D ⊆ slice (h*k) k)
    (hshift : ∀ X ∈ D, ∀ x ∈ X, ∀ y ∉ X, x < y → insert y (X.erase x) ∈ D)
    (hb : density (slice (h*k) k) (· ∉ D) ≤ min 0.0577 (a₀/6))
    (hlinks : ∀ y : Fin (h*k), a₀ ≤ density ((slice (h*k) k).filter (fun X => y ∈ X)) (· ∈ D)) :
    ∃ X : Fin h → Row (h*k), (∀ i, X i ∈ D) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ univ.biUnion X = univ := by
  classical
  have hne : D.Nonempty := by
    by_contra! he
    have hkN : k ≤ h*k := Nat.le_mul_of_pos_left k hh
    have hb' := hb.trans (min_le_left _ _)
    rw [missing_density_eq hkN D hD, he] at hb'
    norm_num at hb'
  by_cases hk : k = 0
  · obtain ⟨X, hX⟩ := hne
    have hzero : X = ∅ := card_eq_zero.mp ((mem_powersetCard.mp (hD hX)).2.trans hk)
    have hU : (univ : Row (h*k)) = ∅ := card_eq_zero.mp (by simp [hk])
    exact ⟨fun _ => X, fun _ => hX, fun _ _ _ => by simp [hzero], by rw [hzero, hU]; ext y; simp⟩
  · by_cases h₁ : h = 1
    · obtain ⟨X, hX⟩ := hne
      have hU : X = univ := eq_univ_of_card _ (by
        rw [(mem_powersetCard.mp (hD hX)).2, Fintype.card_fin, h₁, one_mul])
      refine ⟨fun _ => X, fun _ => hX, fun i j hij => ?_, ?_⟩
      · have : Subsingleton (Fin h) := by rw [h₁]; infer_instance
        exact (hij (this.elim i j)).elim
      · ext y
        simp only [mem_univ, iff_true, mem_biUnion, true_and]
        exact ⟨⟨0,hh⟩, hU.symm ▸ mem_univ y⟩
    · exact repair_partition_one_part_nonzero (by omega) (by omega) a₀ D hD hshift hb hlinks

end WindowCompare
