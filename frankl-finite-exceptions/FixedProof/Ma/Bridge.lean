module

public import FixedProof.Ma.Main

@[expose] public section

/-!
Ma, arXiv:2612.29659, Theorem 1.2, from the complemented form back to `k`-sets.
The case `k = t`, where all admissible families have at most one member, is separate.
-/
open Finset

namespace FranklLarge

/-- `F` consists of `k`-sets, and any `r` members of `F`, repetition allowed, have at least `t` common points. -/
def Admissible (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ F, X.card = k) ∧
  ∀ X : Fin r → Finset (Fin n), (∀ j, X j ∈ F) →
    t ≤ (univ.filter fun x => ∀ j, x ∈ X j).card

/-- The Frankl family on `M`: all `k`-subsets of `[n]` that miss at most `i` points of `M`. -/
def frankl {n : ℕ} (k i : ℕ) (M : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = k ∧ (M \ X).card ≤ i

/-- The first `m` points of `[n]`. -/
def initial (n m : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < m

/-- The largest size of a Frankl family of an index `i` with `t + r i ≤ n`. -/
def best (r t k n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun i => t + r * i ≤ n).sup fun i => (frankl k i (initial n (t + r * i))).card

/-- `F` is a Frankl family of an index `i` that attains the maximum `best r t k n`. -/
def IsBestFrankl (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (i : ℕ) (M : Finset (Fin n)), M.card = t + r * i ∧ F = frankl k i M ∧ F.card = best r t k n

end FranklLarge

namespace Ma
open FranklLarge
variable {n k r t i j : ℕ}

theorem mem_frankl {M X : PointSet n} : X ∈ frankl k i M ↔ X.card = k ∧ (M \ X).card ≤ i := by simp [frankl]

theorem compl_model {M X : PointSet n} (hk : k ≤ n) : Xᶜ ∈ modl (n - k) i M ↔ X ∈ frankl k i M := by
  have h1 := card_le_univ X
  rw [Fintype.card_fin] at h1
  rw [mem_modl, mem_frankl, card_compl, Fintype.card_fin, show Xᶜ ∩ M = M \ X by ext z; simp [and_comm]]
  exact and_congr_left fun _ => by omega

theorem frankl_ms (hk : k ≤ n) (M : PointSet n) : (frankl k i M).card = ms n (n - k) M.card i := by
  rw [← card_modl]
  refine card_bij' (fun X _ => Xᶜ) (fun X _ => Xᶜ) (fun X hX => (compl_model hk).mpr hX) (fun S hS => ?_) (fun X _ => compl_compl X) fun X _ => compl_compl X
  rw [← compl_model hk, compl_compl]; exact hS

theorem frankl_bs (hk : k ≤ n) (h : t + r * i ≤ n) : (frankl k i (initial n (t + r * i))).card = bs r t n (n - k) i := by
  rw [frankl_ms hk, bs]; congr 1; exact card_seg h

theorem best_bmax (hk : k ≤ n) : best r t k n = bmax r t n (n - k) n :=
  sup_congr rfl fun _ hi => frankl_bs hk (mem_filter.mp hi).2

theorem frankl_adm {M : PointSet n} (hM : M.card = t + r * i) : Admissible r t k (frankl k i M) := by
  refine ⟨fun X hX => (mem_frankl.mp hX).1, fun X hX => ?_⟩
  have h1 : M ⊆ (univ.filter fun x => ∀ j, x ∈ X j) ∪ univ.biUnion fun j => M \ X j := fun z hz => by
    by_cases h : ∀ j, z ∈ X j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_sdiff.mpr ⟨hz, hj⟩⟩)
  have h2 : (univ.biUnion fun j => M \ X j).card ≤ r * i := by
    refine card_biUnion_le.trans ((sum_le_sum fun j _ => (mem_frankl.mp (hX j)).2).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  omega

theorem attained (ht : t ≤ n) : ∃ i, t + r * i ≤ n ∧ best r t k n = (frankl k i (initial n (t + r * i))).card := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup ((range (n + 1)).filter fun i => t + r * i ≤ n)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simpa using ht⟩⟩ fun i => (frankl k i (initial n (t + r * i))).card
  exact ⟨i, (mem_filter.mp hi).2, h⟩

theorem frankl_le_best (hr : 1 ≤ r) (h : t + r * i ≤ n) : (frankl k i (initial n (t + r * i))).card ≤ best r t k n := by
  have : i ≤ r * i := Nat.le_mul_of_pos_left _ hr
  exact le_sup (f := fun i => (frankl k i (initial n (t + r * i))).card) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

theorem k_le (hr : 3 ≤ r) (hk : r * k ≤ (r - 1) * n) : k ≤ n :=
  Nat.le_of_mul_le_mul_left (hk.trans (Nat.mul_le_mul_right n (Nat.sub_le r 1))) (by omega)

theorem to_par (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t < k) (hk : r * k ≤ (r - 1) * n) (h2k : 2 * k ≤ n + t + r - 3) :
    Par r t n (n - k) := by
  have hkn := k_le hr hk
  refine ⟨hr, ht, by omega, ?_, by omega⟩
  have h1 : (r - 1) * n + n = r * n := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [Nat.mul_sub]; omega

/-- `k = t`: at most one member -/
theorem one_member (hr : 1 ≤ r) (hr2 : 2 ≤ r) {F : Family n} (hF : Admissible r t t F) : F.card ≤ 1 := by
  refine card_le_one.mpr fun A hA B hB => ?_
  have h1 := hF.2 (fun j => if j.val = 0 then A else B) fun j => by split_ifs <;> assumption
  have h2 : (univ.filter fun x => ∀ j : Fin r, x ∈ if j.val = 0 then A else B) ⊆ A ∩ B := fun x hx => by
    have hx := (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨by simpa using hx ⟨0, hr⟩, by simpa using hx ⟨1, hr2⟩⟩
  have h3 := h1.trans (card_le_card h2)
  have a := eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) (by rw [hF.1 A hA]; exact h3)
  have b := eq_of_subset_of_card_le (inter_subset_right : A ∩ B ⊆ B) (by rw [hF.1 B hB]; exact h3)
  exact a.symm.trans b

theorem best_one (hr : 3 ≤ r) (ht : t ≤ n) : best r t t n = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, h1, h2⟩ := attained (r := r) (k := t) ht
    rw [h2]; exact one_member (by omega) (by omega) (frankl_adm (card_seg h1))
  · refine le_trans (card_pos.mpr ⟨seg n t, mem_frankl.mpr ⟨card_seg ht, ?_⟩⟩) (frankl_le_best (i := 0) (by omega) (by simpa using ht))
    have : initial n (t + r * 0) = seg n t := rfl
    rw [this, sdiff_self]; exact Nat.zero_le _

/-- **Ma, Theorem 1.2** -/
theorem theorem_12 (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n) (h2k : 2 * k ≤ n + t + r - 3) :
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  have hkn := k_le hr hk
  refine ⟨?_, fun F hF => ?_⟩
  · obtain ⟨i, h1, h2⟩ := attained (r := r) (k := k) (htk.trans hkn)
    exact ⟨_, frankl_adm (card_seg h1), h2.symm⟩
  rcases htk.eq_or_lt with rfl | htk
  · have h1 := best_one hr hkn
    refine ⟨h1 ▸ one_member (by omega) (by omega) hF, fun he => ?_, fun ⟨_, _, _, _, h⟩ => h⟩
    obtain ⟨X, rfl⟩ := card_eq_one.mp (he.trans h1)
    have hX := hF.1 X (mem_singleton_self _)
    refine ⟨0, X, by rw [hX]; simp, ?_, he⟩
    ext Y
    rw [mem_singleton, mem_frankl, Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset]
    refine ⟨fun h => ⟨h ▸ hX, h ▸ Subset.rfl⟩, fun h => (eq_of_subset_of_card_le h.2 (by omega)).symm⟩
  · have P := to_par hr ht htk hk h2k
    have hsn : seg n n = univ := by ext x; simp
    have hD : Adm r t n (F.image compl) := by
      refine ⟨fun A _ => by rw [hsn]; exact subset_univ _, fun X hX => ?_⟩
      have h1 : ∀ i, (X i)ᶜ ∈ F := fun i => by
        obtain ⟨Y, hY, h⟩ := mem_image.mp (hX i)
        rwa [← h, compl_compl]
      have h2 := hF.2 (fun i => (X i)ᶜ) h1
      have h3 : univ.biUnion X = (univ.filter fun x => ∀ j, x ∈ (X j)ᶜ)ᶜ := by ext z; simp
      rw [h3, card_compl, Fintype.card_fin]; omega
    have hl : lift (n - k) n (F.image compl) = F.image compl := by
      ext S
      rw [mem_lift, hsn, inter_univ]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp h
      rw [card_compl, Fintype.card_fin, hF.1 Y hY]
    have hc : (F.image compl).card = F.card := card_image_of_injective _ compl_injective
    obtain ⟨h1, h2⟩ := P.holds n (by omega) le_rfl _ hD
    rw [← card_lift le_rfl hD.1, hl, hc, ← best_bmax hkn] at h1 h2
    refine ⟨h1, fun he => ?_, fun ⟨_, _, _, _, h⟩ => h⟩
    obtain ⟨i, M, -, h3, h4⟩ := h2 he
    refine ⟨i, M, h3, ?_, he⟩
    ext X
    rw [← compl_model hkn, ← h4]
    exact ⟨fun h => mem_image_of_mem _ h, fun h => by
      obtain ⟨Y, hY, h5⟩ := mem_image.mp h; rwa [← compl_injective h5]⟩

/-- **Ma, Theorem 1.2**, two optimal indices -/
theorem indices_12 (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n) (h2k : 2 * k ≤ n + t + r - 3)
    (hi : t + r * i ≤ n) (hj : t + r * j ≤ n) (hij : i < j)
    (hi' : (frankl k i (initial n (t + r * i))).card = best r t k n)
    (hj' : (frankl k j (initial n (t + r * j))).card = best r t k n) : j = i + 1 := by
  have hkn := k_le hr hk
  rcases htk.eq_or_lt with rfl | htk
  · exfalso
    rw [best_one hr hkn] at hj'
    obtain ⟨X, hX⟩ := card_pos.mp (show 0 < (frankl t j (initial n (t + r * j))).card by omega)
    obtain ⟨h1, h2⟩ := mem_frankl.mp hX
    have h3 := le_card_sdiff X (initial n (t + r * j))
    have h4 : (initial n (t + r * j)).card = t + r * j := card_seg hj
    have h5 : 3 * j ≤ r * j := Nat.mul_le_mul_right _ hr
    omega
  · rw [frankl_bs hkn hi, best_bmax hkn] at hi'
    rw [frankl_bs hkn hj, best_bmax hkn] at hj'
    exact (to_par hr ht htk hk h2k).consecutive le_rfl hj hij hi' hj'

/-- one term of (1.1) -/
theorem frankl_sum (hk : k ≤ n) (h : t + r * i ≤ n) : (frankl k i (initial n (t + r * i))).card = ∑ j ∈ range (i + 1),
    (t + r * i).choose j * if t + r * i ≤ k + j then (n - t - r * i).choose (k + j - t - r * i) else 0 := by
  rw [frankl_bs hk h, bs, ms]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [wt, show n - t - r * i = n - (t + r * i) by omega, show k + j - t - r * i = k + j - (t + r * i) by omega]
  split_ifs with h1 h2 h2
  · rw [← Nat.choose_symm (show n - k - j ≤ n - (t + r * i) by omega)]; congr 1; omega
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  · rfl

/-- **Ma, (1.1)** -/
theorem formula_12 (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n) :
    best r t k n = (range ((k - t) / (r - 1) + 1)).sup fun i => ∑ j ∈ range (i + 1),
      (t + r * i).choose j * if t + r * i ≤ k + j then (n - t - r * i).choose (k + j - t - r * i) else 0 := by
  have hkn := k_le hr hk
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hk ⊢
  refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.sup_le fun i hi => ?_)
  · have hin := (mem_filter.mp hi).2
    rw [frankl_sum hkn hin]
    by_cases h1 : i ≤ (k - t) / q
    · exact le_sup (f := fun i => ∑ j ∈ range (i + 1), (t + (q + 1) * i).choose j *
        if t + (q + 1) * i ≤ k + j then (n - t - (q + 1) * i).choose (k + j - t - (q + 1) * i) else 0) (mem_range.mpr (by omega))
    · refine le_trans (le_of_eq (sum_eq_zero fun j hj => ?_)) (Nat.zero_le _)
      have h2 := (Nat.div_lt_iff_lt_mul (show 0 < q by omega)).mp (not_le.mp h1)
      have h3 := mem_range.mp hj
      have h4 : (q + 1) * i = i * q + i := by ring
      rw [ite_eq_right (by omega), mul_zero]
  · have h1 : i ≤ (k - t) / q := by have := mem_range.mp hi; omega
    have h2 := (Nat.le_div_iff_mul_le (show 0 < q by omega)).mp h1
    have h4 : (q + 1) * i = i * q + i := by ring
    have h5 : k + i ≤ n := by
      refine Nat.le_of_mul_le_mul_left (?_ : q * (k + i) ≤ q * n) (by omega)
      have h6 : q * (k + i) = q * k + i * q := by ring
      have h7 : (q + 1) * k = q * k + k := by ring
      omega
    have h6 : t + (q + 1) * i ≤ n := by omega
    rw [← frankl_sum hkn h6]
    exact frankl_le_best (by omega) h6

end Ma
