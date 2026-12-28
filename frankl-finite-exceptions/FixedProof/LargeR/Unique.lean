module

public import FixedProof.Ma.Bridge
public import FixedProof.LargeR.Edge

@[expose] public section

/-! Lemma 1, Lemma 2 (Ma, arXiv:2612.29659, Lemma 3.2 (2), through `Ma.undo`) and Proposition 3: uniqueness from the
shifted case. -/
open Finset

namespace FranklLarge

/-- `F` is a Frankl family. -/
def IsFrankl (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (i : ℕ) (M : Finset (Fin n)), M.card = t + r * i ∧ F = frankl k i M

/-- `F` is an r-wise t-intersecting family of `k`-sets of maximum size. -/
def IsLargest (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  Admissible r t k F ∧ ∀ G : Finset (Finset (Fin n)), Admissible r t k G → G.card ≤ F.card

/-- `F` is shifted: a point of a member can be replaced by any smaller point outside it. For the complements of the
members this is a shift to the right. -/
def Shifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ X ∈ F, ∀ x y : Fin n, x < y → y ∈ X → x ∉ X → insert x (X.erase y) ∈ F

/-- One shift: `y` is replaced by `x` in every member where this is possible and leads outside `F`. In the
complements `x` is replaced by `y`. -/
def shiftOne {n : ℕ} (x y : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image fun X => if y ∈ X ∧ x ∉ X ∧ insert x (X.erase y) ∉ F then insert x (X.erase y) else X

end FranklLarge

namespace LargeR
open Ma FranklLarge
variable {r t k n i : ℕ} {F : Family n} {x y : Fin n} {M X : PointSet n}

theorem mem_co {A : PointSet n} : A ∈ F.image compl ↔ Aᶜ ∈ F :=
  ⟨fun h => by obtain ⟨Y, hY, rfl⟩ := mem_image.mp h; rwa [compl_compl], fun h => mem_image.mpr ⟨_, h, compl_compl A⟩⟩

theorem co_co : (F.image compl).image compl = F := by ext A; rw [mem_co, mem_co, compl_compl]

theorem adm_union (hF : Admissible r t k F) : UnionBound (n - t) (fun _ : Fin r => F.image compl) := by
  intro X hX
  have h2 := hF.2 (fun i => (X i)ᶜ) fun i => mem_co.mp (hX i)
  have h3 : univ.biUnion X = (univ.filter fun x => ∀ j, x ∈ (X j)ᶜ)ᶜ := by ext z; simp
  rw [h3, card_compl, Fintype.card_fin]; omega

theorem union_adm (ht : t ≤ n) (hc : ∀ X ∈ F, X.card = k) (hu : UnionBound (n - t) (fun _ : Fin r => F.image compl)) :
    Admissible r t k F := by
  refine ⟨hc, fun X hX => ?_⟩
  have h2 := hu (fun i => (X i)ᶜ) fun i => mem_image_of_mem _ (hX i)
  have h3 : (univ.biUnion fun i => (X i)ᶜ) = (univ.filter fun x => ∀ j, x ∈ X j)ᶜ := by ext z; simp
  have h4 := card_le_univ (univ.filter fun x => ∀ j, x ∈ X j)
  rw [h3, card_compl] at h2
  rw [Fintype.card_fin] at h2 h4; omega

theorem move_co (hxy : x ≠ y) : move x y Xᶜ = (insert x (X.erase y))ᶜ := by
  ext z; simp only [move, mem_insert, mem_erase, mem_compl, not_or, not_and]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hxy.symm, fun h => absurd rfl h⟩
    · exact ⟨h1, fun _ => h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2 h⟩

theorem shift_co (hxy : x ≠ y) : (shiftOne x y F).image compl = shift x y (F.image compl) := by
  unfold shiftOne shift
  rw [image_image, image_image]
  refine image_congr fun X _ => ?_
  have h : Shifts x y (F.image compl) Xᶜ ↔ y ∈ X ∧ x ∉ X ∧ insert x (X.erase y) ∉ F := by
    unfold Shifts
    rw [move_co hxy, mem_co, compl_compl, mem_compl, mem_compl, not_not]; tauto
  simp only [Function.comp_apply, step, h]
  split_ifs
  · exact (move_co hxy).symm
  · rfl

theorem co_frankl (hk : k ≤ n) : (frankl k i M).image compl = modl (n - k) i M := by
  ext A; rw [mem_co, ← compl_model hk, compl_compl]

theorem hyp (hr : 3 ≤ r) (hk : r * k ≤ (r - 1) * n) : k ≤ n ∧ n ≤ r * (n - k) := by
  have hkn := k_le hr hk
  refine ⟨hkn, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel] at hk
  rw [Nat.add_sub_cancel_left]; nlinarith

/-- **Lemma 1** -/
theorem edge_small (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    (hi : 1 ≤ i) (hki : k ≤ t + (r - 1) * i) (hM : M.card = t + r * i) :
    (frankl k i M).card < (frankl k 0 (initial n t)).card := by
  obtain ⟨hkn, hrd⟩ := hyp hr hk
  have h0 := frankl_bs (r := r) (t := t) (i := 0) hkn (by omega)
  rw [show t + r * 0 = t by simp] at h0
  have h0' : bs r t n (n - k) 0 = (n - t).choose (n - k) := by simp [bs, ms, wt]
  rw [h0, h0']
  have hMn := card_le_univ M
  rw [hM, Fintype.card_fin] at hMn
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hki
  have e0 : (q + 1) * i = q * i + i := by ring
  have hX : ∀ X ∈ frankl k i M, (M ∩ X).card + (M \ X).card = t + (q + 1) * i ∧ (M \ X).card ≤ i := fun X hX => by
    refine ⟨?_, (mem_frankl.mp hX).2⟩
    rw [← hM, add_comm]; exact card_sdiff_add_card_inter M X
  rcases hki.lt_or_eq with h | h
  · have : frankl k i M = ∅ := eq_empty_of_forall_notMem fun X h1 => by
      obtain ⟨a, b⟩ := hX X h1
      have := card_le_card (inter_subset_right : M ∩ X ⊆ X)
      rw [(mem_frankl.mp h1).1] at this; omega
    rw [this, card_empty]; exact Nat.choose_pos (by omega)
  · have h1 : frankl k i M ⊆ M.powersetCard k := fun X h1 => by
      obtain ⟨a, b⟩ := hX X h1
      have hc := (mem_frankl.mp h1).1
      have : M ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact mem_powersetCard.mpr ⟨inter_eq_right.mp this, hc⟩
    refine (card_le_card h1).trans_lt ?_
    rw [card_powersetCard, hM]
    obtain ⟨e, he⟩ : ∃ e, n = t + (q + 1) * i + e := ⟨n - (t + (q + 1) * i), by omega⟩
    have hte : t ≤ q * e := by
      rw [show n - k = i + e by omega] at hrd
      have : (q + 1) * (i + e) = (q + 1) * i + q * e + e := by ring
      omega
    obtain ⟨e, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp at hte; omega
      · omega⟩
    rw [show n - t = (q + 1) * i + (e + 1) by omega, show n - k = i + (e + 1) by omega]
    refine lt_of_le_of_lt ?_ (edge_choose (by omega) hi e)
    rw [← Nat.choose_symm (show k ≤ t + (q + 1) * i by omega), show t + (q + 1) * i - k = i by omega]
    exact Nat.choose_le_choose _ (by omega)

/-- **Lemma 2** -/
theorem undo_one (hr : 3 ≤ r) (ht : 1 ≤ t) (hk : r * k ≤ (r - 1) * n) (hki : t + (r - 1) * i < k)
    (hxy : x ≠ y) (hF : Admissible r t k F) (hM : M.card = t + r * i) (h : shiftOne x y F = frankl k i M) :
    ∃ M' : Finset (Fin n), M'.card = t + r * i ∧ F = frankl k i M' := by
  obtain ⟨hkn, hrd⟩ := hyp hr hk
  have e0 : r * i = (r - 1) * i + i := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hid : i + 1 ≤ n - k := by
    by_contra h1
    have := Nat.mul_le_mul_left (r - 1) (show n - k ≤ i by omega)
    have h2 : r * (n - k) = (r - 1) * (n - k) + (n - k) := by
      obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    omega
  obtain ⟨V, -, hV, h2⟩ := undo (r := r) (E := F.image compl) hxy hr ht hM hid (by omega) hrd (adm_union hF) fun S hS => by
    rw [← shift_co hxy, h, co_frankl hkn, mem_modl, and_iff_right hS]
  refine ⟨V, hV.trans hM, ?_⟩
  ext X
  rw [← compl_model hkn, mem_modl]
  have h3 := h2 Xᶜ
  rw [mem_co, compl_compl] at h3
  refine ⟨fun hX => ?_, fun hX => (h3 hX.1).mpr hX.2⟩
  have h4 : Xᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hF.1 X hX]
  exact ⟨h4, (h3 h4).mp hX⟩

theorem shift_largest (ht : t ≤ n) (hxy : x < y) (hF : IsLargest r t k F) : IsLargest r t k (shiftOne x y F) := by
  have hc : (shiftOne x y F).card = F.card := by
    rw [← card_image_of_injective _ compl_injective, shift_co hxy.ne, shift, card_image_of_injOn (step_inj _ _ _),
      card_image_of_injective _ compl_injective]
  refine ⟨union_adm ht (fun X hX => ?_) ?_, fun G hG => hc ▸ hF.2 G hG⟩
  · obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    split_ifs with h
    · rw [card_insert_of_notMem fun h' => h.2.1 (mem_of_mem_erase h'), card_erase_add_one h.1, hF.1.1 Y hY]
    · exact hF.1.1 Y hY
  · rw [shift_co hxy.ne]; exact (adm_union hF.1).shift_all hxy

/-- every largest family is a Frankl family if this holds for the shifted ones, `k > t` -/
theorem largest_frankl (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t < k) (hk : r * k ≤ (r - 1) * n)
    (H : ∀ G : Family n, IsLargest r t k G → Shifted G → IsFrankl r t k G) (hF : IsLargest r t k F) :
    IsFrankl r t k F := by
  classical
  have hkn := k_le hr hk
  by_contra hn
  obtain ⟨G, hG, hmax⟩ := exists_max_image (univ.filter fun F : Family n => IsLargest r t k F ∧ ¬ IsFrankl r t k F)
    (fun F => potential (F.image compl)) ⟨F, mem_filter.mpr ⟨mem_univ _, hF, hn⟩⟩
  obtain ⟨g1, g2⟩ := (mem_filter.mp hG).2
  have hs : ¬ Shifted G := fun h => g2 (H G g1 h)
  unfold Shifted at hs
  push Not at hs
  obtain ⟨X, hX, x, y, hxy, hy, hx, hX'⟩ := hs
  have l1 := shift_largest (htk.le.trans hkn) hxy g1
  have p := potential_shift hxy (G.image compl)
  rw [← shift_co hxy.ne] at p
  have p1 := lt_of_le_of_ne p.1 fun e => hX' (by
    have := p.2 e Xᶜ (mem_image_of_mem _ hX) (mem_compl.mpr hx) (by simpa using hy)
    rwa [move_co hxy.ne, mem_co, compl_compl] at this)
  have f1 : IsFrankl r t k (shiftOne x y G) := by
    by_contra h
    exact absurd p1 (not_lt.mpr (hmax _ (mem_filter.mpr ⟨mem_univ _, l1, h⟩)))
  obtain ⟨i, M, hM, h⟩ := f1
  have hki : t + (r - 1) * i < k := by
    by_contra h1
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at h1; omega
    · have h2 := edge_small hr ht htk.le hk hi (not_lt.mp h1) hM
      have h3 := l1.2 _ (frankl_adm (r := r) (i := 0) (M := initial n t) ((card_seg (htk.le.trans hkn)).trans (by omega)))
      rw [h] at h3; omega
  obtain ⟨M', h1, h2⟩ := undo_one hr ht hk hki hxy.ne g1.1 hM h
  exact g2 ⟨i, M', h1, h2⟩

/-- **Proposition 3** -/
theorem unique (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    (H : ∀ G : Finset (Finset (Fin n)), IsLargest r t k G → Shifted G → IsFrankl r t k G) :
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  classical
  have hkn := k_le hr hk
  rcases htk.eq_or_lt with rfl | htk
  · exact theorem_12 hr ht le_rfl hk (by omega)
  obtain ⟨i, h1, h2⟩ := attained (r := r) (k := k) (htk.le.trans hkn)
  have a0 := frankl_adm (r := r) (k := k) (card_seg h1)
  refine ⟨⟨_, a0, h2.symm⟩, ?_⟩
  -- a Frankl family has at most `best` members
  have hb : ∀ F : Family n, IsFrankl r t k F → F.card ≤ best r t k n := by
    rintro F ⟨j, M, hM, rfl⟩
    have hj : t + r * j ≤ n := by have := card_le_univ M; rwa [hM, Fintype.card_fin] at this
    refine le_trans (le_of_eq ?_) (frankl_le_best (by omega) hj)
    rw [frankl_ms hkn, frankl_ms hkn, hM]; congr 1; exact (card_seg hj).symm
  obtain ⟨L, hL, hmax⟩ := exists_max_image (univ.filter fun F : Family n => Admissible r t k F) card
    ⟨_, mem_filter.mpr ⟨mem_univ _, a0⟩⟩
  have lL : IsLargest r t k L := ⟨(mem_filter.mp hL).2, fun G hG => hmax G (mem_filter.mpr ⟨mem_univ _, hG⟩)⟩
  have hLb := hb L (largest_frankl hr ht htk hk H lL)
  refine fun F hF => ⟨(lL.2 F hF).trans hLb, fun he => ?_, fun ⟨_, _, _, _, h⟩ => h⟩
  obtain ⟨j, M, hM, h⟩ := largest_frankl hr ht htk hk H ⟨hF, fun G hG => he ▸ (lL.2 G hG).trans hLb⟩
  exact ⟨j, M, hM, h, he⟩

/-- Proposition 3 together with Ma's theorem -/
theorem conjecture (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    (H : n + t + r - 3 < 2 * k → ∀ G : Finset (Finset (Fin n)), Admissible r t k G → Shifted G →
      best r t k n ≤ G.card → IsFrankl r t k G) :
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  by_cases h : 2 * k ≤ n + t + r - 3
  · exact theorem_12 hr ht htk hk h
  · refine unique hr ht htk hk fun G hG hs => H (not_le.mp h) G hG.1 hs ?_
    obtain ⟨i, h1, h2⟩ := attained (r := r) (k := k) (htk.trans (k_le hr hk))
    rw [h2]; exact hG.2 _ (frankl_adm (card_seg h1))

end LargeR
