module

public import FixedProof.Ma.Sizes

@[expose] public section

/-! Ma, arXiv:2612.29659, Sections 4 and 5: the last `r` points, the good pivots (Ma's `G_j`), and the exchanges
(5.3), (5.4). -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- Ma's `T'`: the points after `[p]` except the last point `e` of `[m]` -/
def Tp (p : ℕ) (e : Fin n) : PointSet n := univ.filter fun x => p ≤ x.val ∧ x.val < e.val

theorem mem_Tp {e x : Fin n} : x ∈ Tp p e ↔ p ≤ x.val ∧ x.val < e.val := by simp [Tp]

structure Stage (r t m p s : ℕ) (e : Fin n) (D : Family n) : Prop where
  G : Good r t m e D
  hs : 1 ≤ s
  hm : m = t + r * s
  hp : p + r = m
  size : ∀ F ∈ Piv e D, F.card = s
  exch : Exch (m - t) r e D

/-- every set with as many points of `T` as `F` can replace the part of `F` in `T'` -/
def Gd (p : ℕ) (e : Fin n) (D : Family n) (F : PointSet n) : Prop :=
  ∀ Y ⊆ insert e (Tp p e), Y.card = (F ∩ Tp p e).card → (F ∩ seg n p) ∪ Y ∈ D

open Classical in
/-- the union of Ma's `G_j` -/
noncomputable def Gs (p : ℕ) (e : Fin n) (D : Family n) : Family n := (Piv e D).filter (Gd p e D)
open Classical in
/-- Ma's `R` -/
noncomputable def Rs (p : ℕ) (e : Fin n) (D : Family n) : Family n := (Piv e D).filter fun F => ¬ Gd p e D F
/-- the number of points in `T'` -/
def tr (p : ℕ) (e : Fin n) (F : PointSet n) : ℕ := (F ∩ Tp p e).card

theorem mem_Gs {e : Fin n} {D : Family n} {F : PointSet n} : F ∈ Gs p e D ↔ F ∈ Piv e D ∧ Gd p e D F := by simp [Gs]
theorem mem_Rs {e : Fin n} {D : Family n} {F : PointSet n} : F ∈ Rs p e D ↔ F ∈ Piv e D ∧ ¬ Gd p e D F := by simp [Rs]

/-- unsuccessful exchanges, Ma's `ℓ_z(F)` -/
noncomputable def el (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) (F : PointSet n) : ℕ :=
  ((F ∩ seg n p).filter fun x => insert z (F.erase x) ∉ Gs p e D).card
/-- unsuccessful exchanges, Ma's `m_z(W)` -/
noncomputable def mu (p : ℕ) (e : Fin n) (D : Family n) (z : Fin n) (W : PointSet n) : ℕ :=
  ((seg n p \ W).filter fun y => insert y (W.erase z) ∉ Gs p e D).card

namespace Stage
variable {e : Fin n} {D : Family n}

theorem eval (S : Stage r t m p s e D) : e.val + 1 = p + r := by rw [S.hp]; exact S.G.he

theorem p_eq (S : Stage r t m p s e D) : p = t + r * (s - 1) := by
  have h1 := S.hm; have h2 := S.hp
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := S.hs; omega⟩
  rw [Nat.add_sub_cancel]
  have : r * (s' + 1) = r * s' + r := by ring
  omega

theorem s_le (S : Stage r t m p s e D) : s ≤ p := by
  have h1 := S.p_eq; have := S.G.ht; have := S.G.hr
  have := Nat.le_mul_of_pos_left (s - 1) (show 0 < r by omega)
  omega

theorem pn (S : Stage r t m p s e D) : p ≤ n := by have := S.G.mn; have := S.hp; omega
theorem card_P (S : Stage r t m p s e D) : (seg n p).card = p := card_seg S.pn

theorem card_Tp (S : Stage r t m p s e D) : (Tp p e).card = r - 1 := by
  have h1 : Tp p e = seg n (m - 1) \ seg n p := by
    ext x; rw [mem_Tp, mem_sdiff, mem_seg, mem_seg]; have := S.G.he; omega
  have hr := S.G.hr; have h2 := S.hp; have := S.G.mn
  rw [h1, card_sdiff_of_subset (seg_mono (by omega)), card_seg (by omega), S.card_P]; omega

theorem P_lt {x y : Fin n} (hx : x ∈ seg n p) (hy : y ∈ insert e (Tp p e)) (S : Stage r t m p s e D) : x < y := by
  have h1 := mem_seg.mp hx
  refine Fin.lt_def.mpr ?_
  rcases mem_insert.mp hy with rfl | hy
  · have := S.eval; have := S.G.hr; omega
  · have := (mem_Tp.mp hy).1; omega

theorem T_lt (S : Stage r t m p s e D) {y : Fin n} (hy : y ∈ insert e (Tp p e)) : y.val < m := by
  have := S.G.he
  rcases mem_insert.mp hy with rfl | hy
  · omega
  · have := (mem_Tp.mp hy).2; omega

theorem e_nP (S : Stage r t m p s e D) : e ∉ seg n p := fun h => by
  have := mem_seg.mp h; have := S.eval; have := S.G.hr; omega
theorem e_nT : e ∉ Tp p e := fun h => by have := (mem_Tp.mp h).2; omega
theorem PT : Disjoint (seg n p) (Tp p e) := disjoint_left.mpr fun x h1 h2 => by
  have := mem_seg.mp h1; have := (mem_Tp.mp h2).1; omega

/-- a member without `e` lies in `[p] ∪ T'` -/
theorem split_mem (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ D) (he : e ∉ F) {x : Fin n} (hx : x ∈ F) :
    x ∈ seg n p ∨ x ∈ Tp p e := by
  have h1 := S.G.lt_e hF hx fun h => he (h ▸ hx)
  have := Fin.lt_def.mp h1
  rw [mem_seg, mem_Tp]; omega

theorem parts (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ D) (he : e ∉ F) : (F ∩ seg n p) ∪ (F ∩ Tp p e) = F := by
  rw [← inter_union_distrib_left, inter_eq_left]
  intro x hx; exact mem_union.mpr (S.split_mem hF he hx)

theorem card_parts (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ D) (he : e ∉ F) :
    (F ∩ seg n p).card + tr p e F = F.card := by
  rw [tr, ← card_union_of_disjoint (PT.mono inter_subset_right inter_subset_right), S.parts hF he]

theorem piv_card (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ Piv e D) : (F ∩ seg n p).card + tr p e F = s := by
  obtain ⟨h1, h2, -⟩ := mem_Piv.mp hF
  rw [S.card_parts h1 h2, S.size F hF]

theorem gs_piv {F : PointSet n} (hF : F ∈ Gs p e D) : F ∈ Piv e D := (mem_Gs.mp hF).1

theorem in_shift (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ D) {x z : Fin n} (hx : x ∈ F) (hxP : x ∈ seg n p)
    (hz : z ∈ insert e (Tp p e)) (hzF : z ∉ F) : insert z (F.erase x) ∈ D :=
  S.G.right F hF x hx z (P_lt hxP hz S) (S.T_lt hz) hzF

/-- traces after the exchange of `x ∈ [p]` and `z ∈ T'` -/
theorem trace_in {F : PointSet n} {x z : Fin n} (hxP : x ∈ seg n p) (hz : z ∈ Tp p e) (hzF : z ∉ F) :
    insert z (F.erase x) ∩ seg n p = (F ∩ seg n p).erase x ∧ insert z (F.erase x) ∩ Tp p e = insert z (F ∩ Tp p e) ∧
    tr p e (insert z (F.erase x)) = tr p e F + 1 := by
  have h1 : x ∉ Tp p e := disjoint_left.mp PT hxP
  have h2 : insert z (F.erase x) ∩ Tp p e = insert z (F ∩ Tp p e) := by
    rw [insert_inter_of_mem hz, erase_inter, erase_eq_of_notMem fun h => h1 (mem_inter.mp h).2]
  refine ⟨?_, h2, ?_⟩
  · rw [insert_inter_of_notMem fun h => disjoint_left.mp PT h hz, erase_inter]
  · rw [tr, h2, card_insert_of_notMem fun h => hzF (mem_inter.mp h).1, tr]

theorem trace_out {W : PointSet n} {y z : Fin n} (hyP : y ∈ seg n p) (hz : z ∈ Tp p e) (hzW : z ∈ W) :
    tr p e (insert y (W.erase z)) + 1 = tr p e W ∧ z ∉ insert y (W.erase z) := by
  have h1 : y ∉ Tp p e := disjoint_left.mp PT hyP
  refine ⟨?_, fun h => ?_⟩
  · rw [tr, insert_inter_of_notMem h1, erase_inter, card_erase_add_one (mem_inter.mpr ⟨hzW, hz⟩), tr]
  · rcases mem_insert.mp h with h | h
    · exact h1 (h ▸ hz)
    · exact notMem_erase _ _ h

/-- the exchange keeps the property `Gd` -/
theorem gd_in (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ Gs p e D) {x z : Fin n} (hx : x ∈ F) (hxP : x ∈ seg n p)
    (hz : z ∈ Tp p e) (hzF : z ∉ F) : Gd p e D (insert z (F.erase x)) := by
  intro Y hY hc
  obtain ⟨h1, h2, h3⟩ := trace_in hxP hz hzF
  have h4 : Y.card = tr p e F + 1 := hc.trans h3
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  have h5 := (mem_Gs.mp hF).2 (Y.erase y) ((erase_subset _ _).trans hY) (by rw [card_erase_of_mem hy, h4]; rfl)
  have h6 := hY hy
  have h7 : ∀ w ∈ insert e (Tp p e), w ∉ seg n p := fun w hw hw' => (P_lt hw' hw S).ne rfl
  have h8 := S.in_shift h5 (mem_union_left _ (mem_inter.mpr ⟨hx, hxP⟩)) hxP h6 (by
    rw [mem_union]; rintro (h | h)
    · exact h7 y h6 (mem_inter.mp h).2
    · exact notMem_erase _ _ h)
  rw [h1]
  convert h8 using 1
  ext w
  simp only [mem_union, mem_erase, mem_inter, mem_insert]
  constructor
  · rintro (⟨h9, h10⟩ | h9)
    · exact Or.inr ⟨h9, Or.inl h10⟩
    · by_cases hw : w = y
      · exact Or.inl hw
      · exact Or.inr ⟨fun h => h7 w (hY h9) (h ▸ hxP), Or.inr ⟨hw, h9⟩⟩
  · rintro (rfl | ⟨h9, h10 | h10⟩)
    · exact Or.inr hy
    · exact Or.inl ⟨h9, h10⟩
    · exact Or.inr h10.2

/-- **(5.3)**: an unsuccessful exchange can be extended by the last point -/
theorem fail_ext (S : Stage r t m p s e D) {F : PointSet n} (hF : F ∈ Gs p e D) {x z : Fin n} (hx : x ∈ F) (hxP : x ∈ seg n p)
    (hz : z ∈ Tp p e) (hzF : z ∉ F) (hU : insert z (F.erase x) ∉ Gs p e D) : insert e (insert z (F.erase x)) ∈ D := by
  obtain ⟨h1, h2, -⟩ := mem_Piv.mp (gs_piv hF)
  by_contra hn
  refine hU (mem_Gs.mpr ⟨mem_Piv.mpr ⟨S.in_shift h1 hx hxP (mem_insert_of_mem hz) hzF, fun h => ?_, hn⟩, S.gd_in hF hx hxP hz hzF⟩)
  rcases mem_insert.mp h with h | h
  · exact e_nT (h ▸ hz)
  · exact h2 (mem_of_mem_erase h)

theorem mem_D {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) (i : Fin r) : X i ∈ D := (hX.1 i).1

/-- the union may lose one point if it wins two -/
theorem no_gain2 (S : Stage r t m p s e D) {X Y : Fin r → PointSet n} (hX : Crt (m - t) e D X) (hY : ∀ i, Y i ∈ D) {x y : Fin n}
    (h : ∀ w, (∃ i, w ∈ X i) → w ≠ x → ∃ i, w ∈ Y i) (he : ∃ i, e ∈ Y i) (hy : ∃ i, y ∈ Y i) (hye : y ≠ e)
    (hyX : ¬ ∃ i, y ∈ X i) : False := by
  have h1 : insert e (insert y ((univ.biUnion X).erase x)) ⊆ univ.biUnion Y := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_union'.mpr he
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_union'.mpr hy
    · obtain ⟨a, b⟩ := mem_erase.mp hw
      exact mem_union'.mpr (h w (mem_union'.mp b) a)
  have h2 := card_le_card h1
  have h3 : y ∉ (univ.biUnion X).erase x := fun h => hyX (mem_union'.mp (mem_of_mem_erase h))
  rw [card_insert_of_notMem (by
      rw [mem_insert]; rintro (h | h)
      · exact hye h.symm
      · exact Good.crt_e hX (mem_of_mem_erase h)), card_insert_of_notMem h3] at h2
  have := pred_card_le_card_erase (s := univ.biUnion X) (a := x)
  have := S.G.cov Y hY
  have := hX.2; have := S.G.htm
  omega

/-- a failure of `F` at `z` puts `z` into the union -/
theorem z_in (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i : Fin r} {x z : Fin n}
    (hz : z ∈ Tp p e) (hU : insert e (insert z ((X i).erase x)) ∈ D) : ∃ j, z ∈ X j := by
  by_contra hn
  refine S.no_gain2 hX (Y := Function.update X i _) (x := x) (y := z) (Good.upd_mem (mem_D hX) i hU) ?_ ⟨i, by simp⟩
    ⟨i, by simp⟩ (fun h => e_nT (h ▸ hz)) hn
  rintro w ⟨l, hl⟩ hw
  rw [← mem_union', mem_upd]
  by_cases h : l = i
  · subst h; exact Or.inl (by simp [hw, hl])
  · exact Or.inr ⟨l, h, hl⟩

/-- the two replacements before (5.4): `W - z + y` is no member, for `y = x` or `y` outside the union -/
theorem no_back (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i j : Fin r} (hij : i ≠ j) {x y z : Fin n}
    (hz : z ∈ X j) (hU : insert e (insert z ((X i).erase x)) ∈ D) (hy : y = x ∨ (y ≠ e ∧ ¬ ∃ l, y ∈ X l)) :
    insert y ((X j).erase z) ∉ D := by
  intro hW
  have hYD : ∀ l, Function.update (Function.update X i (insert e (insert z ((X i).erase x)))) j (insert y ((X j).erase z)) l ∈ D :=
    Good.upd_mem (Good.upd_mem (mem_D hX) i hU) j hW
  have hYi : Function.update (Function.update X i (insert e (insert z ((X i).erase x)))) j (insert y ((X j).erase z)) i =
      insert e (insert z ((X i).erase x)) := by rw [Function.update_of_ne hij, Function.update_self]
  have hYj : Function.update (Function.update X i (insert e (insert z ((X i).erase x)))) j (insert y ((X j).erase z)) j =
      insert y ((X j).erase z) := by rw [Function.update_self]
  have hYl : ∀ l, l ≠ i → l ≠ j →
      Function.update (Function.update X i (insert e (insert z ((X i).erase x)))) j (insert y ((X j).erase z)) l = X l :=
    fun l h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
  generalize Function.update (Function.update X i (insert e (insert z ((X i).erase x)))) j (insert y ((X j).erase z)) = Y
    at hYD hYi hYj hYl
  have keep : ∀ w, (∃ i, w ∈ X i) → w ≠ x → ∃ i, w ∈ Y i := by
    rintro w ⟨l, hl⟩ hw
    by_cases h1 : l = i
    · subst h1; exact ⟨l, by rw [hYi]; simp [hw, hl]⟩
    by_cases h2 : l = j
    · subst h2
      by_cases h3 : w = z
      · exact ⟨i, by rw [hYi, h3]; simp⟩
      · exact ⟨l, by rw [hYj]; simp [h3, hl]⟩
    · exact ⟨l, by rw [hYl l h1 h2]; exact hl⟩
  have he : ∃ l, e ∈ Y l := ⟨i, by rw [hYi]; simp⟩
  rcases hy with rfl | ⟨h1, h2⟩
  · refine S.G.no_gain hX hYD (fun w hw => ?_) he
    by_cases h : w = y
    · exact ⟨j, by rw [hYj, h]; simp⟩
    · exact keep w hw h
  · exact S.no_gain2 hX hYD keep he ⟨j, by rw [hYj]; simp⟩ h1 h2

/-- the number of points of `[p]` outside a critical tuple that contains `z ∈ T'` -/
theorem outside (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {z : Fin n} (hz : z ∈ Tp p e)
    (hzX : z ∈ univ.biUnion X) : t - (r - 1) ≤ (seg n p \ univ.biUnion X).card := by
  have h1 : (univ.biUnion X ∩ seg n p) ∪ (univ.biUnion X ∩ Tp p e) ⊆ univ.biUnion X :=
    union_subset inter_subset_left inter_subset_left
  have h2 := card_le_card h1
  rw [card_union_of_disjoint (PT.mono inter_subset_right inter_subset_right), hX.2] at h2
  have h3 := card_sdiff_add_card_inter (seg n p) (univ.biUnion X)
  have h4 : 0 < (univ.biUnion X ∩ Tp p e).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzX, hz⟩⟩
  rw [inter_comm] at h3
  rw [S.card_P] at h3
  have := S.hp; have := S.G.htm; have := S.G.hr
  omega

/-- **(5.4)** -/
theorem mu_ge (S : Stage r t m p s e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i : Fin r} (hF : X i ∈ Gs p e D)
    {z : Fin n} (hz : z ∈ Tp p e) (hzF : z ∉ X i) (hl : 0 < el p e D z (X i)) :
    ∃ j, i ≠ j ∧ z ∈ X j ∧ el p e D z (X i) + (t - (r - 1)) ≤ mu p e D z (X j) ∧
      ∀ y ∈ seg n p \ univ.biUnion X, insert y ((X j).erase z) ∉ D := by
  have ext : ∀ x ∈ (X i ∩ seg n p).filter (fun x => insert z ((X i).erase x) ∉ Gs p e D), insert e (insert z ((X i).erase x)) ∈ D :=
    fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      obtain ⟨h3, h4⟩ := mem_inter.mp h1
      exact S.fail_ext hF h3 h4 hz hzF h2
  obtain ⟨x, hx⟩ := card_pos.mp hl
  obtain ⟨j, hj⟩ := S.z_in hX hz (ext x hx)
  have hij : i ≠ j := by rintro rfl; exact hzF hj
  have out : ∀ y ∈ seg n p \ univ.biUnion X, insert y ((X j).erase z) ∉ D := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
    exact S.no_back hX hij hj (ext x hx) (Or.inr ⟨fun h => S.e_nP (h ▸ h1), fun h => h2 (mem_union'.mpr h)⟩)
  refine ⟨j, hij, hj, ?_, out⟩
  have h1 := S.outside hX hz (mem_union'.mpr ⟨j, hj⟩)
  have h2 : Disjoint ((X i ∩ seg n p).filter fun x => insert z ((X i).erase x) ∉ Gs p e D) (seg n p \ univ.biUnion X) :=
    disjoint_left.mpr fun w h3 h4 => (mem_sdiff.mp h4).2 (mem_union'.mpr ⟨i, (mem_inter.mp (mem_filter.mp h3).1).1⟩)
  have h3 := card_union_of_disjoint h2
  have h4 : ((X i ∩ seg n p).filter fun x => insert z ((X i).erase x) ∉ Gs p e D) ∪ (seg n p \ univ.biUnion X) ⊆
      (seg n p \ X j).filter fun y => insert y ((X j).erase z) ∉ Gs p e D := by
    intro w hw
    have nG : insert w ((X j).erase z) ∉ D → insert w ((X j).erase z) ∉ Gs p e D := fun h h' => h (mem_Piv.mp (gs_piv h')).1
    rcases mem_union.mp hw with h5 | h5
    · have h6 := mem_inter.mp (mem_filter.mp h5).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h6.2, disjoint_left.mp (S.G.crt_disj hX hij) h6.1⟩,
        nG (S.no_back hX hij hj (ext w h5) (Or.inl rfl))⟩
    · have h6 := mem_sdiff.mp h5
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h6.1, fun h => h6.2 (mem_union'.mpr ⟨j, h⟩)⟩, nG (out w h5)⟩
  have h5 := card_le_card h4
  rw [h3] at h5
  exact (Nat.add_le_add_left h1 _).trans h5

end Stage
end Ma
