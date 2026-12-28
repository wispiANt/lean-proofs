module

public import FixedProof.Ma.Project
public import FixedProof.Ma.Third
public import FixedProof.Ma.Upper
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 4.1: the comparison of the weights of `D` and of the projected family, core by core. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

namespace Rnd
variable {T : PointSet n} {Ω : Type} [Fintype Ω] {R Z : Ω → ℕ → PointSet n}

theorem sum_aux {R : Ω → ℕ → PointSet n} (sub : ∀ ω x, R ω x ⊆ T) {x : ℕ}
    (c : ∀ Y ⊆ T, wt n d p x * (univ.filter fun ω => R ω x = Y).card = Fintype.card Ω * wt n d m (x + Y.card))
    (q : PointSet n → Prop) [DecidablePred q] : wt n d p x * (univ.filter fun ω => q (R ω x)).card =
      Fintype.card Ω * ∑ Y ∈ T.powerset.filter q, wt n d m (x + Y.card) := by
  rw [card_eq_sum_card_fiberwise (f := fun ω => R ω x) (t := T.powerset.filter q)
    (fun ω hω => mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (sub ω x), (mem_filter.mp (mem_coe.mp hω)).2⟩)), mul_sum, mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hY
  rw [← c Y (mem_powerset.mp h1)]
  congr 2
  ext ω; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ h2, h⟩⟩

end Rnd

/-- the pivots with core `X` -/
def PX (p : ℕ) (e : Fin n) (D : Family n) (X : PointSet n) : Family n := (Piv e D).filter fun F => F ∩ seg n p = X

open Classical in
/-- gain and loss of one pivot -/
noncomputable def gn (n d m p r s : ℕ) (e : Fin n) (D : Family n) (F : PointSet n) : ℝ :=
  if F ∈ Gs p e D then (if tr p e F = 0 then -(wt n d m s : ℝ) else cc r (wt n d m) s (tr p e F) / (r - 1).choose (tr p e F))
  else wt n d m (s + 1)

namespace Stage
variable {e : Fin n} {D : Family n}

/-- traces of the pivots with core `X` -/
theorem px (S : Stage r t m p s e D) {X F : PointSet n} (hF : F ∈ PX p e D X) :
    F ∈ Piv e D ∧ X ∪ (F ∩ Tp p e) = F ∧ X.card + tr p e F = s := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hF
  obtain ⟨h3, h4, -⟩ := mem_Piv.mp h1
  refine ⟨h1, ?_, ?_⟩
  · rw [← h2]; exact S.parts h3 h4
  · rw [← h2]; exact S.piv_card h1

theorem px_inj (S : Stage r t m p s e D) (X : PointSet n) : Set.InjOn (fun F => F ∩ Tp p e) (PX p e D X : Set (PointSet n)) :=
  fun F hF F' hF' h => by
    have h : F ∩ Tp p e = F' ∩ Tp p e := h
    rw [← (S.px hF).2.1, ← (S.px hF').2.1, h]

/-- a set that properly contains the trace of a pivot does not extend the core -/
theorem maxl (S : Stage r t m p s e D) {X F Y : PointSet n} (hX : X ⊆ seg n p) (hF : F ∈ PX p e D X) (hY : Y ⊆ insert e (Tp p e))
    (hFY : F ∩ Tp p e ⊆ Y) (hc : tr p e F < Y.card) : X ∪ Y ∉ D := by
  intro h
  obtain ⟨h1, h2, h3⟩ := S.px hF
  obtain ⟨-, heF, hn⟩ := mem_Piv.mp h1
  obtain ⟨w, hw, hwF⟩ := exists_mem_notMem_of_card_lt_card hc
  have hwX : w ∉ X := fun h' => disjoint_left.mp S.PTe (hX h') (hY hw)
  have hwF' : w ∉ F := fun h' => by
    rw [← h2] at h'; exact (mem_union.mp h').elim hwX hwF
  have h4 : insert w F ∈ D := S.G.down _ h _ (insert_subset (mem_union_right _ hw) (by
    rw [← h2]; exact union_subset_union_right hFY))
  rcases mem_insert.mp (hY hw) with rfl | hwT
  · exact hn h4
  · have h5 := S.G.right _ h4 w (mem_insert_self _ _) e (Fin.lt_def.mpr (mem_Tp.mp hwT).2) (by have := S.G.he; omega) (fun h' => by
      rcases mem_insert.mp h' with h' | h'
      · exact e_nT (h' ▸ hwT)
      · exact heF h')
    rw [erase_insert hwF'] at h5
    exact hn h5

open Classical in
/-- the additional sets `Y` for a small core -/
noncomputable def Mx (p s : ℕ) (e : Fin n) (D : Family n) (X : PointSet n) : Family n := (insert e (Tp p e)).powerset.filter fun Y =>
  X ∪ Y ∉ D ∧ ∀ Y' ⊆ Y, Y'.card ≤ s - X.card → X ∪ Y' ∈ D

theorem mem_Mx {X Y : PointSet n} : Y ∈ Mx p s e D X ↔ Y ⊆ insert e (Tp p e) ∧ X ∪ Y ∉ D ∧
    ∀ Y' ⊆ Y, Y'.card ≤ s - X.card → X ∪ Y' ∈ D := by simp [Mx]

/-- the gain of a small core -/
theorem gain_small (S : Stage r t m p s e D) {X : PointSet n} (hX : X ⊆ seg n p) (hx : X.card < s) :
    ∑ F ∈ PX p e D X, gn n d m p r s e D F ≤ ∑ Y ∈ Mx p s e D X, (wt n d m (X.card + Y.card) : ℝ) := by
  classical
  have hr := S.G.hr
  set ZX := (PX p e D X).image fun F => F ∩ Tp p e with hZX
  have cZ : ZX.card = (PX p e D X).card := card_image_of_injOn (S.px_inj X)
  have trj : ∀ F ∈ PX p e D X, tr p e F = s - X.card := fun F hF => by have := (S.px hF).2.2; omega
  by_cases hg : ∃ F₀ ∈ PX p e D X, Gd p e D F₀
  · obtain ⟨F₀, h0, h1⟩ := hg
    have jr : s - X.card ≤ r - 1 := by
      rw [← trj F₀ h0, ← S.card_Tp]; exact card_le_card inter_subset_right
    have allD : ∀ Y ⊆ insert e (Tp p e), Y.card = s - X.card → X ∪ Y ∈ D := fun Y hY hc => by
      have := h1 Y hY (hc.trans (trj F₀ h0).symm)
      rwa [(mem_filter.mp h0).2] at this
    have allG : ∀ F ∈ PX p e D X, F ∈ Gs p e D := fun F hF => mem_Gs.mpr ⟨(S.px hF).1, fun Y hY hc => by
      rw [(mem_filter.mp hF).2]; exact allD Y hY (hc.trans (trj F hF))⟩
    obtain ⟨j, hj⟩ : ∃ j, s - X.card = j := ⟨_, rfl⟩
    rw [hj] at jr allD
    have ch : (0 : ℝ) < (r - 1).choose j := by exact_mod_cast Nat.choose_pos jr
    have e1 : ∑ F ∈ PX p e D X, gn n d m p r s e D F = ZX.card * (cc r (wt n d m) s j / (r - 1).choose j) := by
      rw [cZ, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun F hF => ?_
      rw [gn, ite_eq_left (allG F hF), trj F hF, hj, ite_eq_right (by omega)]
    have up : ∀ l ∈ Icc (j + 1) r, ZX.card * r.choose l ≤ ((Mx p s e D X).filter fun Y => Y.card = l).card * (r - 1).choose j := by
      intro l hl
      have h2 := upper_succ (G := Tp p e) (e := e) (j := j) (l := l) e_nT (mem_Icc.mp hl).1 (Z := ZX)
        (M := (Mx p s e D X).filter fun Y => Y.card = l) (fun A hA => by
          obtain ⟨F, hF, rfl⟩ := mem_image.mp hA
          exact ⟨inter_subset_right, (trj F hF).trans hj⟩) (fun A hA Y hY hc hAY => by
          obtain ⟨F, hF, rfl⟩ := mem_image.mp hA
          refine mem_filter.mpr ⟨mem_Mx.mpr ⟨hY, S.maxl hX hF hY hAY (by rw [trj F hF, hc]; have := (mem_Icc.mp hl).1; omega), ?_⟩, hc⟩
          intro Y' hY' hc'
          rw [hj] at hc'
          obtain ⟨B, b1, b2, b3⟩ := exists_subsuperset_card_eq hY' hc' (show j ≤ Y.card by have := (mem_Icc.mp hl).1; omega)
          exact S.G.down _ (allD B (b2.trans hY) b3) _ (union_subset_union_right b1)) fun Y hY => (mem_filter.mp hY).2
      rwa [S.card_Tp, show r - 1 + 1 = r by omega] at h2
    rw [e1]
    have e2 : ∑ l ∈ Icc (j + 1) r, (((Mx p s e D X).filter fun Y => Y.card = l).card : ℝ) * wt n d m (X.card + l) ≤
        ∑ Y ∈ Mx p s e D X, (wt n d m (X.card + Y.card) : ℝ) := by
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (fun Y => Y.card ∈ Icc (j + 1) r) _) fun _ _ _ => Nat.cast_nonneg _)
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc (j + 1) r) (fun Y hY => (mem_filter.mp hY).2)]
      refine sum_congr rfl fun l hl => ?_
      have h3 : ((Mx p s e D X).filter fun Y => Y.card ∈ Icc (j + 1) r).filter (fun Y => Y.card = l) = (Mx p s e D X).filter fun Y => Y.card = l := by
        ext Y; simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hl⟩, h.2⟩⟩
      rw [h3, sum_congr rfl fun Y hY => by rw [(mem_filter.mp hY).2], sum_const, nsmul_eq_mul]
    refine le_trans ?_ e2
    rw [cc, Nat.cast_sum, sum_div, mul_sum]
    refine sum_le_sum fun l hl => ?_
    have h4 : (ZX.card : ℝ) * r.choose l ≤ ((Mx p s e D X).filter fun Y => Y.card = l).card * (r - 1).choose j := by exact_mod_cast up l hl
    have h5 := (mem_Icc.mp hl).1
    rw [show s + l - j = X.card + l by omega, Nat.cast_mul, mul_div_assoc', div_le_iff₀ ch]
    have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (wt n d m (X.card + l)))
    linarith
  · push Not at hg
    have e1 : ∑ F ∈ PX p e D X, gn n d m p r s e D F = ∑ F ∈ PX p e D X, (wt n d m (s + 1) : ℝ) :=
      sum_congr rfl fun F hF => by rw [gn, ite_eq_right fun h => hg F hF (mem_Gs.mp h).2]
    rw [e1]
    have inj : Set.InjOn (fun F => insert e (F ∩ Tp p e)) (PX p e D X : Set (PointSet n)) := fun F hF F' hF' h => by
      refine S.px_inj X hF hF' ?_
      have h : insert e (F ∩ Tp p e) = insert e (F' ∩ Tp p e) := h
      have a : ∀ G : PointSet n, e ∉ G ∩ Tp p e := fun G h => e_nT (mem_inter.mp h).2
      change F ∩ Tp p e = F' ∩ Tp p e
      rw [← erase_insert (a F), h, erase_insert (a F')]
    have e2 : ∑ F ∈ PX p e D X, (wt n d m (s + 1) : ℝ) = ∑ Y ∈ (PX p e D X).image (fun F => insert e (F ∩ Tp p e)), (wt n d m (X.card + Y.card) : ℝ) := by
      rw [sum_image inj]
      refine sum_congr rfl fun F hF => ?_
      rw [card_insert_of_notMem fun h => e_nT (mem_inter.mp h).2, ← (S.px hF).2.2, tr, add_assoc]
    rw [e2]
    refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => Nat.cast_nonneg _
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hY
    have sT : insert e (F ∩ Tp p e) ⊆ insert e (Tp p e) := insert_subset_insert _ inter_subset_right
    have he0 : e ∉ F ∩ Tp p e := fun h => e_nT (mem_inter.mp h).2
    refine mem_Mx.mpr ⟨sT, S.maxl hX hF sT (subset_insert _ _) (by rw [card_insert_of_notMem he0, tr]; omega), fun Y' hY' hc => ?_⟩
    have hFD := (mem_Piv.mp (S.px hF).1).1
    by_cases heY : e ∈ Y'
    · -- some `z ∈ F ∩ T'` is not in `Y'`
      have h1 : (Y'.erase e).card < (F ∩ Tp p e).card := by
        rw [card_erase_of_mem heY]
        have h2 := trj F hF
        have h3 := card_pos.mpr ⟨e, heY⟩
        rw [tr] at h2; omega
      obtain ⟨z, hz, hzY⟩ := exists_mem_notMem_of_card_lt_card h1
      obtain ⟨hzF, hzT⟩ := mem_inter.mp hz
      have h4 := S.G.right F hFD z hzF e (Fin.lt_def.mpr (mem_Tp.mp hzT).2) (by have := S.G.he; omega) (mem_Piv.mp (S.px hF).1).2.1
      refine S.G.down _ h4 _ fun w hw => ?_
      have hze : z ≠ e := fun h => e_nT (h ▸ hzT)
      rcases mem_union.mp hw with hw | hw
      · refine mem_insert_of_mem (mem_erase.mpr ⟨fun h => ?_, ?_⟩)
        · exact disjoint_left.mp PT (hX hw) (h ▸ hzT)
        · rw [← (S.px hF).2.1]; exact mem_union_left _ hw
      · by_cases hwe : w = e
        · exact mem_insert.mpr (Or.inl hwe)
        · refine mem_insert_of_mem (mem_erase.mpr ⟨fun h => ?_, ?_⟩)
          · exact hzY (mem_erase.mpr ⟨hze, h ▸ hw⟩)
          · exact (mem_inter.mp ((mem_insert.mp (hY' hw)).resolve_left hwe)).1
    · refine S.G.down _ hFD _ fun w hw => ?_
      rcases mem_union.mp hw with hw | hw
      · rw [← (S.px hF).2.1]; exact mem_union_left _ hw
      · exact (mem_inter.mp ((mem_insert.mp (hY' hw)).resolve_left fun h => heY (h ▸ hw))).1

open Classical in
/-- the comparison for one core -/
theorem core (S : Stage r t m p s e D) {Ω : Type} [Fintype Ω] [Nonempty Ω] {R Z : Ω → ℕ → PointSet n}
    (hf : 0 < wt n d m s) (H : Rnd n d m p r (insert e (Tp p e)) R Z) {X : PointSet n} (hX : X ⊆ seg n p) :
    (Fintype.card Ω : ℝ) * (∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), (wt n d m (X.card + Y.card) : ℝ) +
      ∑ F ∈ PX p e D X, gn n d m p r s e D F) ≤
    wt n d p X.card * (univ.filter fun ω => X ∈ AA d p s e D (R ω) (Z ω)).card := by
  have K0 : 0 < Fintype.card Ω := Fintype.card_pos
  have KR : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast K0
  by_cases h0 : wt n d p X.card = 0
  · have h1 := Rnd.sum_aux H.subZ (H.cZ X.card) (fun Y => X ∪ Y ∈ D)
    rw [h0, zero_mul] at h1
    have h2 : ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), wt n d m (X.card + Y.card) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left K0.ne'
    have h3 : PX p e D X = ∅ := by
      by_contra hne
      obtain ⟨F, hF⟩ := nonempty_iff_ne_empty.mpr hne
      have h4 := H.cR X.card (F ∩ Tp p e) (inter_subset_right.trans (subset_insert _ _))
      have h5 := (S.px hF).2.2
      rw [tr] at h5
      rw [h0, zero_mul, h5] at h4
      have := Nat.mul_pos K0 hf; omega
    have h2' : ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), (wt n d m (X.card + Y.card) : ℝ) = 0 := by exact_mod_cast h2
    rw [h2', h3, h0]; simp
  have h0 : 0 < wt n d p X.card := Nat.pos_of_ne_zero h0
  by_cases hx : X.card < s
  · -- a small core
    have h1 := Rnd.sum_aux H.subZ (H.cZ X.card) (fun Y => ∀ Y' ⊆ Y, Y'.card ≤ s - X.card → X ∪ Y' ∈ D)
    have h2 : (univ.filter fun ω => X ∈ AA d p s e D (R ω) (Z ω)) =
        univ.filter fun ω => ∀ Y' ⊆ Z ω X.card, Y'.card ≤ s - X.card → X ∪ Y' ∈ D := by
      refine filter_congr fun ω _ => ?_
      rw [mem_AA, InA]
      exact ⟨fun h => h.2.2.2 hx, fun h => ⟨hX, h0, fun h' => absurd hx (not_lt.mpr h'), fun _ => h⟩⟩
    have h3 : ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => ∀ Y' ⊆ Y, Y'.card ≤ s - X.card → X ∪ Y' ∈ D), wt n d m (X.card + Y.card) =
        ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), wt n d m (X.card + Y.card) + ∑ Y ∈ Mx p s e D X, wt n d m (X.card + Y.card) := by
      rw [← sum_filter_add_sum_filter_not _ (fun Y => X ∪ Y ∈ D), filter_filter, filter_filter]
      congr 1
      · refine sum_congr (filter_congr fun Y _ => ⟨fun h => h.2, fun h => ⟨fun Y' hY' _ => ?_, h⟩⟩) fun _ _ => rfl
        exact S.G.down _ h _ (union_subset_union_right hY')
      · refine sum_congr ?_ fun _ _ => rfl
        rw [Mx]; exact filter_congr fun Y _ => and_comm
    rw [h3, ← h2] at h1
    have h4 : (wt n d p X.card : ℝ) * (univ.filter fun ω => X ∈ AA d p s e D (R ω) (Z ω)).card = Fintype.card Ω *
        (∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), (wt n d m (X.card + Y.card) : ℝ) +
          ∑ Y ∈ Mx p s e D X, (wt n d m (X.card + Y.card) : ℝ)) := by exact_mod_cast h1
    rw [h4]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (S.gain_small hX hx)) KR.le
  · -- a large core
    have h1 := Rnd.sum_aux H.subR (H.cR X.card) (fun Y => X ∪ Y ∈ D)
    have inA : ∀ ω, X ∪ star e (R ω X.card) ∈ D → X ∈ AA d p s e D (R ω) (Z ω) := fun ω h =>
      mem_AA.mpr ⟨hX, h0, fun _ => h, fun h' => absurd h' hx⟩
    have PXs : ∀ F ∈ PX p e D X, F = X ∧ X.card = s := fun F hF => by
      obtain ⟨-, a2, a3⟩ := S.px hF
      have : F ∩ Tp p e = ∅ := card_eq_zero.mp (by rw [tr] at a3; omega)
      rw [this, union_empty] at a2
      exact ⟨a2.symm, by omega⟩
    have h1' : (wt n d p X.card : ℝ) * (univ.filter fun ω => X ∪ R ω X.card ∈ D).card = Fintype.card Ω *
        ∑ Y ∈ (insert e (Tp p e)).powerset.filter (fun Y => X ∪ Y ∈ D), (wt n d m (X.card + Y.card) : ℝ) := by exact_mod_cast h1
    rw [mul_add, ← h1']
    by_cases hP : X ∈ Piv e D
    · have hXX : X ∈ PX p e D X := mem_filter.mpr ⟨hP, inter_eq_left.mpr hX⟩
      have hs : X.card = s := (PXs X hXX).2
      have e1 : PX p e D X = {X} := by
        ext F; rw [mem_singleton]; exact ⟨fun h => (PXs F h).1, fun h => h ▸ hXX⟩
      have tr0 : tr p e X = 0 := by have := (S.px hXX).2.2; omega
      have hG : X ∈ Gs p e D := (S.low hP (PT.mono_left hX)).1
      have h2 := H.cR X.card ∅ (empty_subset _)
      rw [card_empty, add_zero, hs] at h2
      have h2' : (wt n d p s : ℝ) * (univ.filter fun ω => R ω s = ∅).card = Fintype.card Ω * wt n d m s := by exact_mod_cast h2
      rw [e1, sum_singleton, gn, ite_eq_left hG, ite_eq_left tr0, mul_neg, ← h2', hs, ← sub_eq_add_neg, sub_le_iff_le_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h3 : (univ.filter fun ω => X ∪ R ω s ∈ D) ⊆ (univ.filter fun ω => X ∈ AA d p s e D (R ω) (Z ω)) ∪ univ.filter fun ω => R ω s = ∅ := by
        intro ω hω
        have hω := (mem_filter.mp hω).2
        by_cases hR : R ω s = ∅
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hR⟩)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, inA ω ?_⟩)
          rw [hs, star, ite_eq_right hR]; exact hω
      exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
    · have e1 : PX p e D X = ∅ := by
        by_contra hne
        obtain ⟨F, hF⟩ := nonempty_iff_ne_empty.mpr hne
        exact hP ((PXs F hF).1 ▸ (S.px hF).1)
      rw [e1, sum_empty, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine Nat.cast_le.mpr (card_le_card fun ω hω => ?_)
      have hω := (mem_filter.mp hω).2
      refine mem_filter.mpr ⟨mem_univ _, inA ω ?_⟩
      rw [star]; split_ifs with hR
      · rw [hR, union_empty] at hω
        rw [union_comm, singleton_union]
        by_contra hn
        exact hP (mem_Piv.mpr ⟨hω, fun h => S.e_nP (hX h), hn⟩)
      · exact hω

end Stage
end Ma
