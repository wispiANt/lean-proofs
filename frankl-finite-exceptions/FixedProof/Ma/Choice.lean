module

public import FixedProof.Ma.Swap
public import FixedProof.Ma.Perturb

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 3: the choice of the counterexample `D`, and (3.3) for the weights `v`. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- admissible families on `[m]`, complemented -/
def Adm (r t m : ℕ) (D : Family n) : Prop := (∀ A ∈ D, A ⊆ seg n m) ∧ UnionBound (m - t) (fun _ : Fin r => D)

theorem lift_shift {D : Family n} {x y : Fin n} (hxy : x < y) (hy : y.val < m) :
    lift d m (shift x y D) = shift x y (lift d m D) := by
  have xs : x ∈ seg n m := mem_seg.mpr ((Fin.lt_def.mp hxy).trans hy)
  have ys : y ∈ seg n m := mem_seg.mpr hy
  have hc : ∀ {z : Fin n} {T : PointSet n}, z ∉ T → (insert z T).card = T.card + 1 := fun h => card_insert_of_notMem h
  ext S
  rw [mem_lift]
  rcases three_cases x y S with h | ⟨T, hx, hy', rfl | rfl⟩
  · rw [shift_same h hxy.ne, mem_lift, shift_same (by simp only [mem_inter, xs, ys, and_true]; exact h) hxy.ne]
  · rw [shift_x hx hy' hxy.ne, mem_lift, mem_lift, insert_inter_of_mem xs, insert_inter_of_mem ys,
      shift_x (by simp [hx]) (by simp [hy']) hxy.ne, hc hx, hc hy']
    tauto
  · rw [shift_y hx hy' hxy.ne, mem_lift, mem_lift, insert_inter_of_mem xs, insert_inter_of_mem ys,
      shift_y (by simp [hx]) (by simp [hy']) hxy.ne, hc hx, hc hy']
    tauto

theorem Adm.shift {D : Family n} (h : Adm r t m D) {x y : Fin n} (hxy : x < y) (hy : y.val < m) : Adm r t m (shift x y D) := by
  refine ⟨fun A hA => ?_, h.2.shift_all hxy⟩
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  unfold step; split_ifs
  · exact insert_subset (mem_seg.mpr hy) ((erase_subset _ _).trans (h.1 B hB))
  · exact h.1 B hB

/-- a counterexample on `[m]` -/
def Bad (r t d m : ℕ) (D : Family n) : Prop := Adm r t m D ∧ bmax r t n d m ≤ W n d m D ∧ ¬ IsModel r t d m (lift d m D)

/-- **The choice of `D`** and (3.3) for the weights `v`. -/
theorem Par.choose (h : Par r t n d) {e : Fin n} (he : e.val + 1 = m) (htm : t < m) {v : ℕ → ℝ} (vpos : ∀ a, 0 < v a)
    (hv : ∀ D E : Family n, W n d m D < W n d m E → ∑ A ∈ D, v A.card < ∑ A ∈ E, v A.card)
    {D₀ : Family n} (h0 : Bad r t d m D₀) :
    ∃ D : Family n, Good r t m e D ∧ Bad r t d m D ∧
      ∀ I ⊆ Piv e D, ∀ J ⊆ Piv e D, Disjoint I J →
        (∀ X : Fin r → PointSet n, Crt (m - t) e D X → (∃ i, X i ∈ I) → ∃ i, X i ∈ J) →
        ∑ F ∈ I, v (F.card + 1) ≤ ∑ F ∈ J, v F.card := by
  classical
  have hr := h.hr
  have hmn : m ≤ n := by have := e.2; omega
  set V : Family n → ℝ := fun D => ∑ A ∈ D, v A.card with hV
  obtain ⟨D₁, m1, max1⟩ := exists_max_image (univ.filter (Bad r t d m)) V ⟨D₀, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  obtain ⟨D, m2, max2⟩ := exists_max_image ((univ.filter (Bad r t d m)).filter fun D => V D = V D₁) potential
    ⟨D₁, mem_filter.mpr ⟨m1, rfl⟩⟩
  obtain ⟨m3, m4⟩ := mem_filter.mp m2
  have P1 : Bad r t d m D := (mem_filter.mp m3).2
  have P2 : ∀ E, Bad r t d m E → V E ≤ V D := fun E hE => (max1 E (mem_filter.mpr ⟨mem_univ _, hE⟩)).trans_eq m4.symm
  have P3 : ∀ E, Bad r t d m E → V E = V D → potential E ≤ potential D := fun E hE he =>
    max2 E (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hE⟩, he.trans m4⟩)
  obtain ⟨⟨sub, cov⟩, hB, hM⟩ := P1
  -- a family above `D` that is no counterexample has a model as its lift
  have model : ∀ E, Adm r t m E → W n d m D ≤ W n d m E → V D < V E → IsModel r t d m (lift d m E) := fun E hE hW hVE => by
    by_contra hn
    exact absurd (P2 E ⟨hE, hB.trans hW, hn⟩) (not_le.mpr hVE)
  have cov1 : ∀ E, IsModel r t d m (lift d m E) → Adm r t m E → W n d m E ≤ bmax r t n d m := fun E hE hA => by
    rw [← card_lift hmn hA.1]; exact hE.card_le hmn (by omega)
  have max : ∀ A ⊆ seg n m, UnionBound (m - t) (fun _ : Fin r => insert A D) → A ∈ D := by
    intro A hA hU
    by_contra hAD
    have a1 : Adm r t m (insert A D) := ⟨fun B hB => (mem_insert.mp hB).elim (fun h => h ▸ hA) (sub B), hU⟩
    have hW : W n d m D ≤ W n d m (insert A D) := by rw [W, W, sum_insert hAD]; omega
    have a2 := model _ a1 hW (by rw [hV]; simp only [sum_insert hAD]; linarith [vpos A.card])
    have a3 := cov1 _ a2 a1
    refine hM ?_
    have a4 : lift d m D ⊆ lift d m (insert A D) := fun S hS => by
      obtain ⟨b1, b2⟩ := mem_lift.mp hS; exact mem_lift.mpr ⟨b1, mem_insert_of_mem b2⟩
    rwa [eq_of_subset_of_card_le a4 (by rw [card_lift hmn a1.1, card_lift hmn sub]; omega)]
  have down : Downward D := by
    intro A hA B hBA
    refine max B (hBA.trans (sub A hA)) fun X hX => ?_
    let Y : Fin r → PointSet n := fun i => if X i = B then A else X i
    refine (card_le_card ?_).trans (cov Y fun i => ?_)
    · intro x hx
      obtain ⟨i, hi⟩ := mem_union'.mp hx
      refine mem_union'.mpr ⟨i, ?_⟩
      simp only [Y]; split_ifs with h1
      · exact hBA (h1 ▸ hi)
      · exact hi
    · simp only [Y]; split_ifs with h1
      · exact hA
      · exact (mem_insert.mp (hX i)).resolve_left h1
  have right : RightOn m D := by
    intro A hA x hx y hxy hy hyA
    by_contra hn
    have a1 : Adm r t m (shift x y D) := Adm.shift ⟨sub, cov⟩ hxy hy
    have e1 : ∀ f : ℕ → ℕ, ∑ A ∈ shift x y D, f A.card = ∑ A ∈ D, f A.card := fun f => by
      rw [shift, sum_image (step_inj x y D)]; exact sum_congr rfl fun A _ => by rw [card_step]
    have e2 : V (shift x y D) = V D := by
      simp only [hV, shift]; rw [sum_image (step_inj x y D)]; exact sum_congr rfl fun A _ => by rw [card_step]
    have e3 : W n d m (shift x y D) = W n d m D := e1 _
    have hp : potential D < potential (shift x y D) :=
      lt_of_le_of_ne (potential_shift hxy D).1 fun h => hn ((potential_shift hxy D).2 h A hA hx hyA)
    have a2 : IsModel r t d m (lift d m (shift x y D)) := by
      by_contra hn'
      exact absurd (P3 _ ⟨a1, by rw [e3]; exact hB, hn'⟩ e2) (not_le.mpr hp)
    have a3 := cov1 _ a2 a1
    obtain ⟨i, M, b1, b2, b3⟩ := a2
    have him : t + r * i ≤ m := by have := card_le_card b1; rwa [b2, card_seg hmn] at this
    have b4 : bs r t n d i = bmax r t n d m := by
      have c1 : (modl d i M).card = bs r t n d i := by rw [card_modl, b2]; rfl
      rw [← b3, card_lift hmn a1.1, e3] at c1
      have := bs_le (r := r) (t := t) (n := n) (d := d) (by omega) him
      omega
    have b5 := h.strict hmn him b4
    obtain ⟨V', c1, c2, c3⟩ := undo (E := lift d m D) hxy.ne hr h.ht b2 (h.arith (him.trans hmn)) (by omega) h.hnd
      (lift_cov cov htm.le hmn) (fun S hS => by
        rw [← lift_shift hxy hy, b3, mem_modl]; exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩)
    refine hM ⟨i, V', c1.trans (insert_subset (mem_seg.mpr hy) b1), c2.trans b2, ?_⟩
    ext S
    rw [mem_modl]
    by_cases hS : S.card = d
    · rw [c3 S hS]; exact ⟨fun h => ⟨hS, h⟩, fun h => h.2⟩
    · exact iff_of_false (fun h => hS (mem_lift.mp h).1) fun h => hS h.1
  have G : Good r t m e D := ⟨he, hr, h.ht, htm, sub, down, right, cov, max⟩
  refine ⟨D, G, ⟨⟨sub, cov⟩, hB, hM⟩, fun I hI J hJ hIJ hX => ?_⟩
  by_contra hlt
  have pI : ∀ F ∈ I, F ∈ D ∧ e ∉ F ∧ insert e F ∉ D := fun F hF => mem_Piv.mp (hI hF)
  have pJ : ∀ F ∈ J, F ∈ D ∧ e ∉ F ∧ insert e F ∉ D := fun F hF => mem_Piv.mp (hJ hF)
  set E : Family n := (D \ J) ∪ I.image (insert e) with hE
  have mE : ∀ A, A ∈ E ↔ (A ∈ D ∧ A ∉ J) ∨ ∃ F ∈ I, insert e F = A := fun A => by
    rw [hE, mem_union, mem_sdiff, mem_image]
  have aE : Adm r t m E := by
    refine ⟨fun A hA => ?_, fun X hXE => ?_⟩
    · rcases (mE A).mp hA with h1 | ⟨F, hF, rfl⟩
      · exact sub A h1.1
      · exact insert_subset (mem_seg.mpr (by omega)) (sub F (pI F hF).1)
    · by_contra hc
      have hD : ∀ i, (X i).erase e ∈ D := fun i => by
        rcases (mE _).mp (hXE i) with h1 | ⟨F, hF, h1⟩
        · exact down _ h1.1 _ (erase_subset _ _)
        · rw [← h1, erase_insert (pI F hF).2.1]; exact (pI F hF).1
      have hcrt : Crt (m - t) e D fun i => (X i).erase e := by
        refine ⟨fun i => ⟨hD i, notMem_erase _ _⟩, le_antisymm (cov _ hD) ?_⟩
        have : univ.biUnion X ⊆ insert e (univ.biUnion fun i => (X i).erase e) := by
          intro x hx
          obtain ⟨i, hi⟩ := mem_union'.mp hx
          by_cases h : x = e
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert_of_mem (mem_union'.mpr ⟨i, mem_erase.mpr ⟨h, hi⟩⟩)
        have := (card_le_card this).trans (card_insert_le _ _)
        omega
      have hi : ∃ i, (X i).erase e ∈ I := by
        by_contra hn
        push Not at hn
        refine hc (cov X fun i => ?_)
        rcases (mE _).mp (hXE i) with h1 | ⟨F, hF, h1⟩
        · exact h1.1
        · exact absurd (by rw [← h1, erase_insert (pI F hF).2.1]; exact hF) (hn i)
      obtain ⟨j, hj⟩ := hX _ hcrt hi
      rcases (mE _).mp (hXE j) with h1 | ⟨F, hF, h1⟩
      · by_cases h2 : e ∈ X j
        · exact (pJ _ hj).2.2 (by rw [insert_erase h2]; exact h1.1)
        · rw [erase_eq_of_notMem h2] at hj; exact h1.2 hj
      · rw [← h1, erase_insert (pI F hF).2.1] at hj
        exact disjoint_left.mp hIJ hF hj
  have inj : Set.InjOn (insert e : PointSet n → PointSet n) (I : Set (PointSet n)) := fun A hA B hB hAB => by
    rw [← erase_insert (pI A hA).2.1, ← erase_insert (pI B hB).2.1]; exact congrArg (fun S => S.erase e) hAB
  have vE : V E = V D - ∑ F ∈ J, v F.card + ∑ F ∈ I, v (F.card + 1) := by
    simp only [hV, hE]
    rw [sum_union (disjoint_left.mpr fun A hA hA' => by
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hA'
        exact (pI F hF).2.2 (mem_sdiff.mp hA).1), sum_image inj,
      ← sum_sdiff (show J ⊆ D from fun F hF => (pJ F hF).1) (f := fun A => v A.card)]
    have : ∑ F ∈ I, v (insert e F).card = ∑ F ∈ I, v (F.card + 1) :=
      sum_congr rfl fun F hF => by rw [card_insert_of_notMem (pI F hF).2.1]
    rw [this]; ring
  have hVE : V D < V E := by rw [vE]; linarith
  have hWE : W n d m D ≤ W n d m E := by
    by_contra hn; exact absurd (hv E D (not_le.mp hn)) (not_lt.mpr hVE.le)
  obtain ⟨i, M, b1, b2, b3⟩ := model E aE hWE hVE
  refine hM ⟨i, M, b1, b2, swap_model h G b1 b2 b3 aE.1 hWE hB (fun A hA heA => ?_) fun A hA heA => ?_⟩
  · rcases (mE A).mp hA with h1 | ⟨F, hF, rfl⟩
    · exact h1.1
    · exact absurd (mem_insert_self _ _) heA
  · exact (mE A).mpr (Or.inl ⟨hA, fun h1 => (pJ A h1).2.1 heA⟩)
end Ma
