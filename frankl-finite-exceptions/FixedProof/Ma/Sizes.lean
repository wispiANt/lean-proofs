module

public import FixedProof.Ma.Choice
public import FixedProof.Ma.Cake

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 3.3: all pivots have the same size `s`, `m = t + r s`, and the step is feasible. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- the statement proved by induction on `m` -/
def Holds (r t n d m : ℕ) : Prop := ∀ D : Family n, Adm r t m D →
  W n d m D ≤ bmax r t n d m ∧ (W n d m D = bmax r t n d m → IsModel r t d m (lift d m D))

/-- the strict exchange property of Lemma 5.1 -/
def Exch (L r : ℕ) (e : Fin n) (D : Family n) : Prop := ∀ I ⊆ Piv e D, ∀ J ⊆ Piv e D, Disjoint I J → I.Nonempty →
  (∀ X : Fin r → PointSet n, Crt L e D X → (∃ i, X i ∈ I) → ∃ i, X i ∈ J) → I.card < J.card

/-- if every pivot has weight zero, then `D` has the lift of a family on `[m-1]` -/
theorem Good.drop {e : Fin n} {D : Family n} (G : Good r t m e D) (h0 : ∀ F ∈ Piv e D, wt n d m F.card = 0) :
    ∃ D₁ : Family n, Adm r t (m - 1) D₁ ∧ lift d (m - 1) D₁ = lift d m D := by
  have hmn := G.mn; have he := G.he; have htm := G.htm; have hr := G.hr
  refine ⟨D.filter fun A => e ∉ A ∧ insert e A ∈ D, ⟨fun A hA => ?_, fun X hX => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, -⟩ := mem_filter.mp hA
    intro x hx
    have h3 := G.lt_e h1 hx fun h => h2 (h ▸ hx)
    have := Fin.lt_def.mp h3
    exact mem_seg.mpr (by omega)
  · have h1 := G.cov (fun i => insert e (X i)) fun i => (mem_filter.mp (hX i)).2.2
    have h2 : insert e (univ.biUnion X) ⊆ univ.biUnion fun i => insert e (X i) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_union'.mpr ⟨⟨0, by omega⟩, mem_insert_self _ _⟩
      · obtain ⟨i, hi⟩ := mem_union'.mp hx; exact mem_union'.mpr ⟨i, mem_insert_of_mem hi⟩
    have h3 := card_le_card h2
    rw [card_insert_of_notMem fun h => by
      obtain ⟨i, hi⟩ := mem_union'.mp h; exact (mem_filter.mp (hX i)).2.1 hi] at h3
    omega
  · ext S
    rw [mem_lift, mem_lift, mem_filter]
    refine and_congr_right fun hS => ?_
    have hes : e ∉ seg n (m - 1) := fun h => by have := mem_seg.mp h; omega
    have hseg : seg n m = insert e (seg n (m - 1)) := by
      ext x; rw [mem_insert, mem_seg, mem_seg, Fin.ext_iff]; omega
    have hn : e ∉ S ∩ seg n (m - 1) := fun h => hes (mem_inter.mp h).2
    by_cases heS : e ∈ S
    · rw [hseg, inter_insert_of_mem heS]
      exact ⟨fun h => h.2.2, fun h => ⟨G.down _ h _ (subset_insert _ _), hn, h⟩⟩
    · rw [hseg, inter_insert_of_notMem heS]
      refine ⟨fun h => h.1, fun h => ⟨h, hn, ?_⟩⟩
      by_contra hp
      have h1 := h0 _ (mem_Piv.mpr ⟨h, hn, hp⟩)
      have h2 : 0 < wt n d m (S ∩ seg n (m - 1)).card := by
        have e1 : S ∩ seg n (m - 1) = S ∩ seg n m := by rw [hseg, inter_insert_of_notMem heS]
        rw [e1]
        have h3 := card_sdiff_add_card_inter S (seg n m)
        have h4 : S \ seg n m ⊆ (seg n m)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
        have h5 := card_le_card h4
        rw [card_compl, Fintype.card_fin, card_seg hmn] at h5
        exact wt_pos_iff.mpr ⟨by omega, by omega⟩
      omega

theorem Par.pivot_pos (h : Par r t n d) {e : Fin n} {D : Family n} (G : Good r t m e D) (hB : Bad r t d m D)
    (IH : Holds r t n d (m - 1)) : ∃ F ∈ Piv e D, 0 < wt n d m F.card := by
  by_contra hn
  push Not at hn
  obtain ⟨D₁, a1, a2⟩ := G.drop (d := d) fun F hF => Nat.le_zero.mp (hn F hF)
  have hmn := G.mn; have hr := h.hr
  obtain ⟨b1, b2⟩ := IH D₁ a1
  have c1 := card_lift (d := d) (by omega) a1.1
  have c2 := card_lift (d := d) hmn hB.1.1
  rw [a2, c2] at c1
  have c3 := bmax_mono (t := t) (n := n) (d := d) (show m - 1 ≤ m by omega) (show 1 ≤ r by omega)
  have := b2 (by have := hB.2.1; omega)
  rw [a2] at this
  exact hB.2.2 (this.mono (by omega))

/-- **Lemma 3.3** -/
theorem Par.same_size (h : Par r t n d) {e : Fin n} (he : e.val + 1 = m) (htm : t < m) {D₀ : Family n} (h0 : Bad r t d m D₀)
    (IH : Holds r t n d (m - 1)) :
    ∃ (D : Family n) (s : ℕ), Good r t m e D ∧ Bad r t d m D ∧ 1 ≤ s ∧ m = t + r * s ∧ 0 < wt n d m s ∧
      (∀ F ∈ Piv e D, F.card = s) ∧ (Piv e D).Nonempty ∧ Exch (m - t) r e D := by
  classical
  obtain ⟨v, κ, hκ, vpos, vv, vW⟩ := exists_weight n d m
  obtain ⟨D, G, hB, ex⟩ := h.choose he htm vpos vW h0
  obtain ⟨F₀, f1, f2⟩ := h.pivot_pos G hB IH
  have hr := h.hr; have hmn := G.mn
  -- two entries of a critical tuple
  have two : ∀ X : Fin r → PointSet n, Crt (m - t) e D X → ∀ i j, i ≠ j →
      κ * (v (X i).card * v (X j).card) ≤ v ((X i).card + 1) * v ((X j).card + 1) := fun X hX i j hij => by
    have := G.crt_two hX hij; have := h.h2
    exact vv _ _ (by omega)
  have hsum : ∀ X : Fin r → PointSet n, Crt (m - t) e D X → ∑ i, r * (X i).card = ∑ _i : Fin r, (m - t) := fun X hX => by
    rw [← mul_sum, G.crt_sum hX, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  set P := (Piv e D).filter fun F => m - t < r * F.card with hP
  set Q := (Piv e D).filter fun F => r * F.card < m - t with hQ
  have PQ : ∀ X : Fin r → PointSet n, Crt (m - t) e D X → (∃ i, X i ∈ P) → ∃ i, X i ∈ Q := fun X hX ⟨i, hi⟩ => by
    by_contra hn
    push Not at hn
    have h1 : ∀ j ∈ univ, m - t ≤ r * (X j).card := fun j _ => by
      by_contra hj; exact hn j (mem_filter.mpr ⟨G.crt_piv hX j, not_le.mp hj⟩)
    exact (sum_lt_sum h1 ⟨i, mem_univ _, (mem_filter.mp hi).2⟩).ne (hsum X hX).symm
  have QP : ∀ X : Fin r → PointSet n, Crt (m - t) e D X → (∃ i, X i ∈ Q) → ∃ i, X i ∈ P := fun X hX ⟨i, hi⟩ => by
    by_contra hn
    push Not at hn
    have h1 : ∀ j ∈ univ, r * (X j).card ≤ m - t := fun j _ => by
      by_contra hj; exact hn j (mem_filter.mpr ⟨G.crt_piv hX j, not_le.mp hj⟩)
    exact (sum_lt_sum h1 ⟨i, mem_univ _, (mem_filter.mp hi).2⟩).ne (hsum X hX)
  have dPQ : Disjoint P Q := disjoint_left.mpr fun F h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  let g : PointSet n → ℝ := fun F => v (F.card + 1) / v F.card
  have gpos : ∀ F, 0 < g F := fun F => div_pos (vpos _) (vpos _)
  -- integration
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ F : PointSet n, (g F)⁻¹ ≤ N ∧ g F / κ ≤ N := by
    refine ⟨∑ F : PointSet n, ((g F)⁻¹ + g F / κ), fun F => ?_⟩
    have p1 : ∀ F, 0 < (g F)⁻¹ := fun F => inv_pos.mpr (gpos F)
    have p2 : ∀ F, 0 < g F / κ := fun F => div_pos (gpos F) (by linarith)
    have := single_le_sum (f := fun F => (g F)⁻¹ + g F / κ) (fun F _ => (add_pos (p1 F) (p2 F)).le) (mem_univ F)
    have := p1 F; have := p2 F
    constructor <;> linarith
  have int := cake P Q (∅ : Finset (Fin 1)) (fun F => v (F.card + 1)) (fun F => (g F)⁻¹) (fun F => v F.card) (fun F => g F / κ)
    (fun _ => 0) N ((inv_pos.mpr (gpos ∅)).le.trans (hN ∅).1) (fun F _ => ⟨(inv_pos.mpr (gpos F)).le, (hN F).1⟩)
    (fun F _ => ⟨(div_pos (gpos F) (by linarith)).le, (hN F).2⟩) (by simp) (fun u hu _ => by
      rw [sum_empty, add_zero, ← sum_filter, ← sum_filter]
      refine ex _ ((filter_subset _ _).trans (filter_subset _ _)) _ ((filter_subset _ _).trans (filter_subset _ _))
        (dPQ.mono (filter_subset _ _) (filter_subset _ _)) fun X hX ⟨i, hi⟩ => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨j, hj⟩ := PQ X hX ⟨i, h1⟩
      have hij : i ≠ j := by rintro rfl; exact disjoint_left.mp dPQ h1 hj
      refine ⟨j, mem_filter.mpr ⟨hj, ?_⟩⟩
      have h3 := two X hX i j hij
      have h4 : κ ≤ g (X i) * g (X j) := by
        simp only [g]
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos (vpos _) (vpos _))]; exact h3
      refine h2.trans_le ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (gpos _) (by linarith)]; linarith)
  rw [sum_empty, add_zero] at int
  have back := ex Q (filter_subset _ _) P (filter_subset _ _) dPQ.symm QP
  have e1 : ∑ F ∈ P, v (F.card + 1) * (g F)⁻¹ = ∑ F ∈ P, v F.card := sum_congr rfl fun F _ => by
    simp only [g]; have := (vpos (F.card + 1)).ne'; have := (vpos F.card).ne'; field_simp
  have e2 : ∑ F ∈ Q, v F.card * (g F / κ) = (∑ F ∈ Q, v (F.card + 1)) / κ := by
    rw [sum_div]; refine sum_congr rfl fun F _ => ?_
    simp only [g]; have := (vpos F.card).ne'; field_simp
  rw [e1, e2, le_div_iff₀ (by linarith)] at int
  have P0 : P = ∅ := by
    by_contra hne
    have : 0 < ∑ F ∈ P, v F.card := sum_pos (fun F _ => vpos _) (nonempty_iff_ne_empty.mpr hne)
    nlinarith
  have size : ∀ F ∈ Piv e D, r * F.card = m - t := by
    intro F hF
    obtain ⟨X, hX, i, rfl⟩ := G.piv_crt hF
    refine le_antisymm ?_ ?_
    · by_contra hn
      have : X i ∈ P := mem_filter.mpr ⟨hF, not_le.mp hn⟩
      rw [P0] at this; exact absurd this (notMem_empty _)
    · by_contra hn
      obtain ⟨j, hj⟩ := QP X hX ⟨i, mem_filter.mpr ⟨hF, not_le.mp hn⟩⟩
      rw [P0] at hj; exact absurd hj (notMem_empty _)
  have hF₀ := size F₀ f1
  have all : ∀ F ∈ Piv e D, F.card = F₀.card := fun F hF =>
    Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) ((size F hF).trans hF₀.symm)
  have pos : 1 ≤ F₀.card := by
    by_contra hn
    rw [show F₀.card = 0 by omega] at hF₀; omega
  refine ⟨D, F₀.card, G, hB, pos, by omega, f2, all, ⟨F₀, f1⟩, fun I hI J hJ hIJ hne hX => ?_⟩
  have h1 := ex I hI J hJ hIJ hX
  have s1 : ∑ F ∈ I, v (F.card + 1) = I.card * v (F₀.card + 1) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun F hF => by rw [all F (hI hF)]
  have s2 : ∑ F ∈ J, v F.card = J.card * v F₀.card := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun F hF => by rw [all F (hJ hF)]
  rw [s1, s2] at h1
  have h2 : κ * (v F₀.card * v F₀.card) ≤ v (F₀.card + 1) * v (F₀.card + 1) := by
    obtain ⟨X, hX, i, hi⟩ := G.piv_crt f1
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
      by_contra hn; push Not at hn
      have := hn ⟨0, by omega⟩; have := hn ⟨1, by omega⟩
      simp_all
    have := two X hX i j hj
    rwa [all _ (G.crt_piv hX i), all _ (G.crt_piv hX j)] at this
  have v0 := vpos F₀.card; have v1 := vpos (F₀.card + 1)
  have h3 : v F₀.card < v (F₀.card + 1) := by
    by_contra hn
    have := mul_le_mul (not_lt.mp hn) (not_lt.mp hn) v1.le v0.le
    nlinarith [mul_pos v0 v0]
  have h4 : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hne
  have h5 : (I.card : ℝ) < J.card := by
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.mp hn) v0.le
    nlinarith
  exact_mod_cast h5
end Ma
