module

public import OddHulls.Interface

/-! Checks that the statements of A and C fit together: from the targets, every animal that is not one-sided is
bounded by a star or a triangle, with explicit constants. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls
open Real MeasureTheory
open EvenHulls (det dot gapAtom gapCross)
open Chains (rad)

theorem len_smul (z : ℝ) (x : Point) : len (z • x) = |z| * len x := by
  rw [len, len, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg z)]
  congr 1; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem len_add (x y : Point) : len (x + y) ≤ len x + len y := by
  have h : ∀ z : Point, len z = ‖(⟨z.1, z.2⟩ : ℂ)‖ := fun z => by
    rw [Complex.norm_def, Complex.normSq_mk, len]; congr 1; ring
  rw [h, h, h]
  exact norm_add_le (⟨x.1, x.2⟩ : ℂ) ⟨y.1, y.2⟩

theorem gauge_len {c : ℝ} (hc : 0 ≤ c) : Gauge fun z => c * len z :=
  ⟨fun x y => by nlinarith [len_add x y], fun z x => by simp only [len_smul]; ring⟩

theorem InPoly.neg {k : ℕ} (hk : 0 < k) {κ w : ℝ} {z : Point} (h : InPoly k κ w z) : InPoly k κ w (-z) := by
  intro j
  have := h (j + k)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have e : ((j + k : ℤ) + κ + 1 / 2) * Chains.ang k = (j + κ + 1 / 2) * Chains.ang k + π := by
    simp only [Chains.ang]; push_cast; field_simp; ring
  rw [e] at this
  simp only [unit, cos_add_pi, sin_add_pi, dot, Prod.fst_neg, Prod.snd_neg] at this ⊢
  linarith

theorem InPoly.add {k : ℕ} {κ w w' : ℝ} {z z' : Point} (h : InPoly k κ w z) (h' : InPoly k κ w' z') :
    InPoly k κ (w + w') (z + z') := by
  intro j
  have := h j; have := h' j
  simp only [dot, Prod.fst_add, Prod.snd_add] at *
  linarith

theorem phi_congr {M : ℕ} {N : Point → ℝ} {f g : ℕ → Point} (h : ∀ i < M, f i = g i) : phi M N f = phi M N g := by
  unfold phi gapCross
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [h i (Finset.mem_range.1 hi), h j ((Finset.mem_range.1 hj).trans (Finset.mem_range.1 hi))]

section
variable {m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}
  {y : Fin (m + 1) → Point} {μ : Fin m → Fin (m + 1) → ℝ} {k : ℕ}

/-- The vector of a moved edge lies in its mass times `Π`, whatever its sign in the walk. -/
theorem Nodes.edge (hk : 0 < k) (H : Nodes P u v h y μ k) (e : Fin m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    InPoly k (1 / 2) (mass u v μ e) (ε • (y (v e) - y (u e))) := by
  have := (H.half e _ (.inl rfl)).1.add ((H.half e _ (.inr rfl)).1.neg hk)
  rw [show halfEdge P u v y e (u e) + -halfEdge P u v y e (v e) = y (v e) - y (u e) by unfold halfEdge; abel] at this
  rcases hε with rfl | rfl
  · simpa [mass] using this
  · simpa [mass] using this.neg hk

theorem Walk.signs {M x p a b ε} (H : Walk k P σ u v M x p a b ε) (e : Fin m) : ε e = 1 ∨ ε e = -1 := by
  by_cases h : Far u v e (x 0)
  · exact .inr ((H.sign e).1 h)
  · exact .inl ((H.sign e).2 h)

/-- Walk, disc bound, masses and transfer together. `δ = s/2`. -/
theorem star_of_targets (hw : Target.walk) (hd : Target.disc) (ht : Target.transfer) (hm : Target.missing)
    (hb : Target.bipartite) (hk : 5 ≤ k) (ho : Odd k) (hA : Animal k P σ) (hT : Tree u v h k P σ)
    (h1 : ¬ OneSided k P σ) (hN : Nodes P u v h y μ k) {η W : ℝ} (hη : 0 < η) (hedge : ∀ e, η ≤ mass u v μ e)
    (hW : ∑ e, mass u v μ e ≤ W) :
    let N := fun z => 2 * (rad k + si k / 2) * len z
    let X := hull2 k P σ - discConst k (si k / 2)
    let path := ∀ i, (out u v h k i).card ≤ 2
    (∃ l : ℤ, Star k (1 / 2) N ⊤ (W - η) (alpha k * η ^ 2) (η • ray k (1 / 2) l) path X) ∨
      (¬ path ∧ Triangle k (1 / 2) N ⊤ W X) := by
  intro N X path
  obtain ⟨M, x, p, a, b, ε, H⟩ := hw k m P σ u v h hk ho hA hT
  have ht0 : 0 < Chains.ang k := by unfold Chains.ang; positivity
  have ht1 : Chains.ang k < π / 2 := by
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk
    unfold Chains.ang
    exact div_lt_div_of_pos_left pi_pos two_pos (by linarith)
  have hs : 0 ≤ si k := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hr : 0 ≤ rad k := by
    have : 0 < cos (Chains.ang k) := cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
    unfold Chains.rad; positivity
  have h3 := H.corners.three
  have hX : X ≤ phi M N (total a b fun e => ε e • (y (v e) - y (u e))) := by
    have := hd k (m + 1) P σ M x p (si k / 2) y hk ho hA H.corners (by linarith) fun g _ => hN.grid (x g)
    rw [phi_congr fun g hg => H.sum y g hg] at this
    exact sub_le_iff_le_add'.2 this
  have hmiss := hm k m P σ u v h M x p a b ε hk ho hA hT H h1
  have hbi := hb k m P σ u v h M x p a b ε hk ho hA hT H
  rcases ht k m M (1 / 2) η W _ N ⊤ a b (mass u v μ) _ hk ho (gauge_len (by linarith)) H.labels (by omega) hη
      trivial trivial (.inl rfl) (fun e => ⟨trivial, hη.le.trans (hedge e), hN.edge (by omega) e (H.signs e)⟩) hW (fun g hg => by
        obtain ⟨e, he⟩ := hmiss g hg
        refine ⟨Finset.univ.erase e, fun f hf => Finset.mem_erase.2 ⟨fun h => he (h ▸ hf), Finset.mem_univ f⟩, ?_⟩
        have := Finset.add_sum_erase Finset.univ (mass u v μ) (Finset.mem_univ e)
        linarith [hedge e]) with ⟨l, A, z, i, j, q, r, t1, t2, t3, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ |
      ⟨h2, a', b', c', i, j, l, t1, t2, t3, h4⟩
  · exact .inl ⟨l, A, z, i, j, q, r, t1, t2, t3, s1, s2, s3, s4, fun h => s5 (hbi h), s6, s7, s8, hX.trans s9⟩
  · exact .inr ⟨fun h => h2 (hbi h), a', b', c', i, j, l, t1, t2, t3, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, hX.trans h4.2.2.2.2⟩
end

/-- Here `q = W - h` with `W = cm - s(1-s)/c` and `h = (1-s)/(2c) + c/2`. -/
theorem star_seven (hn : Target.nodes_seven) (htr : Target.tree) (hw : Target.walk) (hd : Target.disc)
    (ht : Target.transfer) (hm : Target.missing) (hb : Target.bipartite) {k m : ℕ} {P : Fin (m + 1) → Point}
    {σ : Fin (m + 1) → ℤ} (hk : 7 ≤ k) (ho : Odd k) (h2 : 2 ≤ m) (hA : Animal k P σ) (h1 : ¬ OneSided k P σ) :
    let N := fun z => 2 * (rad k + si k / 2) * len z
    let X := hull2 k P σ - discConst k (si k / 2)
    let W := co k * m - si k * (1 - si k) / co k
    let η := leafMass k + co k / 2
    (∃ l : ℤ, Star k (1 / 2) N ⊤ (W - η) (alpha k * η ^ 2) (η • ray k (1 / 2) l) False X) ∨
      Triangle k (1 / 2) N ⊤ W X := by
  intro N X W η
  obtain ⟨u, v, h, hT⟩ := htr k m P σ (by omega) ho hA
  obtain ⟨y, μ, hN, he, hs⟩ := hn k m P σ u v h hk ho h2 hA hT
  have ht0 : 0 < Chains.ang k := by unfold Chains.ang; positivity
  have ht1 : Chains.ang k ≤ π / 7 := by unfold Chains.ang; gcongr; exact_mod_cast hk
  have hc : 0 < co k := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hη : 0 < η := by
    have : si k ≤ 1 := sin_le_one _
    have : 0 ≤ leafMass k := div_nonneg (by linarith) (by linarith)
    simp only [η]; linarith
  rcases star_of_targets hw hd ht hm hb (by omega) ho hA hT h1 hN hη he hs with ⟨l, A, z, i, j, q, r, t1, t2, t3, S⟩ | S
  · exact .inl ⟨l, A, z, i, j, q, r, t1, t2, t3, S.1, S.2.1, S.2.2.1, S.2.2.2.1, False.elim, S.2.2.2.2.2⟩
  · exact .inr S.2

/-- For pentagons `q = cm - .224 - 2(1-s)/(2c)`; paths give a star with one group and no triangle. -/
theorem star_five (hn : Target.nodes_five) (hw : Target.walk) (hd : Target.disc)
    (ht : Target.transfer) (hm : Target.missing) (hb : Target.bipartite) {m : ℕ} {P : Fin (m + 1) → Point}
    {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ} (h2 : 2 ≤ m) (hA : Animal 5 P σ)
    (hT : Tree u v h 5 P σ) (h1 : ¬ OneSided 5 P σ) :
    let N := fun z => 2 * (rad 5 + si 5 / 2) * len z
    let X := hull2 5 P σ - discConst 5 (si 5 / 2)
    let path := ∀ i, (out u v h 5 i).card ≤ 2
    let W := if path then co 5 * m - 224 / 1000 else co 5 * m - 286 / 1000
    let η := 2 * leafMass 5
    (∃ l : ℤ, Star 5 (1 / 2) N ⊤ (W - η) (alpha 5 * η ^ 2) (η • ray 5 (1 / 2) l) path X) ∨
      (¬ path ∧ Triangle 5 (1 / 2) N ⊤ W X) := by
  intro N X path W η
  obtain ⟨y, μ, hN, -, h3, h4, -⟩ := hn m P σ u v h h2 hA hT
  have ht0 : 0 < Chains.ang 5 := by unfold Chains.ang; positivity
  have ht1 : Chains.ang 5 = π / 5 := by simp [Chains.ang]
  have hc : 0 < co 5 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs : si 5 < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := Chains.ang 5 / 2) (y := π / 2)
      (by linarith [pi_pos]) le_rfl (by linarith [pi_pos])
    simpa [si] using this
  have hη : 0 < η := by
    have : 0 < leafMass 5 := div_pos (by linarith) (by linarith)
    simp only [η]; linarith
  refine star_of_targets hw hd ht hm hb le_rfl (by decide) hA hT h1 hN hη (fun e => ?_) ?_
  · have := (hN.half e _ (.inl rfl)).2
    have := (hN.half e _ (.inr rfl)).2
    simp only [η, mass]; linarith
  · by_cases hp : path
    · simpa only [W, ite_eq_left hp] using h3
    · simp only [W, ite_eq_right hp]
      apply h4
      by_contra hc
      exact hp fun i => by by_contra h; exact hc ⟨i, by omega⟩

end OddHulls
