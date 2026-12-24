module

public import OddHulls.Fit
public import OddHulls.C.Item
public import OddHulls.C.Transfer

/-! Stars with whole masses for every animal that is not one-sided, `n ≥ 3`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open EvenHulls (det dot gapAtom gapCross)

/-- An edge, a unit vector in a lattice direction, lies in the hull of the lattice directions. -/
theorem unit_inPoly {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (h : ℤ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    InPoly k 0 1 (ε • unit (h * ang k)) := fun j => by
  rw [dot_smul_left, mul_one]
  have e : dot (unit (h * ang k)) (unit ((j + 0 + 1 / 2) * ang k)) = cos (((2 * (h - j) - 1 : ℤ) : ℝ) * (ang k / 2)) := by
    simp only [dot, unit]; rw [← cos_sub]; congr 1; push_cast; ring
  rw [e]
  rcases hε with rfl | rfl
  · rw [one_mul]; exact cos_odd_le hk ⟨h - j - 1, by ring⟩
  · have h1 := cos_odd_le hk (y := 2 * (h - j) - 1 + 2 * k) ⟨h - j - 1 + k, by ring⟩
    rw [show ((2 * (h - j) - 1 + 2 * k : ℤ) : ℝ) * (ang k / 2) = ((2 * (h - j) - 1 : ℤ) : ℝ) * (ang k / 2) + k * ang k by push_cast; ring,
      mul_ang hk, cos_add_pi] at h1
    linarith

/-- Transfer with whole masses on `K` lines, for any norm and any vectors of the edges. -/
theorem whole_star (hm : Target.missing) {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ}
    {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ} {M : ℕ} {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} {a b : Fin m → ℕ} {ε : Fin m → ℝ}
    (hk : 5 ≤ k) (ho : Odd k) (hA : Animal k P σ) (hT : Tree u v h k P σ) (H : Walk k P σ u v M x p a b ε) (h1 : ¬ OneSided k P σ)
    {K : ℕ} (hK : 5 ≤ K) (hKo : Odd K) {N : Point → ℝ} (hN : Gauge N) {y : Fin m → Point} (hy : ∀ e, InPoly K 0 1 (y e)) {X : ℝ}
    (hX : X ≤ phi M N (total a b y)) :
    (∃ (l : ℤ) (one : Prop), (one ↔ Bipartite a b) ∧ Star K 0 N (AddSubgroup.zmultiples 1) ((m : ℝ) - 1) 0 (ray K 0 l) one X) ∨
      (¬ Bipartite a b ∧ Triangle K 0 N (AddSubgroup.zmultiples 1) m X) := by
  have h3 := H.corners.three
  have hmiss := hm k m P σ u v h M x p a b ε hk ho hA hT H h1
  have one_mem : (1 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := AddSubgroup.mem_zmultiples 1
  have m_mem : (m : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩
  rcases transfer K m M 0 1 m 0 N (AddSubgroup.zmultiples 1) a b (fun _ => 1) _ hK hKo hN H.labels
      (by omega) one_pos one_mem m_mem (.inr ⟨rfl, fun g hg h0 => by
        obtain ⟨n, rfl⟩ := Check.nat_of_mem hg h0.le
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)⟩)
      (fun e => ⟨one_mem, zero_le_one, hy e⟩) (by simp) (fun g hg => by
        obtain ⟨e, he⟩ := hmiss g hg
        refine ⟨Finset.univ.erase e, fun f hf => Finset.mem_erase.2 ⟨fun h => he (h ▸ hf), Finset.mem_univ f⟩, ?_⟩
        have := Finset.add_sum_erase Finset.univ (fun _ : Fin m => (1 : ℝ)) (Finset.mem_univ e)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this ⊢
        linarith) with ⟨l, A, z, i, j, q, r, t1, t2, t3, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ |
      ⟨h0, a', b', c', i, j, l, t1, t2, t3, h4⟩
  · refine .inl ⟨l, _, Iff.rfl, A, z, i, j, q, r, t1, t2, t3, s1, s2, s3, s4, s5, s6, s7, s8, hX.trans ?_⟩
    rwa [one_smul] at s9
  · exact .inr ⟨h0, a', b', c', i, j, l, t1, t2, t3, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, hX.trans h4.2.2.2.2⟩

/-- Contact bound, walk and transfer with whole masses, together with the tree and the walk. -/
theorem unit_walk (htr : Target.tree) (hw : Target.walk) (hcb : Target.contact) (hm : Target.missing)
    {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} (hk : 5 ≤ k) (ho : Odd k) (hA : Animal k P σ) (h1 : ¬ OneSided k P σ) :
    let X := hull2 k P σ - cell2 k
    ∃ u v h M x p a b ε, Tree u v h k P σ ∧ Walk k P σ u v M x p a b ε ∧
      ((∃ (l : ℤ) (one : Prop), (one ↔ Bipartite a b) ∧
        Star k 0 (contactNorm k) (AddSubgroup.zmultiples 1) ((m : ℝ) - 1) 0 (ray k 0 l) one X) ∨
      (¬ Bipartite a b ∧ Triangle k 0 (contactNorm k) (AddSubgroup.zmultiples 1) m X)) := by
  intro X
  obtain ⟨u, v, h, hT⟩ := htr k m P σ hk ho hA
  obtain ⟨M, x, p, a, b, ε, H⟩ := hw k m P σ u v h hk ho hA hT
  have hX : X ≤ phi M (contactNorm k) (total a b fun e => ε e • (P (v e) - P (u e))) := by
    have := hcb k (m + 1) P σ M x p hk ho hA H.corners
    rw [phi_congr fun g hg => H.sum P g hg] at this
    exact sub_le_iff_le_add'.2 this
  have hedge : ∀ e, InPoly k 0 1 (ε e • (P (v e) - P (u e))) := fun e => by
    rw [(hT.step e).2.2, add_sub_cancel_left]; exact unit_inPoly hk ho (h e) (H.signs e)
  exact ⟨u, v, h, M, x, p, a, b, ε, hT, H, whole_star hm hk ho hA hT H h1 hk ho (gauge_wnorm hk) hedge hX⟩

theorem unit_star (htr : Target.tree) (hw : Target.walk) (hcb : Target.contact) (hm : Target.missing)
    {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} (hk : 5 ≤ k) (ho : Odd k) (hA : Animal k P σ) (h1 : ¬ OneSided k P σ) :
    let X := hull2 k P σ - cell2 k
    (∃ (l : ℤ) (one : Prop), Star k 0 (contactNorm k) (AddSubgroup.zmultiples 1) ((m : ℝ) - 1) 0 (ray k 0 l) one X) ∨
      Triangle k 0 (contactNorm k) (AddSubgroup.zmultiples 1) m X := by
  obtain ⟨u, v, h, M, x, p, a, b, ε, -, -, ⟨l, o, -, S⟩ | ⟨-, T⟩⟩ := unit_walk htr hw hcb hm hk ho hA h1
  · exact .inl ⟨l, o, S⟩
  · exact .inr T

end OddHulls.C
