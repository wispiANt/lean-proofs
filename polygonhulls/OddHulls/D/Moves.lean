module

public import OddHulls.D.Junction
public import OddHulls.D.Triangle
public import OddHulls.D.Small
public import OddHulls.A.NodesFive

/-! From the targets to stars: several missed edges (`all_miss`), one missed edge with freely chosen nodes
(`one_miss`), and the junction whose three shared sides touch all its corners (`junction_free`). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.A (Joins inc mem_inc dir_step out_eq dir_inj)

/-- Direction of an edge seen from one of its ends. -/
local notation "dr" => OddHulls.A.dir

variable {m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}
  {M : ℕ} {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} {a b : Fin m → ℕ} {ε : Fin m → ℝ}
  {y : Fin (m + 1) → Point} {μ : Fin m → Fin (m + 1) → ℝ}

/-- Hull area without the disc constant. -/
abbrev rest (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ) : ℝ := hull2 5 P σ - discConst 5 (si 5 / 2)

theorem phi_le (hd : Target.disc) (A : Animal 5 P σ) (W : Walk 5 P σ u v M x p a b ε) (y' : Fin (m + 1) → Point)
    (hg : ∀ g < M, GridNode 5 (si 5 / 2) (P (x g)) (y' (x g))) :
    rest P σ ≤ phi M N5 (total a b fun e => ε e • (y' (v e) - y' (u e))) := by
  have h1 := si_bd
  have := hd 5 (m + 1) P σ M x p (si 5 / 2) y' le_rfl (by decide) A W.corners (by linarith) hg
  rw [phi_congr fun g hg => W.sum y' g hg] at this
  exact sub_le_iff_le_add'.2 this

theorem star_up {k : ℕ} {κ : ℝ} {N : Point → ℝ} {G : AddSubgroup ℝ} {q extra : ℝ} {f : Point} {one : Prop} {X Y : ℝ}
    (hXY : X ≤ Y) (hS : Star k κ N G q extra f one Y) : Star k κ N G q extra f one X := by
  obtain ⟨W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hX⟩ := hS
  exact ⟨W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hXY.trans hX⟩

theorem leaf_pos : 0 ≤ leafMass 5 := by have := lm_bd; linarith

theorem edge_ge (N : Nodes P u v h y μ 5) (e : Fin m) : 0.726542 ≤ mass u v μ e := by
  have h1 := (N.half e _ (.inl rfl)).2; have h2 := (N.half e _ (.inr rfl)).2; have := lm_bd
  unfold mass; linarith

/-- Every gap misses mass at least `η`. -/
theorem all_miss (ht : Target.transfer) (hd : Target.disc) (A : Animal 5 P σ) (W : Walk 5 P σ u v M x p a b ε)
    (N : Nodes P u v h y μ 5) {η V : ℝ} (hη : 0 < η) (hV : ∑ e, mass u v μ e ≤ V)
    (hS : ∀ g < M, ∃ S : Finset (Fin m), (∀ e, Uses a b e g → e ∈ S) ∧ ∑ e ∈ S, mass u v μ e ≤ V - η) :
    (∃ l : ℤ, Star 5 (1 / 2) N5 ⊤ (V - η) (alpha 5 * η ^ 2) (η • ray 5 (1 / 2) l) (Bipartite a b) (rest P σ)) ∨
      (¬ Bipartite a b ∧ Triangle 5 (1 / 2) N5 ⊤ V (rest P σ)) := by
  have hX := phi_le hd A W y fun g _ => N.grid (x g)
  have h3 := W.corners.three
  rcases ht 5 m M (1 / 2) η V _ N5 ⊤ a b (mass u v μ) _ le_rfl (by decide) β5_gauge W.labels (by omega) hη
      trivial trivial (.inl rfl) (fun e => ⟨trivial, by have := edge_ge N e; linarith, N.edge (by omega) e (W.signs e)⟩) hV hS with
    ⟨l, H⟩ | ⟨h2, a', b', c', i, j, l, t1, t2, t3, s1, s2, s3, s4, s5⟩
  · exact .inl ⟨l, star_up hX H⟩
  · exact .inr ⟨h2, a', b', c', i, j, l, t1, t2, t3, s1, s2, s3, s4, hX.trans s5⟩

/-- A gap misses only `e₀`. The nodes `y'` may be any with the disc bound. -/
theorem one_miss (hdir : Target.direct) (hd : Target.disc) (A : Animal 5 P σ) (W : Walk 5 P σ u v M x p a b ε)
    (y' : Fin (m + 1) → Point) (hy : ∀ g < M, GridNode 5 (si 5 / 2) (P (x g)) (y' (x g))) {g : ℕ} (hg : g < M) {e₀ : Fin m}
    (h0 : ¬ Uses a b e₀ g) (h1 : ∀ e, e ≠ e₀ → Uses a b e g) {w : Fin m → ℝ} {q : ℝ}
    (hw : ∀ e, e ≠ e₀ → 0 ≤ w e ∧ InPoly 5 (1 / 2) (w e) (ε e • (y' (v e) - y' (u e))))
    (hq : ∑ e ∈ Finset.univ.erase e₀, w e ≤ q) :
    Star 5 (1 / 2) N5 ⊤ q 0 (ε e₀ • (y' (v e₀) - y' (u e₀))) (Bipartite a b) (rest P σ) :=
  star_up (phi_le hd A W y' hy) (hdir 5 m M (1 / 2) q N5 ⊤ a b w _ g e₀ le_rfl (by decide) β5_gauge W.labels hg h0
    (fun e he => ⟨h1 e he, trivial, hw e he⟩) trivial hq)

theorem mass_joins {e : Fin m} {i j : Fin (m + 1)} (H : Joins u v e i j) : mass u v μ e = μ e i + μ e j := by
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

theorem mid_joins {e : Fin m} {i j : Fin (m + 1)} (H : Joins u v e i j) (z : Point) :
    (1 / 2 : ℝ) • (P (u e) + P (v e)) - z = (1 / 2 : ℝ) • (P i + P j) - z := by
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [add_comm]

theorem cast_iff {a b : ℤ} : (a : ZMod (2 * 5)) = b ↔ (a - b) % 10 = 0 := by
  rw [ZMod.intCast_eq_intCast_iff]; unfold Int.ModEq; push_cast; omega

/-- A direction in the tree belongs to an edge and to a neighbour. -/
theorem out_edge (T : Tree u v h 5 P σ) {i : Fin (m + 1)} {d : ℤ} (hd : (d : ZMod (2 * 5)) ∈ out u v h 5 i) :
    ∃ e z, Joins u v e i z ∧ Step 5 P σ i d z ∧ (dr u h 5 i e : ZMod (2 * 5)) = d := by
  rw [out_eq T, Finset.mem_image] at hd
  obtain ⟨e, he, hde⟩ := hd
  obtain ⟨z, hz⟩ := mem_inc.1 he
  exact ⟨e, z, hz, step_mod (dir_step le_rfl (by decide) T hz) (by have := cast_iff.1 hde; omega), hde⟩

/-- Data of a leaf. -/
theorem leaf_data (T : Tree u v h 5 P σ) (N : Nodes P u v h y μ 5) {e₀ : Fin m} {i j : Fin (m + 1)} (H : Joins u v e₀ i j)
    (hj : (out u v h 5 j).card = 1) : μ e₀ j = leafMass 5 ∧ y j = P j + (si 5 / 2) • (P i - P j) ∧
      ∀ e z, Joins u v e j z → (dr u h 5 j e : ZMod (2 * 5)) = dr u h 5 j e₀ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hj
  have mem : ∀ e z, Joins u v e j z → (dr u h 5 j e : ZMod (2 * 5)) = c := fun e z hz => by
    have : (dr u h 5 j e : ZMod (2 * 5)) ∈ out u v h 5 j := by
      rw [out_eq T]; exact Finset.mem_image_of_mem _ (mem_inc.2 ⟨z, hz⟩)
    rwa [hc, Finset.mem_singleton] at this
  have h0 := mem e₀ i H.symm
  obtain ⟨h1, h2⟩ := N.leaf j (dr u h 5 j e₀) (by rw [hc, h0])
  have st := (dir_step le_rfl (by decide) T H.symm).2.2
  refine ⟨h2 e₀ (by rcases H with ⟨-, h⟩ | ⟨h, -⟩; exacts [.inr h, .inl h]), ?_, fun e z hz => by rw [mem e z hz, h0]⟩
  rw [h1, st, add_sub_cancel_left]

/-- An edge at a cell `i` whose node was moved by `J`. -/
theorem moved_edge (N : Nodes P u v h y μ 5) {e : Fin m} {i z : Fin (m + 1)} (H : Joins u v e i z) {U J : Point} (hU : P z = P i + U)
    {w : ℝ} (hw : InPoly 5 (1 / 2) w ((1 / 2 : ℝ) • U - J)) {y' : Fin (m + 1) → Point} (hi : y' i = P i + J) (hz : y' z = y z)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : InPoly 5 (1 / 2) (w + μ e z) (ε • (y' (v e) - y' (u e))) := by
  have h1 := (N.half e z (by rcases H with ⟨-, h⟩ | ⟨h, -⟩; exacts [.inr h, .inl h])).1
  rw [halfEdge, mid_joins H] at h1
  have h2 := hw.add (h1.neg (by omega))
  rw [show (1 / 2 : ℝ) • U - J + -((1 / 2 : ℝ) • (P i + P z) - y z) = y' z - y' i by rw [hi, hz, hU]; module] at h2
  have h3 := h2.neg (by omega)
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hε with rfl | rfl
  · rwa [one_smul]
  · rwa [neg_one_smul]
  · rwa [one_smul, ← neg_sub]
  · rwa [neg_one_smul, neg_sub]

/-- Lower bound for the mass at the junction in direction `d ± 1`. -/
theorem mu_low (N : Nodes P u v h y μ 5) {e : Fin m} {i z : Fin (m + 1)} (H : Joins u v e i z) {d τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hU : P z = P i + unit ((d + τ : ℤ) * ang 5)) (hi : y i = P i + (si 5 / 2) • unit (d * ang 5)) : 0.39429 ≤ μ e i := by
  have h1 := (N.half e i (by rcases H with ⟨h, -⟩ | ⟨-, h⟩; exacts [.inl h, .inr h])).1 (d + τ - 1)
  rw [halfEdge, mid_joins H, hU, hi, show (((d + τ - 1 : ℤ) : ℝ) + 1 / 2 + 1 / 2) * ang 5 = (d + τ : ℤ) * ang 5 by push_cast; ring,
    show (1 / 2 : ℝ) • (P i + (P i + unit ((d + τ : ℤ) * ang 5))) - (P i + (si 5 / 2) • unit (d * ang 5)) =
      (1 / 2 : ℝ) • unit ((d + τ : ℤ) * ang 5) - (si 5 / 2) • unit (d * ang 5) by module,
    show dot ((1 / 2 : ℝ) • unit ((d + τ : ℤ) * ang 5) - (si 5 / 2) • unit (d * ang 5)) (unit ((d + τ : ℤ) * ang 5)) =
      1 / 2 * dot (unit ((d + τ : ℤ) * ang 5)) (unit ((d + τ : ℤ) * ang 5)) -
      si 5 / 2 * dot (unit (d * ang 5)) (unit ((d + τ : ℤ) * ang 5)) by simp [dot]; ring, dot_unit, dot_unit, sub_self, cos_zero,
    show (d : ℝ) * ang 5 - (d + τ : ℤ) * ang 5 = -(τ * ang 5) by push_cast; ring, cos_neg,
    show cos (τ * ang 5) = cos (ang 5) by rcases hτ with rfl | rfl <;> simp, cos5] at h1
  have b1 := si_bd; have b2 := co_bd; have b4 := si_sq
  rw [b4] at h1
  have e1 : si 5 / 2 * (1 - 2 * ((1 - 2 * si 5) / 4)) = si 5 / 4 + (1 - 2 * si 5) / 8 := by linear_combination (1 / 2 : ℝ) * b4
  rw [e1] at h1
  by_contra hc
  have := mul_le_mul_of_nonneg_left (not_le.1 hc).le (show 0 ≤ co 5 by linarith)
  linarith

/-- All corners of a junction with sides `d - 1, d + 1, d + 5` lie on shared sides, so it has no hull corner. -/
theorem junction_free (W : Walk 5 P σ u v M x p a b ε) {i z₁ z₂ z₃ : Fin (m + 1)} {d : ℤ} (h1 : Step 5 P σ i (d - 1) z₁)
    (h2 : Step 5 P σ i (d + 1) z₂) (h3 : Step 5 P σ i (d + 5) z₃) : ∀ g < M, x g ≠ i := by
  intro g hg hx
  have hc := W.corners.index g hg.le
  rw [hx] at hc
  have key : ∀ (q s : ℤ) (z : Fin (m + 1)), (s = 1 ∨ s = -1) → Step 5 P σ i q z → (p g - (q - s)) % 10 = 0 → False := by
    intro q s z hs hq hp
    have e1 : unit (p g * ang 5) = unit ((q - s : ℤ) * ang 5) := by
      have := OddHulls.A.unit_period (k := 5) le_rfl (a := p g) (b := q - s) (by unfold Int.ModEq; push_cast; omega)
      exact this
    have e2 : unit ((q : ℝ) * ang 5) = rad 5 • (unit ((q - s : ℤ) * ang 5) + unit ((q + s : ℤ) * ang 5)) := by
      have hr : rad 5 * (2 * cos (ang 5)) = 1 := by
        have h1 := si_sq; have h2 := si_bd
        rw [rad, cos5, h1, one_div, inv_mul_cancel₀ (by linarith)]
      have hcs : cos (s * ang 5) = cos (ang 5) := by rcases hs with rfl | rfl <;> simp
      have a1 : ((q - s : ℤ) : ℝ) * ang 5 = q * ang 5 - s * ang 5 := by push_cast; ring
      have a2 : ((q + s : ℤ) : ℝ) * ang 5 = q * ang 5 + s * ang 5 := by push_cast; ring
      ext
      · simp only [unit, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        rw [a1, a2, cos_sub, cos_add, hcs]; linear_combination (-cos (q * ang 5)) * hr
      · simp only [unit, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        rw [a1, a2, sin_sub, sin_add, hcs]; linear_combination (-sin (q * ang 5)) * hr
    have e3 : unit ((q + s + 5 : ℤ) * ang 5) = -unit ((q + s : ℤ) * ang 5) := by
      exact_mod_cast OddHulls.A.unit_mul_k (k := 5) le_rfl (q + s)
    have mem : corner 5 P x p g ∈ tile 5 (P z) (σ z) := by
      have := OddHulls.A.vert_mem (k := 5) (P z) (z := σ z) (j := q + s + 5) (by have := hq.1; have := hq.2.1; omega)
      rw [corner, hx, e1]
      rw [e3, hq.2.2, e2] at this
      rwa [show P i + rad 5 • unit ((q - s : ℤ) * ang 5) = P i + rad 5 • (unit ((q - s : ℤ) * ang 5) + unit ((q + s : ℤ) * ang 5)) +
        rad 5 • -unit ((q + s : ℤ) * ang 5) by module, hq.2.2, e2]
    have := W.corners.owner g hg z mem
    exact OddHulls.A.Step.ne hq (by rw [this, hx])
  have := h1.1; have := h2.1
  have h0 : (p g - d) % 10 = 0 ∨ (p g - d) % 10 = 2 ∨ (p g - d) % 10 = 4 ∨ (p g - d) % 10 = 6 ∨ (p g - d) % 10 = 8 := by omega
  rcases h0 with h | h | h | h | h
  · exact key _ 1 _ (.inl rfl) h2 (by omega)
  · exact key _ (-1) _ (.inr rfl) h2 (by omega)
  · exact key _ 1 _ (.inl rfl) h3 (by omega)
  · exact key _ (-1) _ (.inr rfl) h3 (by omega)
  · exact key _ 1 _ (.inl rfl) h1 (by omega)

end OddHulls.D
