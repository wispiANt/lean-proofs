module

public import OddHulls.D.Moves

/-! All cases for `n ≥ 15`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real Relation
open Chains (ang rad)
open EvenHulls (det dot)
open OddHulls.A (Joins inc mem_inc dir_step out_eq dir_inj)

local notation "dr" => OddHulls.A.dir

variable {m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}
  {M : ℕ} {x : ℕ → Fin (m + 1)} {p : ℕ → ℤ} {a b : Fin m → ℕ} {ε : Fin m → ℝ}
  {y : Fin (m + 1) → Point} {μ : Fin m → Fin (m + 1) → ℝ}

theorem co_m (hm : 14 ≤ m) : 13.314 ≤ co 5 * m := by
  have h1 := co_bd; have h2 : (14 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem alpha_sq {η E : ℝ} (h : 0.307769 * η ^ 2 ≤ E) : alpha 5 * η ^ 2 ≤ E :=
  (mul_le_mul_of_nonneg_right alpha_bd.2 (sq_nonneg η)).trans h

/-- `f` of an edge, up to sign. -/
theorem vec_joins {e : Fin m} {i j : Fin (m + 1)} (H : Joins u v e i j) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (y : Fin (m + 1) → Point) :
    ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧ ε • (y (v e) - y (u e)) = ε' • (y j - y i) := by
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ε, hε, rfl⟩
  · exact ⟨-ε, by rcases hε with rfl | rfl <;> simp, by module⟩

/-! ### Every gap misses two edges -/

theorem miss_two (ht : Target.transfer) (hd : Target.disc) (hm : 14 ≤ m) (A : Animal 5 P σ) (W : Walk 5 P σ u v M x p a b ε)
    (N : Nodes P u v h y μ 5) (h2 : ∀ g < M, ∃ e e', e ≠ e' ∧ ¬ Uses a b e g ∧ ¬ Uses a b e' g)
    (hV : ∑ e, mass u v μ e ≤ co 5 * m - 286 / 1000 ∨ Bipartite a b ∧ ∑ e, mass u v μ e ≤ co 5 * m - 224 / 1000) :
    hull2 5 P σ ≤ five (m + 1) := by
  have hc := co_m hm
  have hS : ∀ V, ∑ e, mass u v μ e ≤ V → ∀ g < M, ∃ S : Finset (Fin m), (∀ e, Uses a b e g → e ∈ S) ∧
      ∑ e ∈ S, mass u v μ e ≤ V - 1.44 := fun V hV g hg => by
    obtain ⟨e, e', hne, h1, h2⟩ := h2 g hg
    refine ⟨(Finset.univ.erase e).erase e', fun f hf => ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h2 (h ▸ hf), fun h => h1 (h ▸ hf)⟩
    · have s1 := Finset.add_sum_erase Finset.univ (mass u v μ) (Finset.mem_univ e)
      have s2 := Finset.add_sum_erase (Finset.univ.erase e) (mass u v μ)
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ e'⟩)
      have := edge_ge N e; have := edge_ge N e'
      linarith
  have ex : alpha 5 * 1.44 ^ 2 ≤ (638191 : ℕ) / 10 ^ 6 := alpha_sq (by norm_num)
  rcases hV with hV | ⟨hb, hV⟩
  · rcases all_miss ht hd A W N (by norm_num) hV (hS _ hV) with ⟨l, H⟩ | ⟨-, H⟩
    · exact ray_star two_ray two_run (by norm_num) (fun h => by simp at h) hm (by norm_num) (by norm_num) H (by linarith)
        (by push_cast; linarith) ex
    · exact triangle_lt hm (by linarith) H
  · rcases all_miss ht hd A W N (by norm_num) hV (hS _ hV) with ⟨l, H⟩ | ⟨h, -⟩
    · exact ray_star two_ray path_two_run (by norm_num) (fun _ => hb) hm (by norm_num) (by norm_num) H (by linarith)
        (by push_cast; linarith) ex
    · exact absurd hb h

/-! ### Three consecutive sides at the junction -/

theorem consecutive (ht : Target.transfer) (hd : Target.disc) (hm : 14 ≤ m) (A : Animal 5 P σ) (W : Walk 5 P σ u v M x p a b ε)
    (N : Nodes P u v h y μ 5) (h1 : ∀ g < M, ∃ e, ¬ Uses a b e g) (hV : ∑ e, mass u v μ e ≤ co 5 * m - 448 / 1000) :
    hull2 5 P σ ≤ five (m + 1) := by
  have hc := co_m hm
  rcases all_miss ht hd A W N (η := 0.72) (by norm_num) hV (fun g hg => by
      obtain ⟨e, h1⟩ := h1 g hg
      refine ⟨Finset.univ.erase e, fun f hf => Finset.mem_erase.2 ⟨fun h => h1 (h ▸ hf), Finset.mem_univ f⟩, ?_⟩
      have s1 := Finset.add_sum_erase Finset.univ (mass u v μ) (Finset.mem_univ e)
      have := edge_ge N e
      linarith) with ⟨l, H⟩ | ⟨-, H⟩
  · exact ray_star cons_ray cons_run (by norm_num) (fun h => by simp at h) hm (by norm_num) (by norm_num) H (by linarith)
      (by push_cast; linarith) (alpha_sq (by norm_num))
  · exact triangle_lt hm (by linarith) H

/-! ### A path with one missed edge -/

/-- The neighbour of the leaf of the missed edge has degree 2. -/
theorem deg_two (T : Tree u v h 5 P σ) (A : Animal 5 P σ) (hm : 14 ≤ m) {e₀ : Fin m} {i j : Fin (m + 1)} (H : Joins u v e₀ i j)
    (hj : (out u v h 5 j).card = 1) : (out u v h 5 i).card ≠ 1 := by
  intro hi
  have one : ∀ {l l' : Fin (m + 1)}, Joins u v e₀ l l' → (out u v h 5 l).card = 1 → ∀ e z, Joins u v e l z → z = l' := by
    intro l l' H hl e z hz
    rw [OddHulls.A.card_out le_rfl (by decide) A T, Finset.card_eq_one] at hl
    obtain ⟨f, hf⟩ := hl
    have h1 : e ∈ inc u v l := mem_inc.2 ⟨z, hz⟩
    have h2 : e₀ ∈ inc u v l := mem_inc.2 ⟨l', H⟩
    rw [hf, Finset.mem_singleton] at h1 h2
    subst h1; subst h2
    exact hz.other H
  have reach : ∀ z, z = i ∨ z = j := fun z => by
    have := T.linked i z
    induction this with
    | refl => exact .inl rfl
    | tail _ hs ih =>
      obtain ⟨e, he⟩ := hs
      rcases ih with rfl | rfl
      · exact .inr (one H hi e _ he)
      · exact .inl (one H.symm hj e _ he)
  have : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j} := fun z _ => by simpa using reach z
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at this; omega

theorem path_one (hdir : Target.direct) (hd : Target.disc) (hm : 14 ≤ m) (A : Animal 5 P σ) (T : Tree u v h 5 P σ)
    (W : Walk 5 P σ u v M x p a b ε) (N : Nodes P u v h y μ 5) (hb : Bipartite a b) (hp : ∀ l, (out u v h 5 l).card ≤ 2)
    {g : ℕ} (hg : g < M) {e₀ : Fin m} (h0 : ¬ Uses a b e₀ g) (h1 : ∀ e, e ≠ e₀ → Uses a b e g) {i j : Fin (m + 1)}
    (H : Joins u v e₀ i j) (hj : (out u v h 5 j).card = 1) (hV : ∑ e, mass u v μ e ≤ co 5 * m - 224 / 1000) :
    hull2 5 P σ ≤ five (m + 1) := by
  have hc := co_m hm
  have hi : (out u v h 5 i).card = 2 := by
    have h1 := deg_two T A hm H hj
    have h2 := hp i
    have h3 : 0 < (out u v h 5 i).card := by
      rw [OddHulls.A.card_out le_rfl (by decide) A T]; exact Finset.card_pos.2 ⟨e₀, mem_inc.2 ⟨j, H⟩⟩
    omega
  have hms : mass u v μ e₀ = leafMass 5 + co 5 / 2 := by
    rw [mass_joins H, (leaf_data T N H hj).1, N.two i hi e₀ (by rcases H with ⟨h, -⟩ | ⟨-, h⟩; exacts [.inl h, .inr h])]; ring
  have hl := lm_up
  have S := one_miss hdir hd A W y (fun g _ => N.grid (x g)) hg h0 h1 (w := mass u v μ) (q := co 5 * m - 1.062798)
    (fun e _ => ⟨by have := edge_ge N e; linarith, N.edge (by omega) e (W.signs e)⟩) (by
      have s1 := Finset.add_sum_erase Finset.univ (mass u v μ) (Finset.mem_univ e₀)
      rw [hms] at s1; linarith)
  obtain ⟨l, S⟩ := star_vertex le_rfl β5_gauge (N.edge (by omega) e₀ (W.signs e₀)) S
  rw [hms] at S
  exact ray_star one_ray one_run (by norm_num) (fun _ => hb) hm (by linarith) (by push_cast; linarith) S (by linarith)
    (by norm_num) (by norm_num)

/-! ### Sides `d - 1, d + 1, d + 5` at the junction -/

/-- The extra leaf hangs at `d + 5`. -/
theorem opposite (hdir : Target.direct) (hd : Target.disc) (hm : 14 ≤ m) (A : Animal 5 P σ) (T : Tree u v h 5 P σ)
    (W : Walk 5 P σ u v M x p a b ε) (N : Nodes P u v h y μ 5) {g : ℕ} (hg : g < M) {e₀ : Fin m} (h0 : ¬ Uses a b e₀ g)
    (h1 : ∀ e, e ≠ e₀ → Uses a b e g) {i j : Fin (m + 1)} (H : Joins u v e₀ i j) (hj : (out u v h 5 j).card = 1)
    (hV : ∑ e, mass u v μ e ≤ co 5 * m - 286 / 1000) {d : ℤ} (hU : P j = P i + unit ((d + 5 : ℤ) * ang 5))
    (hi : y i = P i + (si 5 / 2) • unit (d * ang 5)) (hμ : μ e₀ i = (1 + si 5) / (2 * co 5)) :
    hull2 5 P σ ≤ five (m + 1) := by
  have hc := co_m hm
  obtain ⟨l1, l2, -⟩ := leaf_data T N H hj
  have hms : 1.051462 ≤ mass u v μ e₀ := by
    have b1 := co_bd
    have e : mass u v μ e₀ = 1 / co 5 := by
      rw [mass_joins H, l1, hμ, leafMass]; have : co 5 ≠ 0 := by linarith
      field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]; linarith
  have S := one_miss hdir hd A W y (fun g _ => N.grid (x g)) hg h0 h1 (w := mass u v μ) (q := co 5 * m - 1.337462)
    (fun e _ => ⟨by have := edge_ge N e; linarith, N.edge (by omega) e (W.signs e)⟩) (by
      have s1 := Finset.add_sum_erase Finset.univ (mass u v μ) (Finset.mem_univ e₀)
      linarith)
  obtain ⟨ε', hε', e⟩ := vec_joins H (W.signs e₀) y
  have hn : unit ((d + 5 : ℤ) * ang 5) = -unit (d * ang 5) := by exact_mod_cast OddHulls.A.unit_mul_k (k := 5) le_rfl d
  rw [e, l2, hi, hU, hn, show ε' • (P i + -unit (d * ang 5) + (si 5 / 2) • (P i - (P i + -unit (d * ang 5))) -
    (P i + (si 5 / 2) • unit (d * ang 5))) = (-ε') • unit (d * ang 5) by module] at S
  exact opp_star (by rcases hε' with rfl | rfl <;> simp) hm S (by linarith) le_rfl

/-- The extra leaf hangs at `d + τ`, `τ = ±1`. -/
theorem special (hdir : Target.direct) (hd : Target.disc) (hm : 14 ≤ m) (A : Animal 5 P σ) (T : Tree u v h 5 P σ)
    (W : Walk 5 P σ u v M x p a b ε) (N : Nodes P u v h y μ 5) {g : ℕ} (hg : g < M) {e₀ : Fin m} (h0 : ¬ Uses a b e₀ g)
    (h1 : ∀ e, e ≠ e₀ → Uses a b e g) {i j : Fin (m + 1)} (H : Joins u v e₀ i j) (hj : (out u v h 5 j).card = 1)
    (hV : ∑ e, mass u v μ e ≤ co 5 * m - 286 / 1000) {d τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hU : P j = P i + unit ((d + τ : ℤ) * ang 5)) (hi : y i = P i + (si 5 / 2) • unit (d * ang 5))
    (free : ∀ g < M, x g ≠ i) {e₁ e₂ : Fin m} {z₁ z₂ : Fin (m + 1)} (H1 : Joins u v e₁ i z₁) (H2 : Joins u v e₂ i z₂)
    (n01 : e₀ ≠ e₁) (n02 : e₀ ≠ e₂) (n12 : e₁ ≠ e₂) (hU1 : P z₁ = P i + unit ((d - τ : ℤ) * ang 5))
    (hU2 : P z₂ = P i + unit ((d + 5 : ℤ) * ang 5)) (hinc : ∀ e z, Joins u v e i z → e = e₀ ∨ e = e₁ ∨ e = e₂)
    (hμ : μ e₂ i = (1 + si 5) / (2 * co 5)) : hull2 5 P σ ≤ five (m + 1) := by
  have hc := co_m hm
  obtain ⟨l1, -, -⟩ := leaf_data T N H hj
  have hij : i ≠ j := H.ne T.linked
  -- the only edge at `j` is `e₀`
  have honly : ∀ e z, Joins u v e j z → e = e₀ := fun e z hz => by
    rw [OddHulls.A.card_out le_rfl (by decide) A T, Finset.card_eq_one] at hj
    obtain ⟨f, hf⟩ := hj
    have h1 : e ∈ inc u v j := mem_inc.2 ⟨z, hz⟩
    have h2 : e₀ ∈ inc u v j := mem_inc.2 ⟨i, H.symm⟩
    rw [hf, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  -- new nodes
  let y' : Fin (m + 1) → Point := fun l => if l = i then P i + nodeJ d τ else if l = j then P i + nodeL d τ else y l
  have yi : y' i = P i + nodeJ d τ := by simp [y']
  have yj : y' j = P i + nodeL d τ := by simp [y', hij.symm]
  have yl : ∀ l, l ≠ i → l ≠ j → y' l = y l := fun l h1 h2 => by simp [y', h1, h2]
  have grid : ∀ g < M, GridNode 5 (si 5 / 2) (P (x g)) (y' (x g)) := fun g hg => by
    by_cases hx : x g = j
    · rw [hx, yj]
      refine .inr ⟨d + 7 * τ, ?_⟩
      rw [hU, nodeL]; module
    · rw [yl _ (free g hg) hx]; exact N.grid _
  -- new masses
  let w : Fin m → ℝ := fun e => mass u v μ e + ((if e = e₁ then 0.09207 - μ e₁ i else 0) + if e = e₂ then 0.89375 - μ e₂ i else 0)
  have pos : ∀ e z, Joins u v e i z → 0 ≤ μ e z := fun e z hz => by
    have := (N.half e z (by rcases hz with ⟨-, h⟩ | ⟨h, -⟩; exacts [.inr h, .inl h])).2
    have := lm_bd; linarith
  have w1 : w e₁ = 0.09207 + μ e₁ z₁ := by simp only [w, n12, ite_true, ite_false]; rw [mass_joins H1]; ring
  have w2 : w e₂ = 0.89375 + μ e₂ z₂ := by simp only [w, n12.symm, ite_true, ite_false]; rw [mass_joins H2]; ring
  have hw : ∀ e, e ≠ e₀ → 0 ≤ w e ∧ InPoly 5 (1 / 2) (w e) (ε e • (y' (v e) - y' (u e))) := by
    intro e he
    by_cases h1 : e = e₁
    · subst h1
      rw [w1]
      refine ⟨by have := pos _ _ H1; linarith, moved_edge N H1 hU1 (mass_one d τ hτ) yi ?_ (W.signs _)⟩
      exact yl _ (H1.ne T.linked).symm fun h => he (honly _ i (h ▸ H1.symm))
    by_cases h2 : e = e₂
    · subst h2
      rw [w2]
      refine ⟨by have := pos _ _ H2; linarith, moved_edge N H2 hU2 (mass_two d τ hτ) yi ?_ (W.signs _)⟩
      exact yl _ (H2.ne T.linked).symm fun h => he (honly _ i (h ▸ H2.symm))
    have hwe : w e = mass u v μ e := by simp only [w, h1, h2, ite_false]; ring
    have not_i : ∀ z z', Joins u v e z z' → z ≠ i := fun z z' hz hzi => by
      rcases hinc e z' (hzi ▸ hz) with h | h | h
      exacts [he h, h1 h, h2 h]
    have not_j : ∀ z z', Joins u v e z z' → z ≠ j := fun z z' hz hzj => he (honly e z' (hzj ▸ hz))
    rw [hwe, yl _ (not_i _ _ (.inl ⟨rfl, rfl⟩)) (not_j _ _ (.inl ⟨rfl, rfl⟩)), yl _ (not_i _ _ (.inr ⟨rfl, rfl⟩)) (not_j _ _ (.inr ⟨rfl, rfl⟩))]
    exact ⟨by have := edge_ge N e; linarith, N.edge (by omega) e (W.signs e)⟩
  have hsum : ∑ e ∈ Finset.univ.erase e₀, w e ≤ co 5 * m - 1.1402 := by
    have s1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ e₀)
    have s2 : ∑ e, w e = ∑ e, mass u v μ e + ((0.09207 - μ e₁ i) + (0.89375 - μ e₂ i)) := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have s3 : w e₀ = mass u v μ e₀ := by simp only [w, n01, n02, ite_false]; ring
    rw [s2, s3, mass_joins H, l1] at s1
    have k0 := mu_low N H hτ hU hi
    have k1 := mu_low N H1 (d := d) (τ := -τ) (by rcases hτ with rfl | rfl <;> simp) (by rw [hU1]; rfl) hi
    have k2 := fork_bd; rw [← hμ] at k2
    have k3 := lm_bd
    linarith
  have S := one_miss hdir hd A W y' grid hg h0 h1 hw hsum
  obtain ⟨ε', hε', e⟩ := vec_joins H (W.signs e₀) y'
  rw [e, yi, yj, show ε' • (P i + nodeL d τ - (P i + nodeJ d τ)) = ε' • (nodeL d τ - nodeJ d τ) by module] at S
  exact spec_star hτ hε' hm S (by linarith) le_rfl

end OddHulls.D
