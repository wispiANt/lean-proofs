module

public import FixedProof.Compose.Term

@[expose] public section

/-! The two kinds of step of a list on one side: the new label comes from the prefix, or from the labels that are used by neither. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N M : ℕ} {ι : Type*} [Fintype ι]
variable {κ : Fin N → ι → ℝ} {H : (ι → ℝ) → ℝ} {C : ℝ} {P Q R : Finset (Fin N)} {φ ψ : Finset (Fin N) → ℝ} {p : ℝ} {d : Fin N → ℝ} {s a A : ℝ}

theorem asl {x y a b : ℝ} (h : |x| ≤ a) (h' : |y| ≤ b) : |x - y| ≤ a + b := (abs_sub x y).trans (add_le_add h h')

theorem smul_dn {x a c : ℝ} {ν : ι → ℝ} (h : |x| ≤ a) (hν : ‖ν‖ ≤ c) : ‖x • ν‖ ≤ a * c := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul h hν (norm_nonneg _) ((abs_nonneg _).trans h)

/-- the second-order error in a mean -/
theorem tay (hH : Bw 3 H C) (Xf w : Equiv.Perm (Fin N) → ι → ℝ) {b : ℝ} (hw : ∀ π, ‖w π‖ ≤ b) :
    |avg N 0 fun π => φ (π • P) * ψ (π • R) * (H (Xf π + w π) - H (Xf π) - fderiv ℝ H (Xf π) (w π))| ≤
      C * b ^ 2 * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R)) := by
  have C0 := hH.C0
  have b0 := (norm_nonneg _).trans (hw 1)
  refine (abs_avg_le _).trans ((avg_mono (g := fun π => C * b ^ 2 * (|φ (π • P)| * |ψ (π • R)|)) fun π _ => ?_).trans ?_)
  · rw [abs_mul, abs_mul, mul_comm (C * b ^ 2)]
    refine mul_le_mul_of_nonneg_left ((hH.taylor (n := 1) _ _).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw π) 2) C0
  · rw [avg_mul]
    refine mul_le_mul_of_nonneg_left ((avg_mul_le_sqrt _ _).trans ?_) (by positivity)
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left (n2_le_n4 _) (Real.sqrt_nonneg _)

theorem n4_card (h : R.card = Q.card) : (n4 fun π : Equiv.Perm (Fin N) => ψ (π • R)) = n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q) := by
  unfold n4
  rw [avg_card R fun Z => ψ Z ^ 4, avg_card Q fun Z => ψ Z ^ 4, h]

theorem inv5 {B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hN : 0 < N) {k : ℕ} (hk : k ≤ 5) (hB : p ^ k * N ≤ B) : 1 / B ≤ 1 / (p ^ 5 * N) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hp1 hk) N0.le).trans hB)

/-- the new label comes from outside the prefix -/
theorem stepOut (hs : 0 ≤ s) (hA : 0 ≤ A) (hm : Mom d s) (ha : ∀ z, |d z| ≤ A / √N) (hN : 0 < N) (hp : 0 < p) (hp1 : p ≤ 1) (hκ : ∀ q, ‖κ q‖ ≤ 1) (hH : Bw 3 H C)
    {e u : Fin N} (he : e ∈ Q) (heP : e ∉ P) (hu : u ∉ Q) (huP : u ∉ P) {Z Z' : Finset (Fin N)} (hZ : p * N ≤ Z.card) (hZ' : p * N ≤ Z'.card)
    (hZQ : ∀ w ∈ Z, w ∈ Q ∧ w ∉ P) (hZQ' : ∀ w ∈ Z', w ∉ Q ∧ w ∉ P) (x0 : ι → ℝ) :
    |avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u (Q.erase e))) * H (xs x0 d κ π)| ≤
      300 * (1 + A) ^ 2 * (1 + s) * C * (1 / (p ^ 5 * N)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q)) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have C0 := hH.C0
  set a := A / √N with had
  have a2 : a ^ 2 = A ^ 2 * (1 / N) := by rw [had, div_pow, Real.sq_sqrt N0.le]; ring
  set T := √(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q) with hT
  have T0 : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) (n4_nonneg _)
  set w : Equiv.Perm (Fin N) → ι → ℝ := fun π => d (π u) • (κ e - κ u) + d (π e) • (κ u - κ e) with hw
  have n2 : ∀ q q', ‖κ q - κ q'‖ ≤ 2 := fun q q' => (norm_sub_le _ _).trans (by linarith [hκ q, hκ q'])
  have key : (avg N 0 fun π => φ (π • P) * ψ (π • insert u (Q.erase e)) * H (xs x0 d κ π)) =
      avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π + w π) := by
    rw [← avg_mul_right (all_mem (Equiv.swap e u))]
    refine avg_congr fun π _ => ?_
    have e1 : (π * Equiv.swap e u) • insert u (Q.erase e) = π • Q := by
      rw [mul_smul]; congr 1
      ext z
      rw [mem_smul_iff, Equiv.swap_inv, mem_insert, mem_erase]
      by_cases h1 : z = e
      · subst h1; simp [he]
      · by_cases h2 : z = u
        · subst h2; rw [Equiv.swap_apply_right]; simp [hu, Ne.symm h1]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
    rw [swap_smul (by simp [heP, huP]), e1, xs_swap]
    congr 2; simp only [hw]; module
  have hX : ∀ q z, ∀ π : Equiv.Perm (Fin N), ‖xs x0 d κ (π * Equiv.swap q z) - xs x0 d κ π‖ ≤ 8 * a := fun q z π => by
    rw [xs_swap, add_sub_cancel_left]
    have := smul_dn (asl (ha (π z)) (ha (π q))) (n2 q z)
    have a0 : 0 ≤ a := (abs_nonneg _).trans (ha q)
    linarith
  have t1 := dlin (φ := φ) (ψ := ψ) (P := P) (R := Q) hs hm ha hN hp hH hZ (fun w hw => by simp [heP, (hZQ w hw).2]) (fun w hw => by simp [he, (hZQ w hw).1]) (fun z _ π => hX e z π)
    (ν := κ u - κ e) ((n2 _ _).trans (by norm_num))
  have t2 := dlin (φ := φ) (ψ := ψ) (P := P) (R := Q) hs hm ha hN hp hH hZ' (fun w hw => by simp [huP, (hZQ' w hw).2]) (fun w hw => by simp [hu, (hZQ' w hw).1]) (fun z _ π => hX u z π)
    (ν := κ e - κ u) ((n2 _ _).trans (by norm_num))
  have t3 := tay (φ := φ) (ψ := ψ) (P := P) (R := Q) hH (xs x0 d κ) w (b := 4 * a) fun π => by
    have := norm_add_le (d (π u) • (κ e - κ u)) (d (π e) • (κ u - κ e))
    have := smul_dn (ha (π u)) (n2 e u); have := smul_dn (ha (π e)) (n2 u e)
    simp only [hw]; linarith
  have split : (avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u (Q.erase e))) * H (xs x0 d κ π)) =
      -((avg N 0 fun π => φ (π • P) * ψ (π • Q) * (H (xs x0 d κ π + w π) - H (xs x0 d κ π) - fderiv ℝ H (xs x0 d κ π) (w π))) +
        (avg N 0 fun π => φ (π • P) * ψ (π • Q) * (fderiv ℝ H (xs x0 d κ π) (d (π e) • (κ u - κ e)))) +
        avg N 0 fun π => φ (π • P) * ψ (π • Q) * (fderiv ℝ H (xs x0 d κ π) (d (π u) • (κ e - κ u)))) := by
    have : (avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u (Q.erase e))) * H (xs x0 d κ π)) =
        (avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π)) - avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π + w π) := by
      rw [← key, ← avg_sub]; congr 1; funext π; ring
    rw [this, ← avg_add, ← avg_add, ← avg_sub, ← neg_one_mul, ← avg_mul]
    congr 1; funext π; simp only [hw, map_add]; ring
  have i1 : 1 / (N : ℝ) ≤ 1 / (p ^ 5 * N) := inv5 (k := 0) hp hp1 hN (by norm_num) (by simp)
  have i2 : 1 / (p * N) ≤ 1 / (p ^ 5 * N) := inv5 (k := 1) hp hp1 hN (by norm_num) (by simp)
  rw [split, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t3 t1)) t2).trans ?_)
  set q5 := 1 / (p ^ 5 * N) with hq5
  have q0 : 0 ≤ q5 := by positivity
  have j1 : a ^ 2 ≤ A ^ 2 * q5 := a2.trans_le (mul_le_mul_of_nonneg_left i1 (sq_nonneg _))
  have j2 : 1 / (p * N) * s ≤ q5 * s := mul_le_mul_of_nonneg_right i2 hs
  have CT : 0 ≤ C * T := mul_nonneg C0 T0
  calc _ = C * T * (112 * a ^ 2 + 12 * (1 / (p * N) * s)) := by ring
    _ ≤ C * T * (112 * (A ^ 2 * q5) + 12 * (q5 * s)) := by gcongr
    _ = C * T * q5 * (112 * A ^ 2 + 12 * s) := by ring
    _ ≤ C * T * q5 * (300 * (1 + A) ^ 2 * (1 + s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg CT q0)
        nlinarith [mul_nonneg hA hs, mul_nonneg (sq_nonneg A) hs]
    _ = _ := by ring

variable {t : Fin M ↪ Fin N} {X Y : Finset (Fin M)} {α β γ : ι → ℝ} {k : ι}

omit [Fintype ι] in
/-- the labels at `e`, `u₀` are exchanged with the labels at `v`, `u` -/
theorem relab (hPQ : Disjoint P Q) {e u₀ u v : Fin N} (he : e ∈ Q) (hu₀ : u₀ ∈ P) (uP : u ∈ P) (vQ : v ∈ Q) (x0 : ι → ℝ) :
    (avg N 0 fun π => φ (π • P) * ψ (π • insert u₀ (Q.erase e)) * H (xs x0 d κ π)) =
      avg N 0 fun π => φ (π • P) * ψ (π • insert u (Q.erase v)) *
        H (xs x0 d κ π + (d (π v) - d (π e)) • (κ e - κ v) + (d (π u) - d (π u₀)) • (κ u₀ - κ u)) := by
  classical
  have uQ : u ∉ Q := disjoint_left.mp hPQ uP
  have vP : v ∉ P := disjoint_right.mp hPQ vQ
  have eP : e ∉ P := disjoint_right.mp hPQ he
  have u₀Q : u₀ ∉ Q := disjoint_left.mp hPQ hu₀
  rw [← avg_mul_right (all_mem (Equiv.swap e v * Equiv.swap u₀ u))]
  refine avg_congr fun π _ => ?_
  have e1 : (π * (Equiv.swap e v * Equiv.swap u₀ u)) • insert u₀ (Q.erase e) = π • insert u (Q.erase v) := by
    rw [mul_smul]; congr 1
    rw [smul_eq, image_insert, image_erase (Equiv.injective _), ← smul_eq]
    have h1 : (Equiv.swap e v * Equiv.swap u₀ u) u₀ = u := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne] <;> rintro rfl <;> contradiction
    have h2 : (Equiv.swap e v * Equiv.swap u₀ u) e = v := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := u₀) (b := u) (x := e) (by rintro rfl; contradiction) (by rintro rfl; contradiction), Equiv.swap_apply_left]
    rw [h1, h2, swap_smul (by simp [u₀Q, uQ])]
    congr 2
    have := swap_smul (P := Q) (q := e) (w := v) (by simp [he, vQ]) 1
    simpa using this
  have e2 : (π * (Equiv.swap e v * Equiv.swap u₀ u)) • P = π • P := by
    rw [← mul_assoc, swap_smul (by simp [hu₀, uP]), swap_smul (by simp [eP, vP])]
  have e3 : (π * Equiv.swap e v) u = π u := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] <;> intro h <;> [exact uQ (h ▸ he); exact uQ (h ▸ vQ)]
  have e4 : (π * Equiv.swap e v) u₀ = π u₀ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] <;> intro h <;> [exact u₀Q (h ▸ he); exact u₀Q (h ▸ vQ)]
  rw [e1, e2, ← mul_assoc, xs_swap, xs_swap, e3, e4]

set_option maxHeartbeats 1000000 in
/-- the new label comes from the prefix -/
theorem stepIn (h : Cls p t X Y P Q κ α β γ k) (hPQ : Disjoint P Q) (hMN : p * N ≤ M) (h2 : 2 ≤ p * M)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hm : Mom d s) (ha : ∀ z, |d z| ≤ A / √N) (hN : 0 < N) (hκ : ∀ q, ‖κ q‖ ≤ 1) (hH : Wt 3 H C)
    {e u₀ : Fin N} (he : e ∈ Q) (hu₀ : u₀ ∈ P) (x0 : ι → ℝ) :
    |avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u₀ (Q.erase e))) * H (xs x0 d κ π)| ≤
      300 * (1 + A) ^ 2 * (1 + s) * C * (1 / (p ^ 5 * N)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q)) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have M0 : (0 : ℝ) < M := by exact_mod_cast h.hM
  have hp := h.hp
  have C0 := hH.C0
  have hp1 : p ≤ 1 := by
    have : (X.card : ℝ) ≤ M := by exact_mod_cast (card_le_univ X).trans_eq (Fintype.card_fin M)
    have := h.cX.trans this
    nlinarith
  have cx := h.cX; have cy := h.cY; have cz := h.cZ
  obtain ⟨u', hu'⟩ : X.Nonempty := card_pos.mp (by exact_mod_cast (show (0 : ℝ) < X.card by linarith))
  obtain ⟨v', hv'⟩ : Y.Nonempty := card_pos.mp (by exact_mod_cast (show (0 : ℝ) < Y.card by linarith))
  set u := t u' with hu
  set v := t v' with hv
  have uP : u ∈ P := (h.hP _).mpr hu'
  have vQ : v ∈ Q := (h.hQ _).mpr hv'
  have uQ : u ∉ Q := disjoint_left.mp hPQ uP
  have vP : v ∉ P := disjoint_right.mp hPQ vQ
  have eP : e ∉ P := disjoint_right.mp hPQ he
  have u₀Q : u₀ ∉ Q := disjoint_left.mp hPQ hu₀
  set R := insert u (Q.erase v) with hR
  have cR : R.card = Q.card := by
    rw [hR, card_insert_of_notMem fun h => uQ (mem_erase.mp h).2, card_erase_of_mem vQ]
    have := card_pos.mpr ⟨v, vQ⟩; omega
  set a := A / √N with had
  have a0 : 0 ≤ a := by positivity
  have a2 : a ^ 2 = A ^ 2 * (1 / N) := by rw [had, div_pow, Real.sq_sqrt N0.le]; ring
  set T := √(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q) with hT
  have T0 : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) (n4_nonneg _)
  set X2 : Equiv.Perm (Fin N) → ι → ℝ := fun π => xs x0 d κ π + (d (π u) - d (π v)) • (β - γ) with hX2
  set w : Equiv.Perm (Fin N) → ι → ℝ := fun π => d (π v) • (κ e - κ v + (β - γ)) + d (π e) • (κ v - κ e) + d (π u₀) • (κ u - κ u₀) + d (π u) • (κ u₀ - κ u - (β - γ)) with hw
  have n2 : ∀ q q', ‖κ q - κ q'‖ ≤ 2 := fun q q' => (norm_sub_le _ _).trans (by linarith [hκ q, hκ q'])
  have nβ := h.n1
  have n3 : ‖κ e - κ v + (β - γ)‖ ≤ 3 := (norm_add_le _ _).trans (by linarith [n2 e v])
  have n3' : ‖κ u₀ - κ u - (β - γ)‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [n2 u₀ u])
  have key : (avg N 0 fun π => φ (π • P) * ψ (π • insert u₀ (Q.erase e)) * H (xs x0 d κ π)) =
      avg N 0 fun π => φ (π • P) * ψ (π • R) * H (X2 π + w π) := by
    rw [relab hPQ he hu₀ uP vQ]
    refine avg_congr fun π _ => ?_
    congr 2; simp only [hw, hX2]; module
  have hX : ∀ q z, ∀ π : Equiv.Perm (Fin N), ‖X2 (π * Equiv.swap q z) - X2 π‖ ≤ 8 * a := fun q z π => by
    have e : X2 (π * Equiv.swap q z) - X2 π = (d (π z) - d (π q)) • (κ q - κ z) +
        ((d ((π * Equiv.swap q z) u) - d ((π * Equiv.swap q z) v)) - (d (π u) - d (π v))) • (β - γ) := by
      simp only [hX2]; rw [xs_swap]; module
    rw [e]
    have g1 := smul_dn (asl (ha (π z)) (ha (π q))) (n2 q z)
    have g2 := smul_dn (asl (asl (ha ((π * Equiv.swap q z) u)) (ha ((π * Equiv.swap q z) v))) (asl (ha (π u)) (ha (π v)))) nβ
    exact (norm_add_le _ _).trans (by linarith)
  have pp : 0 < p ^ 2 / 2 := by positivity
  have pM : p ^ 2 / 2 * N ≤ p * M / 2 := by nlinarith [mul_le_mul_of_nonneg_left hMN hp.le]
  -- the four labels
  have t1 : |avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π v) • (κ e - κ v + (β - γ))))| ≤
      3 * (C * (2 * (8 * a ^ 2 + 1 / (p ^ 2 / 2 * N) * s)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R))) := by
    refine dlin hs hm ha hN pp hH.bw (Z := ((X ∪ Y)ᶜ).map t) ?_ (fun z hz => ?_) (fun z hz => ?_) (fun z _ π => hX v z π) n3
    · have h1 : ((((X ∪ Y)ᶜ).map t).card : ℝ) = M - X.card - Y.card := by
        have := card_union_of_disjoint h.hd
        rw [card_map, card_compl, Fintype.card_fin, Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin M)), this]; push_cast; ring
      rw [h1]; linarith
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      simp only [mem_compl, mem_union, not_or] at hi
      exact iff_of_false vP (by rw [h.hP]; exact hi.1)
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      simp only [mem_compl, mem_union, not_or] at hi
      refine iff_of_false ?_ ?_
      · simp only [hR, mem_insert, mem_erase, not_or, ne_eq, not_true, false_and, not_false_iff, and_true]
        rintro h; exact uQ (h ▸ vQ)
      · simp only [hR, mem_insert, mem_erase, not_or, h.hQ, not_and]
        exact ⟨fun h => hi.1 (t.injective h ▸ hu'), fun _ => hi.2⟩
  have t2 : |avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π e) • (κ v - κ e)))| ≤
      3 * (C * (2 * (8 * a ^ 2 + 1 / (p ^ 2 / 2 * N) * s)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R))) := by
    by_cases hev : e = v
    · rw [hev, sub_self]
      simp only [smul_zero, map_zero, mul_zero, avg_const, abs_zero]
      have := n4_nonneg fun π : Equiv.Perm (Fin N) => ψ (π • R)
      positivity
    refine dlin hs hm ha hN pp hH.bw (Z := (Y.erase v').map t) ?_ (fun z hz => ?_) (fun z hz => ?_) (fun z _ π => hX e z π) ((n2 _ _).trans (by norm_num))
    · rw [card_map, card_erase_of_mem hv', Nat.cast_sub (card_pos.mpr ⟨v', hv'⟩), Nat.cast_one]; linarith
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      exact iff_of_false eP (by rw [h.hP]; exact disjoint_right.mp h.hd (mem_erase.mp hi).2)
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      refine iff_of_true (mem_insert_of_mem (mem_erase.mpr ⟨hev, he⟩)) (mem_insert_of_mem (mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (t.injective h), ?_⟩))
      rw [h.hQ]; exact (mem_erase.mp hi).2
  have t3 : |avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π u₀) • (κ u - κ u₀)))| ≤
      3 * (C * (2 * (8 * a ^ 2 + 1 / (p ^ 2 / 2 * N) * s)) * (√(avg N 0 fun π => φ (π • P) ^ 2) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R))) := by
    by_cases hev : u₀ = u
    · rw [hev, sub_self]
      simp only [smul_zero, map_zero, mul_zero, avg_const, abs_zero]
      have := n4_nonneg fun π : Equiv.Perm (Fin N) => ψ (π • R)
      positivity
    refine dlin hs hm ha hN pp hH.bw (Z := (X.erase u').map t) ?_ (fun z hz => ?_) (fun z hz => ?_) (fun z _ π => hX u₀ z π) ((n2 _ _).trans (by norm_num))
    · rw [card_map, card_erase_of_mem hu', Nat.cast_sub (card_pos.mpr ⟨u', hu'⟩), Nat.cast_one]; linarith
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      exact iff_of_true hu₀ (by rw [h.hP]; exact (mem_erase.mp hi).2)
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      refine iff_of_false ?_ ?_
      · simp only [hR, mem_insert, mem_erase, not_or]; exact ⟨hev, fun h => u₀Q h.2⟩
      · simp only [hR, mem_insert, mem_erase, not_or, h.hQ]
        exact ⟨fun h => (mem_erase.mp hi).1 (t.injective h), fun h' => disjoint_left.mp h.hd (mem_erase.mp hi).2 h'.2⟩
  have t4 : |avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π u) • (κ u₀ - κ u - (β - γ))))| ≤
      3 * (2 * (C + C * Real.pi) * (√(avg N 0 fun π => φ (π • P) ^ 2) * (2 * (2 * a / (p ^ 2 * √M) + 1 / (p * M) * s) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • Q)))) := by
    have := core2 h hu' hv' (hH.2.2 ((3 : ℝ)⁻¹ • (κ u₀ - κ u - (β - γ))) (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)) ha x0 φ ψ
    have h4 := this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hold hs hm _ (by positivity) (by positivity) _) (Real.sqrt_nonneg _)) (by positivity))
    rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 3 by norm_num)] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [← abs_of_pos (show (0 : ℝ) < 3 by norm_num), ← abs_mul, ← avg_mul, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    congr 1; congr 1; funext π
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have t5 := tay (φ := φ) (ψ := ψ) (P := P) (R := R) hH.bw X2 w (b := 12 * a) fun π => by
    have g1 := smul_dn (ha (π v)) n3; have g2 := smul_dn (ha (π e)) (n2 v e)
    have g3 := smul_dn (ha (π u₀)) (n2 u u₀); have g4 := smul_dn (ha (π u)) n3'
    have := norm_add_le (d (π v) • (κ e - κ v + (β - γ)) + d (π e) • (κ v - κ e) + d (π u₀) • (κ u - κ u₀)) (d (π u) • (κ u₀ - κ u - (β - γ)))
    have := norm_add_le (d (π v) • (κ e - κ v + (β - γ)) + d (π e) • (κ v - κ e)) (d (π u₀) • (κ u - κ u₀))
    have := norm_add_le (d (π v) • (κ e - κ v + (β - γ))) (d (π e) • (κ v - κ e))
    simp only [hw]; linarith
  have t6 := (core1 h hu' hv' hH (d := d) x0 φ ψ).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (n2_le_n4 _) (Real.sqrt_nonneg _)) (by positivity))
  rw [n4_card cR, ← hT] at t1 t2 t3 t5
  rw [← hT] at t6
  have split : (avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u₀ (Q.erase e))) * H (xs x0 d κ π)) =
      (avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π) - φ (π • P) * ψ (π • R) * H (X2 π)) -
      ((avg N 0 fun π => φ (π • P) * ψ (π • R) * (H (X2 π + w π) - H (X2 π) - fderiv ℝ H (X2 π) (w π))) +
        (avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π v) • (κ e - κ v + (β - γ))))) +
        (avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π e) • (κ v - κ e)))) +
        (avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π u₀) • (κ u - κ u₀)))) +
        avg N 0 fun π => φ (π • P) * ψ (π • R) * (fderiv ℝ H (X2 π) (d (π u) • (κ u₀ - κ u - (β - γ))))) := by
    have : (avg N 0 fun π => φ (π • P) * (ψ (π • Q) - ψ (π • insert u₀ (Q.erase e))) * H (xs x0 d κ π)) =
        (avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π)) - avg N 0 fun π => φ (π • P) * ψ (π • R) * H (X2 π + w π) := by
      rw [← key, ← avg_sub]; congr 1; funext π; ring
    rw [this, ← avg_add, ← avg_add, ← avg_add, ← avg_add, ← avg_sub, ← avg_sub]
    congr 1; funext π; simp only [hw, map_add]; ring
  have i1 : 1 / (N : ℝ) ≤ 1 / (p ^ 5 * N) := inv5 (k := 0) hp hp1 hN (by norm_num) (by simp)
  have i2 : 1 / (p ^ 2 * N) ≤ 1 / (p ^ 5 * N) := inv5 (k := 2) hp hp1 hN (by norm_num) (by simp)
  have i3 : 1 / (p ^ 4 * M) ≤ 1 / (p ^ 5 * N) := inv5 (k := 5) hp hp1 hN le_rfl (by nlinarith [mul_le_mul_of_nonneg_left hMN (pow_nonneg hp.le 4)])
  have i4 : 1 / (p * M) ≤ 1 / (p ^ 5 * N) := inv5 (k := 2) hp hp1 hN (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_left hMN hp.le])
  have i5 : 1 / (p ^ 2 * (√M * √N)) ≤ 1 / (p ^ 5 * N) := inv5 (k := 3) hp hp1 hN (by norm_num) (by
    have : p * √N ≤ √M := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt N0.le]
      nlinarith [mul_le_mul_of_nonneg_right hp1 (mul_nonneg hp.le N0.le)]
    have h1 := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg N)
    rw [mul_assoc, Real.mul_self_sqrt N0.le] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg p)])
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add t6 ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add t5 t1)) t2)) t3)) t4))).trans ?_)
  set q5 := 1 / (p ^ 5 * N) with hq5
  have q0 : 0 ≤ q5 := by positivity
  have j1 : a ^ 2 ≤ A ^ 2 * q5 := a2.trans_le (mul_le_mul_of_nonneg_left i1 (sq_nonneg _))
  have j2 : 1 / (p ^ 2 / 2 * N) * s ≤ 2 * q5 * s := by
    refine mul_le_mul_of_nonneg_right ?_ hs
    calc _ = 2 * (1 / (p ^ 2 * N)) := by field_simp
      _ ≤ _ := by linarith
  have j3 : 2 * a / (p ^ 2 * √M) ≤ 2 * A * q5 := by
    calc _ = 2 * A * (1 / (p ^ 2 * (√M * √N))) := by rw [had]; field_simp
      _ ≤ _ := by gcongr
  have j4 : 1 / (p * M) * s ≤ q5 * s := mul_le_mul_of_nonneg_right i4 hs
  have CT : 0 ≤ C * T := mul_nonneg C0 T0
  have hπ := Real.pi_lt_four
  calc _ = C * T * (1 / (p ^ 4 * M) * (1 + Real.pi) + 144 * a ^ 2 + 18 * (8 * a ^ 2 + 1 / (p ^ 2 / 2 * N) * s) +
          12 * (1 + Real.pi) * (2 * a / (p ^ 2 * √M) + 1 / (p * M) * s)) := by rw [hT]; ring
    _ ≤ C * T * (q5 * (1 + 4) + 144 * (A ^ 2 * q5) + 18 * (8 * (A ^ 2 * q5) + 2 * q5 * s) + 12 * (1 + 4) * (2 * A * q5 + q5 * s)) := by
        have := Real.pi_pos; gcongr
    _ = C * T * q5 * (5 + 288 * A ^ 2 + 96 * s + 120 * A) := by ring
    _ ≤ C * T * q5 * (300 * (1 + A) ^ 2 * (1 + s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg CT q0)
        nlinarith [mul_nonneg hA hs, mul_nonneg (sq_nonneg A) hs]
    _ = _ := by ring

end Last.Comp
