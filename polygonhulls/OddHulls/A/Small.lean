module

public import OddHulls.A.Polygon
public import OddHulls.A.Contact

/-! Up to three cells every animal is one-sided. For three cells `a - c - b` the tips of `a` and `b` are hull corners.
On the short way between them no hull corner belongs to `c`, so some hull side leads from `a` to `b`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real MeasureTheory Set Relation
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

section
variable {k n : ℕ} {P : Fin n → Point} {σ : Fin n → ℤ}

theorem dot_add (w a b : Point) : dot w (a + b) = dot w a + dot w b := by simp [dot]; ring
theorem dot_smul' (w a : Point) (c : ℝ) : dot w (c • a) = c * dot w a := by simp [dot]; ring

/-- A strict maximum of a linear functional on the hull is one of the corners. -/
theorem top_corner {M : ℕ} {x : ℕ → Fin n} {p : ℕ → ℤ} (C : Corners k P σ M x p) {q w : Point} (hq : q ∈ hull k P σ)
    (h : ∀ z ∈ hull k P σ, z ≠ q → dot w z < dot w q) : ∃ g < M, corner k P x p g = q := by
  by_contra! hn
  rw [← C.hull] at hq
  have : corner k P x p '' Iio M ⊆ {z | dot w z < dot w q} := by
    rintro _ ⟨g, hg, rfl⟩
    exact h _ (tile_hull _ (Corners.mem_tile C (le_of_lt hg))) (hn g hg)
  have hlt : dot w q < dot w q := convexHull_min this (convex_halfSpace_lt (dot_lin w) _) hq
  exact lt_irrefl _ hlt

theorem dot_self_unit (x : ℝ) : dot (unit x) (unit x) = 1 := by rw [dot_unit, sub_self, cos_zero]

theorem tip_vertex (hk : 5 ≤ k) (q : Point) (h j : ℤ) : q + rad k • unit (j * ang k) = q + rad k • unit (h * ang k) ∨
    dot (unit (h * ang k)) (q + rad k • unit (j * ang k)) < dot (unit (h * ang k)) (q + rad k • unit (h * ang k)) := by
  obtain ⟨_, _, s0, _, _, hc, _, hr, _⟩ := ang_facts hk
  have ct : cos (ang k) < 1 := by nlinarith
  have e : (j : ℝ) * ang k = h * ang k + ((j - h : ℤ) : ℝ) * ang k := by push_cast; ring
  rcases cos_multiple hk (j - h) with ⟨c1, c2⟩ | c1
  · left
    have : unit (j * ang k) = unit (h * ang k) := by
      rw [e]; simp only [unit, cos_add, sin_add, c1, c2]; ext <;> simp
    rw [this]
  · right
    rw [dot_add, dot_smul', dot_add, dot_smul', dot_self_unit, dot_unit, ← cos_neg (h * ang k - j * ang k),
      show -(h * ang k - j * ang k) = ((j - h : ℤ) : ℝ) * ang k by push_cast; ring]
    nlinarith

/-- The tip of a cell that is farthest in the direction of its step from `c`. -/
theorem tip_max (hk : 5 ≤ k) (A : Animal k P σ) {a c : Fin n} {h : ℤ} (S : Step k P σ c h a)
    (near : ∀ i, i ≠ a → i ≠ c → ∃ h', Step k P σ c h' i) :
    ∀ z ∈ hull k P σ, z ≠ P a + rad k • unit (h * ang k) →
      dot (unit (h * ang k)) z < dot (unit (h * ang k)) (P a + rad k • unit (h * ang k)) := by
  obtain ⟨_, _, _, _, _, _, _, hr, hr1⟩ := ang_facts hk
  obtain ⟨r1, _⟩ := Chains.rad_lt hk
  have ct : cos (ang k) < 1 := by
    have := (ang_facts hk).2.2.2.2.2.1; have := (ang_facts hk).2.2.1; nlinarith
  intro z hz hne
  refine (convexHull_min (iUnion_subset fun i => ?_) (EvenHulls.Crossing.support_hull (unit (h * ang k)) _) hz).resolve_left hne
  have va : dot (unit (h * ang k)) (P a + rad k • unit (h * ang k)) = dot (unit (h * ang k)) (P c) + 1 + rad k := by
    rw [S.2.2, dot_add, dot_add, dot_smul', dot_self_unit]; ring
  have low : ∀ i, dot (unit (h * ang k)) (P i) < dot (unit (h * ang k)) (P c) + 1 → ∀ z ∈ tile k (P i) (σ i),
      dot (unit (h * ang k)) z < dot (unit (h * ang k)) (P a + rad k • unit (h * ang k)) := by
    intro i hi z hz
    have h1 := tile_disc hk hz (h * ang k)
    have e : dot (unit (h * ang k)) (z - P i) = dot (unit (h * ang k)) z - dot (unit (h * ang k)) (P i) := by
      simp [dot]; ring
    rw [va]; linarith
  by_cases hia : i = a
  · subst hia
    refine convexHull_min ?_ (EvenHulls.Crossing.support_hull (unit (h * ang k)) (P i + rad k • unit (h * ang k)))
    rintro _ ⟨j, hj, rfl⟩
    exact tip_vertex hk (P i) h j
  by_cases hic : i = c
  · subst hic; exact fun z hz => .inr (low i (by linarith) z hz)
  · obtain ⟨h', S'⟩ := near i hia hic
    refine fun z hz => .inr (low i ?_ z hz)
    rw [S'.2.2, dot_add, dot_unit]
    rcases cos_multiple hk (h - h') with ⟨c1, c2⟩ | c1
    · exfalso
      refine hia (Animal.inj hk A ?_)
      rw [S.2.2, S'.2.2, show (h : ℝ) * ang k = h' * ang k + ((h - h' : ℤ) : ℝ) * ang k by push_cast; ring]
      simp only [unit, cos_add, sin_add, c1, c2]; simp
    · rw [show (h : ℝ) * ang k - h' * ang k = ((h - h' : ℤ) : ℝ) * ang k by push_cast; ring]; linarith

end

/-! ### Cones of support functionals -/

theorem cone_signs {A B a b w : Point} (hAB : 0 < det A B) (a1 : dot a A < 0) (a2 : dot a A + dot a B < 0)
    (w1 : 0 < dot w A) (w2 : dot w B < 0) (b1 : 0 < dot b B) (b2 : 0 < dot b A + dot b B) (hab : 0 < det a b) :
    0 < det a w ∧ 0 < det w b := by
  have cb : ∀ u v : Point, det u v * det A B = dot u A * dot v B - dot u B * dot v A := fun u v => by
    simp only [det, dot]; ring
  have h0 := cb a b
  have hpos : 0 < dot a A * dot b B - dot a B * dot b A := by rw [← h0]; positivity
  have h1 : dot a B ≤ 0 := by
    by_contra! h
    have h2 : dot b A < 0 := by
      by_contra! h'; nlinarith [mul_pos (neg_pos.mpr a1) b1, mul_nonneg h.le h']
    nlinarith [mul_pos (neg_pos.mpr a1) b1, mul_pos h (neg_pos.mpr h2)]
  have h2 : 0 ≤ dot b A := by
    by_contra! h
    nlinarith [mul_pos (neg_pos.mpr a1) b1, mul_nonneg (neg_nonneg.mpr h1) (neg_pos.mpr h).le]
  constructor
  · refine pos_of_mul_pos_left (b := det A B) ?_ hAB.le
    rw [cb]; nlinarith [mul_pos (neg_pos.mpr a1) (neg_pos.mpr w2), mul_nonneg (neg_nonneg.mpr h1) w1.le]
  · refine pos_of_mul_pos_left (b := det A B) ?_ hAB.le
    rw [cb]; nlinarith [mul_pos w1 b1, mul_nonneg (neg_pos.mpr w2).le h2]

/-- A vector in the cone of two unit vectors is close to one of them. -/
theorem cone_far {a b w : Point} {L ρ : ℝ} (ha : dot a a = 1) (hb : dot b b = 1) (hab : 0 < det a b) (h1 : 0 < det a w)
    (h2 : 0 < det w b) (hL : 0 < L) (hw : L ^ 2 = dot w w) (hρ : 0 ≤ ρ) (wa : dot w a ≤ ρ * L) (wb : dot w b ≤ ρ * L)
    (hs : 2 * ρ ^ 2 < 1 + dot a b) : False := by
  have e1 : det a b * dot w w = det w b * dot w a + det a w * dot w b := by simp only [det, dot]; ring
  have e2 : det a b * (dot w a + dot w b) = (det w b + det a w) * (1 + dot a b) := by
    have : det a b * (dot w a + dot w b) = det w b * dot a a + det a w * dot b b + (det w b + det a w) * dot a b := by
      simp only [det, dot]; ring
    rw [this, ha, hb]; ring
  set D := det a b
  set S := det w b + det a w with hS
  have hS0 : 0 < S := by positivity
  have f1 : D * L ≤ ρ * S := by
    refine le_of_mul_le_mul_right ?_ hL
    have := mul_le_mul_of_nonneg_left wa h2.le
    have := mul_le_mul_of_nonneg_left wb h1.le
    rw [← hw] at e1; nlinarith
  have f2 : S * (1 + dot a b) ≤ 2 * ρ * (D * L) := by
    rw [← e2]
    have := mul_le_mul_of_nonneg_left (add_le_add wa wb) hab.le
    linarith
  have f3 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 2 * ρ by positivity)
  have f4 := mul_lt_mul_of_pos_left hs hS0
  nlinarith

section
variable {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ}

/-- Between the tips of `a` and `b` no hull corner belongs to `c`. -/
theorem middle_hidden (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) {a b c : Fin (m + 1)} {ha hb : ℤ}
    (Sa : Step k P σ c ha a) (Sb : Step k P σ c hb b) (hab : a ≠ b) (all : ∀ i, i = a ∨ i = b ∨ i = c)
    (hd : 0 < sin (hb * ang k - ha * ang k)) :
    ∃ (M : ℕ) (x : ℕ → Fin (m + 1)) (p : ℕ → ℤ) (g : ℕ), Corners k P σ M x p ∧ g < M ∧ x g = a ∧ x (g + 1) = b := by
  obtain ⟨M, x₀, p₀, C₀⟩ := corners_exist k _ P σ hk ho (by omega) A
  have hM : 0 < M := by have := C₀.three; omega
  have hr := (ang_facts hk).2.2.2.2.2.2.2.1
  have ta := tip_max hk A Sa fun i h1 h2 => ⟨hb, by rcases all i with rfl | rfl | rfl <;> [exact absurd rfl h1; exact Sb; exact absurd rfl h2]⟩
  have tb := tip_max hk A Sb fun i h1 h2 => ⟨ha, by rcases all i with rfl | rfl | rfl <;> [exact Sa; exact absurd rfl h1; exact absurd rfl h2]⟩
  have ma : P a + rad k • unit (ha * ang k) ∈ tile k (P a) (σ a) := vert_mem _ (by have := Sa.1; have := Sa.2.1; omega)
  have mb : P b + rad k • unit (hb * ang k) ∈ tile k (P b) (σ b) := vert_mem _ (by have := Sb.1; have := Sb.2.1; omega)
  obtain ⟨i, hi, hi'⟩ := top_corner C₀ (tile_hull _ ma) ta
  -- number the corners from the tip of `a`
  have C := Corners.shift C₀ i
  set x : ℕ → Fin (m + 1) := fun j => x₀ ((j + i) % M) with hx
  set p : ℕ → ℤ := fun j => p₀ ((j + i) % M) with hp
  have c0 : corner k P x p 0 = P a + rad k • unit (ha * ang k) := by
    rw [← hi']; simp only [corner, hx, hp, zero_add, Nat.mod_eq_of_lt hi]
  obtain ⟨l, hl, cl⟩ := top_corner C (tile_hull _ mb) tb
  have x0 : x 0 = a := (C.owner 0 hM a (c0 ▸ ma)).symm
  have xl : x l = b := (C.owner l hl b (cl ▸ mb)).symm
  have l0 : 0 < l := Nat.pos_of_ne_zero fun h => hab (by rw [← x0, ← xl, h])
  have hid : ∀ j, 0 < j → j < l → x j ≠ c := by
    intro j h1 h2 hc
    obtain ⟨w, hw⟩ := corner_support C (h2.trans hl)
    have cv : 0 < det (corner k P x p j - corner k P x p 0) (corner k P x p l - corner k P x p 0) :=
      C.convex 0 j l h1 h2 hl
    have n1 : corner k P x p j ≠ corner k P x p 0 := fun h => by rw [h] at cv; simp [det] at cv
    have n2 : corner k P x p l ≠ corner k P x p 0 := fun h => by rw [h] at cv; simp [det] at cv
    have n3 : corner k P x p j ≠ corner k P x p l := fun h => by rw [h] at cv; simp [det, mul_comm] at cv
    have mem : ∀ g < M, corner k P x p g ∈ hull k P σ := fun g hg => tile_hull _ (Corners.mem_tile C hg.le)
    have dsub : ∀ u y z : Point, dot u (y - z) = dot u y - dot u z := fun u y z => by simp [dot]; ring
    have a1 := ta _ (mem j (h2.trans hl)) (c0 ▸ n1)
    have a2 := ta _ (mem l hl) (c0 ▸ n2)
    have b1 := tb _ (mem j (h2.trans hl)) (cl ▸ n3)
    have b2 := tb _ (mem 0 hM) (cl ▸ n2.symm)
    have w1 := hw _ (mem 0 hM) n1.symm
    have w2 := hw _ (mem l hl) n3.symm
    rw [← c0] at a1 a2; rw [← cl] at b1 b2
    have hD : 0 < det (unit (ha * ang k)) (unit (hb * ang k)) := by rw [det_unit]; exact hd
    obtain ⟨s1, s2⟩ := cone_signs (A := corner k P x p j - corner k P x p 0) (B := corner k P x p l - corner k P x p j)
      (a := unit (ha * ang k)) (b := unit (hb * ang k)) (w := w) (by convert cv using 1; simp [det]; ring)
      (by rw [dsub]; linarith) (by rw [dsub, dsub]; linarith) (by rw [dsub]; linarith) (by rw [dsub]; linarith)
      (by rw [dsub]; linarith) (by rw [dsub, dsub]; linarith) hD
    have hW : 0 < dot w w := by
      by_contra! h
      have := mul_self_nonneg w.1; have := mul_self_nonneg w.2
      simp only [dot] at h
      have e1 := mul_self_eq_zero.mp (show w.1 * w.1 = 0 by linarith)
      have e2 := mul_self_eq_zero.mp (show w.2 * w.2 = 0 by linarith)
      simp [det, e1, e2] at s1
    set L := √(dot w w) with hLd
    have hL : 0 < L := sqrt_pos.mpr hW
    have hL2 : L ^ 2 = dot w w := sq_sqrt hW.le
    -- the inscribed disc of a neighbour limits the step in direction `w`
    have lim : ∀ (i : Fin (m + 1)) (h : ℤ), Step k P σ c h i → dot w (unit (h * ang k)) ≤ (rad k - 1 / 2) * L := by
      intro i h S
      have hz : P i + (1 / (2 * L)) • w ∈ tile k (P i) (σ i) := disc_tile hk _ (by
        have e : dot (P i + (1 / (2 * L)) • w - P i) (P i + (1 / (2 * L)) • w - P i) = (1 / (2 * L)) ^ 2 * dot w w := by
          simp [dot]; ring
        rw [e, ← hL2]; apply le_of_eq; field_simp; norm_num)
      have h1 : dot w (P i + (1 / (2 * L)) • w) ≤ dot w (corner k P x p j) := by
        by_cases he : P i + (1 / (2 * L)) • w = corner k P x p j
        · rw [he]
        · exact (hw _ (tile_hull _ hz) he).le
      have h2 : dot w (unit (p j * ang k)) ≤ L := by
        have := dot_unit_le hL.le hL2.ge (p j * ang k)
        simp only [dot] at this ⊢; linarith
      rw [corner, hc, dot_add, dot_smul', dot_add, dot_smul', S.2.2, dot_add, ← hL2] at h1
      have h3 : 1 / (2 * L) * L ^ 2 = L / 2 := by field_simp
      rw [h3] at h1
      nlinarith
    have hrho : rad k - 1 / 2 < si k := by have := (Chains.rad_lt hk).2.2.2; unfold si; linarith
    have hrho0 : 0 ≤ rad k - 1 / 2 := by
      have := (ang_facts hk).2.2.2.2.2.2.2.2; nlinarith [cos_le_one (ang k)]
    refine cone_far (dot_self_unit _) (dot_self_unit _) hD s1 s2 hL hL2 hrho0
      (lim a ha Sa) (lim b hb Sb) ?_
    have hcos := (ang_facts hk).2.2.2.2.2.1
    have hb' : -cos (ang k) ≤ dot (unit (ha * ang k)) (unit (hb * ang k)) := by
      rw [dot_unit]
      have e : ((hb - ha + k : ℤ) : ℝ) * ang k = hb * ang k - ha * ang k + π := by
        push_cast; rw [← Chains.k_ang hk]; ring
      rcases cos_multiple hk (hb - ha + k) with ⟨_, h2⟩ | h1
      · rw [e, sin_add_pi] at h2; linarith
      · rw [e, cos_add_pi] at h1; rw [← cos_neg (ha * ang k - hb * ang k), neg_sub]; linarith
    have : (rad k - 1 / 2) ^ 2 < si k ^ 2 := by nlinarith
    unfold si at this; rw [hcos] at hb'; linarith
  -- the first corner after 0 that does not belong to `a`
  have ex : ∃ j, x j ≠ a := ⟨l, by rw [xl]; exact hab.symm⟩
  classical
  have h1 := Nat.find_spec ex
  have h2 : Nat.find ex ≤ l := Nat.find_min' ex (by rw [xl]; exact hab.symm)
  have h3 : 0 < Nat.find ex := Nat.pos_of_ne_zero fun h => h1 (by rw [h, x0])
  refine ⟨M, x, p, Nat.find ex - 1, C, by omega, not_not.mp (Nat.find_min ex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel h3]
  rcases h2.lt_or_eq with h | h
  · exact ((all _).resolve_left h1).resolve_right (hid _ h3 h)
  · rw [h, xl]

end

theorem small : Target.small := by
  intro k m P σ hk ho hm A
  have nb : ∀ i j : Fin (m + 1), i ≠ j → ∃ c h, Step k P σ i h c := by
    intro i j hij
    rcases (A.linked i j).cases_head with h | ⟨c, ⟨h, hc⟩, -⟩
    · exact absurd h hij
    · exact ⟨c, h, hc⟩
  interval_cases m
  · obtain ⟨M, x, p, C⟩ := corners_exist k _ P σ hk ho (by omega) A
    exact ⟨1, M, x, p, 0, fun i => i.elim0, C, by have := C.three; omega, (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm,
      (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm⟩
  · obtain ⟨M, x, p, C⟩ := corners_exist k _ P σ hk ho (by omega) A
    have h3 := C.three
    -- not all corners belong to one cell
    have ex : ∃ g < M, x g ≠ x (g + 1) := by
      by_contra! h
      have const : ∀ g ≤ M, x g = x 0 := by
        intro g
        induction g with
        | zero => exact fun _ => rfl
        | succ g ih => exact fun hg => (h g hg).symm.trans (ih (by omega))
      obtain ⟨j, hj⟩ := exists_ne (x 0)
      have sub : hull k P σ ⊆ tile k (P (x 0)) (σ (x 0)) := by
        rw [← C.hull]
        refine convexHull_min ?_ (tile_convex _ _)
        rintro _ ⟨g, hg, rfl⟩
        rw [← const g (le_of_lt hg)]; exact Corners.mem_tile C (le_of_lt hg)
      have hc := center_interior hk (P j) (σ j)
      exact disjoint_left.mp (Animal.miss hk A hj) hc (sub (tile_hull j (interior_subset hc)))
    obtain ⟨g, hg, hne⟩ := ex
    have two : ∀ i j l : Fin 2, i ≠ j → l ≠ i → l = j := by decide
    obtain ⟨c, h, S⟩ := nb _ _ hne.symm
    obtain rfl := two _ _ c hne.symm (Step.ne S).symm
    have inj : Function.Injective ![x (g + 1), x g] := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), M, x, p, g, fun i => ?_, C, hg, rfl, rfl⟩
    fin_cases i; exact ⟨h, S⟩
  · have flip : ∀ {i j h}, Step k P σ i h j → Step k P σ j (h + k) i := fun S => Step.symm hk ho S
    -- a cell with two neighbours
    obtain ⟨a, b, c, ha, hb, hab, Sa, Sb⟩ : ∃ (a b c : Fin 3) (ha hb : ℤ), a ≠ b ∧ Step k P σ c ha a ∧ Step k P σ c hb b := by
      obtain ⟨d, h, S⟩ := nb 0 1 (by decide)
      have third : ∀ d : Fin 3, 0 ≠ d → ∃ z, z ≠ 0 ∧ z ≠ d ∧ ∀ i, i = 0 ∨ i = d ∨ i = z := by decide
      obtain ⟨z, z0, zd, hz⟩ := third d (Step.ne S)
      obtain ⟨e, h', S'⟩ := nb z 0 z0
      rcases hz e with rfl | rfl | rfl
      · exact ⟨d, z, 0, h, _, zd.symm, S, flip S'⟩
      · exact ⟨0, z, e, _, _, z0.symm, flip S, flip S'⟩
      · exact absurd rfl (Step.ne S')
    have ac := (Step.ne Sa).symm
    have bc := (Step.ne Sb).symm
    have all : ∀ i, i = a ∨ i = b ∨ i = c := by
      have : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ i, i = a ∨ i = b ∨ i = c := by decide
      exact this a b c hab ac bc
    have finish : ∀ (a b : Fin 3) (ha hb : ℤ), a ≠ b → a ≠ c → b ≠ c → Step k P σ c ha a → Step k P σ c hb b →
        (∃ (M : ℕ) (x : ℕ → Fin 3) (p : ℕ → ℤ) (g : ℕ), Corners k P σ M x p ∧ g < M ∧ x g = a ∧ x (g + 1) = b) →
        OneSided k P σ := by
      rintro a b ha hb hab ac bc Sa Sb ⟨M, x, p, g, C, hg, h1, h2⟩
      have inj : Function.Injective ![b, c, a] := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hab, ac, bc, hab.symm, ac.symm, bc.symm]
      refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), M, x, p, g, fun i => ?_, C, hg, h1, h2⟩
      fin_cases i
      · exact ⟨_, flip Sb⟩
      · exact ⟨_, Sa⟩
    rcases lt_trichotomy (sin (hb * ang k - ha * ang k)) 0 with hs | hs | hs
    · exact finish b a hb ha hab.symm bc ac Sb Sa (middle_hidden hk ho A Sb Sa hab.symm (fun i => by have := all i; tauto)
        (by rw [← neg_sub, sin_neg]; linarith))
    · exfalso
      rw [show (hb : ℝ) * ang k - ha * ang k = ((hb - ha : ℤ) : ℝ) * ang k by push_cast; ring] at hs
      obtain ⟨w, hw⟩ := sin_eq_zero_iff.mp hs
      have ht := (ang_facts hk).1
      have h1 : hb - ha = w * k := by
        have : ((hb - ha : ℤ) : ℝ) = w * k := by
          refine mul_right_cancel₀ ht.ne' ?_
          rw [← hw, ← Chains.k_ang hk]; ring
        exact_mod_cast this
      -- both steps have the parity of the type of `c`
      obtain ⟨v, rfl⟩ : ∃ v, w = 2 * v := by
        have h2 : (hb - ha) % 2 = 0 := by have := Sa.1; have := Sb.1; omega
        obtain ⟨l, hl⟩ := ho
        rw [h1, hl] at h2; push_cast at h2
        rw [show w * (2 * l + 1) = 2 * (w * l) + w by ring] at h2
        exact ⟨w / 2, by omega⟩
      refine hab (Animal.inj hk A ?_)
      rw [Sa.2.2, Sb.2.2, show (hb : ℝ) * ang k = ha * ang k + v * (2 * π) by
        push_cast at hw; linear_combination -hw]
      simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · exact finish a b ha hb hab ac bc Sa Sb (middle_hidden hk ho A Sa Sb hab all hs)

end OddHulls.A
