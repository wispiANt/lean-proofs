module

public import FixedProof.BlindAverage

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- the positions of the `t - 1` holes: the last ones inside -/
def holes (n m t : ℕ) : Finset (Fin n) := univ.filter fun x => m < x.val + t ∧ x.val < m

/-- the last `D` positions; for `D = u + t - 1` the positions of the repeats -/
def reps (n D : ℕ) : Finset (Fin n) := univ.filter fun x => n - D ≤ x.val

/-- the positions of a row at rank `a`: the first `a` inside, the first `d - a - D` outside, and the last `D`. The rows with repeats
have `D = u + t - 1`, the others `D = 0`; for `D = 0` this is `start n m d a`. -/
def rowPos (n m d D a : ℕ) : Finset (Fin n) :=
  univ.filter fun x => (x.val < m ∧ x.val < a ∧ a ≤ d) ∨ (m ≤ x.val ∧ x.val < m + (d - a - D)) ∨ n - D ≤ x.val

/-- The mean of `Φ` if the designation has the density `g` against the uniform one, and the free labels are in uniform order: `σ` takes
positions to labels, `σ • holes` are the holes and `σ • reps` the repeats. -/
noncomputable def dmean (n m t u : ℕ) (g : Finset (Fin n) → Finset (Fin n) → ℝ) (Φ : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  avg n m fun σ => g (σ • holes n m t) (σ • reps n (u + t - 1)) * Φ σ

/-- the number of repeats of row `i` -/
def repN (t u : ℕ) (rep : Finset ℕ) (i : ℕ) : ℕ := if i ∈ rep then u + t - 1 else 0

/-- the numbers of §10 -/
structure Frame (r n t u d m K L : ℕ) : Prop where
  hr : 3 ≤ r
  hm : m = t + r * K
  hu : u + n = r * d
  ht : 1 ≤ t
  hL : 1 ≤ L
  /-- the clip is short -/
  hK : (r + 2) * ((r - 1) * L + r) ≤ K
  /-- the repeats are few -/
  he : (r + 2) * ((r - 1) * L + r) + (u + t - 1) + K ≤ d
  htK : t ≤ r * K

def pos (n m d K : ℕ) (I : Finset (Fin n)) (l : ℤ) : Finset (Fin n) := start n m d (rank K l) ∩ I

namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem hKd : K ≤ d := by have := s.he; omega
/-- the number of labels outside -/
theorem hN : (n : ℤ) = m + (r * (d - K) - (t + u)) := by
  have h1 := s.hm; have h2 := s.hu; zify at h1 h2; rw [h1]; linarith
theorem mn : m + (u + t - 1) + 1 ≤ n := by
  have h1 := s.hN; have h2 := s.he; have h3 := s.hr; have h4 := s.ht
  zify at h2 h3
  have h5 : ((u + t - 1 : ℕ) : ℤ) = u + t - 1 := by omega
  rw [h5] at h2
  have h6 : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr; have := s.hKd; omega
  have h7 : (0 : ℤ) < (r + 2) * ((r - 1 : ℕ) * L + r) := by have := s.hr; positivity
  omega
end Frame

namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem B5 : 5 * ((r - 1) * L) + 15 ≤ K := by
  have := s.hK; have := s.hr
  have : 5 * ((r - 1) * L + r) ≤ (r + 2) * ((r - 1) * L + r) := by gcongr; omega
  omega
theorem Bd : 5 * ((r - 1) * L) + 15 + (u + t - 1) + K ≤ d := by
  have := s.he; have := s.hr
  have : 5 * ((r - 1) * L + r) ≤ (r + 2) * ((r - 1) * L + r) := by gcongr; omega
  omega
theorem LB : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by have := s.hr; omega)
theorem K3 : 3 * K + t ≤ m := by
  have := s.hm; have := s.hr
  have : 3 * K ≤ r * K := by gcongr
  omega
theorem N3 : 3 * (d - K) + m ≤ n + (t + u) := by
  have := s.hN; have := s.hr; have := s.hKd
  have : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr <;> omega
  omega
theorem N3' : 2 * (d - K) + 5 * ((r - 1) * L) + 15 + m ≤ n + 1 := by
  have := s.N3; have := s.Bd; have := s.ht; omega
end Frame

theorem mem_startS {a : ℕ} (ha : a ≤ d) {x : Fin n} : x ∈ start n m d a ↔ (x.val < m ∧ x.val < a) ∨ (m ≤ x.val ∧ x.val < m + (d - a)) := by
  rw [mem_start]; omega

namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem mln : m ≤ n := by have := s.mn; omega

theorem pos_in {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    pos n m d K (inside n m) l = univ.filter fun x => x.val < rank K l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x; simp only [pos, mem_inter, mem_inside, mem_startS (show rank K l ≤ d by omega), mem_filter, mem_univ, true_and]; omega

theorem pos_out {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    pos n m d K (inside n m)ᶜ l = univ.filter fun x => m ≤ x.val ∧ x.val < m + (d - rank K l) := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x; simp only [pos, mem_inter, mem_compl, mem_inside, mem_startS (show rank K l ≤ d by omega), mem_filter, mem_univ, true_and]; omega

theorem card_in {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) : ((pos n m d K (inside n m) l).card : ℤ) = K + l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have := s.mln
  have e : univ.filter (fun x : Fin n => x.val < rank K l) = univ.filter fun x : Fin n => 0 ≤ x.val ∧ x.val < rank K l := by simp
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  rw [s.pos_in h1 h2, e, card_seg' (by omega)]; omega

theorem card_ou {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) : ((pos n m d K (inside n m)ᶜ l).card : ℤ) = d - K - l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have := s.mln; have := s.N3'
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  rw [s.pos_out h1 h2, card_seg' (by omega)]; omega

/-- the numbers of a side -/
theorem ratio {I : Finset (Fin n)} (hI : IsSide n m I) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    0 < (pos n m d K I l).card ∧ (pos n m d K I l).card < I.card ∧
      (I.card : ℝ) * (1 / (pos n m d K I l).card + 1 / (I.card - (pos n m d K I l).card)) ≤ 5 * r := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have hr := s.hr; have hm := s.hm; have ht := s.htK
  have key : ∀ a M X : ℕ, 0 < X → 4 * X ≤ 5 * a → M ≤ 2 * r * X → 5 * M ≤ 4 * r * (M - a) → a < M →
      (M : ℝ) * (1 / a + 1 / (M - a)) ≤ 5 * r := fun a M X x0 x1 x2 x3 x4 => by
    have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have a1 : (0 : ℝ) < M - a := by rw [sub_pos]; exact_mod_cast x4
    have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have y1 : (4 : ℝ) * X ≤ 5 * a := by exact_mod_cast x1
    have y2 : (M : ℝ) ≤ 2 * r * X := by exact_mod_cast x2
    have y3 : (5 : ℝ) * M ≤ 4 * r * (M - a) := by rw [← Nat.cast_sub x4.le]; exact_mod_cast x3
    have z1 : (M : ℝ) / a ≤ 5 / 2 * r := by rw [div_le_iff₀ a0]; nlinarith
    have z2 : (M : ℝ) / (M - a) ≤ 4 / 5 * r := by rw [div_le_iff₀ a1]; linarith
    have : (M : ℝ) * (1 / a + 1 / (M - a)) = M / a + M / (M - a) := by ring
    rw [this]; linarith
  have r3 : 3 * K ≤ r * K := by gcongr
  rcases hI with rfl | rfl
  · have c := s.card_in h1 h2
    rw [card_inside s.mln]
    generalize (pos n m d K (inside n m) l).card = a at c ⊢
    refine ⟨by omega, by omega, key a m K (by omega) (by omega) (by rw [mul_assoc]; omega) ?_ (by omega)⟩
    have : 12 * (m - a) ≤ 4 * r * (m - a) := by gcongr; omega
    omega
  · have c := s.card_ou h1 h2
    have q := s.hN
    rw [card_outside s.mln]
    generalize (pos n m d K (inside n m)ᶜ l).card = a at c ⊢
    have e1 : ((d - K : ℕ) : ℤ) = d - K := by omega
    have e3 : (n - m : ℕ) + (t + u) = r * (d - K) := by zify; rw [e1]; omega
    refine ⟨by omega, by omega, key a (n - m) (d - K) (by omega) (by omega) (by rw [mul_assoc]; omega) ?_ (by omega)⟩
    have : 12 * (n - m - a) ≤ 4 * r * (n - m - a) := by gcongr; omega
    omega
end Frame

/-- the rotation of the outside positions that takes the last `D` positions to the first ones -/
theorem exists_turn {D : ℕ} (h : m + D ≤ n) : ∃ τ : Equiv.Perm (Fin n), ∀ x : Fin n,
    (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D := by
  refine ⟨⟨fun x => ⟨if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D, ?_⟩,
    fun x => ⟨if x.val < m then x.val else if n - D ≤ x.val then x.val - (n - D - m) else x.val + D, ?_⟩, fun x => ?_, fun x => ?_⟩, fun x => rfl⟩
  · have := x.2; split <;> [skip; split] <;> omega
  · have := x.2; split <;> [skip; split] <;> omega
  · have := x.2; ext; dsimp only; split_ifs <;> omega
  · have := x.2; ext; dsimp only; split_ifs <;> omega

/-- a rotation takes the positions of a chain to those of a row with `D` repeats -/
theorem Frame.exists_row (s : Frame r n t u d m K L) {D : ℕ} (hD : D ≤ u + t - 1) :
    ∃ τ ∈ sides n m, (∀ x, (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D) ∧
      ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), τ • start n m d (rank K l) = rowPos n m d D (rank K l) := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b6 := s.mn
  obtain ⟨τ, hτ⟩ := exists_turn (n := n) (m := m) (D := D) (by omega)
  refine ⟨τ, fun x => by rw [hτ]; split <;> [skip; split] <;> omega, hτ, fun l hl => ?_⟩
  rw [mem_Ioc] at hl
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x
  obtain ⟨x, rfl⟩ := τ.surjective x
  rw [mem_smul', mem_startS (by omega)]
  have := x.2
  simp only [rowPos, mem_filter, mem_univ, true_and, hτ]
  split_ifs <;> omega

theorem card_holes (h : t - 1 ≤ m) (hm : m ≤ n) (ht : 1 ≤ t) : (holes n m t).card = t - 1 := by
  have : holes n m t = univ.filter fun x : Fin n => m + 1 - t ≤ x.val ∧ x.val < m := by
    ext x; simp only [holes, mem_filter, mem_univ, true_and]; omega
  rw [this, card_seg' hm]; omega

theorem card_reps {D : ℕ} (h : D ≤ n) : (reps n D).card = D := by
  have : reps n D = univ.filter fun x : Fin n => n - D ≤ x.val ∧ x.val < n := by ext x; simp [reps]
  rw [this, card_seg' le_rfl]; omega

end Last.Signs
