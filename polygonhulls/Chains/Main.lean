module

public import Chains.Hops
public import Chains.Exists

/-! Single-letter hops, the order of the letters, and the targets of `Chains.Statement`. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

/-- If two high vertices differ by `sin σ` in height, then `σ` is small. -/
theorem small_angle {k : ℕ} (hk : 5 ≤ k) {σ su sv cu cv : ℝ} (f : sin σ = rad k * su - rad k * sv)
    (g : 0 < cos σ + rad k * cv - rad k * cu) (u1 : cos (ang k) ≤ su) (u2 : su ≤ 1)
    (v1 : cos (ang k) ≤ sv) (v2 : sv ≤ 1) (u3 : |cu| ≤ sin (ang k)) (v3 : |cv| ≤ sin (ang k)) :
    cos (ang k / 2) < cos σ := by
  obtain ⟨_, _, hs, hs1, hc, _, e2, hr, hr1⟩ := ang_facts hk
  obtain ⟨_, r1, _, r3⟩ := rad_lt hk
  have b1 := mul_le_mul_of_nonneg_left (abs_le.mp u3).1 hr.le
  have b2 := mul_le_mul_of_nonneg_left (abs_le.mp v3).2 hr.le
  have b3 := mul_le_mul_of_nonneg_left u1 hr.le
  have b4 := mul_le_mul_of_nonneg_left v1 hr.le
  have b5 := mul_le_mul_of_nonneg_left u2 hr.le
  have b6 := mul_le_mul_of_nonneg_left v2 hr.le
  have b7 := sq_lt_sq' (show -sin (ang k / 2) < sin σ by linarith) (by linarith)
  have b8 : rad k * sin (ang k / 2) < 1/4 := by nlinarith
  rw [e2] at b1 b2
  have b9 : -cos (ang k / 2) < cos σ := by linarith [mul_pos hc (sub_pos.mpr b8)]
  by_contra! hle
  linarith [sin_sq_add_cos_sq σ, sin_sq_add_cos_sq (ang k / 2), sq_le_sq' b9.le hle]

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

/-- A hop of length one runs exactly in the direction of its letter. -/
theorem Best.single (hk : 5 ≤ k) (ho : Odd k) (B : Best k m h L) {u v : Label} (hE : Hop L u v)
    (hlen : v.1 = u.1 + 1) : Normal (pos k h u) (pos k h v) ((h u.1 - k/2) * ang k) := by
  obtain ⟨h0, h1, hs, hs1, hc, e1, e2, hr, hr1⟩ := ang_facts hk
  have r2 := (rad_lt hk).2.2.1
  obtain ⟨ρ, hρ, β0, e0⟩ := B.hop_ne hE.1
  obtain ⟨β, hβ, hβπ⟩ := lift_angle β0 (h u.1 * ang k)
  have e : pos k h v - pos k h u = ρ • unit β := by rw [hβ, e0]
  have cu := (B.mem.corner u hE.1.mem.1).2
  have cv := (B.mem.corner v hE.1.mem.2).2
  have cw := B.mem.word u.1 (by have := (B.mem.corner v hE.1.mem.2).1; omega)
  unfold Corner at cu cv
  obtain ⟨mu, mv⟩ := B.high hk hE hρ e
  obtain ⟨u1, u2⟩ := high_cos hk mu
  obtain ⟨v1, v2⟩ := high_cos hk mv
  have f2 := (B.frame hE.1 hρ e).2
  rw [hlen, height_succ] at f2
  have hsum := along k h β (cos (β - h u.1 * ang k)) u.1 1 fun i h1 h2 => by
    rw [show i = u.1 by omega]
  have hρ' : ρ = cos (β - h u.1 * ang k) + rad k * cos (β - v.2 * ang k) - rad k * cos (β - u.2 * ang k) := by
    have f1 := congrArg Prod.fst e
    have f2 := congrArg Prod.snd e
    simp only [pos, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] at f1 f2
    rw [Nat.cast_one, one_mul] at hsum
    rw [← hsum, ← hlen, cos_sub, cos_sub]
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination (-ρ) * (sin_sq_add_cos_sq β) - cos β * f1 - sin β * f2
  set A := h u.1 with hA
  set σ := β - A * ang k with hσ
  -- `σ` is small
  have hcs : cos (ang k / 2) < cos σ :=
    small_angle hk (by linarith) (by linarith) u1 (sin_le_one _) v1 (sin_le_one _) u2 v2
  have hσt : |σ| < ang k / 2 := by
    by_contra! hle
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) hβπ hle
    rw [cos_abs] at this
    linarith
  obtain ⟨n, hn⟩ := ho
  have hkt := k_ang hk
  have hkn : (k:ℝ) = 2 * n + 1 := by rw [hn]; push_cast; ring
  -- the two corners are the two vertices next to the direction `σ`
  have key : ∀ p : ℤ, (∀ j : ℤ, (j - p) % 2 = 0 → sin (β - j * ang k) ≤ sin (β - p * ang k)) →
      ((p - A + n) % 2 = 0 ∧ sin (β - p * ang k) = cos (ang k / 2 - σ)) ∨
      ((p - A + n) % 2 = 1 ∧ sin (β - p * ang k) = cos (ang k / 2 + σ)) := by
    intro p hp
    have sc : ∀ j : ℤ, cos (j * ang k - (β - π/2)) = sin (β - j * ang k) := fun j => by
      rw [show j * ang k - (β - π/2) = π/2 - (β - j * ang k) by ring, cos_pi_div_two_sub]
    obtain ⟨g, g1, g2, g3⟩ := near_lift hk p (β - π/2) fun j hj => by rw [sc, sc]; exact hp j hj
    rw [sc p] at g3
    have g4 : g * ang k - (β - π/2) = (g - A + n + 1/2) * ang k - σ := by
      rw [← hkt, hkn, hσ]; ring
    rw [g4] at g2 g3
    have b1 := abs_le.mp g2
    have b2 := abs_lt.mp hσt
    have c1 : (-2 : ℝ) < (g - A + n : ℤ) := by push_cast; by_contra! hle; nlinarith
    have c2 : ((g - A + n : ℤ) : ℝ) < 1 := by push_cast; by_contra! hle; nlinarith
    have c1 : -2 < g - A + n := by exact_mod_cast c1
    have c2 : g - A + n < 1 := by exact_mod_cast c2
    obtain ⟨l, hl⟩ := g1.dvd
    have hl : p - g = 2 * (k * l) := by linarith
    rcases (by omega : g - A + n = 0 ∨ g - A + n = -1) with c | c
    · left
      refine ⟨by omega, ?_⟩
      rw [← g3, show (g:ℝ) - A + n = 0 by exact_mod_cast c]; congr 1; ring
    · right
      refine ⟨by omega, ?_⟩
      rw [← g3, show (g:ℝ) - A + n = -1 by exact_mod_cast c, ← cos_neg]; congr 1; ring
  have h00 : sin σ = 0 := by
    have hsr : 0 < rad k * sin (ang k / 2) := mul_pos hr hs
    rcases key u.2 mu with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases key v.2 mv with ⟨p2, q2⟩ | ⟨p2, q2⟩
    · omega
    · rw [q1, q2, cos_sub, cos_add] at f2
      have : sin σ * (1 - 2 * (rad k * sin (ang k / 2))) = 0 := by linear_combination f2
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    · rw [q1, q2, cos_sub, cos_add] at f2
      have : sin σ * (1 + 2 * (rad k * sin (ang k / 2))) = 0 := by linear_combination f2
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    · omega
  have hc1 : cos σ = 1 := by
    have := sin_sq_add_cos_sq σ
    rw [h00] at this
    exact (mul_self_eq_one_iff.mp (by linarith)).resolve_right (by linarith)
  exact normal_of_dir hk hρ e h00 hc1

/-- Proof of `Target.hops`. -/
theorem hops : Target.hops := by
  intro k m h L φ hk ho B hφ
  have shape : ∀ u v, Hop L u v → Shape k h u v := by
    intro u v hE
    rcases (show v.1 = u.1 + 1 ∨ u.1 + 2 ≤ v.1 by have := hE.2; omega) with hl | hl
    · exact Or.inl ⟨hl, B.single hk ho hE hl⟩
    · exact Or.inr (B.run hk hφ hE hl)
  refine ⟨shape, fun i j hij hj => ?_⟩
  have h0 := (ang_facts hk).1
  have h1 := abs_le.mp (hφ.near i (by omega))
  have h2 := abs_le.mp (hφ.near j hj)
  rcases (hφ.mono i j hij.le hj).eq_or_lt with he | hlt
  · obtain ⟨u, v, hE, ⟨a1, a2⟩, a3, a4⟩ := (hφ.same i j (by omega) hj).mp he
    rcases shape u v hE with ⟨hl, _⟩ | ⟨l, q, _, hl, hw, _⟩
    · omega
    · have hh : ∀ i, u.1 ≤ i → i < v.1 → h i = l + 1 ∨ h i = l := by
        intro i a1 a2
        obtain ⟨g1, g2⟩ := hw ((i - u.1) / 2) (by omega)
        rcases Nat.mod_two_eq_zero_or_one (i - u.1) with p | p
        · left; rwa [show u.1 + 2 * ((i - u.1) / 2) = i by omega] at g1
        · right; rwa [show u.1 + 2 * ((i - u.1) / 2) + 1 = i by omega] at g2
      have := hh i a1 a2
      have := hh j a3 a4
      omega
  · have : (h i : ℝ) < h j + 2 := lt_of_mul_lt_mul_right (by linarith) h0.le
    have : h i < h j + 2 := by exact_mod_cast this
    omega

end Best

/-- All of it for one maximizer: after lifting the letters by multiples of `2k` the cells are the same,
the levers turn inside a half turn, each letter is nearest to its lever, every hop is a single letter or
a run `(j+1, j)^q` with the stated normal, and the letters never drop by more than one along the chain. -/
theorem structure_theorem (k m : ℕ) (h : ℕ → ℤ) (L : List Label) (hk : 5 ≤ k) (ho : Odd k)
    (B : Best k m h L) : ∃ g φ, (∀ i < m, g i ≡ h i [ZMOD 2 * k]) ∧ (∀ c ∈ L, pos k g c = pos k h c) ∧
      Best k m g L ∧ Levers k m g L φ ∧ (∀ u v, Hop L u v → Shape k g u v) ∧
      ∀ i j, i < j → j < m → g i ≤ g j + 1 := by
  obtain ⟨g, φ, h1, h2, h3, h4⟩ := levers k m h L hk ho B
  exact ⟨g, φ, h1, h2, h3, h4, hops k m g L φ hk ho h3 h4⟩

end Chains
