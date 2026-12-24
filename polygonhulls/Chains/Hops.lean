module

public import Chains.Swap

/-! A hop is a single letter or a run `(j+1, j)^q`, with the stated outer normals. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

/-- The sum of the steps along a hop, in the direction of the hop. -/
theorem along (k : ℕ) (h : ℕ → ℤ) (β C : ℝ) (x n : ℕ)
    (hC : ∀ i, x ≤ i → i < x + n → cos (β - h i * ang k) = C) :
    (centre k h (x+n) - centre k h x).1 * cos β + (centre k h (x+n) - centre k h x).2 * sin β = n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i h1 h2 => hC i h1 (by omega)
    have h2 := hC (x+n) (by omega) (by omega)
    rw [cos_sub] at h2
    rw [← add_assoc, centre_succ]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, unit] at h1 ⊢
    push_cast; linear_combination h1 + h2

theorem normal_of_dir {k : ℕ} (hk : 5 ≤ k) {a b : Point} {ρ β y : ℝ} (hρ : 0 < ρ) (e : b - a = ρ • unit β)
    (h1 : sin (β - y * ang k) = 0) (h2 : cos (β - y * ang k) = 1) :
    Normal a b ((y - k/2) * ang k) := by
  refine ⟨ρ, hρ, ?_⟩
  rw [e, show (y - k/2) * ang k = y * ang k - π/2 by rw [← k_ang hk]; ring]
  congr 1
  have : β = (β - y * ang k) + y * ang k := by ring
  rw [this]
  simp only [unit, J, cos_add, sin_add, h1, h2, sin_sub_pi_div_two, cos_sub_pi_div_two]
  simp

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

/-- Both corners of a hop are high in their cells. -/
theorem Best.high (hk : 5 ≤ k) (B : Best k m h L) {u v : Label} (hE : Hop L u v) {ρ β : ℝ} (hρ : 0 < ρ)
    (e : pos k h v - pos k h u = ρ • unit β) :
    (∀ j : ℤ, (j - u.2) % 2 = 0 → sin (β - j * ang k) ≤ sin (β - u.2 * ang k)) ∧
    (∀ j : ℤ, (j - v.2) % 2 = 0 → sin (β - j * ang k) ≤ sin (β - v.2 * ang k)) := by
  have hr := (ang_facts hk).2.2.2.2.2.2.2.1
  obtain ⟨f1, f2⟩ := B.frame hE.1 hρ e
  have cu := (B.mem.corner u hE.1.mem.1).2
  have cv := (B.mem.corner v hE.1.mem.2).2
  have huv := hE.2
  unfold Corner at cu cv
  constructor <;> intro j hj <;> refine le_of_mul_le_mul_left ?_ hr
  · linarith [f1 u.1 j (by simp only [Corner]; omega) le_rfl huv.le]
  · linarith [f1 v.1 j (by simp only [Corner]; omega) huv.le le_rfl]

theorem high_cos {k : ℕ} (hk : 5 ≤ k) {β : ℝ} {p : ℤ}
    (hmax : ∀ j : ℤ, (j - p) % 2 = 0 → sin (β - j * ang k) ≤ sin (β - p * ang k)) :
    cos (ang k) ≤ sin (β - p * ang k) ∧ |cos (β - p * ang k)| ≤ sin (ang k) := by
  obtain ⟨h0, h1, hs, hs1, hc, e1, e2, hr, hr1⟩ := ang_facts hk
  obtain ⟨j, hj, hjs⟩ := near_vertex hk p β
  have h2 := hjs.trans (hmax j hj)
  refine ⟨h2, abs_le_of_sq_le_sq ?_ (by rw [e2]; positivity)⟩
  have h3 : 0 < cos (ang k) := by rw [e1]; nlinarith
  nlinarith [sin_sq_add_cos_sq (β - p * ang k), sin_sq_add_cos_sq (ang k)]

/-- Every letter of a long hop, paired with one of the other parity, moves along the hop line. -/
theorem Best.pairs (B : Best k m h L) {u v : Label} (hE : Hop L u v) {ρ β : ℝ} (hρ : 0 < ρ)
    (e : pos k h v - pos k h u = ρ • unit β) {i j : ℕ} (hi : u.1 ≤ i ∧ i < v.1) (hj : u.1 ≤ j ∧ j < v.1)
    (hiu : ((u.1:ℤ) - i) % 2 = 0) (hij : ((u.1:ℤ) - j) % 2 = 1) :
    sin (β - h i * ang k) + sin (β - h j * ang k) = 0 ∧
    (∀ l : ℤ, (l - u.1) % 2 = 0 →
      sin (β - h i * ang k) + rad k * sin (β - l * ang k) ≤ rad k * sin (β - u.2 * ang k)) ∧
    ((v.1 - u.1 : ℤ) % 2 = 1 → ∀ l : ℤ, (l - v.1) % 2 = 0 →
      rad k * sin (β - l * ang k) ≤ sin (β - h i * ang k) + rad k * sin (β - v.2 * ang k)) := by
  obtain ⟨mu, mv⟩ := hE.1.mem
  have cu := (B.mem.corner u mu).2
  have cv := (B.mem.corner v mv).2
  unfold Corner at cu cv
  -- the letters `h i`, `h j` as first two or last two letters of the hop
  obtain ⟨g, Bg, pg, g1, g2⟩ := B.swap2 hE.1 (x := u.1) (y := u.1+1) (by omega) (by omega) hi hj
    (by push_cast; omega) (by omega) (by push_cast; omega)
  obtain ⟨f1, _⟩ := Bg.frame hE.1 hρ (by rw [pg u mu, pg v mv, e])
  have a1 := f1 (u.1+1+1) u.2 (by simp only [Corner]; push_cast; omega) (by omega) (by omega)
  have a0 := fun l hl => f1 (u.1+1) l hl (by omega) (by omega)
  simp only [height_succ, g1, g2] at a1 a0
  obtain ⟨w, hw⟩ : ∃ w, v.1 = w + 1 + 1 := ⟨v.1 - 2, by omega⟩
  have b1 : 0 ≤ sin (β - h i * ang k) + sin (β - h j * ang k) ∧
      ((v.1 - u.1 : ℤ) % 2 = 1 → ∀ l : ℤ, (l - v.1) % 2 = 0 →
      rad k * sin (β - l * ang k) ≤ sin (β - h i * ang k) + rad k * sin (β - v.2 * ang k)) := by
    rcases Int.emod_two_eq_zero_or_one (v.1 - u.1 : ℤ) with hp | hp
    · obtain ⟨g, Bg, pg, g1, g2⟩ := B.swap2 hE.1 (x := w+1) (y := w) (by omega) (by omega) hj hi
        (by push_cast; omega) (by push_cast; omega) (by omega)
      obtain ⟨f1, f2⟩ := Bg.frame hE.1 hρ (by rw [pg u mu, pg v mv, e])
      have a1 := f1 w v.2 (by simp only [Corner]; omega) (by omega) (by omega)
      rw [hw] at f2
      simp only [height_succ, g1, g2] at a1 f2
      exact ⟨by linarith, fun h => by omega⟩
    · obtain ⟨g, Bg, pg, g1, g2⟩ := B.swap2 hE.1 (x := w+1) (y := w) (by omega) (by omega) hi hj
        (by push_cast; omega) (by push_cast; omega) (by omega)
      obtain ⟨f1, f2⟩ := Bg.frame hE.1 hρ (by rw [pg u mu, pg v mv, e])
      have a1 := f1 w v.2 (by simp only [Corner]; omega) (by omega) (by omega)
      have a0 := fun l hl => f1 (w+1) l hl (by omega) (by omega)
      rw [hw] at f2
      simp only [height_succ, g1, g2] at a1 f2 a0
      refine ⟨by linarith, fun _ l hl => ?_⟩
      have := a0 l (by simp only [Corner]; push_cast; omega)
      linarith
  refine ⟨le_antisymm (by linarith) b1.1, fun l hl => ?_, b1.2⟩
  have := a0 l (by simp only [Corner]; push_cast; omega)
  linarith

theorem Levers.close {φ : ℕ → ℝ} (hk : 5 ≤ k) (hφ : Levers k m h L φ) (B : Best k m h L) {u v : Label}
    (hE : Hop L u v) {i j : ℕ} (hi : u.1 ≤ i ∧ i < v.1) (hj : u.1 ≤ j ∧ j < v.1) : h i ≤ h j + 2 := by
  have h0 := (ang_facts hk).1
  have hv := (B.mem.corner v hE.1.mem.2).1
  have e := (hφ.same i j (by omega) (by omega)).mpr ⟨u, v, hE, hi, hj⟩
  have h1 := abs_le.mp (hφ.near i (by omega))
  have h2 := abs_le.mp (hφ.near j (by omega))
  rw [← e] at h2
  have : (h i : ℝ) ≤ h j + 2 := le_of_mul_le_mul_right (by linarith) h0
  exact_mod_cast this

/-- Hops of length at least two are runs `(j+1, j)^q`. -/
theorem Best.run {φ : ℕ → ℝ} (hk : 5 ≤ k) (B : Best k m h L) (hφ : Levers k m h L φ) {u v : Label}
    (hE : Hop L u v) (hlen : u.1 + 2 ≤ v.1) : ∃ (j : ℤ) (q : ℕ), 1 ≤ q ∧ v.1 = u.1 + 2 * q ∧
    (∀ s < q, h (u.1 + 2 * s) = j + 1 ∧ h (u.1 + 2 * s + 1) = j) ∧
    Normal (pos k h u) (pos k h v) ((j + 1/2 - k/2) * ang k) := by
  obtain ⟨h0, h1, hs, hs1, hc, e1, e2, hr, hr1⟩ := ang_facts hk
  have hv := (B.mem.corner v hE.1.mem.2).1
  have cu := (B.mem.corner u hE.1.mem.1).2
  have cv := (B.mem.corner v hE.1.mem.2).2
  unfold Corner at cu cv
  obtain ⟨ρ, hρ, β, e⟩ := B.hop_ne hE.1
  have pr := fun i j hi hj => B.pairs hE hρ e (i := i) (j := j) hi hj
  obtain ⟨mu, mv⟩ := B.high hk hE hρ e
  obtain ⟨u1, u2⟩ := high_cos hk mu
  obtain ⟨v1, v2⟩ := high_cos hk mv
  set A := h u.1 with hA
  set C := h (u.1+1) with hC
  have par : ∀ i, u.1 ≤ i ∧ i < v.1 → (h i - i) % 2 = 0 := fun i hi => B.mem.word i (by omega)
  have cl := fun i j hi hj => hφ.close hk B hE (i := i) (j := j) hi hj
  -- two letters of different parity differ by one and are symmetric to the hop
  have two : ∀ i j, u.1 ≤ i ∧ i < v.1 → u.1 ≤ j ∧ j < v.1 → ((u.1:ℤ) - i) % 2 = 0 → ((u.1:ℤ) - j) % 2 = 1 →
      (h i = h j + 1 ∨ h i = h j - 1) ∧ sin (β - (h i + h j) / 2 * ang k) = 0 := by
    intro i j hi hj p1 p2
    have := cl i j hi hj
    have := cl j i hj hi
    have := par i hi
    have := par j hj
    have hd : h i = h j + 1 ∨ h i = h j - 1 := by omega
    refine ⟨hd, ?_⟩
    have key := (pr i j hi hj p1 p2).1
    rw [sin_add_sin] at key
    have e3 : (β - h i * ang k - (β - h j * ang k)) / 2 = (h j - h i) * (ang k / 2) := by ring
    have e4 : cos ((h j - h i) * (ang k / 2)) = cos (ang k / 2) := by
      rcases hd with hd | hd <;> rw [hd] <;> push_cast <;> ring_nf
      rw [show ang k * (-1/2) = -(ang k * (1/2)) by ring, cos_neg]
    rw [e3, e4] at key
    rw [show β - (h i + h j) / 2 * ang k = (β - h i * ang k + (β - h j * ang k)) / 2 by ring]
    rcases mul_eq_zero.mp key with h' | h'
    · linarith
    · exact absurd h' hc.ne'
  have rx : u.1 ≤ u.1 ∧ u.1 < v.1 := ⟨le_rfl, by omega⟩
  have ry : u.1 ≤ u.1 + 1 ∧ u.1 + 1 < v.1 := ⟨by omega, by omega⟩
  obtain ⟨hAC, h00⟩ := two u.1 (u.1+1) rx ry (by simp) (by push_cast; omega)
  rw [← hA, ← hC] at hAC h00
  have st : sin (ang k) ≠ 0 := by rw [e2]; positivity
  -- a third letter would make two different multiples of `t/2` parallel to the hop
  have nothird : ∀ y z : ℝ, sin (β - y * ang k) = 0 → sin (β - z * ang k) = 0 → z = y + 1 ∨ z = y - 1 → False := by
    intro y z hy hz hyz
    have hcos := sin_sq_add_cos_sq (β - y * ang k)
    rcases hyz with rfl | rfl
    · rw [show β - (y+1) * ang k = (β - y * ang k) - ang k by ring, sin_sub, hy] at hz
      have : cos (β - y * ang k) = 0 := (mul_eq_zero.mp (by linarith : cos (β - y * ang k) * sin (ang k) = 0)).resolve_right st
      rw [hy, this] at hcos; norm_num at hcos
    · rw [show β - (y-1) * ang k = (β - y * ang k) + ang k by ring, sin_add, hy] at hz
      have : cos (β - y * ang k) = 0 := (mul_eq_zero.mp (by linarith : cos (β - y * ang k) * sin (ang k) = 0)).resolve_right st
      rw [hy, this] at hcos; norm_num at hcos
  have evenL : ∀ i, u.1 ≤ i ∧ i < v.1 → ((u.1:ℤ) - i) % 2 = 0 → h i = A := by
    intro i hi p
    obtain ⟨h3, h4⟩ := two i (u.1+1) hi ry p (by push_cast; omega)
    rw [← hC] at h3 h4
    by_contra hne
    refine nothird _ _ h00 h4 ?_
    rcases h3 with h3 | h3 <;> rcases hAC with h5 | h5
    · omega
    · left; rw [h3, h5]; push_cast; ring
    · right; rw [h3, h5]; push_cast; ring
    · omega
  have oddL : ∀ j, u.1 ≤ j ∧ j < v.1 → ((u.1:ℤ) - j) % 2 = 1 → h j = C := by
    intro j hj p
    obtain ⟨h3, h4⟩ := two u.1 j rx hj (by simp) p
    rw [← hA] at h3 h4
    by_contra hne
    refine nothird _ _ h00 h4 ?_
    rcases h3 with h3 | h3 <;> rcases hAC with h5 | h5
    · omega
    · right; rw [show h j = A - 1 by omega, show C = A + 1 by omega]; push_cast; ring
    · left; rw [show h j = A + 1 by omega, show C = A - 1 by omega]; push_cast; ring
    · omega
  -- the sign of the direction
  set θ := β - (A + C) / 2 * ang k with hθ
  have hθ2 : cos θ = 1 ∨ cos θ = -1 := by
    have := sin_sq_add_cos_sq θ
    rw [h00] at this
    exact mul_self_eq_one_iff.mp (by linarith)
  have ang2 : ∀ l : ℤ, l = A ∨ l = C → cos (β - l * ang k) = cos θ * cos (ang k / 2) := by
    intro l hl
    have : β - l * ang k = θ + ang k / 2 ∨ β - l * ang k = θ - ang k / 2 := by
      rcases hl with rfl | rfl <;> rcases hAC with h5 | h5 <;> simp only [hθ, h5] <;> push_cast
      · right; ring
      · left; ring
      · left; ring
      · right; ring
    rcases this with h6 | h6 <;> rw [h6]
    · rw [cos_add, h00]; ring
    · rw [cos_sub, h00]; ring
  have hpar : ∀ i, u.1 ≤ i ∧ i < v.1 → h i = A ∨ h i = C := by
    intro i hi
    rcases Int.emod_two_eq_zero_or_one ((u.1:ℤ) - i) with p | p
    · exact Or.inl (evenL i hi p)
    · exact Or.inr (oddL i hi p)
  obtain ⟨n, hn⟩ : ∃ n, v.1 = u.1 + n := ⟨v.1 - u.1, by omega⟩
  have hsum := along k h β (cos θ * cos (ang k / 2)) u.1 n fun i h1 h2 => ang2 _ (hpar i ⟨h1, by omega⟩)
  have hρ' : ρ = n * (cos θ * cos (ang k / 2)) + rad k * cos (β - v.2 * ang k) - rad k * cos (β - u.2 * ang k) := by
    have f1 := congrArg Prod.fst e
    have f2 := congrArg Prod.snd e
    simp only [pos, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] at f1 f2
    rw [← hsum, ← hn, cos_sub, cos_sub]
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination (-ρ) * (sin_sq_add_cos_sq β) - cos β * f1 - sin β * f2
  have hc1 : cos θ = 1 := by
    refine hθ2.resolve_right fun hneg => ?_
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have b1 := abs_le.mp u2
    have b2 := abs_le.mp v2
    have b3 := (rad_lt hk).2.2.1
    rw [e2] at b1 b2
    have b4 := mul_le_mul_of_nonneg_left b2.2 hr.le
    have b5 := mul_le_mul_of_nonneg_left b1.1 hr.le
    rw [hneg] at hρ'
    nlinarith [mul_pos hc (sub_pos.mpr b3), mul_nonneg (sub_nonneg.mpr hn2) hc.le]
  -- the order of the two letters and the parity of the length
  obtain ⟨_, first, last⟩ := pr u.1 (u.1+1) rx ry (by simp) (by push_cast; omega)
  rw [← hA] at first last
  have hr3 := (rad_lt hk).2.2.2
  have hAC' : A = C + 1 := by
    refine hAC.resolve_right fun h5 => ?_
    obtain ⟨l, hl, hls⟩ := near_vertex hk u.1 β
    have h6 := first l hl
    rw [show β - A * ang k = θ + ang k / 2 by simp only [hθ, h5]; push_cast; ring, sin_add, h00, hc1] at h6
    nlinarith [mul_le_mul_of_nonneg_left hls hr.le, mul_le_mul_of_nonneg_left (sin_le_one (β - u.2 * ang k)) hr.le]
  have hev : (v.1 - u.1 : ℤ) % 2 = 0 := by
    refine (Int.emod_two_eq_zero_or_one _).resolve_right fun hodd => ?_
    obtain ⟨l, hl, hls⟩ := near_vertex hk v.1 β
    have h6 := last hodd l hl
    rw [show β - A * ang k = θ - ang k / 2 by simp only [hθ, hAC']; push_cast; ring,
      show sin (θ - ang k / 2) = -sin (ang k / 2) by rw [sin_sub, h00, hc1]; ring] at h6
    nlinarith [mul_le_mul_of_nonneg_left hls hr.le, mul_le_mul_of_nonneg_left (sin_le_one (β - v.2 * ang k)) hr.le]
  refine ⟨C, n / 2, by omega, by omega, fun s hs => ⟨?_, ?_⟩, ?_⟩
  · rw [evenL _ (by omega) (by push_cast; omega), hAC']
  · exact oddL _ (by omega) (by push_cast; omega)
  · have hy : ((A:ℝ) + C) / 2 = C + 1/2 := by rw [hAC']; push_cast; ring
    rw [hθ, hy] at h00 hc1
    exact normal_of_dir hk hρ e h00 hc1

end Best
end Chains
