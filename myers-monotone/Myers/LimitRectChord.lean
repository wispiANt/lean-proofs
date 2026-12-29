module

public import Mathlib

@[expose] public section

/-! Real version of RectChord.lean for 7.15, carrying an additive margin E. First interpolate the corners in u, then in b.
The two mixed products have computable, nonnegative interpolation errors.
The positive width w may be arbitrary when the chord endpoints agree. -/
namespace Myers.K7.Limit.Rect
def mix (t a b : ℝ) : ℝ := (1-t)*a + t*b

def Chord (g : ℝ → ℝ) : Prop :=
  ∀ x y t, 0 ≤ x → x ≤ y → 0 ≤ t → t ≤ 1 → mix t (g x) (g y) ≤ g (mix t x y)

structure Props (U : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (σ : ℝ → ℝ → ℝ) : Prop where
  U_mono : ∀ x y, 0 ≤ x → x ≤ y → U x ≤ U y
  A_mono : ∀ x x' y, 0 ≤ x → x ≤ x' → 0 ≤ y → A x y ≤ A x' y
  A_anti : ∀ x y y', 0 ≤ x → 0 ≤ y → y ≤ y' → A x y' ≤ A x y
  U_chord : Chord U
  A_chord : ∀ y, 0 ≤ y → Chord (fun x => A x y)
  U_tan : ∀ x y, 0 ≤ x → 0 ≤ y → U y ≤ U x + l x * (y-x)
  A_tan : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → A x y - σ x y * (z-y) ≤ A x z
  σ_mono : ∀ x x' y, 0 ≤ x → x ≤ x' → 0 ≤ y → σ x y ≤ σ x' y


variable {U : ℝ → ℝ} {A : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {σ : ℝ → ℝ → ℝ}
  (H : Props U A l σ) {L R m n u b z w E : ℝ}

def tang (A σ : ℝ → ℝ → ℝ) (x c y : ℝ) := A x c - σ x c * (y-c)
def up (U l : ℝ → ℝ) (c u b : ℝ) := U c + l c * (u + 2*b-c)
noncomputable def Cb (A σ : ℝ → ℝ → ℝ) (z w x₀ x₁ c u b : ℝ) :=
  mix ((u+z*b-x₀)/w) (tang A σ x₀ c b) (tang A σ x₁ c b)

def Corner (U : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (σ : ℝ → ℝ → ℝ)
    (E z w x₀ x₁ c d e u b : ℝ) : Prop :=
  up U l e u b + E ≤ U ((1-z)*b) + Cb A σ z w x₀ x₁ c u b + tang A σ (z*b) d (u+b)

theorem mix_le {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix p a b ≤ mix p c d := add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
      (mul_le_mul_of_nonneg_left hb hp)

theorem mix_exists (hl : L ≤ u) (hr : u ≤ R) : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ u = mix p L R := by
  rcases (hl.trans hr).eq_or_lt with e | e
  · exact ⟨0, le_rfl, by norm_num, by simp [mix]; linarith⟩
  have h := sub_pos.mpr e
  refine ⟨(u-L)/(R-L), div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith), ?_⟩
  unfold mix; field_simp; ring

theorem corner_u {x₀ x₁ c d e : ℝ} (hu : L ≤ u) (hu' : u ≤ R)
    (hL : Corner U A l σ E z w x₀ x₁ c d e L b)
    (hR : Corner U A l σ E z w x₀ x₁ c d e R b) :
    Corner U A l σ E z w x₀ x₁ c d e u b := by
  obtain ⟨p,hp,hp',rfl⟩ := mix_exists hu hu'
  unfold Corner Cb up tang mix at *
  linear_combination (1-p) * hL + p * hR

include H
theorem Cb_le {x₀ x₁ c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hx : 0 ≤ x₀)
    (h0 : x₀ ≤ u+z*b) (h1 : u+z*b ≤ x₁)
    (hw : 0 < w) (hw' : w = x₁-x₀ ∨ x₁ = x₀) :
    Cb A σ z w x₀ x₁ c u b ≤ A (u+z*b) b := by
  have hle : u+z*b-x₀ ≤ w := by rcases hw' with hw' | hw' <;> linarith
  let t := (u+z*b-x₀)/w
  have ht : 0 ≤ t := div_nonneg (by linarith) hw.le
  have ht' : t ≤ 1 := (div_le_one hw).2 hle
  have eq : mix t x₀ x₁ = u+z*b := by
    unfold mix t
    rcases hw' with hw' | hw'
    · field_simp; rw [hw']; ring
    · rw [hw']; have he : x₀ = u+z*b := by linarith
      linear_combination he
  have h := H.A_chord b hb x₀ x₁ t hx (h0.trans h1) ht ht'
  rw [eq] at h
  exact (mix_le ht ht' (H.A_tan _ c b hx hc hb)
    (H.A_tan _ c b (hx.trans (h0.trans h1)) hc hb)).trans h

theorem Cb_chord {x₀ x₁ c t : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x₀) (hx' : x₀ ≤ x₁)
    (_hmn : m ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 0 ≤ z) (hw : 0 < w) :
    mix t (Cb A σ z w x₀ x₁ c u m) (Cb A σ z w x₀ x₁ c u n)
      ≤ Cb A σ z w x₀ x₁ c u (mix t m n) := by
  have h := H.σ_mono x₀ x₁ c hx hx' hc
  have h0 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) hz)
    (sq_nonneg (n-m))) (sub_nonneg.mpr h)
  unfold Cb tang mix
  linear_combination (1/w) * h0

theorem V_chord {d t : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hm : 0 ≤ m) (hmn : m ≤ n)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : 0 ≤ z) :
    mix t (tang A σ (z*m) d (u+m)) (tang A σ (z*n) d (u+n)) ≤
      A (z*mix t m n) (u+mix t m n) := by
  have h0 := mul_nonneg hz hm
  have h1 := mul_le_mul_of_nonneg_left hmn hz
  have h2 : 0 ≤ u + mix t m n := by
    have hn := hm.trans hmn
    have : 0 ≤ 1-t := by linarith
    unfold mix; positivity
  have h3 := H.σ_mono _ _ d h0 h1 hd
  have h4 := H.A_chord _ h2 _ _ t h0 h1 ht ht'
  rw [show mix t (z*m) (z*n) = z*mix t m n by unfold mix; ring] at h4
  refine le_trans ?_ ((mix_le ht ht' (H.A_tan _ d _ h0 hd h2)
    (H.A_tan _ d _ (h0.trans h1) hd h2)).trans h4)
  have h5 := mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (sub_nonneg.mpr hmn)) (sub_nonneg.mpr h3)
  unfold tang mix
  linear_combination h5

theorem test4 {c d e : ℝ}
    (hL : 0 ≤ L) (hu : L ≤ u) (hu' : u ≤ R) (hm : 0 ≤ m) (hb : m ≤ b) (hb' : b ≤ n)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : 0 < w) (hw' : w = R+z*n-(L+z*m) ∨ R+z*n = L+z*m)
    (h00 : Corner U A l σ E z w (L+z*m) (R+z*n) c d e L m)
    (h10 : Corner U A l σ E z w (L+z*m) (R+z*n) c d e R m)
    (h01 : Corner U A l σ E z w (L+z*m) (R+z*n) c d e L n)
    (h11 : Corner U A l σ E z w (L+z*m) (R+z*n) c d e R n) : U (u+2*b) + E ≤
      U ((1-z)*b) + A (u+z*b) b + A (z*b) (u+b) := by
  have hu0 := hL.trans hu
  have hb0 := hm.trans hb
  have hmn := hb.trans hb'
  have h₀ := add_le_add hu (mul_le_mul_of_nonneg_left hb hz)
  have h₁ := add_le_add hu' (mul_le_mul_of_nonneg_left hb' hz)
  have h₂ := add_nonneg hL (mul_nonneg hz hm)
  have hc₀ := corner_u hu hu' h00 h10
  have hc₁ := corner_u hu hu' h01 h11
  obtain ⟨t,ht,ht',rfl⟩ := mix_exists hb hb'
  have h1 := H.U_chord _ _ t (mul_nonneg (sub_nonneg.mpr hz') hm)
    (mul_le_mul_of_nonneg_left hmn (sub_nonneg.mpr hz')) ht ht'
  rw [show mix t ((1-z)*m) ((1-z)*n) = (1-z)*mix t m n by unfold mix; ring] at h1
  have h2 := (Cb_chord H hc h₂ (h₀.trans h₁) hmn ht ht' hz hw (u := u)).trans
    (Cb_le H hc hb0 h₂ h₀ h₁ hw hw')
  have h3 := V_chord H hd hu0 hm hmn ht ht' hz
  have h4 := mix_le ht ht' hc₀ hc₁
  refine (add_le_add (H.U_tan e _ he (by positivity)) (le_refl E)).trans ?_
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
  unfold up mix at h4
  simp only [mix] at *
  linear_combination h4

end Myers.K7.Limit.Rect
