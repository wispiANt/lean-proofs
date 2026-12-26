module

public import CancellativeFive.LightReal

@[expose] public section

/-! Descent through `Light.verify` and the real triple inequality. -/
namespace CancellativeFive.Light

open Set

noncomputable section

/-! ### One-variable chord step -/

/-- Along an affine piece in the first coordinate, `V` loses at most
`(β-α)²/50` against its endpoint values. -/
theorem interp1 {α β y y₂ y₃ K mb kb mc kc : ℝ} (hy : y ∈ Icc α β)
    (lin : ∀ z ∈ Icc α β, bR z = mb*z+kb ∧ cR z = mc*z+kc)
    (h₂ : 0 ≤ y₂) (h₃ : 0 ≤ y₃)
    (hα : K ≤ V α y₂ y₃) (hβ : K ≤ V β y₂ y₃) :
    K - (β-α)^2/50 ≤ V y y₂ y₃ := by
  obtain ⟨l,u⟩ := hy
  have hab : α ≤ β := l.trans u
  rcases eq_or_lt_of_le hab with e | lt
  · subst e
    have : y = α := le_antisymm u l
    subst this
    nlinarith [sq_nonneg (0:ℝ)]
  set t := (y-α)/(β-α) with ht
  have hd : 0 < β - α := sub_pos.mpr lt
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr l) hd.le
  have t1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hyt : y = (1-t)*α + t*β := by
    rw [ht]; field_simp; ring
  obtain ⟨ba,ca⟩ := lin α ⟨le_rfl,hab⟩
  obtain ⟨bb,cb⟩ := lin β ⟨hab,le_rfl⟩
  obtain ⟨byy,cy⟩ := lin y ⟨l,u⟩
  have q₂ := cR_le h₂
  have q₃ := cR_le h₃
  -- exact convexity defect of a function quadratic in the first coordinate
  have key : (1-t)*V α y₂ y₃ + t*V β y₂ y₃ - V y y₂ y₃ =
      (cR y₂ + cR y₃) * (t*(1-t)) * (β-α)^2 := by
    unfold V Wf
    rw [ba,ca,bb,cb,byy,cy,hyt]
    ring
  have tt : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (2*t-1)]
  have tt0 : 0 ≤ t*(1-t) := mul_nonneg t0 (by linarith)
  have sq0 := sq_nonneg (β-α)
  have bound : (cR y₂ + cR y₃) * (t*(1-t)) * (β-α)^2 ≤ (β-α)^2/50 := by
    have : (cR y₂ + cR y₃) * (t*(1-t)) ≤ 1/50 := by
      rcases le_total 0 (cR y₂ + cR y₃) with hc | hc
      · nlinarith
      · nlinarith
    nlinarith
  nlinarith

/-- The three chord steps on a product of affine pieces. -/
theorem interp3 {α₁ β₁ α₂ β₂ α₃ β₃ p q r K : ℝ}
    {m₁ k₁ n₁ l₁ m₂ k₂ n₂ l₂ m₃ k₃ n₃ l₃ : ℝ}
    (L₁ : ∀ z ∈ Icc α₁ β₁, bR z = m₁*z+k₁ ∧ cR z = n₁*z+l₁)
    (L₂ : ∀ z ∈ Icc α₂ β₂, bR z = m₂*z+k₂ ∧ cR z = n₂*z+l₂)
    (L₃ : ∀ z ∈ Icc α₃ β₃, bR z = m₃*z+k₃ ∧ cR z = n₃*z+l₃)
    (z₁ : 0 ≤ α₁) (z₂ : 0 ≤ α₂) (z₃ : 0 ≤ α₃)
    (hp : p ∈ Icc α₁ β₁) (hq : q ∈ Icc α₂ β₂) (hr : r ∈ Icc α₃ β₃)
    (hc : ∀ a ∈ [α₁,β₁], ∀ b ∈ [α₂,β₂], ∀ c ∈ [α₃,β₃], K ≤ V a b c) :
    K - (β₁-α₁)^2/50 - (β₂-α₂)^2/50 - (β₃-α₃)^2/50 ≤ V p q r := by
  have ab₁ : α₁ ≤ β₁ := hp.1.trans hp.2
  have ab₂ : α₂ ≤ β₂ := hq.1.trans hq.2
  -- third coordinate
  have s3 : ∀ a ∈ [α₁,β₁], ∀ b ∈ [α₂,β₂], K - (β₃-α₃)^2/50 ≤ V a b r := by
    intro a ha b hb
    have a0 : 0 ≤ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl <;> linarith
    have b0 : 0 ≤ b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl|rfl <;> linarith
    rw [V_swap13]
    refine interp1 hr L₃ b0 a0 ?_ ?_
    · rw [← V_swap13]; exact hc a ha b hb α₃ (by simp)
    · rw [← V_swap13]; exact hc a ha b hb β₃ (by simp)
  have r0 : 0 ≤ r := z₃.trans hr.1
  -- second coordinate
  have s2 : ∀ a ∈ [α₁,β₁], K - (β₃-α₃)^2/50 - (β₂-α₂)^2/50 ≤ V a q r := by
    intro a ha
    have a0 : 0 ≤ a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl <;> linarith
    rw [V_swap12]
    refine interp1 hq L₂ a0 r0 ?_ ?_
    · rw [← V_swap12]; exact s3 a ha α₂ (by simp)
    · rw [← V_swap12]; exact s3 a ha β₂ (by simp)
  have q0 : 0 ≤ q := z₂.trans hq.1
  have := interp1 hp L₁ q0 r0 (s2 α₁ (by simp)) (s2 β₁ (by simp))
  linarith

/-! ### Decoding the corner and pruning arithmetic -/

theorem cast_sq_abs (y : ℕ) : (((y - D : ℕ) : ℝ) + ((D - y : ℕ) : ℝ))^2 = ((y:ℝ) - D)^2 := by
  rcases le_total y D with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]

/-- A passing corner test gives the real value at the scaled corner. -/
theorem corner_real {err : ℕ} {x y z : Point} (h : corner err x y z = true) :
    (err:ℝ)/(50*(D:ℝ)^2) ≤ Wf (ry x) (x.b/D) (x.c/D) (ry y) (y.b/D) (y.c/D)
      (ry z) (z.b/D) (z.c/D) := by
  unfold corner at h
  simp only [decide_eq_true_eq] at h
  unfold gain loss sq at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  simp only [cast_sq_abs] at h'
  have hD := D_pos
  set W := Wf (ry x) (x.b/D) (x.c/D) (ry y) (y.b/D) (y.c/D) (ry z) (z.b/D) (z.c/D) with hW
  have e : 600*(D:ℝ)^3*W = 25 * (x.y + y.y + z.y) * (D:ℝ) ^ 2 + 150 * x.y * y.y * z.y
      + (x.b * (300 * (D:ℝ) ^ 2 + 600 * y.y * z.y) + 600 * x.c * ((y.y - (D:ℝ))^2 + (z.y - (D:ℝ))^2))
      + (y.b * (300 * (D:ℝ) ^ 2 + 600 * z.y * x.y) + 600 * y.c * ((z.y - (D:ℝ))^2 + (x.y - (D:ℝ))^2))
      + (z.b * (300 * (D:ℝ) ^ 2 + 600 * x.y * y.y) + 600 * z.c * ((x.y - (D:ℝ))^2 + (y.y - (D:ℝ))^2))
      - (15 * (D:ℝ) ^ 3 + 50 * (x.y * y.y + y.y * z.y + z.y * x.y) * (D:ℝ)
        + 400 * x.b * (y.y + z.y) * (D:ℝ) + 400 * y.b * (z.y + x.y) * (D:ℝ)
        + 400 * z.b * (x.y + y.y) * (D:ℝ)) := by
    rw [hW]; unfold Wf ry; field_simp; ring
  rw [div_le_iff₀ (by positivity)]
  have h12 : 0 ≤ 12*(D:ℝ)*(W*(50*(D:ℝ)^2) - err) := by nlinarith
  by_contra hc
  have : 12*(D:ℝ)*(W*(50*(D:ℝ)^2) - err) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

theorem ry_nonneg (p : Point) : 0 ≤ ry p := div_nonneg (Nat.cast_nonneg _) D_pos.le

theorem mem_rbox {x : Box} {p : ℝ} (hp : p ∈ rbox x) :
    (x.1.y:ℝ) ≤ p*D ∧ p*D ≤ x.2.y := by
  have hD := D_pos
  obtain ⟨l,u⟩ := hp
  unfold ry at l u
  rw [div_le_iff₀ hD] at l
  rw [le_div_iff₀ hD] at u
  exact ⟨l,u⟩

/-- The pruning test bounds the budget summand from below on the whole box. -/
theorem low_le {x : Box} (hle : x.1.y ≤ x.2.y) {p : ℝ} (hp : p ∈ rbox x) :
    ((low x : ℕ):ℝ) - ((high x : ℕ):ℝ) ≤ (D:ℝ)^3 * g p := by
  have hD := D_pos
  obtain ⟨l,u⟩ := mem_rbox hp
  have eg : (D:ℝ)^3 * g p = 7*D*(p*D-D)^2 - (p*D-D)^3 := by unfold g; ring
  rw [eg]
  set Y := p*(D:ℝ)
  unfold low high
  rcases le_total x.1.y D with ha | ha <;> rcases le_total x.2.y D with hb | hb
  · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb]
    push_cast [Nat.cast_sub hb]
    have hb' : (x.2.y:ℝ) ≤ D := by exact_mod_cast hb
    have s0 : 0 ≤ (D:ℝ) - x.2.y := by linarith
    have s1 : (D:ℝ) - x.2.y ≤ D - Y := by linarith
    nlinarith [mul_le_mul s1 s1 s0 (by linarith), mul_nonneg (sub_nonneg.mpr s1)
      (add_nonneg (add_nonneg (sq_nonneg ((D:ℝ)-Y)) (mul_nonneg s0 (by linarith : (0:ℝ) ≤ D-Y)))
        (sq_nonneg ((D:ℝ) - x.2.y)))]
  · rw [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb]
    push_cast [Nat.cast_sub hb]
    have s1 : Y - D ≤ (x.2.y:ℝ) - D := by linarith
    nlinarith [sq_nonneg (Y-D), mul_nonneg (sub_nonneg.mpr s1)
      (add_nonneg (add_nonneg (sq_nonneg (Y-D)) (sq_nonneg ((x.2.y:ℝ)-D)))
        (sq_nonneg (Y-D + ((x.2.y:ℝ)-D))))]
  · have e1 : x.1.y = D := le_antisymm (hle.trans hb) ha
    have e2 : x.2.y = D := le_antisymm hb (e1 ▸ hle)
    have hY : Y = D := by
      rw [e1] at l; rw [e2] at u; linarith
    rw [e1, e2, Nat.sub_self, hY]
    simp
  · rw [Nat.sub_eq_zero_of_le hb]
    push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
    have ha' : (D:ℝ) ≤ x.1.y := by exact_mod_cast ha
    have s0 : 0 ≤ (x.1.y:ℝ) - D := by linarith
    have s1 : (x.1.y:ℝ) - D ≤ Y - D := by linarith
    have s2 : Y - D ≤ (x.2.y:ℝ) - D := by linarith
    nlinarith [mul_le_mul s1 s1 s0 (by linarith), mul_nonneg (sub_nonneg.mpr s2)
      (add_nonneg (add_nonneg (sq_nonneg (Y-D)) (sq_nonneg ((x.2.y:ℝ)-D)))
        (sq_nonneg (Y-D + ((x.2.y:ℝ)-D))))]

theorem Good.zero {k : ℕ} {x : Box} (h : Good k x) : Good 0 x := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.mono

/-- Affine weights on the real span of a good box, and exact corner weights. -/
theorem Good.real {x : Box} (h : Good 0 x) : ∃ mb kb mc kc : ℝ,
    (∀ y ∈ Icc (ry x.1) (ry x.2), bR y = mb*y+kb ∧ cR y = mc*y+kc) ∧
    (∀ e ∈ ends x, bR (ry e) = (e.b:ℝ)/D ∧ cR (ry e) = (e.c:ℝ)/D) ∧ x.1.y ≤ x.2.y := by
  obtain ⟨s,hs,h1,h2,hle,-,-⟩ := h
  obtain ⟨mb,kb,mc,kc,hl,-⟩ := piece_affine hs
  refine ⟨mb,kb,mc,kc,?_,?_,hle⟩
  · intro y hy
    apply hl
    have hD := D_pos
    obtain ⟨a1,-,-,-⟩ := h1
    obtain ⟨-,a2,-,-⟩ := h2
    have l : ry s.1 ≤ ry x.1 := div_le_div_of_nonneg_right (by exact_mod_cast a1) hD.le
    have u : ry x.2 ≤ ry s.2 := div_le_div_of_nonneg_right (by exact_mod_cast a2) hD.le
    exact ⟨l.trans hy.1, hy.2.trans u⟩
  · intro e he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact decode hs h1
    · exact decode hs h2

/-- Soundness of one `test`. -/
theorem test_sound {x y z : Box} (gx : Good 0 x) (gy : Good 0 y) (gz : Good 0 z)
    (h : test x y z = true) {p q r : ℝ} (hp : p ∈ rbox x) (hq : q ∈ rbox y)
    (hr : r ∈ rbox z) (hB : g p + g q + g r ≤ 27/2) : 0 ≤ V p q r := by
  obtain ⟨m₁,k₁,n₁,l₁,L₁,E₁,le₁⟩ := gx.real
  obtain ⟨m₂,k₂,n₂,l₂,L₂,E₂,le₂⟩ := gy.real
  obtain ⟨m₃,k₃,n₃,l₃,L₃,E₃,le₃⟩ := gz.real
  have hD := D_pos
  unfold test at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with h | h
  · exfalso
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast at h'
    have a := low_le le₁ hp
    have b := low_le le₂ hq
    have c := low_le le₃ hr
    have hm := mul_le_mul_of_nonneg_left hB (pow_nonneg hD.le 3)
    rw [mul_add, mul_add] at hm
    linarith
  · set K := (((width x ^ 2 + width y ^ 2 + width z ^ 2 : ℕ)) : ℝ)/(50*(D:ℝ)^2) with hK
    have hc : ∀ a ∈ [ry x.1, ry x.2], ∀ b ∈ [ry y.1, ry y.2], ∀ c ∈ [ry z.1, ry z.2],
        K ≤ V a b c := by
      intro a ha b hb c hc
      have pick : ∀ (w : Box) (t : ℝ), t ∈ [ry w.1, ry w.2] → ∃ e ∈ ends w, t = ry e := by
        intro w t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨w.1, by simp [ends], rfl⟩
        · exact ⟨w.2, by simp [ends], rfl⟩
      obtain ⟨e₁,he₁,rfl⟩ := pick x a ha
      obtain ⟨e₂,he₂,rfl⟩ := pick y b hb
      obtain ⟨e₃,he₃,rfl⟩ := pick z c hc
      have w := corner_real (h e₁ he₁ e₂ he₂ e₃ he₃)
      obtain ⟨b₁,c₁⟩ := E₁ e₁ he₁
      obtain ⟨b₂,c₂⟩ := E₂ e₂ he₂
      obtain ⟨b₃,c₃⟩ := E₃ e₃ he₃
      unfold V
      rw [b₁,c₁,b₂,c₂,b₃,c₃]
      exact w
    have := interp3 L₁ L₂ L₃ (ry_nonneg _) (ry_nonneg _) (ry_nonneg _) hp hq hr hc
    have eK : K = (ry x.2 - ry x.1)^2/50 + (ry y.2 - ry y.1)^2/50 + (ry z.2 - ry z.1)^2/50 := by
      rw [hK]
      unfold width ry
      push_cast [Nat.cast_sub le₁, Nat.cast_sub le₂, Nat.cast_sub le₃]
      field_simp
    linarith

theorem rbox_halves {x : Box} {p : ℝ} (hp : p ∈ rbox x) : ∃ a ∈ halves x, p ∈ rbox a := by
  rcases le_total p (ry (mid x)) with h | h
  · exact ⟨(x.1, mid x), by simp [halves], hp.1, h⟩
  · exact ⟨(mid x, x.2), by simp [halves], h, hp.2⟩

/-- Soundness of the dyadic descent `verify`, using midpoint compatibility. -/
theorem verify_sound (n : ℕ) : ∀ {x y z : Box}, Good n x → Good n y → Good n z →
    verify n x y z = true → ∀ {p q r : ℝ}, p ∈ rbox x → q ∈ rbox y → r ∈ rbox z →
    g p + g q + g r ≤ 27/2 → 0 ≤ V p q r := by
  induction n with
  | zero => intro x y z gx gy gz h p q r hp hq hr hB; exact test_sound gx gy gz h hp hq hr hB
  | succ n ih =>
    intro x y z gx gy gz h p q r hp hq hr hB
    simp only [verify, Bool.or_eq_true] at h
    rcases h with h | h
    · exact test_sound gx.zero gy.zero gz.zero h hp hq hr hB
    split_ifs at h
    · simp only [List.all_eq_true] at h
      obtain ⟨a,ha,hpa⟩ := rbox_halves hp
      exact ih (gx.halves.2 a ha) gy.mono gz.mono (h a ha) hpa hq hr hB
    · simp only [List.all_eq_true] at h
      obtain ⟨a,ha,hqa⟩ := rbox_halves hq
      exact ih gx.mono (gy.halves.2 a ha) gz.mono (h a ha) hp hqa hr hB
    · simp only [List.all_eq_true] at h
      obtain ⟨a,ha,hra⟩ := rbox_halves hr
      exact ih gx.mono gy.mono (gz.halves.2 a ha) (h a ha) hp hq hra hB

/-- Sorted triples of pieces are certified by `tripleGrid`. -/
theorem sorted_sound {x y z : Box} (hx : x ∈ pieces) (hy : y ∈ pieces) (hz : z ∈ pieces)
    (o₁ : x.1.y ≤ y.1.y) (o₂ : y.1.y ≤ z.1.y) {p q r : ℝ} (hp : p ∈ rbox x)
    (hq : q ∈ rbox y) (hr : r ∈ rbox z) (hB : g p + g q + g r ≤ 27/2) : 0 ≤ V p q r := by
  have h := tripleGrid
  unfold grid at h
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h x hx y hy z hz with h | h
  · omega
  · exact verify_sound 24 (pieces_good x hx) (pieces_good y hy) (pieces_good z hz) h hp hq hr hB

/-- The pieces cover `[0, 13/5]`. -/
theorem cover {p : ℝ} (hp : p ∈ Icc 0 (13/5)) : ∃ s ∈ pieces, p ∈ rbox s := by
  obtain ⟨l,u⟩ := hp
  have m : ∀ (a b c a' b' c' : ℕ), (knot a b c, knot a' b' c') ∈ pieces →
      (a:ℝ)/1000 ≤ p → p ≤ (a':ℝ)/1000 → ∃ s ∈ pieces, p ∈ rbox s :=
    fun a b c a' b' c' h h1 h2 => ⟨_, h, by simp only [rbox, ry_knot, mem_Icc]; exact ⟨h1,h2⟩⟩
  by_cases h1 : p ≤ 1/20
  · exact m 0 160 40 50 120 34 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : p ≤ 1/10
  · exact m 50 120 34 100 80 22 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : p ≤ 3/20
  · exact m 100 80 22 150 50 15 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h4 : p ≤ 1/5
  · exact m 150 50 15 200 20 10 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h5 : p ≤ 1/4
  · exact m 200 20 10 250 0 11 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h6 : p ≤ 2/5
  · exact m 250 0 11 400 0 0 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)
  · exact m 400 0 0 2600 0 0 (by simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, true_or, or_true]) (by norm_num; linarith) (by norm_num; linarith)

/-- **Light triple inequality** (the light-triple check) over the reals:
`f(uᵢ,uⱼ,uₖ) + ∑ᵢ [b(yᵢ) G(uⱼ,uₖ) + c(yᵢ)(uⱼ²+uₖ²)] ≥ 0` whenever all
`yᵢ ∈ [0, 13/5]` and `∑ (7uᵢ²−uᵢ³) ≤ 27/2`, with `uᵢ = yᵢ − 1`. -/
theorem lightTriple {p q r : ℝ} (hp : p ∈ Icc 0 (13/5)) (hq : q ∈ Icc 0 (13/5))
    (hr : r ∈ Icc 0 (13/5)) (hB : g p + g q + g r ≤ 27/2) : 0 ≤ V p q r := by
  obtain ⟨x,hx,hpx⟩ := cover hp
  obtain ⟨y,hy,hqy⟩ := cover hq
  obtain ⟨z,hz,hrz⟩ := cover hr
  have e1 : V p q r = V p r q := by unfold V Wf; ring
  have e2 : V p q r = V q p r := by unfold V Wf; ring
  have e3 : V p q r = V q r p := by unfold V Wf; ring
  have e4 : V p q r = V r p q := by unfold V Wf; ring
  have e5 : V p q r = V r q p := by unfold V Wf; ring
  rcases le_total x.1.y y.1.y with a | a <;> rcases le_total y.1.y z.1.y with b | b <;>
    rcases le_total x.1.y z.1.y with c | c <;>
    first
    | exact sorted_sound hx hy hz (by omega) (by omega) hpx hqy hrz hB
    | (rw [e1]; exact sorted_sound hx hz hy (by omega) (by omega) hpx hrz hqy (by linarith))
    | (rw [e2]; exact sorted_sound hy hx hz (by omega) (by omega) hqy hpx hrz (by linarith))
    | (rw [e3]; exact sorted_sound hy hz hx (by omega) (by omega) hqy hrz hpx (by linarith))
    | (rw [e4]; exact sorted_sound hz hx hy (by omega) (by omega) hrz hpx hqy (by linarith))
    | (rw [e5]; exact sorted_sound hz hy hx (by omega) (by omega) hrz hqy hpx (by linarith))

end

end CancellativeFive.Light
