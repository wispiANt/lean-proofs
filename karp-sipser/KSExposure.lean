module

public import KSAttachment
public import KSWarning

@[expose] public section

/-! A bounded certificate for a left vertex makes every attachment
to a surviving right vertex require a second nearby attachment. -/
namespace KSExposure
open KSWarning KSAttachment Finset
variable {L R V : Type} (E : L → R → Prop)

/-- Only the listed left rows may occur as witnesses. Restricting them
to the ball minus the root prevents a later return to the root. -/
def localMsg (allowed : L → Prop) : ℕ → L → R → Prop
  | 0 => fun _ _ => False
  | t+1 => fun u v => allowed u ∧ ∀ w, w ≠ v → E u w →
      ∃ x, x ≠ u ∧ E x w ∧ localMsg allowed t x w

def certified (B : L → L → Prop) (t : ℕ) (u : L) : Prop :=
  ∀ w, E u w → ∃ x, x ≠ u ∧ E x w ∧
    localMsg E (fun i => B u i ∧ i ≠ u) t x w

theorem transfer (F : L → R → Prop) (allowed : L → Prop)
    (keep : ∀ i j, E i j → F i j)
    (back : ∀ i, allowed i → ∀ j, F i j → E i j)
    (t : ℕ) (u : L) (v : R) (m : localMsg E allowed t u v) :
    msg F t u v := by
  induction t generalizing u v with
  | zero => exact False.elim m
  | succ t ih =>
    intro w hw ew
    obtain ⟨x, ne, ex, mx⟩ := m.2 w hw (back u m.1 w ew)
    exact ⟨x, ne, keep x w ex, ih x w mx⟩

variable [DecidableEq V] (row : V → L) (col : V → R)

/-- The event permits arbitrary additions outside each protected region.
In particular the later exposure of rows in the proposed Hall set is allowed. -/
def survives (B : L → L → Prop) (G s : Finset V) : Prop :=
  ∃ (F : L → R → Prop) (S : R → Prop),
    Stable F S ∧ (∀ i j, E i j → F i j) ∧
    (∀ x ∈ s, F (row x) (col x) ∧ S (col x)) ∧
    ∀ x ∈ G, ∀ i, B (row x) i → ∀ j, F i j → E i j ∨
      ∃ y ∈ s, row y = i ∧ col y = j

omit [DecidableEq V] in
theorem collision (B : L → L → Prop) (G : Finset V)
    (root : ∀ x ∈ G, B (row x) (row x))
    (cert : ∀ x ∈ G, ∃ t, certified E B t (row x))
    (s : Finset V) (hs : survives E row col B G s)
    (x : V) (hx : x ∈ G) (xs : x ∈ s) :
    ∃ y ∈ s, y ≠ x ∧ B (row x) (row y) := by
  obtain ⟨F,S,stable,keep,live,changes⟩ := hs
  obtain ⟨t,h⟩ := cert x hx
  by_contra hn
  have only (i : L) (hi : B (row x) i) (j : R) (e : F i j) :
      E i j ∨ row x = i ∧ col x = j := by
    rcases changes x hx i hi j e with old | ⟨y,ys,ry,cy⟩
    · exact .inl old
    have eq : y = x := Classical.byContradiction fun ne =>
      hn ⟨y,ys,ne,ry.symm ▸ hi⟩
    subst y
    exact .inr ⟨ry,cy⟩
  have back : ∀ i, (B (row x) i ∧ i ≠ row x) → ∀ j, F i j → E i j :=
    fun i hi j e => (only i hi.1 j e).resolve_right fun he => hi.2 he.1.symm
  apply blocks F S stable (t+1) (row x) (col x) (live x xs).1 _ (live x xs).2
  intro w hw ew
  have old := (only _ (root x hx) w ew).resolve_right fun he => hw he.2.symm
  obtain ⟨i, ne, ei, mi⟩ := h w old
  exact ⟨i,ne,keep _ _ ei,transfer E F _ keep back t i w mi⟩

variable [Fintype V]

theorem exposureBound (B : L → L → Prop) (G : Finset V)
    (root : ∀ x ∈ G, B (row x) (row x))
    (cert : ∀ x ∈ G, ∃ t, certified E B t (row x))
    (N : V → Finset V)
    (near : ∀ x ∈ G, ∀ y, B (row x) (row y) → y ∈ N x)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (small : 4 * d * p ≤ 1) :
    mass p (survives E row col B G) ≤ Real.exp (G.card * (-p + 2 * d * p^2)) := by
  apply attachment N hp hp' refl sym d deg small
  intro s hs x hx xs
  obtain ⟨y,ys,ne,b⟩ := collision E row col B G root cert s hs x hx xs
  exact ⟨y,near x hx y b,ne,ys⟩

/-- Explicit sparse scaling. Here a is the guaranteed fraction of
certified rows and k−1 is the number of proposed right vertices. -/
theorem sparseExposure (B : L → L → Prop) (G : Finset V)
    (root : ∀ x ∈ G, B (row x) (row x))
    (cert : ∀ x ∈ G, ∃ t, certified E B t (row x))
    (N : V → Finset V)
    (near : ∀ x ∈ G, ∀ y, B (row x) (row y) → y ∈ N x)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d)
    {a c n k b : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n)
    (hd : (d : ℝ) ≤ b*k) (small : 4*(b*k)*c ≤ n)
    (size : a*n*(k-1) ≤ G.card) (upper : (G.card : ℝ) ≤ n*k) :
    mass (c/n) (survives E row col B G) ≤
      Real.exp (-c*a*(k-1) + 2*b*c^2*k^2/n) := by
  have sm : 4 * (d : ℝ) * (c/n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hn, one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hc).trans small
  refine (exposureBound E row col B G root cert N near refl sym d deg
    (div_nonneg hc hn.le) ((div_lt_one hn).mpr hcn) sm).trans ?_
  apply Real.exp_le_exp.mpr
  rw [mul_add, mul_neg]
  apply add_le_add
  · apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right size (div_nonneg hc hn.le)))
    exact le_of_eq (by field_simp)
  · calc
      _ ≤ n*k * (2*(d : ℝ)*(c/n)^2) := mul_le_mul_of_nonneg_right upper (by positivity)
      _ ≤ n*k * (2*(b*k)*(c/n)^2) := by
        apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans upper)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (sq_nonneg _)
      _ = _ := by field_simp

/-- Independent second exposure. Its forbidden set may depend on all first
stage observations. Both size tests are made before the relevant exposure. -/
theorem twoStage {W : Type} [DecidableEq W] [Fintype W]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1)
    (A : Finset V → Prop) (T : Finset V → Finset W)
    (P : Finset V → Finset W → Prop)
    (u m : ℝ) (first : mass p A ≤ Real.exp u)
    (necessary : ∀ s t, P s t → A s ∧ m ≤ (T s).card ∧ Disjoint (T s) t) :
    (∑ s ∈ (univ : Finset V).powerset, weight p s * mass p (P s)) ≤
      Real.exp (u - p*m) := by
  classical
  rw [sub_eq_add_neg, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right first (Real.exp_pos _).le)
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  have hw : 0 ≤ weight p s := by unfold weight; positivity
  by_cases ex : ∃ t, P s t
  · obtain ⟨t,ht⟩ := ex
    obtain ⟨ha,hm,_⟩ := necessary s t ht
    rw [ite_eq_left ha]
    apply mul_le_mul_of_nonneg_left _ hw
    have h := mass_mono hp hp'.le (A := P s) (B := cylinder ∅ (T s))
      (fun z hz => ⟨empty_subset _,(necessary s z hz).2.2⟩)
    rw [cyl _ _ (by simp), card_empty, pow_zero, one_mul] at h
    refine h.trans ?_
    calc
      _ ≤ Real.exp (-p) ^ (T s).card := pow_le_pow_left₀ hq
        (by linarith [Real.add_one_le_exp (-p)]) _
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hm hp]
  · push Not at ex
    simp only [ex, ↓reduceIte, sum_const_zero, mul_zero]
    exact mul_nonneg (by split <;> simp [hw]) (Real.exp_pos _).le

#print axioms sparseExposure
#print axioms twoStage
end KSExposure
