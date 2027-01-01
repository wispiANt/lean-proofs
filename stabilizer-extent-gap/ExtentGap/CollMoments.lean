module
public import ExtentGap.CollPair
public import ExtentGap.CollHolder

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap.Coll

variable {k j m p q : ℕ} {ι : Type} [Fintype ι]

def edgeSum (g : Bits k → Bits j) (f : PolynomialSample k) : ℝ :=
  ∑ u : Edge g, (sign (f.1 u.1.1) : ℝ) * sign (f.1 u.1.2)

def sqSum (f : PolynomialSample k) : ℝ := (∑ x, (sign (f.1 x) : ℝ))^2

/-- Group the ordered pairs by common image to obtain a sum of squares. -/
theorem edgeSum_nonneg (g : Bits k → Bits j) (f : PolynomialSample k) : 0 ≤ edgeSum g f := by
  let w := fun x => (sign (f.1 x) : ℝ)
  have h : edgeSum g f = ∑ b, (∑ x with g x = b, w x)^2 := by
    let E := univ.filter fun u : Bits k × Bits k => g u.1 = g u.2
    unfold edgeSum
    rw [← sum_subtype E (p := fun u => g u.1 = g u.2) (by simp [E]) (fun u => w u.1 * w u.2)]
    unfold E
    rw [sum_filter,Fintype.sum_prod_type,← sum_fiberwise univ g]
    apply sum_congr rfl
    intro b _
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [mul_sum,sum_filter]
    simp [(mem_filter.mp hx).2,eq_comm]
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _

variable {g : Bits k → Bits j}

theorem edge_pow (f : PolynomialSample k) (g : Bits k → Bits j) (p : ℕ) :
    (↑(edgeSum g f ^ p : ℝ) : ℂ) = ∑ U : Fin p → Edge g, reads U f := by
  have h := Fintype.prod_sum (κ := fun _ : Fin p => Edge g)
    (fun _ u => phase (f.1 u.1.1) * phase (f.1 u.1.2))
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  simpa [edgeSum,reads,phase] using h

theorem sq_pow (f : PolynomialSample k) (hq : Fintype.card ι = 2*q) :
    (↑(sqSum f ^ q : ℝ) : ℂ) = ∑ X : ι → Bits k, character X f := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bits k) (fun _ x => phase (f.1 x))
  simp only [prod_const,card_univ,hq,pow_mul] at h
  simpa [sqSum,character,phase] using h

def endpoints (U : Fin p → Edge g) : Fin p ⊕ Fin p → Bits k :=
  Sum.elim (fun i => (U i).1.1) (fun i => (U i).1.2)

theorem endpoints_char (U : Fin p → Edge g) (f : PolynomialSample k) :
    character (endpoints U) f = reads U f := by
  rw [character,Fintype.prod_sum_type,reads,prod_mul_distrib]
  rfl

def matched (g : Bits k → Bits j) (p : ℕ) (ι : Type) [Fintype ι] :=
  univ.filter fun t : (Fin p → Edge g) × (ι → Bits k) =>
    balanced (Sum.elim (endpoints t.1) t.2)

theorem orthog_count {α β : Type} [Fintype α] [Fintype β] (X : α → β → Bits k)
    (M : PolynomialSample k → ℝ)
    (hM : ∀ f, (M f : ℂ) = ∑ a, character (X a) f) :
    ∑ f, M f = (Fintype.card (PolynomialSample k) : ℝ) *
      (univ.filter fun a => balanced (X a)).card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [hM]
  rw [sum_comm]
  simp_rw [orthogonality]
  rw [← sum_filter]
  simp [mul_comm]

theorem matched_moment (g : Bits k → Bits j) (p : ℕ) (hq : Fintype.card ι = 2*q) :
    mixed (edgeSum g) sqSum p q =
      (Fintype.card (PolynomialSample k) : ℝ) * (matched g p ι).card := by
  unfold mixed matched
  refine orthog_count (fun t : (Fin p → Edge g) × (ι → Bits k) =>
    Sum.elim (endpoints t.1) t.2) (fun f => edgeSum g f ^ p * sqSum f ^ q) ?_
  intro f
  rw [Complex.ofReal_mul,edge_pow,sq_pow f hq,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro U _
  rw [mul_sum]
  apply sum_congr rfl
  intro X _
  simp only [← endpoints_char,character,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem pair_moment (g : Bits k → Bits j) (m : ℕ) :
    ∑ f, edgeSum g f ^ m =
      (Fintype.card (PolynomialSample k) : ℝ) *
        (univ.filter (Good (ι := Fin m) (g := g))).card := by
  have h : (univ.filter (Good (ι := Fin m) (g := g))) =
      univ.filter fun U : Fin m → Edge g => balanced (endpoints U) := by
    ext U
    simp [Good,balanced,endpoints_char]
  rw [h]
  apply orthog_count (fun U : Fin m → Edge g => endpoints U)
  intro f
  simp_rw [edge_pow,endpoints_char]

theorem sq_moment (k m : ℕ) :
    ∑ f : PolynomialSample k, sqSum f ^ m =
      (Fintype.card (PolynomialSample k) : ℝ) * momentCount k m := by
  let _ : DecidableEq (Fin m ⊕ Fin m) := fun x y => Classical.propDecidable (x = y)
  unfold momentCount tuples
  simp only [Function.id_comp]
  refine orthog_count (fun X : (Fin m ⊕ Fin m) → Bits k => X) (fun f => sqSum f ^ m) ?_
  intro f
  exact sq_pow f (by simp [two_mul])

/-- Interpolate the all-pairs count with the unrestricted moment and cancel the sample size. -/
theorem matched_bound {s D : ℕ} (hg : AffineMap g)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^D)
    (hp : p + q = m) (hq : Fintype.card ι = 2*q)
    (hs : 0 < s) (hs' : m ≤ s^2) (hk : 2*D + 4*s ≤ k) :
    (matched g p ι).card ^ m ≤ (2^((k+1)*p))^m * momentCount k m ^ q := by
  let f : PolynomialSample k := ⟨fun _ => false, fun _ _ _ _ _ => rfl⟩
  have ha : 0 < ∑ b, edgeSum g b ^ m := by
    refine sum_pos' (fun b _ => pow_nonneg (edgeSum_nonneg g b) _) ⟨f,mem_univ _,?_⟩
    have : Nonempty (Edge g) := ⟨⟨(origin,origin),rfl⟩⟩
    apply pow_pos
    simp [edgeSum,f,sign,Fintype.card_pos]
  have hb : 0 < ∑ b : PolynomialSample k, sqSum b ^ m := by
    refine sum_pos' (fun b _ => pow_nonneg (sq_nonneg _) _) ⟨f,mem_univ _,?_⟩
    apply pow_pos
    simp [sqSum,f,sign,Bits]
  have h := holder (edgeSum g) sqSum (edgeSum_nonneg g) (fun _ => sq_nonneg _) hp ha hb
  rw [matched_moment g p hq,pair_moment,sq_moment] at h
  let N := Fintype.card (PolynomialSample k)
  let P := (univ.filter (Good (ι := Fin m) (g := g))).card
  have H : (N * (matched g p ι).card) ^ m ≤ (N * P)^p * (N * momentCount k m)^q := by
    exact_mod_cast h
  rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,hp] at H
  apply (Nat.le_of_mul_le_mul_left H (Nat.pow_pos (by exact Fintype.card_pos))).trans
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (pair_count hg hf hs hs' hk) p).trans_eq
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

end ExtentGap.Coll
