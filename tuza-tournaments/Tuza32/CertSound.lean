module

public import Mathlib

@[expose] public section

/-! Integer coefficient certificates for strict positivity over ℚ. Lists are in
ascending degree order. A nested list has the κ coefficients on the outside. -/
namespace Tuza32.Cert

variable {A B C : Type}

def ev (f : A → ℚ) (x : ℚ) : List A → ℚ
  | [] => 0
  | a :: as => f a + x * ev f x as

def uni (p : List ℤ) (t : ℚ) : ℚ := ev Int.cast t p
def poly (p : List (List ℤ)) (t k : ℚ) : ℚ := ev (fun cs => uni cs t) k p

/-- `a :: as` represents `a*z^as.length + y * H(as)`. -/
def he (f : A → ℚ) (y z : ℚ) : List A → ℚ
  | [] => 0
  | a :: as => f a * z ^ as.length + y * he f y z as

private theorem he_map (f : B → ℚ) (g : A → B) (p : List A) (y z : ℚ) :
    he f y z (p.map g) = he (f ∘ g) y z p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [he, ih]

private theorem he_scale (f g : A → ℚ) (c : ℚ) (p : List A) (y z : ℚ)
    (h : ∀ a, g a = c * f a) : he g y z p = c * he f y z p := by
  induction p with
  | nil => simp [he]
  | cons a p ih => simp only [he, h, ih]; ring

private theorem he_end (f : A → ℚ) (zero : A) (hz : f zero = 0) (p : List A) (y z : ℚ) :
    he f y z (p ++ [zero]) = z * he f y z p := by
  induction p with
  | nil => simp [he, hz]
  | cons a p ih => simp [he, ih, pow_succ]; ring

private theorem he_zip (f : A → ℚ) (g : B → ℚ) (h : C → ℚ) (op : A → B → C)
    (a : List A) (b : List B) (y z : ℚ) (hlen : a.length = b.length)
    (hop : ∀ a b, h (op a b) = f a + g b) :
    he h y z (List.zipWith op a b) = he f y z a + he g y z b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [he]
  | cons v a ih =>
    cases b with
    | nil => simp at hlen
    | cons w b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [he, ih b hlen, hop, hlen]; ring

def step (zero : A) (add : A → A → A) (a b : A → A) (p : List A) : List A :=
  List.zipWith add (p.map a ++ [zero]) (zero :: p.map b)

private theorem step_len (zero : A) (add : A → A → A) (a b : A → A) (p : List A) :
    (step zero add a b p).length = p.length + 1 := by simp [step]

private theorem he_step (f : A → ℚ) (zero : A) (add : A → A → A) (a b : A → A)
    (u v y z : ℚ) (p : List A) (h0 : f zero = 0) (ha : ∀ s t, f (add s t) = f s + f t)
    (hu : ∀ s, f (a s) = u * f s) (hv : ∀ s, f (b s) = v * f s) :
    he f y z (step zero add a b p) = (u*z + v*y) * he f y z p := by
  rw [step, he_zip f f f _ _ _ _ _ (by simp) ha, he_end f _ h0]
  simp only [he, h0, zero_mul, zero_add, he_map]
  rw [he_scale f (f ∘ a) u _ _ _ hu, he_scale f (f ∘ b) v _ _ _ hv]
  ring

/-- Homogeneous Horner substitution. The second output carries powers of `c*z+d*y`.
The first carries that same power times the original polynomial at `(u*z+v*y)/(c*z+d*y)`. -/
def transform (zero : A) (add : A → A → A) (smul : ℤ → A → A)
    (a b : A → A) (c d : ℤ) : List A → List A × List ℤ
  | [] => ([zero], [1])
  | s :: ss =>
    let (q, w) := transform zero add smul a b c d ss
    let w' := step 0 (· + ·) (c * ·) (d * ·) w
    (List.zipWith add (step zero add a b q) (w'.map (fun i => smul i s)), w')

private theorem transform_spec (f : A → ℚ) (zero : A) (add : A → A → A) (smul : ℤ → A → A)
    (a b : A → A) (c d : ℤ) (u v y z : ℚ) (p : List A)
    (h0 : f zero = 0) (ha : ∀ s t, f (add s t) = f s + f t)
    (hs : ∀ (i : ℤ) s, f (smul i s) = (i : ℚ) * f s)
    (hu : ∀ s, f (a s) = u * f s) (hv : ∀ s, f (b s) = v * f s)
    (hn : (c : ℚ)*z + d*y ≠ 0) :
    let (q, w) := transform zero add smul a b c d p
    q.length = w.length ∧
      he (Int.cast : ℤ → ℚ) y z w = ((c : ℚ)*z + d*y) ^ p.length ∧
      he f y z q = ((c : ℚ)*z + d*y) ^ p.length *
        ev f ((u*z + v*y) / ((c : ℚ)*z + d*y)) p := by
  induction p with
  | nil => simp [transform, he, ev, h0]
  | cons s p ih =>
    simp only [transform, List.length_cons] at *
    rcases ih with ⟨hlen, hw, hq⟩
    have hw' := he_step (Int.cast : ℤ → ℚ) 0 (· + ·) (c * ·) (d * ·) c d y z
      (transform zero add smul a b c d p).2 (by simp) (by simp) (by simp) (by simp)
    rw [hw, ← pow_succ'] at hw'
    have hlen' : (step zero add a b (transform zero add smul a b c d p).1).length =
        ((step 0 (· + ·) (c * ·) (d * ·) (transform zero add smul a b c d p).2).map
          (fun i => smul i s)).length := by simp [step_len, hlen]
    refine ⟨by simp [hlen'], hw', ?_⟩
    rw [he_zip f f f _ _ _ _ _ hlen' ha, he_step f _ _ _ _ u v y z _ h0 ha hu hv, hq, he_map]
    rw [he_scale (Int.cast : ℤ → ℚ) (f ∘ fun i => smul i s) (f s) _ _ _
      (fun i => by simp only [Function.comp_apply, hs, mul_comm]), hw']
    simp only [ev, pow_succ']
    set n : ℚ := (c : ℚ)*z + d*y
    set m : ℚ := u*z + v*y
    generalize ev f (m/n) p = value
    have hcancel : n * (m/n) = m := by rw [mul_comm, div_mul_cancel₀ _ hn]
    linear_combination -(n ^ p.length * value) * hcancel

private theorem he_pos (f : A → ℚ) (p : List A) (y z : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 < y + z) (hn : p ≠ []) (hp : ∀ a ∈ p, 0 < f a) : 0 < he f y z p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have ha := hp a (by simp)
    have htail : ∀ b ∈ p, 0 < f b := fun b hb => hp b (by simp [hb])
    cases p with
    | nil => simpa [he] using ha
    | cons b p =>
      have ht := ih (by simp) htail
      by_cases hz' : 0 < z
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (pow_pos hz' _)) (mul_nonneg hy ht.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (pow_nonneg hz _)) (mul_pos (by linarith) ht)

private theorem he_nonneg (f : A → ℚ) (p : List A) (y z : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : ∀ a ∈ p, 0 ≤ f a) : 0 ≤ he f y z p := by
  induction p with
  | nil => simp [he]
  | cons a p ih =>
    exact add_nonneg (mul_nonneg (hp a (by simp)) (pow_nonneg hz _))
      (mul_nonneg hy (ih (fun b hb => hp b (by simp [hb]))))

private theorem interpolate {l h x : ℚ} (hl : l ≤ x) (hh : x ≤ h) :
    ∃ y z : ℚ, 0 ≤ y ∧ 0 ≤ z ∧ y + z = 1 ∧ l*z + h*y = x := by
  by_cases heq : l = h
  · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by rw [heq] at hl ⊢; linarith⟩
  · have hw : 0 < h-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) heq)
    let y := (x-l)/(h-l)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hw.le
    have h1 : y ≤ 1 := (div_le_iff₀ hw).mpr (by linarith)
    refine ⟨y, 1-y, hy, sub_nonneg.mpr h1, by ring, ?_⟩
    dsimp [y]
    field_simp
    <;> ring

def intTransform (a b c d : ℤ) (p : List ℤ) : List ℤ :=
  (transform 0 (· + ·) (· * ·) (a * ·) (b * ·) c d p).1

private theorem intTransform_spec (a b c d : ℤ) (y z : ℚ) (p : List ℤ)
    (hn : (c : ℚ)*z + d*y ≠ 0) :
    he (Int.cast : ℤ → ℚ) y z (intTransform a b c d p) = ((c : ℚ)*z + d*y)^p.length *
      uni p (((a : ℚ)*z + b*y) / ((c : ℚ)*z + d*y)) :=
  (transform_spec (Int.cast : ℤ → ℚ) 0 (· + ·) (· * ·) (a * ·) (b * ·) c d a b y z p
    (by simp) (by simp) (by simp) (by simp) (by simp) hn).2.2

/-- Shift by an integer and test the constant and all higher coefficients. -/
def rayCheck (p : List ℤ) (start : ℤ) : Bool :=
  match intTransform start 1 1 0 p with
  | [] => false
  | a :: as => decide (0 < a) && as.all (fun b => decide (0 ≤ b))

theorem ray_pos (p : List ℤ) (start : ℤ) (hc : rayCheck p start = true)
    (t : ℚ) (ht : (start : ℚ) ≤ t) : 0 < uni p t := by
  let y := t - start
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  have hh := intTransform_spec start 1 1 0 y 1 p (by norm_num)
  norm_num at hh
  rw [show (start : ℚ) + y = t by dsimp [y]; ring] at hh
  rw [← hh]
  unfold rayCheck at hc
  split at hc
  · contradiction
  · rename_i a as heq
    rw [heq, he]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    simp only [one_pow, mul_one]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hc.1)
      (mul_nonneg hy (he_nonneg _ _ _ _ hy zero_le_one (by
        intro b hb; exact_mod_cast hc.2 b hb)))

structure Span where
  lo : ℤ
  hi : ℤ
  scale : ℤ

def Span.lower (s : Span) : ℚ := (s.lo : ℚ) / s.scale
def Span.upper (s : Span) : ℚ := (s.hi : ℚ) / s.scale

/-- Strict signs of all homogeneous coefficients certify the closed interval. -/
def intervalCheck (p : List ℤ) (s : Span) : Bool :=
  let q := intTransform s.lo s.hi s.scale s.scale p
  decide (0 < s.scale) && !q.isEmpty && q.all (fun a => decide (0 < a))

theorem interval_pos (p : List ℤ) (s : Span) (hc : intervalCheck p s = true)
    (t : ℚ) (hl : s.lower ≤ t) (hh : t ≤ s.upper) : 0 < uni p t := by
  obtain ⟨y, z, hy, hz, hsum, hval⟩ := interpolate hl hh
  simp [intervalCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have hs : (0 : ℚ) < s.scale := by exact_mod_cast hc.1.1
  have hd : (s.scale : ℚ)*z + s.scale*y = s.scale := by linear_combination s.scale * hsum
  have hv : ((s.lo : ℚ)*z + s.hi*y) / (s.scale : ℚ) = t := by
    rw [← hval]
    unfold Span.lower Span.upper
    field_simp
  have h := intTransform_spec s.lo s.hi s.scale s.scale y z p (by rw [hd]; exact hs.ne')
  rw [hd, hv] at h
  have hp := he_pos (Int.cast : ℤ → ℚ) _ y z hy hz (by linarith) hc.1.2 (by
    intro a ha; exact_mod_cast hc.2 a ha)
  rw [h] at hp
  exact pos_of_mul_pos_right hp (pow_nonneg hs.le _)

def zadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: zadd p q

private theorem uni_add (p q : List ℤ) (t : ℚ) : uni (zadd p q) t = uni p t + uni q t := by
  induction p generalizing q with
  | nil => simp [zadd, uni, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd, uni, ev]
    | cons b q =>
      simp only [zadd, uni, ev, Int.cast_add] at *
      rw [ih]
      ring

def zscale (i : ℤ) (p : List ℤ) : List ℤ := p.map (i * ·)

private theorem uni_scale (i : ℤ) (p : List ℤ) (t : ℚ) : uni (zscale i p) t = i * uni p t := by
  induction p with
  | nil => simp [uni, ev, zscale]
  | cons a p ih => simp only [uni, ev, zscale, List.map_cons, Int.cast_mul] at *; rw [ih]; ring

def zlin (a b : ℤ) (p : List ℤ) : List ℤ := zadd (zscale a p) (0 :: zscale b p)

private theorem uni_lin (a b : ℤ) (p : List ℤ) (t : ℚ) :
    uni (zlin a b p) t = (a+b*t)*uni p t := by
  rw [zlin, uni_add, uni_scale, show uni (0 :: zscale b p) t = t * uni (zscale b p) t by simp [uni, ev]]
  rw [uni_scale]
  ring

/-- Lower and upper affine bounds on κ with a shared integer denominator. -/
structure Band where
  lo₀ : ℤ
  lo₁ : ℤ
  hi₀ : ℤ
  hi₁ : ℤ
  scale : ℤ

def Band.lower (b : Band) (t : ℚ) : ℚ := ((b.lo₀ : ℚ) + b.lo₁*t) / b.scale
def Band.upper (b : Band) (t : ℚ) : ℚ := ((b.hi₀ : ℚ) + b.hi₁*t) / b.scale

def bandTransform (p : List (List ℤ)) (b : Band) : List (List ℤ) :=
  (transform [] zadd zscale (zlin b.lo₀ b.lo₁) (zlin b.hi₀ b.hi₁) b.scale b.scale p).1

private theorem bandTransform_spec (p : List (List ℤ)) (b : Band) (t k y z : ℚ)
    (hs : (0 : ℚ) < b.scale) (h1 : y+z = 1) (hk : b.lower t * z + b.upper t * y = k) :
    he (fun cs => uni cs t) y z (bandTransform p b) = (b.scale : ℚ)^p.length * poly p t k := by
  have hd : (b.scale : ℚ)*z + b.scale*y = b.scale := by linear_combination b.scale * h1
  have h := (transform_spec (fun cs => uni cs t) [] zadd zscale (zlin b.lo₀ b.lo₁)
    (zlin b.hi₀ b.hi₁) b.scale b.scale ((b.lo₀ : ℚ)+b.lo₁*t) ((b.hi₀ : ℚ)+b.hi₁*t)
    y z p rfl (fun s u => uni_add s u t) (fun i s => uni_scale i s t)
    (fun s => uni_lin _ _ s t) (fun s => uni_lin _ _ s t) (by rw [hd]; exact hs.ne')).2.2
  rw [hd] at h
  have hv : (((b.lo₀ : ℚ)+b.lo₁*t)*z + ((b.hi₀ : ℚ)+b.hi₁*t)*y) / (b.scale : ℚ) = k := by
    rw [← hk]; unfold Band.lower Band.upper; field_simp
  rw [hv] at h
  exact h

inductive Strip where
  | ray (start : ℤ)
  | closed (s : Span)

def Strip.contains : Strip → ℚ → Prop
  | .ray start, t => (start : ℚ) ≤ t
  | .closed s, t => s.lower ≤ t ∧ t ≤ s.upper

def Strip.stripCheck : Strip → List ℤ → Bool
  | .ray start, p => rayCheck p start
  | .closed s, p => intervalCheck p s

private theorem Strip.pos (s : Strip) (p : List ℤ) (t : ℚ)
    (hc : s.stripCheck p = true) (ht : s.contains t) : 0 < uni p t := by
  cases s with
  | ray start => exact ray_pos p start hc t ht
  | closed s => exact interval_pos p s hc t ht.1 ht.2

def Span.left (s : Span) : Span := ⟨2*s.lo, s.lo+s.hi, 2*s.scale⟩
def Span.right (s : Span) : Span := ⟨s.lo+s.hi, 2*s.hi, 2*s.scale⟩

private theorem Span.cover (s : Span) (t : ℚ) (ht : (Strip.closed s).contains t) :
    (Strip.closed s.left).contains t ∨ (Strip.closed s.right).contains t := by
  change s.lower ≤ t ∧ t ≤ s.upper at ht
  have hl : s.left.lower = s.lower := by
    simp only [Span.left, Span.lower, Int.cast_mul, Int.cast_ofNat]; rw [mul_div_mul_left _ _ (by norm_num)]
  have hr : s.right.upper = s.upper := by
    simp only [Span.right, Span.upper, Int.cast_mul, Int.cast_ofNat]; rw [mul_div_mul_left _ _ (by norm_num)]
  rcases le_total t s.left.upper with h | h
  · exact Or.inl ⟨hl.symm ▸ ht.1, h⟩
  · exact Or.inr ⟨h, hr.symm ▸ ht.2⟩

def Band.left (b : Band) : Band :=
  ⟨2*b.lo₀, 2*b.lo₁, b.lo₀+b.hi₀, b.lo₁+b.hi₁, 2*b.scale⟩
def Band.right (b : Band) : Band :=
  ⟨b.lo₀+b.hi₀, b.lo₁+b.hi₁, 2*b.hi₀, 2*b.hi₁, 2*b.scale⟩

private theorem Band.cover (b : Band) (t k : ℚ) (hl : b.lower t ≤ k) (hh : k ≤ b.upper t) :
    (b.left.lower t ≤ k ∧ k ≤ b.left.upper t) ∨ (b.right.lower t ≤ k ∧ k ≤ b.right.upper t) := by
  have l : b.left.lower t = b.lower t := by
    simp only [Band.left, Band.lower, Int.cast_mul, Int.cast_ofNat]
    rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ (by norm_num)]
  have r : b.right.upper t = b.upper t := by
    simp only [Band.right, Band.upper, Int.cast_mul, Int.cast_ofNat]
    rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ (by norm_num)]
  rcases le_total k (b.left.upper t) with h | h
  · exact Or.inl ⟨l.symm ▸ hl, h⟩
  · exact Or.inr ⟨h, r.symm ▸ hh⟩

/-- A dyadic subdivision of a closed box or a half-line times a band. -/
inductive Subdivision where
  | leaf
  | splitT (left right : Subdivision)
  | splitK (left right : Subdivision)

def stripCheck (p : List (List ℤ)) (s : Strip) (b : Band) : Subdivision → Bool
  | .leaf =>
    let q := bandTransform p b
    decide (0 < b.scale) && !q.isEmpty && q.all s.stripCheck
  | .splitT l r =>
    match s with
    | .ray _ => false
    | .closed span => stripCheck p (.closed span.left) b l && stripCheck p (.closed span.right) b r
  | .splitK l r => stripCheck p s b.left l && stripCheck p s b.right r

private theorem check_pos (p : List (List ℤ)) (s : Strip) (b : Band) (tr : Subdivision)
    (hc : stripCheck p s b tr = true) (t k : ℚ) (ht : s.contains t)
    (hl : b.lower t ≤ k) (hh : k ≤ b.upper t) : 0 < poly p t k := by
  induction tr generalizing s b with
  | leaf =>
    simp [stripCheck, Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨y, z, hy, hz, h1, hk⟩ := interpolate hl hh
    have hs : (0 : ℚ) < b.scale := by exact_mod_cast hc.1.1
    have hp := he_pos (fun cs => uni cs t) _ y z hy hz (by linarith) hc.1.2
      (fun a ha => s.pos a t (hc.2 a ha) ht)
    rw [bandTransform_spec p b t k y z hs h1 hk] at hp
    exact pos_of_mul_pos_right hp (pow_nonneg hs.le _)
  | splitT l r il ir =>
    cases s with
    | ray _ => simp [stripCheck] at hc
    | closed span =>
      simp only [stripCheck, Bool.and_eq_true] at hc
      rcases span.cover t ht with ht | ht
      · exact il _ _ hc.1 ht hl hh
      · exact ir _ _ hc.2 ht hl hh
  | splitK l r il ir =>
    simp only [stripCheck, Bool.and_eq_true] at hc
    rcases b.cover t k hl hh with h | h
    · exact il _ _ hc.1 ht h.1 h.2
    · exact ir _ _ hc.2 ht h.1 h.2

def boxCheck (p : List (List ℤ)) (s : Span) (b : Band) (tr : Subdivision) : Bool :=
  stripCheck p (.closed s) b tr

def bandRayCheck (p : List (List ℤ)) (start : ℤ) (b : Band) (tr : Subdivision) : Bool :=
  stripCheck p (.ray start) b tr

theorem box_pos (p : List (List ℤ)) (s : Span) (b : Band) (tr : Subdivision)
    (hc : boxCheck p s b tr = true) (t k : ℚ) (ht : s.lower ≤ t) (ht' : t ≤ s.upper)
    (hl : b.lower t ≤ k) (hh : k ≤ b.upper t) : 0 < poly p t k :=
  check_pos p (.closed s) b tr hc t k ⟨ht, ht'⟩ hl hh

theorem band_ray_pos (p : List (List ℤ)) (start : ℤ) (b : Band) (tr : Subdivision)
    (hc : bandRayCheck p start b tr = true) (t k : ℚ) (ht : (start : ℚ) ≤ t)
    (hl : b.lower t ≤ k) (hh : k ≤ b.upper t) : 0 < poly p t k :=
  check_pos p (.ray start) b tr hc t k ht hl hh

end Tuza32.Cert
