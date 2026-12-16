module

public import EK.Pack4Test
public import EK.Pack4Digit

@[expose] public section


/-! Packed polynomials over the closed unit cube times the nonnegative half-line. A witness lists monomials
with repetitions, so product witnesses are simply Cartesian products. We
collect like terms only once, at the final mask test. -/
namespace EK.Large.Pack4
open Finset EK.Finite EK.Finite.Box
noncomputable section

abbrev Deg := ℕ × ℕ × ℕ × ℕ

def idx (i : Deg) : ℕ := i.1 + 5*i.2.1 + 25*i.2.2.1 + 125*i.2.2.2
def code (i : Deg) : ℤ := (2^1024)^idx i
def term (x : ℝ) (n i : ℕ) := x^i*(1-x)^(n-i)
def wt (x y z u : ℝ) (d i : Deg) :=
  term x d.1 i.1 * term y d.2.1 i.2.1 * term z d.2.2.1 i.2.2.1 * u^i.2.2.2

def Rep (x y z u : ℝ) (p : Packed) (d : Deg) (f : ℝ) : Prop :=
  0 < p.den ∧ ∃ (ι : Type) (s : Finset ι) (i : ι → Deg) (c : ι → ℤ),
    (∀ a ∈ s, i a ≤ d) ∧
    (∑ a ∈ s, |c a|) ≤ (p.mass : ℤ) ∧
    (∑ a ∈ s, c a * code (i a)) = p.val ∧
    (∑ a ∈ s, (c a : ℝ) * wt x y z u d (i a)) = p.den*f

namespace Rep

variable {x y z u f g : ℝ} {p q : Packed} {d e : Deg}

private theorem mono (x y z u : ℝ) {i d : Deg} (hi : i ≤ d) :
    Rep x y z u (bit (idx i)) d (wt x y z u d i) := by
  refine ⟨by exact Nat.zero_lt_one, Unit, {()}, fun _ => i, fun _ => 1,
    fun _ _ => hi, ?_, ?_, ?_⟩ <;> simp only [bit,code,pow_mul,sum_singleton,abs_one,Nat.cast_one,Int.cast_one,one_mul,le_refl]

theorem oX (x y z u : ℝ) : Rep x y z u (bit 0) (1,0,0,0) (1-x) := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,0,0)) (d := (1,0,0,0)) (by decide)
theorem oY (x y z u : ℝ) : Rep x y z u (bit 0) (0,1,0,0) (1-y) := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,0,0)) (d := (0,1,0,0)) (by decide)
theorem oZ (x y z u : ℝ) : Rep x y z u (bit 0) (0,0,1,0) (1-z) := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,0,0)) (d := (0,0,1,0)) (by decide)
theorem X (x y z u : ℝ) : Rep x y z u (bit 1) (1,0,0,0) x := by
  simpa [idx,wt,term] using mono x y z u (i := (1,0,0,0)) (d := (1,0,0,0)) (by decide)
theorem Y (x y z u : ℝ) : Rep x y z u (bit 5) (0,1,0,0) y := by
  simpa [idx,wt,term] using mono x y z u (i := (0,1,0,0)) (d := (0,1,0,0)) (by decide)
theorem Z (x y z u : ℝ) : Rep x y z u (bit 25) (0,0,1,0) z := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,1,0)) (d := (0,0,1,0)) (by decide)

theorem one (x y z u : ℝ) : Rep x y z u (bit 0) (0,0,0,0) 1 := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,0,0)) (d := (0,0,0,0)) (by decide)

theorem powR (x y z u : ℝ) (j : ℕ) :
    Rep x y z u (bit (125*j)) (0,0,0,j) (u^j) := by
  simpa [idx,wt,term] using mono x y z u (i := (0,0,0,j)) (d := (0,0,0,j)) le_rfl

theorem R (x y z u : ℝ) : Rep x y z u (bit 125) (0,0,0,1) u := by
  simpa using powR x y z u 1

theorem sc (h : Rep x y z u p d f) (r : Rat) : Rep x y z u (Box.sc r p) d ((r : ℝ)*f) := by
  obtain ⟨hp,ι,s,i,c,hi,hm,hv,hf⟩ := h
  refine ⟨Nat.mul_pos r.den_pos hp,ι,s,i,fun a => r.num*c a,hi,?_,?_,?_⟩
  · simp only [Box.sc, abs_mul, ← Finset.mul_sum, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · simp only [Box.sc, Box.product_eq, mul_assoc, ← Finset.mul_sum, hv]
  · simp only [Box.sc, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hf, Nat.cast_mul, Rat.cast_def]
    have := r.den_pos
    field_simp

private theorem code_add (i j : Deg) : code (i+j) = code i * code j := by
  unfold code
  rw [← pow_add]
  congr 1
  simp [idx]; ring

private theorem term_mul (x : ℝ) {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    term x (a+b) (i+j) = term x a i * term x b j := by
  simp only [term, show a+b-(i+j) = a-i+(b-j) by omega, pow_add]
  ring

private theorem wt_mul {i j : Deg} (hi : i ≤ d) (hj : j ≤ e) :
    wt x y z u (d+e) (i+j) = wt x y z u d i * wt x y z u e j := by
  simp only [wt,Prod.fst_add,Prod.snd_add]
  rw [term_mul x hi.1 hj.1,term_mul y hi.2.1 hj.2.1,term_mul z hi.2.2.1 hj.2.2.1,pow_add]
  ring

theorem mul (h : Rep x y z u p d f) (k : Rep x y z u q e g) :
    Rep x y z u (p*q) (d+e) (f*g) := by
  obtain ⟨hp,ι,s,i,c,hi,hm,hv,hf⟩ := h
  obtain ⟨hq,κ,t,j,b,hj,hn,hw,hg⟩ := k
  change Rep x y z u (Box.mul p q) _ _
  refine ⟨Nat.mul_pos hp hq,ι × κ,s ×ˢ t,fun a => i a.1 + j a.2,fun a => c a.1*b a.2,
    ?_,?_,?_,?_⟩
  · intro a ha
    have h1 := hi _ (mem_product.mp ha).1
    have h2 := hj _ (mem_product.mp ha).2
    exact ⟨Nat.add_le_add h1.1 h2.1,Nat.add_le_add h1.2.1 h2.2.1,Nat.add_le_add h1.2.2.1 h2.2.2.1,
      Nat.add_le_add h1.2.2.2 h2.2.2.2⟩
  · simp only [Box.mul,sum_product,abs_mul,← sum_mul_sum,Nat.cast_mul]
    exact mul_le_mul hm hn (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · simp only [Box.mul,Box.product_eq,sum_product,code_add,← hv,← hw,sum_mul_sum]
    apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro b hb
    ring
  · simp only [Box.mul, sum_product, Nat.cast_mul]
    rw [show (p.den:ℝ)*q.den*(f*g) = p.den*f*(q.den*g) by ring,← hf,← hg,sum_mul_sum]
    apply sum_congr rfl; intro a ha
    apply sum_congr rfl; intro b hb
    rw [Int.cast_mul,wt_mul (hi _ ha) (hj _ hb)]
    ring

theorem add (h : Rep x y z u p d f) (k : Rep x y z u q d g) :
    Rep x y z u (p+q) d (f+g) := by
  obtain ⟨hp,ι,s,i,c,hi,hm,hv,hf⟩ := h
  obtain ⟨hq,κ,t,j,b,hj,hn,hw,hg⟩ := k
  let G := Nat.gcd p.den q.den
  let A := q.den / G
  let B := p.den / G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hp
  have ha : G ∣ q.den := Nat.gcd_dvd_right _ _
  have hb : G ∣ p.den := Nat.gcd_dvd_left _ _
  have hA : 0 < A := Nat.div_pos (Nat.le_of_dvd hq ha) hG
  have hden : p.den*A = q.den*B := by
    apply Nat.eq_of_mul_eq_mul_right hG
    unfold A B
    rw [mul_assoc,mul_assoc, Nat.div_mul_cancel ha, Nat.div_mul_cancel hb,mul_comm]
  change Rep x y z u ⟨p.val*A+q.val*B,p.mass*A+q.mass*B,p.den*A⟩ d _
  refine ⟨Nat.mul_pos hp hA,ι ⊕ κ,s.disjSum t,Sum.elim i j,
    Sum.elim (fun a => (A:ℤ)*c a) (fun a => (B:ℤ)*b a),?_,?_,?_,?_⟩
  · intro w hw'
    rcases mem_disjSum.mp hw' with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact hi a ha
    · exact hj a ha
  · simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, abs_mul, ← Finset.mul_sum,
      Nat.cast_add, Nat.cast_mul, Int.abs_natCast]
    rw [mul_comm (p.mass:ℤ),mul_comm (q.mass:ℤ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
      (mul_le_mul_of_nonneg_left hn (by positivity))
  · simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum,hv,hw]
    ring
  · simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, Int.cast_mul, Int.cast_natCast,
      mul_assoc, ← Finset.mul_sum,hf,hg]
    rw [Nat.cast_mul]
    have he : (q.den:ℝ)*B = p.den*A := by exact_mod_cast hden.symm
    linear_combination g * he

theorem shift (h : Rep x y z u p d f) (j : ℕ) :
    Rep x y z u (p * bit (125*j)) (d+(0,0,0,j)) (f*u^j) :=
  h.mul (powR x y z u j)

variable {a b c l m : ℕ}

theorem raiseR (h : Rep x y z u p (a,b,c,l) f) (hl : l ≤ m) :
    Rep x y z u p (a,b,c,m) f := by
  obtain ⟨hp,ι,s,i,w,hi,hm,hv,hf⟩ := h
  exact ⟨hp,ι,s,i,w,fun t ht => (hi t ht).trans
    (show (a,b,c,l) ≤ (a,b,c,m) from ⟨le_rfl,le_rfl,le_rfl,hl⟩),hm,hv,hf⟩

theorem addMax (h : Rep x y z u p (a,b,c,l) f) (k : Rep x y z u q (a,b,c,m) g) :
    Rep x y z u (p+q) (a,b,c,max l m) (f+g) :=
  (h.raiseR (le_max_left l m)).add (k.raiseR (le_max_right l m))

private def unpack (n : ℕ) : Deg := (n%5,n/5%5,n/25%5,n/125)

private theorem idx_lt {i : Deg} (hi : i ≤ (4,4,4,l)) : idx i < 125*(l+1) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hi
  simp only at h₀ h₁ h₂ h₃
  unfold idx
  omega

private theorem unpack_idx {i : Deg} (hi : i ≤ (4,4,4,l)) : unpack (idx i) = i := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hi
  simp only at h₀ h₁ h₂ h₃
  unfold unpack idx
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega)
    (Prod.ext (by dsimp; omega) (by dsimp; omega)))

set_option maxRecDepth 4096
set_option exponentiation.threshold 1100

private theorem pack_eq (c : ℕ → ℤ) (n : ℕ) :
    Digit.pack (List.ofFn (fun j : Fin n => c j.val)) =
    ∑ j ∈ range n, c j * (2^1024)^j := by
  induction n generalizing c with
  | zero => simp [Digit.pack]
  | succ n ih =>
    rw [List.ofFn_succ, sum_range_succ']
    change c 0 + 2^1024*Digit.pack (List.ofFn (fun j : Fin n => c (j.val+1))) = _
    rw [ih (fun j => c (j+1)), Finset.mul_sum, pow_zero, mul_one, add_comm]
    apply congrArg (· + c 0)
    apply sum_congr rfl
    intro j hj
    rw [pow_succ ((2:ℤ)^1024) j]
    rw [mul_comm ((2:ℤ)^1024), mul_assoc]

private theorem term_nonneg (hx : x ∈ Set.Icc 0 1) (j : ℕ) : 0 ≤ term x 4 j :=
  mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private theorem term_pos (hx : x ∈ Set.Icc 0 1) : ∃ j ≤ 4, 0 < term x 4 j := by
  rcases hx.1.eq_or_lt with he|he
  · exact ⟨0,by decide,by simp [term,← he]⟩
  · exact ⟨4,by decide,by simpa [term] using pow_pos he 4⟩

theorem pos (h : Rep x y z u p (4,4,4,l) f) (hp : Pack4.passes l p = true)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (hu : 0 ≤ u) : 0 < f := by
  obtain ⟨hd,ι,s,i,c,hi,hm,hv,hf⟩ := h
  simp only [Pack4.passes,decide_eq_true_eq,Pack4.rep,Nat.shiftLeft_eq,one_mul] at hp
  let C (n : ℕ) := ∑ a ∈ s with idx (i a) = n, c a
  have hidx : ∀ a ∈ s, idx (i a) ∈ range (125*(l+1)) :=
    fun a ha => mem_range.mpr (idx_lt (hi a ha))
  let L := List.ofFn (fun j : Fin (125*(l+1)) => C j.val)
  have hpack : Digit.pack L = p.val := by
    rw [pack_eq C, ← hv, ← sum_fiberwise_of_maps_to (g := fun a => idx (i a)) hidx]
    apply sum_congr rfl
    intro n hn
    unfold C
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    unfold code
    rw [(mem_filter.mp ha).2]
  have hbound : ∀ b ∈ L, |b| < 2^1022 := by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans hm)) ?_
    · exact fun _ _ _ => abs_nonneg _
    · exact_mod_cast hp.2.1
  have hall : ∀ b ∈ L, 0 < b := by
    apply Digit.sound (n := 125*(l+1)) L List.length_ofFn hbound <;> rw [hpack]
    · exact hp.2.2.1
    · exact hp.2.2.2
  have hc (n : ℕ) (hn : n ∈ range (125*(l+1))) : 0 < (C n : ℝ) := by
    have ht : 0 < C n := hall _ (List.mem_ofFn.mpr ⟨⟨n,mem_range.mp hn⟩,rfl⟩)
    exact_mod_cast ht
  have he : (∑ n ∈ range (125*(l+1)), (C n : ℝ) * wt x y z u (4,4,4,l) (unpack n)) = p.den*f := by
    rw [← hf, ← sum_fiberwise_of_maps_to (g := fun a => idx (i a)) hidx]
    apply sum_congr rfl
    intro n hn
    unfold C
    rw [Int.cast_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha₀, rfl⟩ := mem_filter.mp ha
    rw [unpack_idx (hi a ha₀)]
  apply pos_of_mul_pos_right _ (show 0 ≤ (p.den:ℝ) by positivity)
  rw [← he]
  apply sum_pos'
  · intro n hn
    exact mul_nonneg (hc n hn).le (mul_nonneg (mul_nonneg (mul_nonneg (term_nonneg hx _)
      (term_nonneg hy _)) (term_nonneg hz _)) (pow_nonneg hu _))
  · obtain ⟨a,ha,ha'⟩ := term_pos hx
    obtain ⟨b,hb,hb'⟩ := term_pos hy
    obtain ⟨w,hw,hw'⟩ := term_pos hz
    have hdeg : (a,b,w,0) ≤ (4,4,4,l) := ⟨ha,hb,hw,Nat.zero_le _⟩
    have hn := mem_range.mpr (idx_lt hdeg)
    refine ⟨idx (a,b,w,0),hn,mul_pos (hc _ hn) ?_⟩
    rw [unpack_idx hdeg]
    exact mul_pos (mul_pos (mul_pos ha' hb') hw') (by simp)

end Rep
end
end EK.Large.Pack4
