module
public import CrossMany.Mode
public import CrossMany.Fixed
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Suffix
variable {m n a k j b : ℕ} {β Q w v : ℝ}

def tilt (β Q : ℝ) (k j : ℕ) := (β/Q)^j * ((1-β)/(1-Q))^(k-j)

theorem tilt_eq (b0 : 0 < β) (b1 : β < 1) (q0 : 0 < Q) (q1 : Q < 1)
    (hv : v = β/(1-β)) (hw : w = Q/(1-Q)) (hj : j ≤ k) :
    tilt β Q k j = (v/w)^j * ((w+1)/(v+1))^k := by
  have t1 := sub_pos.mpr b1
  have t2 := sub_pos.mpr q1
  have e : (w+1)/(v+1) = (1-β)/(1-Q) := by rw [hv,hw]; field_simp; ring
  have f : β/Q = (v/w)*((1-β)/(1-Q)) := by rw [hv,hw]; field_simp
  rw [e,tilt,f,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hj]

theorem tilted_compare (b0 : 0 < β) (b1 : β < 1) (q0 : 0 < Q) (q1 : Q < 1)
    (hw : w = Q/(1-Q)) (hj : j ≤ k) (ha : a ≤ n+k)
    (eb : β*((n+k:ℕ):ℝ) = a) (e : a = b+j) :
    topAtom w n b * (w+1)^(k+1) ≤
      (k+1:ℕ)*(w+1)*tilt β Q k j*topAtom w (n+k+1) a := by
  let u := β/(1-β)
  have t1 := sub_pos.mpr b1
  have t2 := sub_pos.mpr q1
  have u0 : 0 < u := div_pos b0 t1
  have w0 : 0 < w := hw.symm ▸ div_pos q0 t2
  have f : u*(((n+k:ℕ):ℝ)-a) = a := by
    unfold u
    rw [div_mul_eq_mul_div,div_eq_iff t1.ne']
    linarith
  have x := atom_compare u0 ha f b
  have lift : topAtom u (n+k) a ≤ topAtom u (n+k+1) a := by
    apply mul_le_mul_of_nonneg_right _ (pow_pos u0 a).le
    unfold ThreeWise.bin
    exact_mod_cast Nat.choose_le_choose a (Nat.le_succ _)
  replace x := x.trans (mul_le_mul_of_nonneg_left lift (by positivity))
  rw [tilt_eq b0 b1 q0 q1 (show u = _ from rfl) hw hj]
  have r := mul_le_mul_of_nonneg_right x
    (by positivity : 0 ≤ (w/u)^b*((w+1)/(u+1))^k*(w+1))
  rw [e] at r ⊢
  unfold topAtom at *
  rw [pow_add] at r
  rw [pow_succ,pow_add]
  simp only [div_pow] at *
  convert r using 1 <;> field_simp

theorem tilt_log (b0 : 0 < β) (b1 : β < 1) (q0 : 0 < Q) (q1 : Q < 1) (hj : j ≤ k) :
    log (tilt β Q k j) = j * log (β/Q) + ((k:ℝ)-j)*log ((1-β)/(1-Q)) := by
  have t1 := sub_pos.mpr b1
  have t2 := sub_pos.mpr q1
  rw [tilt,log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hj]

theorem log_sq {y : ℝ} (h : 0 < y) (u : y ≤ 1) : log y ≤ y-1-(y-1)^2/2 := by
  let f := fun x : ℝ => x-1-(x-1)^2/2-log x
  have der (x : ℝ) (p : 0 < x) : HasDerivAt f (1-(2*(x-1))/2-x⁻¹) x := by
    unfold f
    convert (((hasDerivAt_id' x).sub_const 1).sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2)).sub
        (hasDerivAt_log p.ne') using 1
    norm_num
  have a : AntitoneOn f (Set.Ici y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici y)
    · exact fun x hx => (der x (h.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (der x (h.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    intro x hx
    have xp := h.trans_le (show y ≤ x from interior_subset hx)
    rw [(der x xp).deriv]
    field_simp
    nlinarith [sq_nonneg (x-1)]
  have e := a (show y ∈ Set.Ici y from le_rfl) u u
  simp [f] at e
  linarith

theorem decay {x H : ℝ} (big : 3200 ≤ H) (b0 : 0 < β) (q1 : Q < 1)
    (gap : 99/(100*H) ≤ Q-β) (near : Q-x ≤ 6*(1-Q)/H^2) :
    x*log (β/Q)+(1-x)*log ((1-β)/(1-Q)) ≤ -(2/(5*H^2)) := by
  have h : 0 < H := by linarith
  have bq : β < Q := by linarith [show 0 < 99/(100*H) by positivity]
  have q0 := b0.trans bq
  have p0 := sub_pos.mpr q1
  have b1 := bq.trans q1
  have small : 6/H^2 ≤ 1/(100*H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have xq : Q-x ≤ 6/H^2 := by
    apply near.trans
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases xu : 1 < x
  · have g := log_le_sub_one_of_pos (div_pos b0 q0)
    have l : β/Q-1 ≤ -(99/(100*H)) := by
      have w := div_le_div_of_nonneg_left (sub_nonneg.mpr bq.le) q0 q1.le
      rw [div_one,sub_div,div_self q0.ne'] at w
      linarith
    have s := log_nonneg ((one_le_div p0).mpr (by linarith : 1-Q ≤ 1-β))
    have u : 2/(5*H^2) ≤ 99/(100*H) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-x ≤ 0) s,
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x-1)
        (show log (β/Q) ≤ 0 by linarith [show 0 < 2/(5*H^2) by positivity])]
  have x0 : 0 ≤ x := by linarith [show 0 < 1/(100*H) by positivity,
    show 99/(100*H) = 99*(1/(100*H)) by ring]
  let D := (Q-β)/Q
  have dp : 0 < D := div_pos (sub_pos.mpr bq) q0
  have dq : D*Q = Q-β := div_mul_cancel₀ _ q0.ne'
  have du : D ≤ 1 := (div_le_one q0).mpr (by linarith)
  have dl : 99/(100*H) ≤ D := by nlinarith
  have dx : 98/(100*H) ≤ D*x := by
    have w : D*(Q-x) ≤ 1/(100*H) :=
      (mul_le_mul_of_nonneg_left (xq.trans small) dp.le).trans
        (mul_le_of_le_one_left (by positivity) du)
    linarith [show 98/(100*H) = 99/(100*H)-1/(100*H) by ring]
  have e1 : log (β/Q) ≤ -D-D^2/2 := by
    have e := log_sq (div_pos b0 q0) ((div_le_one q0).mpr bq.le)
    rw [show β/Q-1 = -D by unfold D; rw [sub_div,div_self q0.ne']; ring,neg_sq] at e
    exact e
  have e2 : log ((1-β)/(1-Q)) ≤ D*Q/(1-Q) := by
    apply (log_le_sub_one_of_pos (div_pos (sub_pos.mpr b1) p0)).trans
    rw [dq,div_sub_one p0.ne']
    exact le_of_eq (by ring)
  have e3 : x*(-D)+(1-x)*(D*Q/(1-Q)) ≤ D*(1/(100*H)) := by
    have w : (Q-x)/(1-Q) ≤ 6/H^2 := by
      rw [div_le_iff₀ p0]; convert near using 1; ring
    convert mul_le_mul_of_nonneg_left (w.trans small) dp.le using 1
    field_simp
    ring
  have e4 := mul_le_mul_of_nonneg_left dx dp.le
  have e5 := mul_le_mul_of_nonneg_right dl (by positivity : 0 ≤ 1/(100*H))
  have e6 : 99/(100*H)*(1/(100*H)) = 99/(10000*H^2) := by field_simp; ring
  have g := mul_le_mul_of_nonneg_left e1 x0
  have g' := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 1-x)
  have e7 : 98/(100*H) = 98*(1/(100*H)) := by ring
  rw [e7] at e4
  rw [e6] at e5
  have e8 : 2/(5*H^2) ≤ 48*(99/(10000*H^2)) := by field_simp; norm_num
  linarith only [e3,e4,e5,e8,g,g']
end CrossMany.Suffix
