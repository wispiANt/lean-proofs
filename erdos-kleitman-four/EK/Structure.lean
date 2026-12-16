module

public import Mathlib.Tactic
public import EK.StructureData

@[expose] public section


namespace EK.Structure

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  induction j with
  | zero => simp [binom]
  | succ j ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

noncomputable def fourierUpper (n k : ℕ) (r R2 : ℝ) : ℝ :=
  let m := n/2
  let a := 2*r*(1-r)
  (∑ j ∈ Finset.range (m/2+1), (m.choose (2*j) : ℝ) * (1-a)^(m-2*j) *
    (a^2*R2)^j * (2*j).choose j / 4^j) /
    (n.choose k * r^k * (1-r)^(n-k))

theorem upper_cast (n k : ℕ) (r R2 : ℚ) :
    (upper n k r R2 : ℝ) = fourierUpper n k r R2 := by
  simp only [upper, term, atom, binom_eq, fourierUpper, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]

theorem certificate (K : ℕ) (hk : 4 ≤ K) (hz : K ≤ 63) :
    let N := 3*K+1
    let n : ℝ := N
    let k : ℝ := K
    let r := k/n
    let h := k/(2*k+1)
    let p := (1-r)/3
    let C := 5*h/3
    let g := h*(1-(k-1)*(k-2)/(2*k*(2*k-1)))
    let b := 1/(n*(1-C))
    let D := b/3
    let z := r+D
    let v := z*(1-z)
    let D0 := min D ((C-h)/(2*(1+h)))
    let w := D0*(C-h-(1+h)*D0)/g
    let db := (C-h-(1-2*r)*g)/(2*(1+h-g))
    let w0 := r*(1-r)-(1+h-g)/g*db^2
    let d := ((1-1/(n-1))*(C-h)/g+(1-2*r)/(n-1))*b*r/(1-b)/p
    let R2 := max ((1-117/(10*n))^2) ((27/100 : ℝ)^2) + (31/100 : ℝ)^2
    b < 1 ∧ z < 1/2 ∧ 40*w < 9 ∧
    max ((d+1/n)/(1-1/n)) (z/(1-r)) < 2/3 ∧
    ((n-2)*w+v)/(n*p) < 2/9 ∧ 13/15 < w0/p ∧ v/p < 11/10 ∧
    608/10000 < (1-40*w/2+(40*w)^2/24-(40*w)^3/720) - fourierUpper N K r R2 := by
  have hc : checks K = true := by
    simpa [Nat.sub_add_cancel hk] using ranks ⟨K-4, by omega⟩
  unfold checks at hc
  have hv := of_decide_eq_true hc
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hv
  have cast {p q : ℚ} (h : p < q) : (p : ℝ) < q := Rat.cast_lt.mpr h
  replace a := cast a
  replace b := cast b
  replace c := cast c
  replace d := cast d
  replace e := cast e
  replace f := cast f
  replace g := cast g
  replace h := cast h
  simp only [taylor, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_min, Rat.cast_max, upper_cast] at a b c d e f g h
  exact ⟨a,b,c,d,e,f,g,h⟩

end EK.Structure
