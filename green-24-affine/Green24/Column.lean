module

public import Green24.Analytic

@[expose] public section

namespace Green24.Column

/-- Four times the kernel. All calculations use scaled integer lengths. -/
def G (p q w : Int) :=
  if q+w ≤ p then 4*(q*w) else if p+w ≤ q then 4*(p*w)
  else if p+q ≤ w then 4*(p*q) else 4*(p*q)-(p+q-w)*(p+q-w)

theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

theorem swap {p q w : Int} (hp : 0 ≤ p) (_hq : 0 ≤ q) (_hw : 0 ≤ w) :
    G p q w = G p w q := by
  unfold G
  grind

theorem prod {p q w : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (_hw : 0 ≤ w) :
    G p q w ≤ 4*(p*q) := by
  unfold G
  split
  · have := Int.mul_le_mul_of_nonneg_left (show w ≤ p by omega) hq
    grind
  split
  · have := Int.mul_le_mul_of_nonneg_left (show w ≤ q by omega) hp
    grind
  split
  · omega
  · have := sq (p+q-w); omega

theorem support {p q w t : Int} (ht : 0 ≤ t) (tp : t ≤ p) (tq : t ≤ q)
    (_hw : 0 ≤ w) : G p q w ≤ 4*(t*w+(p-t)*(q-t)) := by
  unfold G
  split
  · have := Int.mul_nonneg (show 0 ≤ p-t-w by omega) (show 0 ≤ q-t by omega)
    grind
  split
  · have := Int.mul_nonneg (show 0 ≤ q-t-w by omega) (show 0 ≤ p-t by omega)
    grind
  split
  · have := Int.mul_nonneg ht (show 0 ≤ w-p-q+t by omega)
    grind
  · have := sq (p+q-w-2*t)
    grind

/-- Relative to the affine majorant used in the column sum. -/
def slack (h t p _q r : Int) := 4*(h*p+t*(r-h))-G p r (h+t)

theorem price {h t p q r a : Int} (hh : 0 ≤ h) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hr : q ≤ r) (ha : 0 ≤ a) (ap : a ≤ p) (at' : a ≤ t) :
    4*((t-a)*(q-p-h+a)) ≤ slack h t p q r := by
  have := support ha ap (show a ≤ h+t by omega) (show 0 ≤ r by omega)
  have := Int.mul_nonneg (show 0 ≤ t-a by omega) (show 0 ≤ r-q by omega)
  unfold slack
  rw [swap (by omega) (by omega) (by omega)]
  grind

theorem regular {h t p q r : Int} (hh : 0 ≤ h) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : q ≤ r) (hreg : t ≤ p ∨ h ≤ q) :
    0 ≤ slack h t p q r := by
  by_cases u : t ≤ p
  · have := price hh ht hq hr ht u (Int.le_refl _)
    simpa using this
  have := price hh ht hq hr hp (Int.le_refl _) (by omega)
  have := Int.mul_nonneg (show 0 ≤ t-p by omega) (show 0 ≤ q-h by omega)
  grind

/-- Use the price min(p,q) on the preceding slot to cover an excess.
This avoids derivatives and a second split into triangle regions. -/
theorem pay {h t p q l r s : Int} (hh : 0 ≤ h) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (hr : q ≤ r) (hs : l ≤ s)
    (sum : p+q+l=3*h) (tl : t ≤ l) (pt : p < t) (qh : q < h) :
    0 ≤ slack h t p q r + slack h t q l s := by
  have a := price hh ht hq hr hp (Int.le_refl _) (by omega)
  rcases Int.le_total p q with pq|qp
  · have b := price hh ht hl hs hp pq (by omega)
    rw [show l = 3*h-p-q by omega] at b
    have := Int.mul_nonneg (show 0 ≤ t-p by omega) (show 0 ≤ h-q by omega)
    grind
  · have b := price hh ht hl hs hq (Int.le_refl _) (by omega)
    rw [show l = 3*h-p-q by omega] at b
    rcases Int.le_total t h with th|th
    · have := Int.mul_nonneg (show 0 ≤ p-q by omega) (show 0 ≤ h-q by omega)
      have := Int.mul_nonneg (show 0 ≤ t-q by omega) (show 0 ≤ h-p by omega)
      grind
    · have := Int.mul_nonneg (show 0 ≤ t-h by omega) (show 0 ≤ 3*h-p-q-t by omega)
      have := sq (h-q-(t-h))
      have := sq (t-h)
      have := sq (h-q)
      grind


private theorem rotated {h t p q l r s v : Int} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hr : q ≤ r) (hs : l ≤ s) (hv : p ≤ v)
    (sum : p+q+l=3*h) (large : t < p ∨ t < q ∨ t < l)
    (pt : p < t) (qh : q < h) :
    0 ≤ slack h t p q r + slack h t q l s + slack h t l p v := by
  have tl : t ≤ l := by omega
  have := pay hh ht hp hq hl hr hs sum tl pt qh
  have := regular hh ht hl hp hv (.inl tl)
  omega

private theorem slack_sum {h t p q l r s v : Int} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hr : q ≤ r) (hs : l ≤ s) (hv : p ≤ v)
    (sum : p+q+l=3*h) :
    0 ≤ slack h t p q r + slack h t q l s + slack h t l p v := by
  by_cases a : t < p ∨ t < q ∨ t < l
  · by_cases f : t ≤ p ∨ h ≤ q
    · by_cases g : t ≤ q ∨ h ≤ l
      · by_cases k : t ≤ l ∨ h ≤ p
        · have := regular hh ht hp hq hr f
          have := regular hh ht hq hl hs g
          have := regular hh ht hl hp hv k
          omega
        have := rotated hh ht hl hp hq hv hr hs (by omega) (by omega) (by omega) (by omega)
        omega
      have := rotated hh ht hq hl hp hs hv hr (by omega) (by omega) (by omega) (by omega)
      omega
    exact rotated hh ht hp hq hl hr hs hv sum a (by omega) (by omega)
  · have := price hh ht hq hr hp (Int.le_refl _) (by omega)
    have := price hh ht hl hs hq (Int.le_refl _) (by omega)
    have := price hh ht hp hv hl (Int.le_refl _) (by omega)
    have := sq (p-q)
    have := sq (q-l)
    have := sq (l-p)
    have eq : p*q + q*l + l*p ≤ 3*h*h := by
      have e : (p+q+l)*(p+q+l) = 9*h*h := by rw [sum]; grind
      grind
    have e : (t-p)*(q-p-h+p)+(t-q)*(l-q-h+q)+(t-l)*(p-l-h+l) =
        3*h*h-(p*q+q*l+l*p) := by
      rw [show l=3*h-p-q by omega]; grind
    omega

def J (p q l r s v u : Int) := G p r u + G q s u + G l v u

theorem zero_bound {p q l r s v u : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    J p q l r s v u ≤ 4*(p+q+l)*u := by
  have aux (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) : G i j u ≤ 4*(i*u) := by
    rw [swap hi hj hu]; exact prod hi hu hj
  have := aux _ _ hp hr
  have := aux _ _ hq hs
  have := aux _ _ hl hv
  unfold J
  grind

theorem column {p q l r s v u h d : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : q ≤ r) (hs : l ≤ s) (hv : p ≤ v) (hu : 0 ≤ u)
    (sum : p+q+l=3*h) (total : r+s+v=3*h+d) (ord : d ≤ 3*h) :
    J p q l r s v u ≤ 4*h*(3*h-d)+4*d*u := by
  by_cases a : h ≤ u
  · have z := slack_sum (h := h) (t := u-h) (by omega) (by omega) hp hq hl hr hs hv sum
    unfold slack at z
    rw [show h+(u-h)=u by omega] at z
    have e : 4*(h*p+(u-h)*(r-h)) + 4*(h*q+(u-h)*(s-h)) + 4*(h*l+(u-h)*(v-h)) =
        4*h*(3*h-d)+4*d*u := by
      rw [show l=3*h-p-q by omega,show v=3*h+d-r-s by omega]; grind
    unfold J
    omega
  · have z := zero_bound hp hq hl (by omega : 0 ≤ r) (by omega : 0 ≤ s) (by omega : 0 ≤ v) hu
    rw [sum] at z
    have := Int.mul_nonneg (show 0 ≤ h-u by omega) (show 0 ≤ 3*h-d by omega)
    grind

end Green24.Column
