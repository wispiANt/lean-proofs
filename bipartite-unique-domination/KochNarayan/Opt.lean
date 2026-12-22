module

public import Perfect
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Integer optimization for the unrestricted and perfect problems. -/
namespace KN

def H (a b r s : ℤ) := 2*a*b + 2*b*r + 2*a*s + r*s
def F (a b r s : ℤ) := H a b r s + (a-1)*(r-s)-s
def base (g t : ℤ) := 2*(g-1)*(t+1)
def gain (c : ℤ) := (max c 0)^2 / 8
def tailGain (c : ℤ) := (max c 0)^2 / 4
def best (g t : ℤ) := base g t + gain (2*g-4-t) + tailGain (t-2*g+3)
def perf (g t : ℤ) := base g t + gain (2*(g-2-t)) + tailGain (t-2*g+3)

lemma gain_le (c x : ℤ) (hx : 0 ≤ x) : x*(c-2*x) ≤ gain c := by
  unfold gain
  have h := mul_le_mul_of_nonneg_left (le_max_left c 0) hx
  have := sq_nonneg (max c 0-4*x)
  have e : 8*(x*(c-2*x)) ≤ (max c 0)^2 := by nlinarith
  omega

lemma tail_le (c x : ℤ) (hx : 0 ≤ x) : x*(c-x) ≤ tailGain c := by
  unfold tailGain
  have h := mul_le_mul_of_nonneg_left (le_max_left c 0) hx
  have := sq_nonneg (max c 0-2*x)
  have e : 4*(x*(c-x)) ≤ (max c 0)^2 := by nlinarith
  omega

lemma gain_eq (c : ℤ) : let x := (max c 0+2)/4
    x*(c-2*x) = gain c := by
  dsimp
  by_cases h : c ≤ 0
  · rw [gain,max_eq_right h]; norm_num
  rw [gain,max_eq_left (by omega : 0 ≤ c)]
  let x := (c+2)/4
  change x*(c-2*x) = c^2/8
  have e : 0 ≤ (c-4*x)^2 := sq_nonneg _
  have u : (c-4*x)^2 ≤ 4 := by
    nlinarith [show -2 ≤ c-4*x by unfold x; omega, show c-4*x ≤ 2 by unfold x; omega]
  have := show c^2 = 8*(x*(c-2*x)) + (c-4*x)^2 by ring
  omega

lemma tail_eq (c : ℤ) : let x := max c 0/2
    x*(c-x) = tailGain c := by
  dsimp
  by_cases h : c ≤ 0
  · rw [tailGain,max_eq_right h]; norm_num
  rw [tailGain,max_eq_left (by omega : 0 ≤ c)]
  let x := c/2
  change x*(c-x) = c^2/4
  have e : 0 ≤ (c-2*x)^2 := sq_nonneg _
  have u : (c-2*x)^2 ≤ 1 := by
    nlinarith [show 0 ≤ c-2*x by unfold x; omega, show c-2*x ≤ 1 by unfold x; omega]
  have := show c^2 = 4*(x*(c-x)) + (c-2*x)^2 by ring
  omega

lemma gain0 {c : ℤ} (h : c ≤ 0) : gain c = 0 := by rw [gain,max_eq_right h]; rfl
lemma tail0 {c : ℤ} (h : c ≤ 0) : tailGain c = 0 := by rw [tailGain,max_eq_right h]; rfl

variable {a b r s g t : ℤ}

lemma base_le (g t : ℤ) : base g t ≤ best g t := by
  have := gain_le (2*g-4-t) 0 le_rfl
  have := tail_le (t-2*g+3) 0 le_rfl
  unfold best
  linarith

lemma shift : F (a-1) (b+1) (r+1) (s-1) = F a b r s + 2*(a-1) := by
  unfold F H; ring

lemma first (_hb : 1 ≤ b) (_hr : 0 ≤ r) (hs : 0 ≤ s) :
    F 1 b r s ≤ best (1+b) (r+s) := by
  have h := tail_le (r+s-2*(1+b)+3) s hs
  have u := gain_le (2*(1+b)-4-(r+s)) 0 le_rfl
  unfold best F H base; linarith

lemma last (ha : 1 ≤ a) :
    F a b r 0 ≤ best (a+b) (r+0) := by
  have h := gain_le (2*(a+b)-4-(r+0)) (a-1) (by omega)
  have u := tail_le (r+0-2*(a+b)+3) 0 le_rfl
  unfold best F H base; linarith

lemma F_le (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F a b r s ≤ best (a+b) (r+s) := by
  let u := min (a-1) s
  have h : F (a-u) (b+u) (r+u) (s-u) ≤ best (a-u+(b+u)) (r+u+(s-u)) := by
    rcases (show a-u = 1 ∨ s-u = 0 by unfold u; omega) with e|e
    · rw [e]; apply first <;> unfold u <;> omega
    rw [e]; apply last; unfold u; omega
  rw [show a-u+(b+u)=a+b by ring,show r+u+(s-u)=r+s by ring] at h
  apply le_trans _ h
  unfold F H
  have n := mul_nonneg (show 0 ≤ u by unfold u; omega) (show 0 ≤ 2*a-u-1 by unfold u; omega)
  linarith

lemma shifted (ha : 2 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r) (hs : 1 ≤ s) :
    F a b r s + 2*(a-1) ≤ best (a+b) (r+s) := by
  simpa only [shift, show a-1+(b+1)=a+b by ring, show r+1+(s-1)=r+s by ring] using
    (F_le (a:=a-1) (b:=b+1) (r:=r+1) (s:=s-1) (by omega) (by omega) (by omega) (by omega))

lemma attain (hg : 2 ≤ g) (ht : 0 ≤ t) :
    ∃ a b r s : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ 0 ≤ s ∧ s ≤ r ∧ a+b=g ∧ r+s=t ∧
      F a b r s = best g t ∧ (a=1 ∨ s=0) := by
  by_cases h : t ≤ 2*g-3
  · let x := (max (2*g-4-t) 0+2)/4
    refine ⟨x+1,g-1-x,t,0,by unfold x; omega,by unfold x; omega,by omega,ht,
      by omega,by omega,?_,.inr rfl⟩
    rw [best,tail0 (by omega),← gain_eq]
    unfold x F H base; ring
  let y := max (t-2*g+3) 0/2
  refine ⟨1,g-1,t-y,y,by omega,by omega,by unfold y; omega,by unfold y; omega,
    by omega,by omega,?_,.inl rfl⟩
  rw [best,gain0 (by omega),← tail_eq]
  unfold y F H base; ring

end KN
