module

public import ThreeWise.Successive

@[expose] public section

open Finset
namespace ThreeWise
variable {n t a b c l u : ℕ}

private theorem increasing_ratios {A B C D r s t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (e : B = r*A) (f : C = s*B) (g : D = t*C) (h : r ≤ s) (i : s ≤ t) :
    B ≤ max A D ∧ C ≤ max A D := by
  by_cases h1 : s ≤ 1
  · have h2 : B ≤ A := by linarith only [e,mul_le_mul_of_nonneg_right (h.trans h1) ha]
    have h3 : C ≤ B := by linarith only [f,mul_le_mul_of_nonneg_right h1 hb]
    exact ⟨le_max_of_le_left h2,le_max_of_le_left (h3.trans h2)⟩
  have h2 : B ≤ C := by linarith only [f,mul_le_mul_of_nonneg_right (le_of_not_ge h1) hb]
  have h3 : C ≤ D := by linarith only [g,mul_le_mul_of_nonneg_right ((le_of_not_ge h1).trans i) hc]
  exact ⟨le_max_of_le_right (h2.trans h3),le_max_of_le_right h3⟩

private theorem endpoints (hn : 3*a+2 ≤ n) :
    let A := S (n+2) (a+1)^3
    let B := 8*S (n+1) (a+1)^2*S (n+1) a
    let C := 8^2*S n (a+1)*S n a^2
    let D := 8^3*S (n-1) a^3
    B ≤ max A D ∧ C ≤ max A D := by
  intro A B C D
  obtain ⟨h,i⟩ := successive hn
  have h1 := z_count (n+1) a
  have h2 := z_avoid (n+1) (a+1)
  have h3 := z_count n a
  have h4 := z_avoid n (a+1)
  have h5 := z_avoid n a
  have h6 : z n (a+1)*S n (a+1) = S (n-1) a := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using z_count (n-1) a
  have h7 : (1-z n a)*S n a = S (n-1) a := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using z_avoid (n-1) a
  have hh := increasing_ratios (A := (A:ℝ)) (B := (B:ℝ)) (C := (C:ℝ)) (D := (D:ℝ))
    (by positivity) (by positivity) (by positivity)
    (by
      unfold A B
      push_cast
      rw [← h1,← h2]
      ring)
    (by
      unfold B C
      push_cast
      conv_lhs =>
        rw [← h4]
        arg 2
        rw [sq]
        congr
        · rw [← h3]
        · rw [← h5]
      ring)
    (by
      unfold C D
      push_cast
      conv_lhs =>
        arg 2
        rw [pow_succ,sq,← h7]
        arg 2
        rw [h7,← h6]
      ring)
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8 by norm_num))
    (mul_le_mul_of_nonneg_left i (show (0:ℝ) ≤ 8 by norm_num))
  exact_mod_cast hh

theorem radius_le (h : 3*a ≤ n-t) : value n t a ≤ D n t :=
  le_sup (f := value n t) (mem_radii.mpr h)

theorem value_cube (h : 3*a ≤ n-t) :
    8^(n-t-3*a)*S (t+3*a) a^3 ≤ D n t^3 := by
  have hh := Nat.pow_le_pow_left (radius_le h) 3
  rwa [value,mul_pow,← pow_mul,mul_comm (n-t-3*a),pow_mul,show (2:ℕ)^3 = 8 by decide] at hh

private theorem between (ht : 0 < t) (ha : 3*(a+1) ≤ n-t) :
    let d := t+3*a+1
    let i := n-t-3*(a+1)
    8^(i+1)*S (d+1) (a+1)^2*S (d+1) a ≤ D n t^3 ∧
    8^(i+2)*S d (a+1)*S d a^2 ≤ D n t^3 := by
  intro d i
  obtain ⟨h1,h2⟩ := endpoints (show 3*a+2 ≤ d by unfold d; omega)
  have h3 : 8^i * max (S (d+2) (a+1)^3) (8^3*S (d-1) a^3) ≤ D n t^3 := by
    rcases le_total (S (d+2) (a+1)^3) (8^3*S (d-1) a^3) with h|h
    · rw [max_eq_right h,← mul_assoc,← pow_add,show i+3 = n-t-3*a by unfold i; omega,
        show d-1 = t+3*a by unfold d; omega]
      exact value_cube (by omega)
    rw [max_eq_left h,show d+2 = t+3*(a+1) by unfold d; omega]
    exact value_cube ha
  constructor
  · rw [pow_succ]
    exact (le_of_eq (by ring : _ = 8^i * (8*S (d+1) (a+1)^2*S (d+1) a))).trans
      ((Nat.mul_le_mul_left _ h1).trans h3)
  rw [pow_add]
  exact (le_of_eq (by ring : _ = 8^i * (8^2*S d (a+1)*S d a^2))).trans
    ((Nat.mul_le_mul_left _ h2).trans h3)

private theorem one_large (ht : 0 < t) (hm : (n-t)%3 = 0) (hs : l+3*a+1 = n-t) :
    8^l*S (n-l) (a+1)*S (n-l) a^2 ≤ D n t^3 := by
  have hh := (between ht (show 3*(a+1) ≤ n-t by omega)).2
  rwa [show n-t-3*(a+1)+2 = l by omega,show t+3*a+1 = n-l by omega] at hh

private theorem two_large (ht : 0 < t) (hm : (n-t)%3 = 0) (hs : l+3*a+2 = n-t) :
    8^l*S (n-l) (a+1)^2*S (n-l) a ≤ D n t^3 := by
  have hh := (between ht (show 3*(a+1) ≤ n-t by omega)).1
  rwa [show n-t-3*(a+1)+1 = l by omega,show t+3*a+1+1 = n-l by omega] at hh

private theorem cap_cases (hb : max a (max b c) ≤ min a (min b c)+1) :
    (b = a ∧ c = a) ∨ (b = a+1 ∧ c = a) ∨ (b = a ∧ c = a+1) ∨
      (b = a+1 ∧ c = a+1) ∨ (a = b+1 ∧ c = b) ∨ (a = b+1 ∧ c = b+1) ∨
      (a = c+1 ∧ b = c+1) := by
  have bound (x y : ℕ) (hx : x ≤ max a (max b c)) (hy : min a (min b c) ≤ y) :
      x ≤ y+1 := hx.trans (hb.trans (Nat.add_le_add_right hy 1))
  have ha := le_max_left a (max b c)
  have hb' := (le_max_left b c).trans (le_max_right a _)
  have hc := (le_max_right b c).trans (le_max_right a _)
  have h1 := min_le_left a (min b c)
  have h2 := (min_le_right a _).trans (min_le_left b c)
  have h3 := (min_le_right a _).trans (min_le_right b c)
  have ab := bound _ _ ha h2
  have ac := bound _ _ ha h3
  have ba := bound _ _ hb' h1
  have bc := bound _ _ hb' h3
  have ca := bound _ _ hc h1
  have cb := bound _ _ hc h2
  clear * - ab ac ba bc ca cb
  rcases (show b = a ∨ b = a+1 ∨ a = b+1 by omega) with h|h|h <;>
    rcases (show c = a ∨ c = a+1 ∨ a = c+1 by omega) with g|g|g <;> omega

theorem M_le_cube (ht : 0 < t) (htn : t ≤ n) (hm : (n-t)%3 = 0) :
    M n (n-t) ≤ D n t^3 := by
  apply Finset.sup_le
  rintro ⟨l,a,b,c⟩ hp
  obtain ⟨hs,hb⟩ := mem_params.mp hp
  simp only [productValue]
  rcases cap_cases hb with
    ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · have h := value_cube (show 3*a ≤ n-t by omega)
    rw [show n-t-3*a = l by omega,show t+3*a = n-l by omega] at h
    rw [e,f]
    exact (le_of_eq (by ring)).trans h
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (one_large (a := a) (l := l) ht hm (by omega))
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (one_large (a := a) (l := l) ht hm (by omega))
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (two_large (a := a) (l := l) ht hm (by omega))
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (one_large (a := b) (l := l) ht hm (by omega))
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (two_large (a := b) (l := l) ht hm (by omega))
  · rw [e,f]
    exact (le_of_eq (by ring)).trans (two_large (a := c) (l := l) ht hm (by omega))

def SingleForm (t : ℕ) (E : Family n) : Prop :=
  ∃ a ∈ radii n t, value n t a = D n t ∧ E = ball (initial n (t+3*a)) a

theorem value_of_ball (_ht : t ≤ n) (_ha : 3*a ≤ n-t) {C : Finset (Fin n)} (hc : C.card = t+3*a) :
    (ball C a).card = value n t a := by
  rw [card_ball,hc,value,Nat.sub_sub]

private theorem same_cap {C : Finset (Fin n)} (ha : a < C.card) (hb : b < C.card)
    (he : ball C a = ball C b) : a = b := by
  have sub {x y : ℕ} (hx : x < C.card) (h : ball C x = ball C y) : x ≤ y := by
    obtain ⟨X,hX,e⟩ := exists_subset_card_eq hx.le
    have hh : X ∈ ball C y := by rw [← h,mem_ball,inter_eq_left.mpr hX,e]
    rwa [mem_ball,inter_eq_left.mpr hX,e] at hh
  exact le_antisymm (sub ha he) (sub hb he.symm)

theorem divisible {E : Family n} (ht : 0 < t) (htn : t ≤ n) (hm : (n-t)%3 = 0)
    (he : Normal E) (hc : Cross (n-t) E E E) :
    E.card ≤ D n t ∧ (E.card = D n t → SingleForm t E) := by
  have hu : n-t < n := by omega
  obtain ⟨h,eq⟩ := shifted_product hu he he he hc
  have hh := M_le_cube ht htn hm
  constructor
  · by_contra! hlt
    have := Nat.pow_lt_pow_left hlt (show 3 ≠ 0 by decide)
    rw [show E.card^3 = E.card*E.card*E.card by ring] at this
    omega
  intro hD
  have heq : E.card * E.card * E.card = M n (n-t) :=
    le_antisymm h (hh.trans_eq (by rw [hD]; ring))
  obtain ⟨l,a,b,c,hp,_,ha,hb,hc'⟩ := eq.mp heq
  have hs := (mem_params.mp hp).1
  have hs' := initial_card (show n-l ≤ n by omega)
  have ab := same_cap (by omega) (by omega) (ha.symm.trans hb)
  have ac := same_cap (by omega) (by omega) (ha.symm.trans hc')
  have he : n-l = t+3*a := by omega
  rw [he] at ha
  refine ⟨a,mem_radii.mpr (by omega),?_,ha⟩
  rw [← hD,ha,value_of_ball htn (by omega) (initial_card (by omega))]

end ThreeWise
