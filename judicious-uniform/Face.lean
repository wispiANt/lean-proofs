module

public import OneHub

@[expose] public section

open Function Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

def move (x : V → ℝ) (i j : V) (u v : ℝ) :=
  update (update x i (x i+u)) j (x j+v)

/-- Exact expansion on a two-coordinate face, with signed increments. -/
def Face (x : V → ℝ) (i j : V) (F : (V → ℝ) → ℝ) (a b c : ℝ) : Prop :=
  ∀ u v, F (move x i j u v) = F x + u*a + v*b + u*v*c

variable {x : V → ℝ} {i j : V} {F G : (V → ℝ) → ℝ} {a b c d e f : ℝ}

lemma Face.sum {ι : Type} (T : Finset ι) (P : ι → (V → ℝ) → ℝ) (a b c : ι → ℝ)
    (h : ∀ S ∈ T, Face x i j (P S) (a S) (b S) (c S)) :
    Face x i j (fun y => ∑ S ∈ T, P S y) (∑ S ∈ T, a S) (∑ S ∈ T, b S) (∑ S ∈ T, c S) := by
  intro u v
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun S hS => h S hS u v

lemma Face.mul (h : Face x i j F a b c) (k : Face x i j G d e f)
    (hi : (a = 0 ∧ c = 0) ∨ (d = 0 ∧ f = 0))
    (hj : (b = 0 ∧ c = 0) ∨ (e = 0 ∧ f = 0)) :
    Face x i j (fun y => F y * G y) (a*G x + F x*d) (b*G x + F x*e)
      (c*G x + F x*f + a*e + b*d) := by
  intro u v
  dsimp only
  rw [h,k]
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hj with ⟨rfl,hc⟩ | ⟨rfl,hc⟩ <;> simp_all only <;> ring

def diff (r : ℕ) (w : Finset V → ℝ) (x : V → ℝ) (p : ℝ) (i j : V) (S : Finset V) :=
  if i ∈ S ∧ j ∈ S then
    2^r * (w S * ((∏ k ∈ (S.erase i).erase j, x k) * p^(r-S.card))) else 0

lemma diff_nn {r : ℕ} {w : Finset V → ℝ} {p : ℝ} {S : Finset V}
    (hw : 0 ≤ w S) (hx : valid x) (hp : 0 ≤ p) :
    0 ≤ diff r w x p i j S := by
  unfold diff
  split
  · exact mul_nonneg (by positivity) (mul_nonneg hw
      (mul_nonneg (prod_nonneg fun k _ => (hx k).1) (by positivity)))
  · exact le_rfl

lemma change_term (r : ℕ) (w : Finset V → ℝ) (p : ℝ) (S : Finset V) (t : ℝ) :
    term r w (update x i (x i+t)) p S = term r w x p S + t * inc r w x p i S := by
  by_cases h : i ∈ S
  · unfold term
    rw [← mul_prod_erase S _ h, update_self, ← mul_prod_erase S x h]
    rw [prod_congr (s₁ := S.erase i) (f := update x i (x i+t)) rfl
      (fun k hk => update_of_ne (mem_erase.mp hk).1 _ _)]
    simp only [inc,h,↓reduceIte]
    ring
  · unfold term
    rw [prod_congr (s₁ := S) (f := update x i (x i+t)) rfl
      (fun k hk => update_of_ne (show k ≠ i by rintro rfl; contradiction) _ _)]
    simp [inc,h]

lemma face_term (hij : i ≠ j) (r : ℕ) (w : Finset V → ℝ) (p : ℝ) (S : Finset V) :
    Face x i j (fun y => term r w y p S) (inc r w x p i S) (inc r w x p j S)
      (diff r w x p i j S) := by
  intro u v
  unfold move
  dsimp only
  rw [show x j + v = update x i (x i+u) j + v by rw [update_of_ne hij.symm],
    change_term, change_term]
  have h : inc r w (update x i (x i+u)) p j S =
      inc r w x p j S + u * diff r w x p i j S := by
    by_cases hj : j ∈ S
    · simp only [inc,diff,hj,↓reduceIte,and_true]
      by_cases hi : i ∈ S
      · have h := mem_erase.mpr ⟨hij,hi⟩
        rw [← mul_prod_erase (S.erase j) _ h, update_self, ← mul_prod_erase (S.erase j) x h]
        rw [prod_congr (s₁ := (S.erase j).erase i) (f := update x i (x i+u)) rfl
          (fun k hk => update_of_ne (mem_erase.mp hk).1 _ _), erase_right_comm, ite_eq_left hi]
        ring
      · rw [prod_congr (s₁ := S.erase j) (f := update x i (x i+u)) rfl
          (fun k hk => update_of_ne (show k ≠ i by rintro rfl; exact hi (mem_erase.mp hk).2) _ _)]
        simp [hi]
    · simp [inc,diff,hj]
  rw [h]
  ring

lemma face_blue (hij : i ≠ j) (r : ℕ) (w : Finset V → ℝ) (p : ℝ) (S : Finset V) :
    Face x i j (fun y => term r w (blue y) p S) (-inc r w (blue x) p i S)
      (-inc r w (blue x) p j S) (diff r w (blue x) p i j S) := by
  intro u v
  have h : blue (move x i j u v) = move (blue x) i j (-u) (-v) := by
    unfold move
    rw [blue_update,blue_update,show 1-(x i+u) = blue x i + -u by unfold blue; ring,
      show 1-(x j+v) = blue x j + -v by unfold blue; ring]
  dsimp only
  rw [h,show term r w (move (blue x) i j (-u) (-v)) p S = _ from face_term hij r w p S (-u) (-v)]
  ring

def Upper (x : V → ℝ) (i j : V) (F : (V → ℝ) → ℝ) (C : ℝ) :=
  ∃ a b c, Face x i j F a b c ∧ c ≤ C

lemma upper_sum {ι : Type} (T : Finset ι) (P : ι → (V → ℝ) → ℝ) (C : ι → ℝ)
    (h : ∀ S ∈ T, Upper x i j (P S) (C S)) :
    Upper x i j (fun y => ∑ S ∈ T, P S y) (∑ S ∈ T, C S) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,0,0,by intro u v; simp, by simp⟩
  | @insert S T hs ih =>
    obtain ⟨a,b,c,h1,h2⟩ := h S (mem_insert_self _ _)
    obtain ⟨d,e,f,h3,h4⟩ := ih fun U hu => h U (mem_insert_of_mem hu)
    refine ⟨a+d,b+e,c+f,?_,by rw [sum_insert hs]; exact add_le_add h2 h4⟩
    intro u v
    have h' := h3 u v
    dsimp only at h' ⊢
    rw [sum_insert hs,sum_insert hs,h1,h']
    ring

def joint (r : ℕ) (T : Family V) (w z : Finset V → ℝ) (p : ℝ) (x : V → ℝ) :=
  ∑ S ∈ T, ∑ U ∈ T, if Disjoint S U then
    term r w x p S * term r z (blue x) (1-p) U else 0

def red (r : ℕ) (T : Family V) (w : Finset V → ℝ) (p : ℝ) (x : V → ℝ) :=
  2^r * traceLoad r T w x p

def blu (r : ℕ) (T : Family V) (z : Finset V → ℝ) (p : ℝ) (x : V → ℝ) :=
  2^r * traceLoad r T z (blue x) (1-p)

variable {r : ℕ} {T : Family V} {w z : Finset V → ℝ} {p : ℝ}

lemma joint_eq :
    joint r T w z p x = red r T w p x * blu r T z p x - cov r T w z x p := by
  rw [eq_sub_iff_add_eq, joint,cov,red,blu,traceLoad,traceLoad,mul_sum,mul_sum,sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  split <;> simp [term]

lemma joint_upper (hij : i ≠ j) (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Upper x i j (joint r T w z p)
      ((∑ S ∈ T, diff r w x p i j S) * blu r T z p x +
       red r T w p x * (∑ U ∈ T, diff r z (blue x) (1-p) i j U)) := by
  have hq := sub_nonneg.mpr hp.2
  have hy := flip_valid hx
  let L := fun S U => diff r w x p i j S * term r z (blue x) (1-p) U +
    term r w x p S * diff r z (blue x) (1-p) i j U
  have he : ∑ S ∈ T, ∑ U ∈ T, L S U =
      (∑ S ∈ T, diff r w x p i j S) * blu r T z p x +
       red r T w p x * (∑ U ∈ T, diff r z (blue x) (1-p) i j U) := by
    simp only [L, sum_add_distrib, ← mul_sum, ← sum_mul, term, red, blu, traceLoad]
  rw [← he]
  unfold joint
  apply upper_sum T (fun S y => ∑ U ∈ T, if Disjoint S U then
    term r w y p S * term r z (blue y) (1-p) U else 0) (fun S => ∑ U ∈ T, L S U)
  intro S hS
  apply upper_sum T (fun U y => if Disjoint S U then
    term r w y p S * term r z (blue y) (1-p) U else 0) (L S)
  intro U hU
  by_cases hd : Disjoint S U
  · simp only [hd,↓reduceIte]
    refine ⟨_,_,_,(face_term hij r w p S).mul (face_blue hij r z (1-p) U) ?_ ?_,?_⟩
    · by_cases h : i ∈ S
      · right; simp [inc,diff,disjoint_left.mp hd h]
      · left; simp [inc,diff,h]
    · by_cases h : j ∈ S
      · right; simp [inc,diff,disjoint_left.mp hd h]
      · left; simp [inc,diff,h]
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (inc_nn j hw hx hp.1 S hS) (neg_nonpos.mpr (inc_nn i hz hy hq U hU)))).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
          (inc_nn i hw hx hp.1 S hS) (neg_nonpos.mpr (inc_nn j hz hy hq U hU))))
  · exact ⟨0,0,0,by intro u v; simp [hd],add_nonneg
      (mul_nonneg (diff_nn (hw S hS) hx hp.1) (term_nn hz hy hq U hU))
      (mul_nonneg (term_nn hw hx hp.1 S hS) (diff_nn (hz U hU) hy hq))⟩

def potential (r : ℕ) (T : Family V) (w z : Finset V → ℝ) (p K R : ℝ) (x : V → ℝ) :=
  (1 + K*(R-red r T w p x)) * (1-blu r T z p x) - K * cov r T w z x p

lemma potential_eq (K R : ℝ) :
    potential r T w z p K R x =
      1+K*R-K*red r T w p x-(1+K*R)*blu r T z p x+K*joint r T w z p x := by
  rw [joint_eq, potential]
  ring

lemma face_red (hij : i ≠ j) :
    Face x i j (red r T w p) (∑ S ∈ T, inc r w x p i S)
      (∑ S ∈ T, inc r w x p j S) (∑ S ∈ T, diff r w x p i j S) := by
  have h : red r T w p = fun y => ∑ S ∈ T, term r w y p S := by
    funext y; rw [red,traceLoad,mul_sum]; rfl
  rw [h]
  exact Face.sum T _ _ _ _ fun S _ => face_term hij r w p S

lemma face_blu (hij : i ≠ j) :
    Face x i j (blu r T z p) (∑ S ∈ T, -inc r z (blue x) (1-p) i S)
      (∑ S ∈ T, -inc r z (blue x) (1-p) j S) (∑ S ∈ T, diff r z (blue x) (1-p) i j S) := by
  have h : blu r T z p = fun y => ∑ S ∈ T, term r z (blue y) (1-p) S := by
    funext y; rw [blu,traceLoad,mul_sum]; rfl
  rw [h]
  exact Face.sum T _ _ _ _ fun S _ => face_blue hij r z (1-p) S

lemma potential_upper (hij : i ≠ j) (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) {K R : ℝ} (hk : 0 ≤ K)
    (hR : red r T w p x ≤ R) (hG : blu r T z p x ≤ 1) :
    Upper x i j (potential r T w z p K R) 0 := by
  obtain ⟨a,b,c,h,hc⟩ := joint_upper (r := r) hij hw hz hx hp
  let L := fun i => -K * (∑ S ∈ T, inc r w x p i S) -
    (1+K*R)*(∑ U ∈ T, -inc r z (blue x) (1-p) i U)
  let D := ∑ S ∈ T, diff r w x p i j S
  let E := ∑ U ∈ T, diff r z (blue x) (1-p) i j U
  refine ⟨L i + K*a,L j + K*b,-K*D-(1+K*R)*E+K*c,?_,?_⟩
  · intro u v
    rw [potential_eq,potential_eq K R (x := x),face_red hij,face_blu hij,h]
    unfold L D E
    ring
  · have hd : 0 ≤ D := sum_nonneg fun S hS => diff_nn (hw S hS) hx hp.1
    have he : 0 ≤ E := sum_nonneg fun U hU => diff_nn (hz U hU) (flip_valid hx) (sub_nonneg.mpr hp.2)
    change c ≤ D * blu r T z p x + red r T w p x * E at hc
    linarith only [mul_le_mul_of_nonneg_left hc hk,he,
      mul_le_mul_of_nonneg_left hG (mul_nonneg hk hd),
      mul_le_mul_of_nonneg_right hR (mul_nonneg hk he)]

end TwoColours
