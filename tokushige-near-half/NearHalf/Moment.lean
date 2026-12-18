module

public import NearHalf.Terminal
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

/-! Finite cube calculus adapted from Tokushige Strong, Cube, Sections, Pilot and Moment. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n r t : ℕ} {p : ℝ}

def avg (p : ℝ) (D : PointSet n) (f : PointSet n → ℝ) :=
  ∑ X ∈ D.powerset, p^X.card * (1-p)^(D.card-X.card) * f X

theorem split (p : ℝ) {D : PointSet n} {x : Fin n} (hx : x ∉ D) (f : PointSet n → ℝ) :
    avg p (insert x D) f = (1-p)*avg p D f + p*avg p D (fun X => f (insert x X)) := by
  have out (X) (h : X ∈ D.powerset) : x ∉ X := notMem_mono (mem_powerset.mp h) hx
  have dis : Disjoint D.powerset (D.powerset.image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro X h e
    obtain ⟨Y,_,rfl⟩ := mem_image.mp e
    exact out _ h (mem_insert_self _ _)
  unfold avg
  rw [powerset_insert, sum_union dis, sum_image, card_insert_of_notMem hx, mul_sum, mul_sum]
  · congr 1
    · refine sum_congr rfl fun X h => ?_
      have := card_le_card (mem_powerset.mp h)
      rw [show D.card+1-X.card = D.card-X.card+1 by omega,pow_succ]
      ring
    · refine sum_congr rfl fun X h => ?_
      rw [card_insert_of_notMem (out _ h), Nat.add_sub_add_right, pow_succ]
      ring
  · intro X h Y k e
    simpa [out X h,out Y k] using congrArg (fun Z : PointSet n => Z.erase x) e

theorem avg_one (p : ℝ) (D : PointSet n) : avg p D (fun _ => 1) = 1 := by
  induction D using Finset.induction_on with
  | empty => simp [avg]
  | @insert x D hx ih => rw [split p hx,ih]; ring

def ind (A : Family n) (X : PointSet n) : ℝ := if X ∈ A then 1 else 0

theorem mass (p : ℝ) (A : Family n) : μ p A = avg p univ (ind A) := by
  simp [avg,ind,mul_ite,μ]

theorem positive_avg (hp : 0 < p) (hu : p ≤ 11/20) (D : PointSet n)
    {f : PointSet n → ℝ} (hf : ∀ X, 0 ≤ f X) : 0 ≤ avg p D f := by
  have : 0 ≤ 1-p := by linarith
  exact sum_nonneg fun X _ => mul_nonneg (by positivity) (hf X)

theorem mass_nn (hp : 0 < p) (hu : p ≤ 11/20) (A : Family n) : 0 ≤ μ p A := by
  rw [mass]
  exact positive_avg hp hu _ (fun X => by simp [ind]; split <;> norm_num)

theorem mono_mass (hp : 0 < p) (hu : p ≤ 11/20) {A B : Family n} (h : A ⊆ B) :
    μ p A ≤ μ p B := by
  have : 0 ≤ 1-p := by linarith
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem mass_le (hp : 0 < p) (hu : p ≤ 11/20) (A : Family n) : μ p A ≤ 1 := by
  refine (mono_mass hp hu (subset_univ A)).trans ?_
  rw [mass]
  rw [show ind (univ : Family n) = fun _ => 1 by funext X; simp [ind],avg_one]

theorem avg_sub (p : ℝ) (D : PointSet n) (f g : PointSet n → ℝ) :
    avg p D (fun X => f X - g X) = avg p D f - avg p D g := by
  simp [avg,mul_sub,sum_sub_distrib]

def Up (A : Family n) := ∀ ⦃X Y⦄, X ∈ A → X ⊆ Y → Y ∈ A

def lift (x : Fin (n+1)) (Y : PointSet n) := Y.map x.succAboveEmb

def proj (x : Fin (n+1)) (X : PointSet (n+1)) : PointSet n :=
  univ.filter fun y => x.succAbove y ∈ X

@[simp] theorem in_proj (x : Fin (n+1)) (X : PointSet (n+1)) (y : Fin n) :
    y ∈ proj x X ↔ x.succAbove y ∈ X := by simp [proj]

@[simp] theorem in_lift (x : Fin (n+1)) (Y : PointSet n) (y : Fin n) :
    x.succAbove y ∈ lift x Y ↔ y ∈ Y := mem_map' x.succAboveEmb

@[simp] theorem out_lift (x : Fin (n+1)) (Y : PointSet n) : x ∉ lift x Y := by
  intro h
  obtain ⟨y,_,e⟩ := mem_map.mp h
  exact Fin.succAbove_ne x y e

@[simp] theorem lift_size (x : Fin (n+1)) (Y : PointSet n) :
    (lift x Y).card = Y.card := card_map _

theorem project (x : Fin (n+1)) (X : PointSet (n+1)) : lift x (proj x X) = X.erase x := by
  ext z
  by_cases e : z = x
  · simp [e]
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq e
  simp [Fin.succAbove_ne]

theorem avg_lift (x : Fin (n+1)) (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p (lift x univ) f = avg p univ (fun X => f (lift x X)) := by
  have e : (lift x univ).powerset = (univ : PointSet n).powerset.image (lift x) := by
    ext X
    simp only [lift,mem_powerset,subset_map_iff,mem_image]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  unfold avg
  rw [e,sum_image (show Function.Injective (lift x) from map_injective x.succAboveEmb).injOn]
  simp only [lift_size]

theorem bit (x : Fin (n+1)) (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p univ f = (1-p)*avg p univ (fun X => f (lift x X)) +
      p*avg p univ (fun X => f (insert x (lift x X))) := by
  have e : insert x (lift x univ) = univ := by
    ext z
    by_cases h : z = x
    · simp [h]
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq h
    simp
  conv_lhs => rw [← e]
  rw [split p (out_lift x _),avg_lift,avg_lift]

def lo (x : Fin (n+1)) (A : Family (n+1)) : Family n :=
  univ.filter fun X => lift x X ∈ A
def hi (x : Fin (n+1)) (A : Family (n+1)) : Family n :=
  univ.filter fun X => insert x (lift x X) ∈ A

@[simp] theorem in_lo (x : Fin (n+1)) (A : Family (n+1)) (X : PointSet n) :
    X ∈ lo x A ↔ lift x X ∈ A := by simp [lo]
@[simp] theorem in_hi (x : Fin (n+1)) (A : Family (n+1)) (X : PointSet n) :
    X ∈ hi x A ↔ insert x (lift x X) ∈ A := by simp [hi]

theorem mix (p : ℝ) (x : Fin (n+1)) (A : Family (n+1)) :
    μ p A = (1-p)*μ p (lo x A) + p*μ p (hi x A) := by
  rw [mass,bit x,mass,mass]
  simp only [avg,ind,in_lo,in_hi]

theorem nested (x : Fin (n+1)) {A : Family (n+1)} (h : Up A) : lo x A ⊆ hi x A :=
  fun _ hx => (in_hi ..).mpr (h ((in_lo ..).mp hx) (subset_insert _ _))

def chooseRows (x : Fin (n+1)) (F : Fin r → Family (n+1)) (j i : Fin r) :=
  if i = j then lo x (F i) else hi x (F i)

theorem up_rows (x : Fin (n+1)) {F : Fin r → Family (n+1)} (h : ∀ i, Up (F i))
    (j i : Fin r) : Up (chooseRows x F j i) := by
  unfold chooseRows
  split
  · intro X Y hx hs
    exact (in_lo ..).mpr (h i ((in_lo ..).mp hx) (map_subset_map.mpr hs))
  intro X Y hx hs
  exact (in_hi ..).mpr (h i ((in_hi ..).mp hx) (insert_subset_insert x (map_subset_map.mpr hs)))

theorem cross_rows (x : Fin (n+1)) {F : Fin r → Family (n+1)} (h : Cross t F)
    (j : Fin r) : Cross t (chooseRows x F j) := by
  intro X hx
  let Y := fun i => if i = j then lift x (X i) else insert x (lift x (X i))
  have hy (i) : Y i ∈ F i := by
    have := hx i
    by_cases e : i = j <;> simpa [Y,chooseRows,e] using this
  apply (h Y hy).trans
  rw [← lift_size x]
  apply card_le_card
  intro z hz
  have mem := (mem_filter.mp hz).2
  have ne : z ≠ x := by
    rintro rfl
    have := mem j
    simp [Y] at this
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq ne
  refine (in_lift ..).mpr (mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩)
  have := mem i
  by_cases e : i = j <;> simpa [Y,e,Fin.succAbove_ne] using this

def diffMass (p : ℝ) (x : Fin (n+1)) (A : Family (n+1)) :=
  μ p (hi x A) - μ p (lo x A)

def Z (p : ℝ) (X : PointSet n) := (X.card : ℝ) - n*p

theorem scale (p c : ℝ) (f : PointSet n → ℝ) :
    avg p univ (fun X => c * f X) = c * avg p univ f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring

theorem centered (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p univ (fun X => Z p X * f X) =
      p*(1-p)*∑ x : Fin (n+1), (avg p univ (fun X => f (insert x (lift x X))) -
        avg p univ (fun X => f (lift x X))) := by
  let b := fun (x : Fin (n+1)) (X : PointSet (n+1)) => (if x ∈ X then 1 else 0 : ℝ) - p
  have e (X : PointSet (n+1)) : Z p X = ∑ x, b x X := by
    simp [Z,b,sum_sub_distrib]
  have h (x : Fin (n+1)) :
      avg p univ (fun X => b x X * f X) = p*(1-p)*
        (avg p univ (fun X => f (insert x (lift x X))) - avg p univ (fun X => f (lift x X))) := by
    rw [bit x]
    simp only [b,out_lift,if_false,mem_insert_self,if_true]
    rw [scale,scale]
    ring
  rw [mul_sum]
  simp_rw [← h]
  unfold avg
  rw [sum_comm (s := (univ : Finset (Fin (n+1))))]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [e,sum_mul,mul_sum]

theorem variance (p : ℝ) :
    avg p univ (fun X : PointSet (n+1) => Z p X * Z p X) = p*(1-p)*(n+1) := by
  rw [centered p (Z p)]
  have e (x : Fin (n+1)) :
      avg p univ (fun X => Z p (insert x (lift x X))) -
      avg p univ (fun X => Z p (lift x X)) = 1 := by
    rw [← avg_sub,← avg_one p (univ : PointSet n)]
    congr 1
    funext X
    simp [Z,card_insert_of_notMem]
  simp [e]

theorem covariance (p : ℝ) (A : Family (n+1)) :
    avg p univ (fun X => Z p X * ind A X) = p*(1-p)*∑ x, diffMass p x A := by
  rw [centered p (ind A)]
  simp only [diffMass,mass,avg,ind,in_hi,in_lo]

theorem row_bound (hp : 0 < p) (hu : p ≤ 11/20) (s : ℝ) (A : Family (n+1)) :
    2*s*(p*(1-p)*(∑ x, diffMass p x A)) ≤ 1 + s^2*(p*(1-p)*(n+1)) := by
  rw [← covariance,← variance (n := n) p,← scale,← scale]
  conv_rhs => lhs; rw [← avg_one p (univ : PointSet (n+1))]
  unfold avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_add]
  have : 0 ≤ 1-p := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [ind]
  split
  · nlinarith [sq_nonneg (s*Z p X - 1)]
  · nlinarith [sq_nonneg (s*Z p X)]

theorem row_le (hp : 0 < p) (hu : p ≤ 11/20) (F : Fin r → Family n) (j : Fin r) :
    productMass p F ≤ μ p (F j) := by
  unfold productMass
  rw [← mul_prod_erase _ _ (mem_univ j)]
  exact mul_le_of_le_one_right (mass_nn hp hu _) (prod_le_one₀
    (fun _ _ => mass_nn hp hu _) (fun _ _ => mass_le hp hu _))

/-- At a good coordinate all relative changes are at most one tenth. -/
def Small (p : ℝ) (x : Fin (n+1)) (F : Fin r → Family (n+1)) :=
  ∀ i, diffMass p x (F i) ≤ μ p (F i) / 10

theorem small_exists (hr : 3 ≤ r) (hp : 9/20 ≤ p) (hu : p ≤ 11/20)
    {P : ℝ} (hP : 0 < P) {F : Fin r → Family (n+1)} (up : ∀ i, Up (F i))
    (big : P ≤ productMass p F)
    (large : 5 < ((n:ℝ)+1) * (P / (10*r))^2) :
    ∃ x, Small p x F := by
  have hpos : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let s : ℝ := P / (10*r)
  have hs : 0 < s := by unfold s; positivity
  have rs : r*s = P/10 := by unfold s; field_simp
  by_contra no
  have each (x : Fin (n+1)) : r*s ≤ ∑ i, diffMass p x (F i) := by
    have h : ¬ Small p x F := fun h => no ⟨x,h⟩
    unfold Small at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply le_trans _ (single_le_sum (f := fun j => diffMass p x (F j))
      (fun j _ => sub_nonneg.mpr (mono_mass hpos hu (nested x (up j)))) (mem_univ i))
    linarith only [rs,hi,big.trans (row_le hpos hu F i)]
  have low := sum_le_sum (s := univ) fun x _ => each x
  rw [sum_comm] at low
  have high := sum_le_sum (s := univ) fun i _ => row_bound hpos hu s (F i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,← mul_sum] at low high
  have l : 1 < ((n:ℝ)+1)*(s^2*(p*(1-p))) := by
    have h : 1/5 ≤ p*(1-p) := by nlinarith
    have k := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*s^2 by positivity)
    change 5 < ((n:ℝ)+1)*s^2 at large
    linarith only [large,k]
  have u := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*s*(p*(1-p)) by positivity)
  linarith only [u,high,mul_lt_mul_of_pos_left l rp]
end NearHalf
