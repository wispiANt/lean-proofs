module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace TPD

abbrev V (m : ℕ) := Fin (m - 1) ⊕ Fin (m + 1)

def side {a b : ℕ} : Fin a ⊕ Fin b → ℤ
  | .inl _ => -1
  | .inr _ => 1

def adj {a b : ℕ} (x y : Fin a ⊕ Fin b) : Prop :=
  x ≠ y ∧ side x = side y

def realizes {a b d : ℕ} (t : ℕ) (f : (Fin a ⊕ Fin b) → Fin d → ℤ) : Prop :=
  ∀ x y, x ≠ y → (adj x y ↔ t ≤ hammingDist (f x) (f y))

/-- Square sign matrix of order 2m for m ≥ 3, with one column singled out. -/
def hadamard (m : ℕ) : Prop :=
  ∃ H : V m → Option (Fin (2*m - 1)) → ℤ,
    (∀ x j, H x j = 1 ∨ H x j = -1) ∧
    ∀ x y, x ≠ y → ∑ j, H x j * H y j = 0

open Finset

def exampleWords : (Fin 2 ⊕ Fin 4) → Fin 4 → ℤ
  | .inl i => fun _ => i.val
  | .inr j => fun k => ((j.val + k.val) % 4 : ℕ)

theorem four : ∃ (d : ℕ) (f : (Fin 2 ⊕ Fin 4) → Fin d → ℤ), realizes 4 f := by
  refine ⟨4, exampleWords, ?_⟩
  unfold realizes adj
  set_option maxRecDepth 4000 in
    decide +kernel

def bit (x y : ℤ) : ℤ := if x = y then 0 else 1

lemma dist {d} (x y : Fin d → ℤ) :
    (hammingDist x y : ℤ) = ∑ i, bit (x i) (y i) := by
  unfold bit
  simp_rw [show ∀ a b : ℤ, (if a = b then (0:ℤ) else 1) = if a ≠ b then 1 else 0 by
    intros; split <;> simp_all]
  simp only [sum_boole, hammingDist]

section
variable {X : Type} [Fintype X] (w c : X → ℤ)

def mass (z : ℤ) := ∑ x with c x = z, w x

def score (D : X → X → ℤ) := ∑ x, ∑ y, w x * w y * D x y

lemma row (z : ℤ) :
    ∑ y, w y * bit z (c y) = (∑ y, w y) - mass w c z := by
  rw [mass, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : c y = z <;> simp [bit, h, Ne.symm]

lemma groupMass (g : ℤ → ℤ) :
    ∑ x, w x * g (c x) = ∑ z ∈ univ.image c, mass w c z * g z := by
  rw [← sum_fiberwise_of_maps_to (g := c) (t := univ.image c)
    (fun i hi => mem_image_of_mem c hi) (fun x => w x * g (c x))]
  apply sum_congr rfl
  intro z _
  rw [mass, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma column (hw : ∑ x, w x = 1) :
    score w (fun x y => bit (c x) (c y)) ≤ 0 ∧
    (score w (fun x y => bit (c x) (c y)) = 0 →
      ∃ a, ∀ z, mass w c z = if z = a then 1 else 0) := by
  have e : score w (fun x y => bit (c x) (c y)) =
      ∑ z ∈ univ.image c, mass w c z * (1 - mass w c z) := by
    unfold score
    simp_rw [mul_assoc, ← mul_sum, row, hw]
    exact groupMass w c (fun z => 1 - mass w c z)
  rw [e]
  have h : ∀ z ∈ univ.image c, mass w c z * (1 - mass w c z) ≤ 0 := by
    intro z _
    rcases le_or_gt (mass w c z) 0 with l|l
    · exact mul_nonpos_of_nonpos_of_nonneg l (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  refine ⟨sum_nonpos h, fun he => ?_⟩
  have hz := (sum_eq_sum_iff_of_le h).mp (by simpa using he)
  have s : ∑ z ∈ univ.image c, mass w c z = 1 :=
    (sum_fiberwise_of_maps_to (g := c) (fun i hi => mem_image_of_mem c hi) w).trans hw
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ z ∈ univ.image c, mass w c z ≠ 0 by omega)
  have one := (mul_eq_zero.mp (hz a ha)).resolve_left hne
  have rest : ∑ z ∈ (univ.image c).erase a, mass w c z = 0 := by
    have := add_sum_erase (univ.image c) (mass w c) ha
    omega
  refine ⟨a, fun z => ?_⟩
  split
  · subst z; omega
  · rename_i hza
    by_cases hz' : z ∈ univ.image c
    · apply (sum_eq_zero_iff_of_nonneg _).mp rest z (mem_erase.mpr ⟨hza,hz'⟩)
      intro i hi
      have := mul_eq_zero.mp (hz i (mem_of_mem_erase hi))
      omega
    · apply sum_eq_zero
      intro i hi
      exact (hz' (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)).elim
end

variable {a b d t : ℕ}
abbrev U (a b : ℕ) := Fin a ⊕ Fin b

def keep (r x : U a b) : ℤ := if x = r then 0 else 1
def weight (r x : U a b) := keep r x * side x

def cost (r : U a b) (t : ℕ) (x y : U a b) : ℤ :=
  weight r x * weight r y * (2 * (t:ℤ) - 1) + keep r x * keep r y -
    if x = y then 2 * (t:ℤ) * keep r x else 0

def actual (r : U a b) (f : U a b → Fin d → ℤ) (x y : U a b) : ℤ :=
  2 * (weight r x * weight r y * (hammingDist (f x) (f y) : ℤ))

lemma comparePair (r : U a b) (f : U a b → Fin d → ℤ) (hf : realizes t f)
    (x y : U a b) :
    cost r t x y ≤ actual r f x y ∧
    (cost r t x y = actual r f x y → x ≠ r → y ≠ r → x ≠ y →
      (hammingDist (f x) (f y) : ℤ) = (t:ℤ) - bit (side x) (side y)) := by
  unfold cost actual weight keep
  by_cases hx : x = r
  · subst x; simp
  by_cases hy : y = r
  · subst y; simp [hx]
  by_cases he : x = y
  · subst y; cases x <;> simp [hx, side]
  have h := hf x y he
  cases x <;> cases y <;> simp [adj, he, side, hx, hy, bit] at * <;> omega

lemma costSum (r : U a b) (hw : ∑ x, weight r x = 1) (t : ℕ) :
    (∑ x, ∑ y, cost r t x y) =
    1 * (2 * (t:ℤ) - 1) + (∑ x, keep r x) * (∑ x, keep r x) -
    2 * (t:ℤ) * (∑ x, keep r x) := by
  simp only [cost, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    ← sum_mul, ← mul_sum, hw, mul_one]

lemma tight (r : U a b) (f : U a b → Fin d → ℤ) (hf : realizes t f)
    (hw : ∑ x, weight r x = 1) (hc : 0 ≤ ∑ x, ∑ y, cost r t x y) :
    (∑ x, ∑ y, cost r t x y) = 0 ∧
    (∀ x y, x ≠ r → y ≠ r → x ≠ y →
      (hammingDist (f x) (f y) : ℤ) = (t:ℤ) - bit (side x) (side y)) ∧
    ∀ i, ∃ z, ∀ u, mass (weight r) (fun x => f x i) u = if u = z then 1 else 0 := by
  let S := fun i => score (weight r) (fun x y => bit (f x i) (f y i))
  have hs : ∀ i ∈ univ, S i ≤ 0 := fun i _ => (column _ (fun x => f x i) hw).1
  have H : ∑ x, ∑ y, actual r f x y = 2 * ∑ i, S i := by
    simp only [actual, dist, ← mul_sum, S, score]
    congr 1
    rw [sum_comm (f := fun i x => ∑ y, weight r x * weight r y * bit (f x i) (f y i))]
    apply sum_congr rfl
    intro x _
    simp_rw [mul_sum]
    rw [sum_comm]
  have hp : ∀ x, ∀ y ∈ univ, cost r t x y ≤ actual r f x y :=
    fun x y _ => (comparePair r f hf x y).1
  have hr : ∀ x ∈ univ, (∑ y, cost r t x y) ≤ ∑ y, actual r f x y :=
    fun x _ => sum_le_sum (hp x)
  have hle := sum_le_sum hr
  have hneg := sum_nonpos hs
  refine ⟨by omega, ?_, ?_⟩
  · intro x y
    exact (comparePair r f hf x y).2 ((sum_eq_sum_iff_of_le (hp x)).mp
      ((sum_eq_sum_iff_of_le hr).mp (by omega) x (mem_univ _)) y (mem_univ _))
  · intro i
    exact (column _ (fun x => f x i) hw).2
      ((sum_eq_sum_iff_of_le hs).mp (by rw [sum_const_zero]; omega) i (mem_univ _))


lemma restore (c : U a b → ℤ) (r : Fin b) (z u : ℤ)
    (h : ∀ u, mass (weight (.inr r)) c u = if u = z then 1 else 0) :
    mass side c u = (if u = c (.inr r) then 1 else 0) + (if u = z then 1 else 0) := by
  rw [← h u, mass, mass]
  have eq : ∀ x : U a b, side x = (if Sum.inr r = x then 1 else 0) +
      weight (.inr r) x := by
    intro x
    by_cases he : x = Sum.inr r
    · subst x; simp [weight, keep, side]
    · simp [weight, keep, he, Ne.symm he]
  conv_lhs => arg 2; ext x; rw [eq x]
  rw [sum_add_distrib, sum_ite_eq]
  simp [eq_comm]

lemma triangle {d} (x y z : Fin d → ℤ)
    (h : ∀ i, x i = y i ∨ y i = z i ∨ z i = x i) :
    ∃ k : ℤ, (hammingDist x y : ℤ) + hammingDist y z + hammingDist z x = 2*k := by
  rw [dist, dist, dist, ← sum_add_distrib, ← sum_add_distrib]
  refine ⟨∑ i, if x i = y i ∧ y i = z i then 0 else 1, ?_⟩
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  specialize h i
  unfold bit
  split_ifs <;> omega

lemma three (c : U a b → ℤ)
    (h : ∀ r : Fin b, ∃ z, ∀ u, mass (weight (.inr r)) c u = if u = z then 1 else 0)
    (i j k : Fin b) :
    c (.inr i) = c (.inr j) ∨ c (.inr j) = c (.inr k) ∨ c (.inr k) = c (.inr i) := by
  obtain ⟨z,hz⟩ := h i
  have aux (l : Fin b) : c (.inr l) = c (.inr i) ∨ c (.inr l) = z := by
    obtain ⟨w,hw⟩ := h l
    have e := restore c i z (c (.inr l)) hz
    rw [restore c l w _ hw] at e
    split_ifs at e <;> omega
  have := aux j
  have := aux k
  omega

theorem six :
    ¬ ∃ (t d : ℕ) (f : (Fin 2 ⊕ Fin 4) → Fin d → ℤ),
      t ≤ 3 ∧ ∀ u v, u ≠ v → (adj u v ↔ t ≤ hammingDist (f u) (f v)) := by
  rintro ⟨t,d,f,ht,hf⟩
  have hw : ∀ r : Fin 4, (∑ x : U 2 4, weight (.inr r) x) = 1 := by decide +kernel
  have hk : ∀ r : Fin 4, (∑ x : U 2 4, keep (.inr r) x) = 5 := by decide +kernel
  have hc (r : Fin 4) : 0 ≤ ∑ x : U 2 4, ∑ y, cost (.inr r) t x y := by
    rw [costSum _ (hw r), hk]; omega
  have H := fun r => tight _ f hf (hw r) (hc r)
  have he := (H 3).1
  rw [costSum _ (hw 3), hk] at he
  have D := (H 3).2.1
  obtain ⟨k,hk'⟩ := triangle (f (.inr 0)) (f (.inr 1)) (f (.inr 2))
    (fun i => three (fun x => f x i) (fun r => (H r).2.2 i) 0 1 2)
  rw [D _ _ (by decide) (by decide) (by decide),
      D _ _ (by decide) (by decide) (by decide),
      D _ _ (by decide) (by decide) (by decide)] at hk'
  simp [bit, side] at hk'
  omega

variable {m : ℕ}

lemma weights (hm : 3 ≤ m) (r : Fin (m+1)) :
    (∑ x : V m, weight (.inr r) x) = 1 ∧
    (∑ x : V m, keep (.inr r) x) = 2*(m:ℤ)-1 := by
  have W (x : V m) : weight (.inr r) x =
      side x - (if Sum.inr r = x then 1 else 0) := by
    by_cases he : x = Sum.inr r
    · subst x; simp [weight, keep, side]
    · simp [weight, keep, he, Ne.symm he]
  have K (x : V m) : keep (.inr r) x =
      1 - (if Sum.inr r = x then 1 else 0) := by
    simp [keep, eq_comm]; split <;> omega
  simp only [W, K, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  simp [Fintype.sum_sum_type, side, V]
  omega

def rigid (f : V m → Fin d → ℤ) : Prop :=
  (∀ x y, x ≠ y → (hammingDist (f x) (f y) : ℤ) =
    (m:ℤ) - bit (side x) (side y)) ∧
  ∀ i (r : Fin (m+1)), ∃ z, ∀ u,
    mass (weight (.inr r)) (fun x => f x i) u = if u = z then 1 else 0

lemma rigidity (hm : 3 ≤ m) (f : V m → Fin d → ℤ) (ht : t ≤ m)
    (hf : realizes t f) : rigid f := by
  have e (r : Fin (m+1)) :
      (∑ x : V m, ∑ y, cost (.inr r) t x y) = 4*((m:ℤ)-1)*(m-t : ℤ) := by
    rw [costSum _ (weights hm r).1, (weights hm r).2]
    ring
  have hc (r : Fin (m+1)) : 0 ≤ ∑ x : V m, ∑ y, cost (.inr r) t x y := by
    rw [e]; exact mul_nonneg (by omega) (by omega)
  have H := fun r => tight _ f hf (weights hm r).1 (hc r)
  refine ⟨fun x y hxy => ?_, fun i r => (H r).2.2 i⟩
  have ex : ∃ r : Fin (m+1), x ≠ .inr r ∧ y ≠ .inr r := by
    let u : Fin (m+1) := ⟨0,by omega⟩
    let v : Fin (m+1) := ⟨1,by omega⟩
    let w : Fin (m+1) := ⟨2,by omega⟩
    by_contra! hn
    have h1 := hn u
    have h2 := hn v
    have h3 := hn w
    have huv : (Sum.inr u : V m) ≠ .inr v := by simp [u,v,Fin.ext_iff]
    have huw : (Sum.inr u : V m) ≠ .inr w := by simp [u,w,Fin.ext_iff]
    have hvw : (Sum.inr v : V m) ≠ .inr w := by simp [v,w,Fin.ext_iff]
    by_cases hx : x = .inr u
    · exact hvw ((h2 (by rw [hx]; exact huv)).symm.trans (h3 (by rw [hx]; exact huw)))
    have hy := h1 hx
    have xv : x = .inr v := by by_contra h; exact huv (hy.symm.trans (h2 h))
    exact huw (hy.symm.trans (h3 (by rw [xv]; exact hvw)))
  obtain ⟨r,hx,hy⟩ := ex
  have he := (H r).1
  rw [e] at he
  have := (mul_eq_zero.mp he).resolve_left (by omega)
  rw [(H r).2.1 x y hx hy hxy]
  omega

theorem family (m : ℕ) (hm : 3 ≤ m) (ho : m % 2 = 1) :
    ¬ ∃ (t d : ℕ) (f : V m → Fin d → ℤ), t ≤ m ∧ realizes t f := by
  rintro ⟨t,d,f,ht,hf⟩
  obtain ⟨D,H⟩ := rigidity hm f ht hf
  let u : Fin (m+1) := ⟨0,by omega⟩
  let v : Fin (m+1) := ⟨1,by omega⟩
  let w : Fin (m+1) := ⟨2,by omega⟩
  obtain ⟨k,hk⟩ := triangle (f (.inr u)) (f (.inr v)) (f (.inr w))
    (fun i => three (fun x => f x i) (H i) u v w)
  rw [D _ _ (by simp [u,v,Fin.ext_iff]), D _ _ (by simp [v,w,Fin.ext_iff]),
    D _ _ (by simp [w,u,Fin.ext_iff])] at hk
  simp [bit, side] at hk
  omega

def base (m : ℕ) : V m := .inr 0

lemma binary (c : V m → ℤ)
    (h : ∀ r : Fin (m+1), ∃ z, ∀ u, mass (weight (.inr r)) c u = if u = z then 1 else 0) :
    ∃ z, (∀ x, c x = c (base m) ∨ c x = z) ∧
      mass side c (c (base m)) = 1 + (if c (base m) = z then 1 else 0) := by
  obtain ⟨z,hz⟩ := h 0
  refine ⟨z, fun x => ?_, by simpa [base] using restore c 0 z (c (base m)) hz⟩
  by_cases hb : ∃ r : Fin (m+1), c (.inr r) = c x
  · obtain ⟨r,hr⟩ := hb
    obtain ⟨w,hw⟩ := h r
    have e := restore c 0 z (c x) hz
    rw [restore c r w _ hw, hr] at e
    unfold base
    split_ifs at e <;> omega
  · have hneg : mass side c (c x) < 0 := by
      unfold mass
      rw [← sum_const_zero (s := univ.filter (fun i => c i = c x)) (M := ℤ)]
      refine sum_lt_sum_of_nonempty ?_ ?_
      · exact ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      intro y hy
      cases y with
      | inl i => exact neg_one_lt_zero
      | inr i => exact (hb ⟨i, (mem_filter.mp hy).2⟩).elim
    rw [restore c 0 z _ hz] at hneg
    split_ifs at hneg <;> omega

lemma lengthSum (hm : 3 ≤ m) (f : V m → Fin d → ℤ) (h : rigid f) :
    ∑ x, side x * (hammingDist (f (base m)) (f x) : ℤ) = 2*(m:ℤ)-1 := by
  have e (x : V m) : (hammingDist (f (base m)) (f x) : ℤ) =
      (m:ℤ) - bit 1 (side x) - (if base m = x then m else 0 : ℤ) := by
    by_cases hx : base m = x
    · subst x; simp [base, side, bit]
    rw [h.1 _ _ hx, ite_eq_right hx, sub_zero]; rfl
  simp_rw [e, mul_sub, mul_ite, mul_zero]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
  simp [Fintype.sum_sum_type, base, side, bit]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

lemma compress (hm : 3 ≤ m) (f : V m → Fin d → ℤ) (h : rigid f) :
    ∃ g : V m → Fin (2*m-1) → ℤ,
      (∀ x j, g x j = 1 ∨ g x j = -1) ∧
      ∀ x y, ∑ j, g x j * g y j = 2*(m:ℤ)-1 - 2*(hammingDist (f x) (f y) : ℤ) := by
  choose z hz using fun i => binary (fun x => f x i) (h.2 i)
  let s := univ.filter (fun i => f (base m) i ≠ z i)
  have len : (s.card : ℤ) = 2*(m:ℤ)-1 := by
    rw [← lengthSum hm f h]
    simp_rw [dist, mul_sum]
    rw [sum_comm]
    change ((univ.filter _).card : ℤ) = _
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    have e := row (side (a := m-1) (b := m+1)) (fun x => f x i) (f (base m) i)
    rw [e, (hz i).2]
    have total : ∑ x : V m, side x = 2 := by
      simp [Fintype.sum_sum_type, side, V]; omega
    rw [total]
    split_ifs <;> omega
  let e : Fin (2*m-1) ≃ s := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; omega)).symm
  let G (x : V m) (i : Fin d) : ℤ := if f x i = f (base m) i then 1 else -1
  refine ⟨fun x j => G x (e j), fun x j => by simp only [G]; split <;> simp, fun x y => ?_⟩
  have prod (i : Fin d) : G x i * G y i = 1 - 2 * bit (f x i) (f y i) := by
    have hx := (hz i).1 x
    have hy := (hz i).1 y
    unfold G bit
    split_ifs <;> omega
  rw [e.sum_comp (fun i => G x i * G y i), ← sum_subtype s (fun i => Iff.rfl)
    (fun i => G x i * G y i)]
  simp_rw [prod]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, len, ← mul_sum, dist]
  congr 2
  apply sum_filter_of_ne
  intro i _ hi
  have hx := (hz i).1 x
  have hy := (hz i).1 y
  unfold bit at hi
  split at hi <;> omega

lemma signSide (x : U a b) : side x = 1 ∨ side x = -1 := by
  cases x <;> simp [side]

lemma signMul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

lemma prodDist (x y : Fin d → ℤ) (hx : ∀ j, x j = 1 ∨ x j = -1)
    (hy : ∀ j, y j = 1 ∨ y j = -1) :
    ∑ j, x j * y j = (d:ℤ) - 2 * hammingDist x y := by
  rw [dist, mul_sum]
  have hd : (d:ℤ) = ∑ _ : Fin d, (1:ℤ) := by simp
  rw [hd, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases hx i with e|e <;> rcases hy i with f|f <;> rw [e, f] <;> decide

theorem transfer (m : ℕ) (hm : 3 ≤ m) :
    (∃ (d : ℕ) (f : V m → Fin d → ℤ), realizes m f) ↔ hadamard m := by
  constructor
  · rintro ⟨d,f,hf⟩
    have h := rigidity hm f le_rfl hf
    obtain ⟨g,hg,hp⟩ := compress hm f h
    let H (x : V m) : Option (Fin (2*m-1)) → ℤ
      | none => 1
      | some j => side x * g x j
    refine ⟨H, ?_, fun x y hxy => ?_⟩
    · intro x j
      cases j with
      | none => exact Or.inl rfl
      | some j => exact signMul (signSide x) (hg x j)
    rw [Fintype.sum_option]
    simp only [H, one_mul]
    simp_rw [show ∀ i, side x * g x i * (side y * g y i) =
      side x * side y * (g x i * g y i) by intro i; ring, ← mul_sum, hp, h.1 x y hxy]
    rcases signSide x with ex|ex <;> rcases signSide y with ey|ey <;>
      rw [ex, ey] <;> simp [bit] <;> omega
  · rintro ⟨H,hs,ho⟩
    let s (x : V m) := side x * H x none
    let f (x : V m) (j : Fin (2*m-1)) := s x * H x (some j)
    have hf (x : V m) (j) : f x j = 1 ∨ f x j = -1 :=
      signMul (signMul (signSide x) (hs x none)) (hs x (some j))
    refine ⟨_,f,fun x y hxy => ?_⟩
    specialize ho x y hxy
    rw [Fintype.sum_option] at ho
    have e := prodDist _ _ (hf x) (hf y)
    unfold f at e
    simp_rw [show ∀ i, s x * H x (some i) * (s y * H y (some i)) =
      s x * s y * (H x (some i) * H y (some i)) by intro i; ring, ← mul_sum,
      show (∑ i, H x (some i) * H y (some i)) = -(H x none * H y none) by omega] at e
    have eq : s x * s y * -(H x none * H y none) = -(side x * side y) := by
      unfold s
      rcases hs x none with ex|ex <;> rcases hs y none with ey|ey <;> rw [ex,ey] <;> ring
    rw [eq] at e
    change -(side x * side y) = _ - 2 * (hammingDist (f x) (f y) : ℤ) at e
    unfold adj
    rw [and_iff_right hxy]
    rcases signSide x with ex|ex <;> rcases signSide y with ey|ey <;>
      rw [ex,ey] at e ⊢ <;> omega

end TPD
