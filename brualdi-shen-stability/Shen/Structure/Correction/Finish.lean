module

public import Shen.Structure.Correction.Cleanup
public import Shen.Structure.Correction.Instance
public import Shen.Structure.Correction.Fill
public import Shen.Structure.Correction.Mass
public import Shen.Structure.Correction.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation
open scoped Classical
variable {r c k s d : ℕ} {A : Board r c} {γ : ℝ}

/-- Row variation of the skew is at most twice the number of changed columns. -/
theorem row_change (hs : ∀ i x, IsSign (A i x)) (P₀ P : Matching A) (i : Fin r) :
    ∑ j, |P.skew i j - P₀.skew i j| ≤ 2 * (dirty P₀ P i).card := by
  have col (x : Fin c) : ∑ j, |P.weight i j x - P₀.weight i j x| ≤
      if P.mate x i ≠ P₀.mate x i then 2 else 0 := by
    by_cases h : P.mate x i = P₀.mate x i
    · simp [Matching.weight,h]
    · rw [ite_eq_left h]
      calc
        _ ≤ ∑ j, ((if P.mate x i = j then (1:ℤ) else 0) + if P₀.mate x i = j then 1 else 0) := by
          refine sum_le_sum fun j _ => (abs_sub _ _).trans ?_
          have a : |A i x| = 1 := by rcases hs i x with a|a <;> simp [a]
          unfold Matching.weight
          refine add_le_add ?_ ?_ <;> split <;> simp [a]
        _ = 2 := by simp [sum_add_distrib]
  calc
    _ ≤ ∑ j, ∑ x, |P.weight i j x - P₀.weight i j x| := by
      refine sum_le_sum fun j _ => ?_
      unfold Matching.skew
      rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, if P.mate x i ≠ P₀.mate x i then (2:ℤ) else 0 := by
      rw [sum_comm]
      exact sum_le_sum fun x _ => col x
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      unfold dirty
      ring

/-- Occurrences of the block U,V which were changed. -/
def moved (P₀ P : Matching A) (cell : Fin r → Word s d) (U V : Word s d) :
    Finset (Fin c × Fin r) :=
  univ.filter fun p => A p.2 p.1 = 1 ∧ cell p.2 = U ∧ cell (P₀.mate p.1 p.2) = V ∧
    P.mate p.1 p.2 ≠ P₀.mate p.1 p.2

theorem dirty_bound (hs : ∀ i x, IsSign (A i x)) (cell : Fin r → Word s d) (P₀ P : Matching A)
    (near : ∀ x i, A i x = 1 → Near (cell i) (cell (P₀.mate x i))) (v : Fin r) :
    (dirty P₀ P v).card ≤ ∑ V ∈ univ.filter (fun V => Near (cell v) V),
      ((moved P₀ P cell (cell v) V).card + (moved P₀ P cell V (cell v)).card) := by
  have sub : dirty P₀ P v ⊆ (univ.filter fun V => Near (cell v) V).biUnion fun V =>
      (moved P₀ P cell (cell v) V).image Prod.fst ∪
        (moved P₀ P cell V (cell v)).image Prod.fst := by
    intro x hx
    have hx := (mem_filter.mp hx).2
    rw [mem_biUnion]
    refine ⟨cell (P₀.mate x v),?_⟩
    rcases hs v x with a|a
    · refine ⟨mem_filter.mpr ⟨mem_univ _,near x v a⟩,mem_union_left _ (mem_image.mpr
        ⟨(x,v),mem_filter.mpr ⟨mem_univ _,a,rfl,rfl,hx⟩,rfl⟩)⟩
    · have b : A (P₀.mate x v) x = 1 := by rw [P₀.flip,a]; rfl
      have n := near x _ b
      rw [P₀.inv x v] at n
      refine ⟨mem_filter.mpr ⟨mem_univ _,n.symm⟩,mem_union_right _ (mem_image.mpr
        ⟨(x,P₀.mate x v),mem_filter.mpr ⟨mem_univ _,b,rfl,by rw [P₀.inv x v],?_⟩,rfl⟩)⟩
      dsimp only
      rw [P₀.inv x v]
      exact fun h => hx ((P.reverse x v _).mpr h)
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun V _ => ?_))
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- A rounded matching with small skew can be corrected to zero skew. -/
theorem Rounded.tiles (hA : Balanced A) (hd : dense A γ) (ec : Even c) (hs : 0 < s)
    (hs' : s ≤ 96000) (d0 : 0 < d) (hr : 0 < r) (hc : 0 < c) (hk : 1 ≤ k) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hsmall : 1/(d:ℝ)^25 ≤ γ/16) (hk2 : 409600 < γ^2 * (k:ℝ)^2)
    (C : Cells A γ k s d) {D : ℕ} (hD : k * (1 + s*(d-1)) = D) (hd2 : d^2 ≤ D)
    (hδ : 32 / delta γ ≤ D) (big : 10^20 ≤ D) (hc90 : 10^20 * D^90 ≤ c)
    {P₀ : Matching A} (h : Rounded P₀ C.cell γ D) : Tiles A := by
  have D0 : 0 < D := by omega
  have kD : k ≤ D := hD ▸ Nat.le_mul_of_pos_right _ (by omega)
  have LD : 1 + s*(d-1) ≤ D := hD ▸ Nat.le_mul_of_pos_left _ (by omega)
  have dD : d ≤ D := (Nat.le_self_pow (by decide) d).trans hd2
  have H := C.filler hA hd hs hr hc hk hγ hγ1 hsmall hk2 kD
  obtain ⟨P,near,weak,moves⟩ := h.cleanup hA hγ hγ1
  have Dr : (0:ℝ) < D := by exact_mod_cast D0
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have K2 : k+1 ≤ 2*D := by omega
  -- changed occurrences in one block
  have mv (U V : Word s d) : D^27 * (moved P₀ P C.cell U V).card ≤ 4*c := by
    have h1 : ∑ i ∈ cellOf C.cell U, ∑ j ∈ cellOf C.cell V, |(P₀.skew i j : ℝ)| ≤
        (2*(D:ℝ))^2 * (c / (D:ℝ)^30) := by
      have one (i j) : |(P₀.skew i j : ℝ)| ≤ c / (D:ℝ)^30 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast h.small i j
      have cu (U : Word s d) : ((cellOf C.cell U).card : ℝ) ≤ 2*D := by
        exact_mod_cast (C.upper U).trans K2
      calc
        _ ≤ ∑ _i ∈ cellOf C.cell U, ∑ _j ∈ cellOf C.cell V, (c / (D:ℝ)^30) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => one i j
        _ = ((cellOf C.cell U).card : ℝ) * (cellOf C.cell V).card * (c / (D:ℝ)^30) := by
          simp only [sum_const,nsmul_eq_mul]; ring
        _ ≤ (2*D) * (2*D) * (c / (D:ℝ)^30) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (cu U) (cu V) (Nat.cast_nonneg _)
            (by positivity)) (by positivity)
        _ = _ := by ring
    have h2 : ((moved P₀ P C.cell U V).card : ℝ) ≤ D * ((2*(D:ℝ))^2 * (c / (D:ℝ)^30)) :=
      (moves U V).trans (mul_le_mul hδ h1 (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        abs_nonneg _) Dr.le)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (D:ℝ)^27)
    have h4 : (D:ℝ)^27 * (D * ((2*(D:ℝ))^2 * (c / (D:ℝ)^30))) = 4*c := by field_simp; ring
    rw [h4] at h3
    exact_mod_cast h3
  have dirt (v : Fin r) : D^26 * (dirty P₀ P v).card ≤ 8*c := by
    have h1 := dirty_bound hA.signs C.cell P₀ P h.support v
    have h2 : D^27 * (dirty P₀ P v).card ≤ D * (8*c) := by
      calc
        _ ≤ ∑ V ∈ univ.filter (fun V => Near (C.cell v) V), (D^27 *
            (moved P₀ P C.cell (C.cell v) V).card + D^27 * (moved P₀ P C.cell V (C.cell v)).card) := by
          simp only [← Nat.mul_add,← mul_sum]
          exact Nat.mul_le_mul_left _ h1
        _ ≤ ∑ _V ∈ univ.filter (fun V => Near (C.cell v) V), 8*c :=
          sum_le_sum fun V _ => by have := mv (C.cell v) V; have := mv V (C.cell v); omega
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul,near_card hs]
          exact Nat.mul_le_mul_right _ LD
    refine Nat.le_of_mul_le_mul_left ?_ D0
    calc
      D * (D^26 * (dirty P₀ P v).card) = D^27 * (dirty P₀ P v).card := by ring
      _ ≤ _ := h2
  have supp0 (i j) (hn : P₀.skew i j ≠ 0) : Near (C.cell i) (C.cell j) := by
    unfold Matching.skew at hn
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
    unfold Matching.weight at hx
    have e : P₀.mate x i = j := by by_contra e; simp [e] at hx
    rcases hA.signs i x with a|a
    · have := h.support x i a; rwa [e] at this
    · have b : A j x = 1 := by rw [← e,P₀.flip,a]; rfl
      have := h.support x j b
      rw [(P₀.reverse x i j).mp e] at this
      exact this.symm
  have supp (i j) (hn : P.skew i j ≠ 0) : Near (C.cell i) (C.cell j) := by
    unfold Matching.skew at hn
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
    unfold Matching.weight at hx
    have e : P.mate x i = j := by by_contra e; simp [e] at hx
    rcases hA.signs i x with a|a
    · have := near x i a; rwa [e] at this
    · have b : A j x = 1 := by rw [← e,P.flip,a]; rfl
      have := near x j b
      rw [(P.reverse x i j).mp e] at this
      exact this.symm
  -- row sums of the skew
  have rows0 (i : Fin r) : (D:ℤ)^26 * ∑ j, |P₀.skew i j| ≤ 2*c := by
    have cnt : (univ.filter fun j => Near (C.cell i) (C.cell j)).card ≤ 2*D := by
      calc
        _ ≤ ((univ.filter fun V => Near (C.cell i) V).biUnion (cellOf C.cell)).card := by
          refine card_le_card fun j hj => mem_biUnion.mpr ⟨C.cell j,mem_filter.mpr
            ⟨mem_univ _,(mem_filter.mp hj).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
        _ ≤ ∑ V ∈ univ.filter (fun V => Near (C.cell i) V), (k+1) :=
          card_biUnion_le.trans (sum_le_sum fun V _ => C.upper V)
        _ = (1 + s*(d-1)) * (k+1) := by rw [sum_const,smul_eq_mul,near_card hs]
        _ ≤ _ := by
          rw [Nat.mul_add,mul_comm _ k,hD]; omega
    have h1 : (D:ℤ)^30 * ∑ j, |P₀.skew i j| ≤ 2*D*c := by
      calc
        _ = ∑ j ∈ univ.filter (fun j => Near (C.cell i) (C.cell j)), |P₀.skew i j| * (D:ℤ)^30 := by
          rw [mul_comm,sum_mul]
          refine (sum_subset (filter_subset _ _) fun j _ hj => ?_).symm
          have : P₀.skew i j = 0 := by
            by_contra hn; exact hj (mem_filter.mpr ⟨mem_univ _,supp0 i j hn⟩)
          rw [this,abs_zero,zero_mul]
        _ ≤ ∑ _j ∈ univ.filter (fun j => Near (C.cell i) (C.cell j)), (c:ℤ) :=
          sum_le_sum fun j _ => h.small i j
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Nat.cast_nonneg _)
    have n0 : (0:ℤ) ≤ ∑ j, |P₀.skew i j| := sum_nonneg fun _ _ => abs_nonneg _
    have D1 : (1:ℤ) ≤ D := by exact_mod_cast D0
    refine le_of_mul_le_mul_left ?_ (by omega : (0:ℤ) < D)
    calc
      (D:ℤ) * ((D:ℤ)^26 * ∑ j, |P₀.skew i j|) = (D:ℤ)^27 * ∑ j, |P₀.skew i j| := by ring
      _ ≤ (D:ℤ)^30 * ∑ j, |P₀.skew i j| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ D1 (by norm_num)) n0
      _ ≤ _ := h1.trans (le_of_eq (by ring))
  obtain ⟨B,hB⟩ : ∃ B, B = 18*c / D^26 := ⟨_,rfl⟩
  have Dp : 0 < D^26 := Nat.pow_pos D0
  have B1 : D^26 * B ≤ 18*c := hB ▸ Nat.mul_div_le _ _
  have rows (i : Fin r) : ∑ j, |P.skew i j| ≤ B := by
    have h1 := row_change hA.signs P₀ P i
    have h2 : ∑ j, |P.skew i j| ≤ ∑ j, |P₀.skew i j| + ∑ j, |P.skew i j - P₀.skew i j| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := abs_add_le (P₀.skew i j) (P.skew i j - P₀.skew i j)
      rwa [add_sub_cancel] at this
    have h3 : (D:ℤ)^26 * (dirty P₀ P i).card ≤ 8*c := by exact_mod_cast dirt i
    have h4 : (D:ℤ)^26 * ∑ j, |P.skew i j| ≤ 18*c := by
      have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h1))
        (by positivity : (0:ℤ) ≤ (D:ℤ)^26)
      have := rows0 i
      nlinarith
    have n0 : (0:ℤ) ≤ ∑ j, |P.skew i j| := sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le n0
    rw [hn] at h4 ⊢
    have h5 : D^26 * n ≤ 18*c := by exact_mod_cast h4
    have : n ≤ B := by
      rw [hB]
      exact (Nat.le_div_iff_mul_le Dp).mpr (by rwa [mul_comm])
    exact_mod_cast this
  have dB (v : Fin r) : (dirty P₀ P v).card ≤ B := by
    rw [hB]
    refine (Nat.le_div_iff_mul_le Dp).mpr ?_
    have := dirt v
    rw [mul_comm]; omega
  -- cell circulation
  have anti (i j) : P.skew j i = -P.skew i j := P.skew_antisymm i j
  have zero (i : Fin r) : ∑ j, P.skew i j = 0 := by
    unfold Matching.skew Matching.weight
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,↓reduceIte]
    exact hA.rows i
  have pos (i j) : ((plus P.skew i j : ℕ):ℤ) ≤ |P.skew i j| := by
    unfold plus
    rw [Int.toNat_eq_max]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have pB (i : Fin r) : ∑ j, plus P.skew i j ≤ B := by
    have := (sum_le_sum fun j (_ : j ∈ univ) => pos i j).trans (rows i)
    exact_mod_cast this
  have pB' (j : Fin r) : ∑ i, plus P.skew i j ≤ B := by
    have := (sum_le_sum fun i (_ : i ∈ univ) => pos i j).trans
      ((sum_congr rfl fun i _ => by rw [anti j i,abs_neg]).le.trans (rows j))
    exact_mod_cast this
  have gflow : Circulation.Flow (cellFlow C.cell P.skew) := by
    constructor
    · intro U V
      unfold cellFlow
      rw [sum_comm,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => anti i j
    · intro U
      unfold Circulation.div cellFlow
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      have := sum_fiberwise univ C.cell fun j => P.skew i j
      exact this.trans (zero i)
  have gnear (U V : Word s d) (hn : cellFlow C.cell P.skew U V ≠ 0) : Near U V := by
    unfold cellFlow at hn
    obtain ⟨i,hi,h1⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨j,hj,h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    have := supp i j h2
    rwa [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at this
  have gsmall (U V : Word s d) : |cellFlow C.cell P.skew U V| ≤ (((k+1)*B : ℕ):ℤ) := by
    calc
      _ ≤ ∑ i ∈ cellOf C.cell U, ∑ j ∈ cellOf C.cell V, |P.skew i j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i ∈ cellOf C.cell U, (B:ℤ) := sum_le_sum fun i _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans (rows i)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.upper U) (Nat.cast_nonneg _)
  obtain ⟨Λ,l1,l2,l3⟩ := cell_fill hs d0 _ gflow gnear _ gsmall
  obtain ⟨Q,q1,q2,q3⟩ := fill H hs d0 hr (F := P.skew) anti zero (fun i j hn =>
    ⟨not_lt.mp fun hw => hn (weak i j hw),supp i j hn⟩) C.upper pB pB' (skew_even hA ec P) Λ l1 l2
    (N := 10 * s * d^2 * (1 + s*(d-1)) * ((k+1)*B)) (fun U => by
      have := l3 U
      exact_mod_cast this)
  -- supply
  have load : 2060 * (2*((k+1)*B)) + 8241 * (10 * s * d^2 * (1 + s*(d-1)) * ((k+1)*B)) +
      (1236 * ((k+1)*B) + s * (1236 * (2*d+1))) ≤ 10^11 * (D^3 * B) + 10^9 * D := by
    have a1 : (k+1)*B ≤ 2*(D^3*B) := by
      calc
        _ ≤ 2*D*B := Nat.mul_le_mul_right _ K2
        _ = 2*(D^1*B) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right D0 (by decide)))
    have a2 : 10 * s * d^2 * (1 + s*(d-1)) * ((k+1)*B) ≤ 1920000 * (D^3*B) := by
      calc
        _ ≤ 10 * 96000 * D * D * (2*D*B) := by gcongr
        _ = _ := by ring
    have a3 : s * (1236 * (2*d+1)) ≤ 96000 * (1236 * (3*D)) := by
      refine Nat.mul_le_mul hs' (Nat.mul_le_mul_left _ (by omega))
    omega
  have enough : 2 * (B + (10^11 * (D^3 * B) + 10^9 * D)) < c / (64 * D^8) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have b1 : B ≤ D^3 * B := Nat.le_mul_of_pos_left _ (Nat.pow_pos D0)
    have b2 : (2 * (B + (10^11 * (D^3 * B) + 10^9 * D)) + 1) ≤
        10^12 * (D^3*B) + 10^10 * D := by omega
    refine (Nat.mul_le_mul_right _ b2).trans ?_
    have b3 : 36 * ((10^12 * (D^3*B)) * (64*D^8)) ≤ 18*c := by
      calc
        _ = (36 * 10^12 * 64) * (D^11 * B) := by ring
        _ ≤ D * (D^11*B) := Nat.mul_le_mul_right _ (le_trans (by norm_num) big)
        _ = D^12 * B := by ring
        _ ≤ D^26 * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right D0 (by decide))
        _ ≤ _ := B1
    have b4 : 2 * ((10^10 * D) * (64*D^8)) ≤ c := by
      calc
        _ = (2 * 10^10 * 64) * D^9 := by ring
        _ ≤ 10^20 * D^90 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right D0 (by decide))
        _ ≤ _ := hc90
    rw [Nat.add_mul]
    omega
  obtain ⟨P',hP'⟩ := realize hA.signs P₀ enough Q P (fun q hq => by
      obtain ⟨n1,n2,m1,m2,m3,m4,av⟩ := q1 q hq
      refine ⟨n1,?_⟩
      have := h.available q.1 q.2.1 q.2.2.1 q.2.2.2 n1 n2 m1 m3 av
      exact Nat.div_le_of_le_mul this)
    (fun i j => by rw [q2]) (fun v => Nat.add_le_add (dB v) ((q3 v).trans load))
  exact P'.tiles hA hP'

end BrualdiShen.Crossing
