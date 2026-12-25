module

public import Shen.Structure.Sampling.ColumnLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv Staircase Separation Crossing
open scoped Classical
set_option exponentiation.threshold 100000

variable {r c s d : ℕ} {A : Board r c} {cell : Fin r → Word s d}

theorem half_of_cells (h : Balanced A) (hr : 0 < r) {g : ℝ} {k : ℕ} (C : Cells A g k s d)
    (x : Fin c) (U : Word s d) (z : ℤ) (hz : IsSign z) :
    |((signed A C.cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25 := by
  have p := C.pattern U x x x z z z
  simp only [and_self] at p
  rw [half_card h x hz] at p
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have : (k:ℝ)/r * (r/2) = k/2 := by field_simp
  rw [this] at p
  exact p

/-- One column's contribution to the passage discrepancy. -/
def passage (cell : Fin r → Word s d) (i j : Fin r) (x : Fin c) (e : Pairing A cell x) : ℝ :=
  (if k : A i x = 1 ∧ A j x = -1 then ind (e (Row.mk cell i k.1) = Row.mk cell j k.2) else 0) -
  (if k : A j x = 1 ∧ A i x = -1 then ind (e (Row.mk cell j k.1) = Row.mk cell i k.2) else 0)

theorem passage_bound (i j : Fin r) (x : Fin c) (e : Pairing A cell x) :
    |passage cell i j x e| ≤ 1 := by
  unfold passage
  have a (p : Prop) [Decidable p] (f : p → Prop) : 0 ≤ (if k : p then ind (f k) else 0) ∧
      (if k : p then ind (f k) else 0) ≤ 1 := by
    split
    · exact ⟨ind_nonneg _,ind_le_one _⟩
    · norm_num
  have h1 := a (A i x = 1 ∧ A j x = -1) fun k => e (Row.mk cell i k.1) = Row.mk cell j k.2
  have h2 := a (A j x = 1 ∧ A i x = -1) fun k => e (Row.mk cell j k.1) = Row.mk cell i k.2
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- Both prescribed matched edges occur, in the positive orientation. -/
def twin (cell : Fin r → Word s d) (i i' j j' : Fin r) (x : Fin c) (e : Pairing A cell x) : ℝ :=
  ind (A i x = 1 ∧ A i' x = 1 ∧ mate e i = j ∧ mate e i' = j')

theorem abs_dev {Ω : Type*} [Fintype Ω] (μ : Law Ω) {f : Ω → ℝ} {l u : ℝ}
    (h : ∀ ω, l ≤ f ω ∧ f ω ≤ u) (ω : Ω) : |f ω - μ.E f| ≤ u - l := by
  have h1 : l ≤ μ.E f := (μ.E_const l).symm.le.trans (μ.E_mono fun ω => (h ω).1)
  have h2 : μ.E f ≤ u := (μ.E_mono fun ω => (h ω).2).trans (μ.E_const u).le
  rw [abs_le]
  constructor <;> linarith [(h ω).1,(h ω).2]

theorem scales {D c d : ℝ} (hd : 10^12 ≤ d) (hD : d ≤ D) (hc : D^90 ≤ c) :
    d ≤ (c/D^30)^2/(2*(4*c)) ∧ d ≤ (c/(2*D^8))^2/(2*c) := by
  have D8 : 8 ≤ D := le_trans (by norm_num) (hd.trans hD)
  have Dp : 0 < D := by linarith
  have cp : 0 < c := lt_of_lt_of_le (by positivity) hc
  have D1 : 1 ≤ D := by linarith
  have aux (a : ℕ) (ha : a + 2 ≤ 90) : 8 * D * D^a ≤ c := by
    calc 8 * D * D^a ≤ D * D * D^a := by gcongr
      _ = D^(a+2) := by ring
      _ ≤ D^90 := pow_le_pow_right₀ D1 ha
      _ ≤ c := hc
  constructor
  · refine hD.trans ?_
    have e : (c/D^30)^2/(2*(4*c)) = c/(8*D^60) := by field_simp; norm_num
    rw [e,le_div_iff₀ (by positivity)]
    linarith [aux 60 (by norm_num)]
  · refine hD.trans ?_
    have e : (c/(2*D^8))^2/(2*c) = c/(8*D^16) := by field_simp; norm_num
    rw [e,le_div_iff₀ (by positivity)]
    linarith [aux 16 (by norm_num)]

abbrev Events (r c : ℕ) (H : Type) := Fin c ⊕ (Fin c × H × H × Fin r) ⊕ (Fin r × Fin r) ⊕
  (Fin r × Fin r × Fin r × Fin r)

/-- The instance chosen for abstract index types in Law.pi. -/
@[reducible] def drawFintype : Fintype (∀ x, Pairing A cell x) :=
  @Pi.instFintype (Fin c) (Pairing A cell) (fun a b => Classical.propDecidable (a = b)) _ _

attribute [local instance 10000] drawFintype

/-- The independent draw, with every size a variable. -/
theorem rounding_core {k L : ℕ} {g : ℝ} (hr : 0 < r) (hc : 0 < c) (h : Balanced A)
    (S : Sizes (d:ℝ) k L g) (hL : ∀ U : Word s d, Fintype.card {V // Near U V} = L)
    (d0 : 0 < d) (hsize : d^100 ≤ k) (hL1 : 0 < L) (h2 : Fintype.card (Word s d) ≤ r) (hr4 : 4 ≤ r)
    (hup : r ≤ d^96101) (hexp : (d:ℝ)^(96101*104) * Real.exp (-(d:ℝ)) < 1)
    (hscale : (k*L)^90 ≤ c) (hcr : c < r^100) (C : Cells A g k s d)
    (W : Weights A C.cell (k*L)) : ∃ P : Matching A, Rounded P C.cell g (k*L) := by
  have s1 : IsSign 1 := Or.inl rfl
  choose ν m1 m2 m3 m4 using fun x => column_board (x := x) S hL
    (fun U z hz => half_of_cells h hr C x U z hz)
    (fun U V i => C.one U V x 1 i s1) (fun U V i p => C.two U V x 1 i p s1)
    (W.w x) (W.support x) (W.close x) (W.row x) (W.col x)
  set n := slots (d:ℝ) k L with hn
  set D : ℝ := ((k*L : ℕ):ℝ) with hDr
  have cr : D^90 ≤ c := by rw [hDr]; exact_mod_cast hscale
  have dD : (d:ℝ) ≤ D := by
    have h1 : d ≤ d^100 := Nat.le_self_pow (by decide) _
    have h2 : k ≤ k * L := Nat.le_mul_of_pos_right _ hL1
    rw [hDr]; exact_mod_cast (h1.trans hsize).trans h2
  have Dp : 0 < D := S.dpos.trans_le dD
  have cp : (0:ℝ) < c := by exact_mod_cast hc
  obtain ⟨exp1,exp2⟩ := scales S.hd dD cr
  let μ := Law.pi ν
  let ε := Real.exp (-(d:ℝ))
  have ε0 : 0 < ε := Real.exp_pos _
  let N : Fin r → Fin r → Fin r → Fin r → (∀ x, Pairing A C.cell x) → ℝ :=
    fun i i' j j' e => ∑ x, twin C.cell i i' j j' x (e x)
  let T : Fin r → Fin r → Fin r → Fin r → Finset (Fin c) := fun i i' j j' =>
    univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧ A j x = -1 ∧ A j' x = -1
  let bad : Events r c (Word s d) → (∀ x, Pairing A C.cell x) → Prop := fun q e =>
    match q with
    | .inl x => ¬ ∀ i, A i x = 1 → Near (C.cell i) (C.cell (mate (e x) i))
    | .inr (.inl (x,U,V,i)) => Near U V ∧ ¬ Partnered g n (e x) U V i
    | .inr (.inr (.inl (i,j))) => (c:ℝ)/D^30 ≤ ∑ x, passage C.cell i j x (e x)
    | .inr (.inr (.inr (i,i',j,j'))) => (i ≠ i' ∧ j ≠ j' ∧ Near (C.cell i) (C.cell j) ∧
        Near (C.cell i') (C.cell j')) ∧
        N i i' j j' e ≤ ((T i i' j j').card : ℝ)/D^2 - c/(2*D^8)
  let b : Events r c (Word s d) → ℝ := fun q => match q with
    | .inl _ => 0
    | .inr (.inl _) => 2*ε
    | .inr (.inr (.inl _)) => ε
    | .inr (.inr (.inr _)) => ε
  have prone (x : Fin c) (Q : Pairing A C.cell x → Prop) :
      μ.pr (fun e => Q (e x)) = (ν x).pr Q :=
    Law.E_pi_one ν x fun e => if Q e then 1 else 0
  have hbad (q) : μ.pr (bad q) ≤ b q := by
    rcases q with x | ⟨x,U,V,i⟩ | ⟨i,j⟩ | ⟨i,i',j,j'⟩
    · exact (prone x _).le.trans (m2 x)
    · by_cases hUV : Near U V
      · refine (μ.pr_mono (t := fun e => ¬ Partnered g n (e x) U V i) fun e he => he.2).trans ?_
        rw [prone x fun e => ¬ Partnered g n e U V i]
        exact m4 x U V hUV i
      · refine le_trans (le_of_eq ?_) (by positivity : 0 ≤ 2*ε)
        rw [Law.pr_ind]
        have zero (e) : ind (bad (.inr (.inl (x,U,V,i))) e) = 0 := ind_false fun he => hUV he.1
        simp only [zero,Law.E_const]
    · have sub : μ.Sub (fun e => ∑ x, passage C.cell i j x (e x)) (4*c) := by
        refine (Law.Sub.pi (v := fun _ => (2:ℝ)^2) fun x => Law.Sub.of_bounded fun e => ?_).mono ?_
        · have := abs_dev (ν x) (f := passage C.cell i j x) (l := -1) (u := 1)
            (fun e => abs_le.mp (passage_bound i j x e)) e
          linarith
        · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          linarith
      have mean : μ.E (fun e => ∑ x, passage C.cell i j x (e x)) = 0 := by
        rw [Law.E_sum]
        have one (x : Fin c) : μ.E (fun e => passage C.cell i j x (e x)) =
            W.w x i j - W.w x j i := by
          refine (Law.E_pi_one ν x (passage C.cell i j x)).trans ?_
          unfold passage
          rw [Law.E_sub]
          have part (i j : Fin r) : (ν x).E (fun e => if k : A i x = 1 ∧ A j x = -1 then
              ind (e (Row.mk C.cell i k.1) = Row.mk C.cell j k.2) else 0) = W.w x i j := by
            by_cases q : A i x = 1 ∧ A j x = -1
            · simp only [q,and_self,↓reduceDIte]
              exact m1 x _ _
            · simp only [q,↓reduceDIte,Law.E_const]
              exact (W.support x i j fun t => q ⟨t.1,t.2.1⟩).symm
          rw [part i j,part j i]
        simp only [one,sum_sub_distrib]
        rw [W.cancel i j,sub_self]
      have up := sub.upper (a := c/D^30) (by positivity) (by positivity)
      rw [mean] at up
      simp only [zero_add] at up
      exact up.trans (Real.exp_le_exp.mpr (neg_le_neg exp1))
    · by_cases hq : i ≠ i' ∧ j ≠ j' ∧ Near (C.cell i) (C.cell j) ∧ Near (C.cell i') (C.cell j')
      · obtain ⟨hi,hj,hn1,hn2⟩ := hq
        have sub : μ.Sub (N i i' j j') c := by
          refine (Law.Sub.pi (v := fun _ => (1:ℝ)^2) fun x => Law.Sub.of_bounded fun e => ?_).mono ?_
          · have := abs_dev (ν x) (f := twin C.cell i i' j j' x) (l := 0) (u := 1)
              (fun e => ⟨ind_nonneg _,ind_le_one _⟩) e
            linarith
          · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
            linarith
        have mean : ((T i i' j j').card : ℝ)/D^2 ≤ μ.E (N i i' j j') := by
          simp only [N]
          rw [Law.E_sum]
          have one (x : Fin c) : ind (A i x = 1 ∧ A i' x = 1 ∧ A j x = -1 ∧ A j' x = -1) *
              (1/D^2) ≤ μ.E (fun e => twin C.cell i i' j j' x (e x)) := by
            refine le_trans ?_ (Law.E_pi_one ν x (twin C.cell i i' j j' x)).ge
            by_cases q : A i x = 1 ∧ A i' x = 1 ∧ A j x = -1 ∧ A j' x = -1
            · rw [ind_true q,one_mul]
              obtain ⟨q1,q2,q3,q4⟩ := q
              refine (m3 x (Row.mk C.cell i q1) (Row.mk C.cell i' q2) (Row.mk C.cell j q3)
                (Row.mk C.cell j' q4) (fun e => hi (congrArg Row.val e))
                (fun e => hj (congrArg Row.val e)) hn1 hn2).trans ?_
              rw [Law.pr_ind]
              refine Law.E_mono _ fun e => ind_le fun he => ?_
              exact ⟨q1,q2,(mate_iff e q1 q3).mpr he.1,(mate_iff e q2 q4).mpr he.2⟩
            · rw [ind_false q,zero_mul]
              exact Law.E_nonneg _ fun _ => ind_nonneg _
          refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => one x)
          rw [← sum_mul,ind_card,mul_one_div]
        refine (μ.pr_mono (t := fun e => N i i' j j' e ≤ μ.E (N i i' j j') - c/(2*D^8))
          fun e he => ?_).trans ?_
        · have := he.2
          linarith
        · exact (sub.lower cp (by positivity)).trans (Real.exp_le_exp.mpr (neg_le_neg exp2))
      · refine le_trans (le_of_eq ?_) ε0.le
        rw [Law.pr_ind]
        have zero (e) : ind (bad (.inr (.inr (.inr (i,i',j,j')))) e) = 0 := ind_false fun he => hq he.1
        simp only [zero,Law.E_const]
  have hsum : ∑ q, b q < 1 := by
    have e : ∑ q, b q = ((2 * (c * (Fintype.card (Word s d) *
        (Fintype.card (Word s d) * r))) + r*r + r*(r*(r*r)) : ℕ) : ℝ) * ε := by
      simp only [Fintype.sum_sum_type,b,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,smul_zero]
      push_cast
      ring
    rw [e]
    have h4 : 2 * (c * (Fintype.card (Word s d) *
        (Fintype.card (Word s d) * r))) + r*r + r*(r*(r*r)) ≤ d^(96101*104) := by
      calc
        _ ≤ 2 * (r^100 * (r * (r * r))) + r*r + r*(r*(r*r)) := by gcongr
        _ = 2 * r^103 + r^2 + r^4 := by ring
        _ ≤ 2 * r^103 + r^103 + r^103 := by
          have := Nat.pow_le_pow_right hr (show 2 ≤ 103 by norm_num)
          have := Nat.pow_le_pow_right hr (show 4 ≤ 103 by norm_num)
          omega
        _ = 4 * r^103 := by ring
        _ ≤ r * r^103 := by gcongr
        _ = r^104 := by ring
        _ ≤ (d^96101)^104 := Nat.pow_le_pow_left hup _
        _ = _ := (pow_mul _ _ _).symm
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ε0.le) hexp
    exact_mod_cast h4
  obtain ⟨e,he⟩ := μ.avoid bad b hbad hsum
  have key1 (x) : ∀ i, A i x = 1 → Near (C.cell i) (C.cell (mate (e x) i)) := by
    have := he (.inl x)
    exact not_not.mp this
  have key2 (x U V i) (hUV : Near U V) : Partnered g n (e x) U V i := by
    by_contra q
    exact he (.inr (.inl (x,U,V,i))) ⟨hUV,q⟩
  have skew (i j) : (((assemble h e).skew i j : ℤ) : ℝ) = ∑ x, passage C.cell i j x (e x) := by
    unfold Matching.skew
    rw [Int.cast_sum]
    exact sum_congr rfl fun x _ => weight_eq h e i j x
  have key3 (i j) : (((assemble h e).skew i j : ℤ) : ℝ) < c/D^30 := by
    rw [skew]
    exact not_le.mp (he (.inr (.inr (.inl (i,j)))))
  refine ⟨assemble h e,⟨fun x i hi => key1 x i hi,?_,⟨n,S.slot_pos,?_⟩,?_⟩⟩
  · intro i j
    have h1 := key3 i j
    have h2 := key3 j i
    rw [(assemble h e).skew_antisymm i j,Int.cast_neg] at h2
    have h3 : |(((assemble h e).skew i j : ℤ) : ℝ)| ≤ c/D^30 :=
      abs_le.mpr ⟨by linarith,h1.le⟩
    rw [le_div_iff₀ (by positivity),hDr] at h3
    exact_mod_cast h3
  · intro x U V hUV
    exact ⟨(key2 x U V ⟨0,hr⟩ hUV).1,(key2 x U V ⟨0,hr⟩ hUV).2.1,
      fun i => (key2 x U V i hUV).2.2⟩
  · intro i i' j j' hi hj hn1 hn2 hT
    have q := he (.inr (.inr (.inr (i,i',j,j'))))
    have q' : ((T i i' j j').card : ℝ)/D^2 - c/(2*D^8) < N i i' j j' e :=
      not_le.mp fun z => q ⟨⟨hi,hj,hn1,hn2⟩,z⟩
    have hN : N i i' j j' e = ((univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧
        (assemble h e).mate x i = j ∧ (assemble h e).mate x i' = j').card : ℝ) :=
      ind_card univ fun x => A i x = 1 ∧ A i' x = 1 ∧ mate (e x) i = j ∧ mate (e x) i' = j'
    rw [hN] at q'
    have hT' : (c:ℝ) ≤ D^6 * (T i i' j j').card := by rw [hDr]; exact_mod_cast hT
    have h1 : (c:ℝ)/D^8 ≤ ((T i i' j j').card : ℝ)/D^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (c:ℝ) * D^2 ≤ (D^6 * (T i i' j j').card) * D^2 := by gcongr
        _ = _ := by ring
    have h2 : (c:ℝ)/(2*D^8) = c/D^8/2 := by field_simp
    set Q := ((univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧
        (assemble h e).mate x i = j ∧ (assemble h e).mate x i' = j').card : ℝ) with hQ
    have h3 : (c:ℝ)/D^8 ≤ 64 * Q := by
      have : 0 ≤ Q := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : (c:ℝ) ≤ 64 * D^8 * Q := by linarith
    rw [hDr,hQ] at h4
    exact_mod_cast h4

theorem rounding_exists : RoundingExists := by
  obtain ⟨M,hM⟩ := beat_power (96101 * 104)
  obtain ⟨R,hR⟩ := Parameters.uniform_budget (max (max M (10^12)) (2^96100))
  refine ⟨R,?_⟩
  intro r c hr hc er ec hRr hrc hcr A h hdense C W
  obtain ⟨hC,-,hbudget,hg,-⟩ := hR hRr hrc
  have hscale : Parameters.scale r ^ 90 ≤ c := by
    refine le_trans (Nat.le_mul_of_pos_left _ ?_) hbudget
    exact lt_of_lt_of_le (by norm_num : 0 < 10^12) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hC,hbig⟩ := max_le_iff.mp hC
  obtain ⟨hdM,hd1⟩ := max_le_iff.mp hC
  have hup := Parameters.rows_upper hr hbig
  have hsize := Parameters.size_lower hr
  have hlow := Parameters.lower r
  have hexp := hM _ hdM
  have hdeg : Parameters.degree r = 1 + 96000 * (Parameters.alphabet r - 1) := rfl
  have hD : Parameters.scale r = Parameters.size r * Parameters.degree r := rfl
  have d0 : 0 < Parameters.alphabet r := lt_of_lt_of_le (by norm_num) hd1
  have g0 : 0 < (radius r)^4 := pow_pos (radius_pos hr) 4
  have S : Sizes (Parameters.alphabet r : ℝ) (Parameters.size r) (Parameters.degree r)
      ((radius r)^4) := {
    hd := by exact_mod_cast hd1
    hk := by exact_mod_cast hsize
    L1 := by
      have : 1 ≤ Parameters.degree r := by omega
      exact_mod_cast this
    hL := by
      have : Parameters.degree r ≤ 96001 * Parameters.alphabet r := by omega
      exact_mod_cast this
    g0 := g0
    g1 := pow_le_one₀ (radius_pos hr).le (radius_le hr)
    hg := by rw [one_div]; exact inv_le_of_inv_le₀ g0 hg }
  have h2 : Fintype.card (Word 96000 (Parameters.alphabet r)) ≤ r := by
    simp only [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_right d0 (by decide)).trans hlow
  have hr4 : 4 ≤ r := by
    have : Parameters.alphabet r ≤ Parameters.alphabet r^96100 := Nat.le_self_pow (by decide) _
    omega
  exact rounding_core hr hc h S
    (fun U => (near_card U (by norm_num) d0).trans hdeg.symm) d0 hsize (by omega) h2 hr4 hup
    hexp hscale hcr C W

end BrualdiShen.Sampling
