module

public import Shen.Structure.Interface
public import Shen.Structure.Correction.Switch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation Equiv
open scoped Classical

variable {r c s d D : ℕ} {A : Board r c} {cell : Fin r → Word s d} {γ : ℝ}

theorem rho_self (i : Fin r) : rho A i i = 0 := by
  unfold rho
  have : mismatch A i i = fun _ => 0 := by funext x; simp [mismatch]
  rw [this]
  simp [avg]

/-- Total weak discrepancy between two cells, over ordered row pairs. -/
def disc (P : Matching A) (cell : Fin r → Word s d) (γ : ℝ) (U V : Word s d) : ℤ :=
  ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, if rho A i j < eta γ then |P.skew i j| else 0

def weakSet (P Q : Matching A) (cell : Fin r → Word s d) (γ : ℝ) (x : Fin c) (U V : Word s d) :=
  (block P cell x U V).filter fun p => rho A p (Q.mate x p) < eta γ

def changed (P Q : Matching A) (cell : Fin r → Word s d) (x : Fin c) (U V : Word s d) :=
  (block P cell x U V).filter fun p => Q.mate x p ≠ P.mate x p

/-- History of the cleanup. In each block a counts the operations with a
strong partner and o counts all operations. -/
structure Inv (P Q : Matching A) (cell : Fin r → Word s d) (γ : ℝ) (n : ℕ)
    (a o : Fin c → Word s d → Word s d → ℕ) : Prop where
  support : ∀ x i, A i x = 1 → Near (cell i) (cell (Q.mate x i))
  blk : ∀ x U V, block Q cell x U V = block P cell x U V
  im : ∀ x U V, (block P cell x U V).image (Q.mate x) = (block P cell x U V).image (P.mate x)
  weak : ∀ x U V, (weakSet P Q cell γ x U V).card + o x U V ≤ (block P cell x U V).card
  chg : ∀ x U V, (changed P Q cell x U V).card ≤ 2 * o x U V
  pay : ∀ x U V, Near U V → a x U V = o x U V ∨ delta γ * n ≤ 4 * a x U V
  disc : ∀ U V, disc Q cell γ U V + ∑ x, ((a x U V : ℤ) + a x V U) ≤ disc P cell γ U V

theorem mem_block {P : Matching A} {x : Fin c} {U V : Word s d} {p : Fin r} :
    p ∈ block P cell x U V ↔ A p x = 1 ∧ cell p = U ∧ cell (P.mate x p) = V := by
  simp [block]

theorem point_sum (i j : Fin r) (U V : Word s d) :
    ∑ a ∈ cellOf cell U, ∑ b ∈ cellOf cell V, (if a = i ∧ b = j then (1:ℤ) else 0) =
      if U = cell i ∧ V = cell j then 1 else 0 := by
  have h (a : Fin r) : ∑ b ∈ cellOf cell V, (if a = i ∧ b = j then (1:ℤ) else 0) =
      if a = i then (if V = cell j then 1 else 0) else 0 := by
    by_cases e : a = i
    · simp only [e,true_and,↓reduceIte,sum_ite_eq']
      simp [cellOf,eq_comm]
    · simp [e]
  simp only [h,sum_ite_eq']
  by_cases a : U = cell i <;> by_cases b : V = cell j <;>
    simp [cellOf,a,b,eq_comm]

/-- One switch in one block, keeping all accounts. -/
theorem Inv.step {P Q : Matching A} {n : ℕ} {a o : Fin c → Word s d → Word s d → ℕ}
    (I : Inv P Q cell γ n a o) (hη : 0 < eta γ) {x : Fin c} {i p : Fin r} (hi : A i x = 1)
    (weak : rho A i (Q.mate x i) < eta γ) (hs : 0 < Q.skew i (Q.mate x i))
    (hp : A p x = 1) (cp : cell p = cell i) (cq : cell (Q.mate x p) = cell (Q.mate x i))
    (far1 : 3 * eta γ < rho A i p) (far2 : 3 * eta γ < rho A i (Q.mate x p))
    (b : ℕ) (hb : b = 0 ∨ (b = 1 ∧ eta γ ≤ rho A p (Q.mate x p)))
    (hpay : b = 0 → delta γ * n ≤ 4 * a x (cell i) (cell (Q.mate x i))) :
    ∃ Q' : Matching A, Inv P Q' cell γ n
      (fun y U V => a y U V + if y = x ∧ U = cell i ∧ V = cell (Q.mate x i) then b else 0)
      (fun y U V => o y U V + if y = x ∧ U = cell i ∧ V = cell (Q.mate x i) then 1 else 0) := by
  have hne : i ≠ p := by
    rintro rfl
    rw [rho_self] at far1
    linarith
  have h : A i x = A p x := hi.trans hp.symm
  have sg : IsSign (A i x) := Or.inl hi
  have sgp : IsSign (A p x) := Or.inl hp
  set j := Q.mate x i with hj
  set q := Q.mate x p with hq
  have strong1 : ¬ rho A i q < eta γ := by linarith
  have strong2 : ¬ rho A p j < eta γ := by
    have := rho_triangle A i j p
    rw [rho_symm A j p] at this
    linarith
  let Q' := Q.switch x i p h hne
  have other (y) (hy : y ≠ x) : Q'.mate y = Q.mate y := Q.switch_other h hne hy
  have ml : Q'.mate x i = q := Q.switch_left h hne sg
  have mr : Q'.mate x p = j := Q.switch_right h hne sg
  have aj : A j x = -1 := by rw [hj,Q.flip,hi]
  have aq : A q x = -1 := by rw [hq,Q.flip,hp]
  have rest (v) (hv : A v x = 1) (h1 : v ≠ i) (h2 : v ≠ p) : Q'.mate x v = Q.mate x v :=
    Q.switch_fixed h hne h1 h2 (by rintro rfl; rw [← hj] at hv; omega)
      (by rintro rfl; rw [← hq] at hv; omega)
  have conj (v) (hv : A v x = 1) : Q'.mate x v = Q.mate x (swap i p v) := by
    by_cases h1 : v = i
    · rw [h1,ml,swap_apply_left]
    by_cases h2 : v = p
    · rw [h2,mr,swap_apply_right]
    rw [rest v hv h1 h2,swap_apply_of_ne_of_ne h1 h2]
  have cells (y v) (hv : A v y = 1) : cell (Q'.mate y v) = cell (Q.mate y v) := by
    by_cases hy : y = x
    · subst hy
      by_cases h1 : v = i
      · rw [h1,ml,cq]
      by_cases h2 : v = p
      · rw [h2,mr,← hq,cq]
      rw [rest v hv h1 h2]
    · rw [other y hy]
  have memi (U V) : i ∈ block P cell x U V ↔ U = cell i ∧ V = cell j := by
    rw [← I.blk,mem_block]
    exact ⟨fun k => ⟨k.2.1.symm,k.2.2.symm⟩,fun k => ⟨hi,k.1.symm,k.2.symm⟩⟩
  have memp (U V) : p ∈ block P cell x U V ↔ U = cell i ∧ V = cell j := by
    rw [← I.blk,mem_block,← hq,cp,cq]
    exact ⟨fun k => ⟨k.2.1.symm,k.2.2.symm⟩,fun k => ⟨hp,k.1.symm,k.2.symm⟩⟩
  have posB {y U V v} (hv : v ∈ block P cell y U V) : A v y = 1 := (mem_block.mp hv).1
  have still {y U V} (hn : ¬ (y = x ∧ U = cell i ∧ V = cell j)) {v}
      (hv : v ∈ block P cell y U V) : Q'.mate y v = Q.mate y v := by
    by_cases hy : y = x
    · subst hy
      refine rest v (posB hv) ?_ ?_
      · rintro rfl; exact hn ⟨rfl,(memi U V).mp hv⟩
      · rintro rfl; exact hn ⟨rfl,(memp U V).mp hv⟩
    · rw [other y hy]
  refine ⟨Q',⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro y v hv
    rw [cells y v hv]
    exact I.support y v hv
  · intro y U V
    rw [← I.blk]
    ext v
    rw [mem_block,mem_block]
    constructor
    · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,(cells y v h1) ▸ h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,(cells y v h1).trans h3⟩
  · intro y U V
    rw [← I.im]
    by_cases hy : y = x
    · subst hy
      have closed (v) (hv : v ∈ block P cell y U V) : swap i p v ∈ block P cell y U V := by
        by_cases h1 : v = i
        · rw [h1,swap_apply_left,memp]; exact (memi U V).mp (h1 ▸ hv)
        by_cases h2 : v = p
        · rw [h2,swap_apply_right,memi]; exact (memp U V).mp (h2 ▸ hv)
        rw [swap_apply_of_ne_of_ne h1 h2]; exact hv
      ext z
      simp only [mem_image]
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨_,closed v hv,(conj v (posB hv)).symm⟩
      · rintro ⟨v,hv,rfl⟩
        refine ⟨_,closed v hv,?_⟩
        rw [conj _ (posB (closed v hv)),swap_apply_self]
    · rw [other y hy]
  · intro y U V
    by_cases hn : y = x ∧ U = cell i ∧ V = cell j
    · obtain ⟨rfl,rfl,rfl⟩ := hn
      simp only [and_self,↓reduceIte]
      have sub : weakSet P Q' cell γ y (cell i) (cell j) ⊆
          (weakSet P Q cell γ y (cell i) (cell j)).erase i := by
        intro v hv
        obtain ⟨hv,hw⟩ := mem_filter.mp hv
        have h1 : v ≠ i := by rintro rfl; rw [ml] at hw; exact strong1 hw
        have h2 : v ≠ p := by rintro rfl; rw [mr] at hw; exact strong2 hw
        rw [rest v (posB hv) h1 h2] at hw
        exact mem_erase.mpr ⟨h1,mem_filter.mpr ⟨hv,hw⟩⟩
      have hm : i ∈ weakSet P Q cell γ y (cell i) (cell j) :=
        mem_filter.mpr ⟨(memi _ _).mpr ⟨rfl,rfl⟩,weak⟩
      have := card_le_card sub
      have := card_erase_add_one hm
      have := I.weak y (cell i) (cell j)
      omega
    · simp only [hn,↓reduceIte,add_zero]
      have : weakSet P Q' cell γ y U V = weakSet P Q cell γ y U V :=
        filter_congr fun v hv => by rw [still hn hv]
      rw [this]
      exact I.weak y U V
  · intro y U V
    by_cases hn : y = x ∧ U = cell i ∧ V = cell j
    · obtain ⟨rfl,rfl,rfl⟩ := hn
      simp only [and_self,↓reduceIte]
      have sub : changed P Q' cell y (cell i) (cell j) ⊆
          insert i (insert p (changed P Q cell y (cell i) (cell j))) := by
        intro v hv
        obtain ⟨hv,hw⟩ := mem_filter.mp hv
        by_cases h1 : v = i
        · rw [h1]; exact mem_insert_self _ _
        by_cases h2 : v = p
        · rw [h2]; exact mem_insert_of_mem (mem_insert_self _ _)
        rw [rest v (posB hv) h1 h2] at hw
        exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hv,hw⟩))
      have := card_le_card sub
      have := card_insert_le i (insert p (changed P Q cell y (cell i) (cell j)))
      have := card_insert_le p (changed P Q cell y (cell i) (cell j))
      have := I.chg y (cell i) (cell j)
      omega
    · simp only [hn,↓reduceIte,add_zero]
      have : changed P Q' cell y U V = changed P Q cell y U V :=
        filter_congr fun v hv => by rw [still hn hv]
      rw [this]
      exact I.chg y U V
  · intro y U V hUV
    by_cases hn : y = x ∧ U = cell i ∧ V = cell j
    · obtain ⟨rfl,rfl,rfl⟩ := hn
      simp only [and_self,↓reduceIte]
      rcases hb with rfl | ⟨rfl,-⟩
      · right; simpa using hpay rfl
      · rcases I.pay y _ _ hUV with e | e
        · left; rw [e]
        · right; push_cast; linarith
    · simp only [hn,↓reduceIte,add_zero]
      exact I.pay y U V hUV
  · intro U V
    have pos : 1 ≤ Q.skew i j := hs
    have ne1 : i ≠ j := by rintro e; rw [← e] at aj; omega
    have ne2 : p ≠ q := by rintro e; rw [← e] at aq; omega
    have ne3 : i ≠ q := by rintro e; rw [← e] at aq; omega
    have ne4 : p ≠ j := by rintro e; rw [← e] at aj; omega
    have term (u v : Fin r) : (if rho A u v < eta γ then |Q'.skew u v| else 0) ≤
        (if rho A u v < eta γ then |Q.skew u v| else 0) -
        ((if u = i ∧ v = j then (1:ℤ) else 0) + (if u = j ∧ v = i then 1 else 0)) +
        (1 - (b:ℤ)) * ((if u = p ∧ v = q then (1:ℤ) else 0) + (if u = q ∧ v = p then 1 else 0)) := by
      have sk := Q.switch_skew h hne sg u v
      change Q'.skew u v = _ at sk
      rw [hi,one_mul,← hj,← hq] at sk
      have anti := Q.skew_antisymm i j
      have b01 : 0 ≤ 1 - (b:ℤ) := by rcases hb with rfl | ⟨rfl,-⟩ <;> norm_num
      by_cases w : rho A u v < eta γ
      · simp only [w,↓reduceIte]
        have z1 : ¬ (u = i ∧ v = q) := by rintro ⟨rfl,rfl⟩; exact strong1 w
        have z2 : ¬ (u = q ∧ v = i) := by
          rintro ⟨rfl,rfl⟩; rw [rho_symm] at w; exact strong1 w
        have z3 : ¬ (u = p ∧ v = j) := by rintro ⟨rfl,rfl⟩; exact strong2 w
        have z4 : ¬ (u = j ∧ v = p) := by
          rintro ⟨rfl,rfl⟩; rw [rho_symm] at w; exact strong2 w
        unfold Circulation.edge at sk
        simp only [z1,z2,z3,z4,↓reduceIte] at sk
        by_cases k1 : u = i ∧ v = j
        · rw [k1.1,k1.2] at sk ⊢
          simp only [hne,ne1,ne3,ne1.symm,ne4.symm,and_self,and_false,false_and,↓reduceIte] at sk ⊢
          rw [abs_of_pos (by omega : 0 < Q.skew i j),abs_of_nonneg (by omega)]
          omega
        by_cases k2 : u = j ∧ v = i
        · rw [k2.1,k2.2] at sk ⊢
          simp only [hne,ne1,ne3,ne1.symm,ne4.symm,and_self,and_false,false_and,↓reduceIte] at sk ⊢
          rw [abs_of_neg (by omega : Q.skew j i < 0),abs_of_nonpos (by omega)]
          omega
        simp only [k1,k2,↓reduceIte] at sk ⊢
        by_cases k3 : (u = p ∧ v = q) ∨ (u = q ∧ v = p)
        · have hb0 : b = 0 := by
            rcases hb with e | ⟨-,e⟩
            · exact e
            · exfalso
              rcases k3 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · linarith
              · rw [rho_symm] at w; linarith
          subst hb0
          have : |Q'.skew u v| ≤ |Q.skew u v| + 1 := by
            rw [sk]
            split_ifs <;> rw [abs_le] <;> constructor <;>
              cases abs_cases (Q.skew u v) <;> omega
          rcases k3 with k | k
          · simp only [k,and_self,↓reduceIte] at this ⊢
            split_ifs <;> push_cast <;> omega
          · simp only [k,and_self,↓reduceIte] at this ⊢
            split_ifs <;> push_cast <;> omega
        · push Not at k3
          have k4 : ¬ (u = p ∧ v = q) := fun e => k3.1 e.1 e.2
          have k5 : ¬ (u = q ∧ v = p) := fun e => k3.2 e.1 e.2
          simp only [k4,k5,↓reduceIte] at sk ⊢
          rw [sk]
          simp
      · simp only [w,↓reduceIte]
        have k1 : ¬ (u = i ∧ v = j) := by rintro ⟨rfl,rfl⟩; exact w weak
        have k2 : ¬ (u = j ∧ v = i) := by
          rintro ⟨rfl,rfl⟩; rw [rho_symm] at w; exact w weak
        simp only [k1,k2,↓reduceIte]
        have : (0:ℤ) ≤ (if u = p ∧ v = q then (1:ℤ) else 0) + (if u = q ∧ v = p then 1 else 0) := by
          split_ifs <;> norm_num
        have := mul_nonneg b01 this
        linarith
    have total : Crossing.disc Q' cell γ U V ≤ Crossing.disc Q cell γ U V -
        (b:ℤ) * ((if U = cell i ∧ V = cell j then (1:ℤ) else 0) +
          (if U = cell j ∧ V = cell i then 1 else 0)) := by
      unfold Crossing.disc
      refine (sum_le_sum fun u _ => sum_le_sum fun v _ => term u v).trans ?_
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
      rw [point_sum i j,point_sum j i,point_sum p q,point_sum q p,cp,cq]
      apply le_of_eq
      ring
    have sums : ∑ y, (((a y U V + if y = x ∧ U = cell i ∧ V = cell j then b else 0 : ℕ) : ℤ) +
        ((a y V U + if y = x ∧ V = cell i ∧ U = cell j then b else 0 : ℕ) : ℤ)) =
        ∑ y, ((a y U V : ℤ) + a y V U) + (b:ℤ) * ((if U = cell i ∧ V = cell j then (1:ℤ) else 0) +
          (if U = cell j ∧ V = cell i then 1 else 0)) := by
      have e (R : Prop) [Decidable R] : ∑ y : Fin c, (((if y = x ∧ R then b else 0 : ℕ)) : ℤ) =
          (b:ℤ) * if R then 1 else 0 := by
        by_cases hR : R <;> simp [hR]
      simp only [Nat.cast_add,sum_add_distrib]
      have sw : (if V = cell i ∧ U = cell j then (1:ℤ) else 0) =
          if U = cell j ∧ V = cell i then 1 else 0 := if_congr and_comm rfl rfl
      rw [e,e,sw]
      ring
    rw [sums]
    have := I.disc U V
    linarith

theorem Inv.init {P : Matching A} {n : ℕ}
    (hs : ∀ x i, A i x = 1 → Near (cell i) (cell (P.mate x i))) :
    Inv P P cell γ n (fun _ _ _ => 0) (fun _ _ _ => 0) where
  support := hs
  blk _ _ _ := rfl
  im _ _ _ := rfl
  weak _ _ _ := by simpa [weakSet] using card_filter_le _ _
  chg _ _ _ := by simp [changed]
  pay _ _ _ _ := Or.inl rfl
  disc _ _ := by simp

/-- Continue until no weak discrepancy remains. -/
theorem Inv.finish {P : Matching A} (hA : Balanced A) (hη : 0 < eta γ) {n : ℕ}
    (part : ∀ x U V, Near U V → ∀ i,
      delta γ/2 * n ≤ ((block P cell x U V).filter fun p => 3 * eta γ < rho A i p ∧
        3 * eta γ < rho A i (P.mate x p) ∧ eta γ ≤ rho A p (P.mate x p)).card ∧
      ((block P cell x U V).filter fun p => rho A i p ≤ 3 * eta γ).card +
        ((block P cell x U V).filter fun p => rho A i (P.mate x p) ≤ 3 * eta γ).card <
        (block P cell x U V).card) :
    ∀ (B : ℕ) (Q : Matching A) (a o : Fin c → Word s d → Word s d → ℕ),
      Inv P Q cell γ n a o →
      (∑ x, ∑ U, ∑ V, (block P cell x U V).card) ≤ B + ∑ x, ∑ U, ∑ V, o x U V →
      ∃ Q' a' o', Inv P Q' cell γ n a' o' ∧ ∀ i j, rho A i j < eta γ → Q'.skew i j = 0 := by
  intro B
  induction B with
  | zero =>
    intro Q a o I hB
    refine ⟨Q,a,o,I,?_⟩
    by_contra! hn
    obtain ⟨i₀,j₀,hw₀,hne₀⟩ := hn
    have : ∃ i j, rho A i j < eta γ ∧ 0 < Q.skew i j := by
      rcases lt_or_gt_of_ne hne₀ with h | h
      · exact ⟨j₀,i₀,by rwa [rho_symm],by rw [Q.skew_antisymm]; omega⟩
      · exact ⟨i₀,j₀,hw₀,h⟩
    obtain ⟨i,j,hw,hs⟩ := this
    obtain ⟨x,-,hx⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℤ))
      (g := Q.weight i j) (by rw [sum_const_zero]; exact hs)
    have hm : Q.mate x i = j := by
      by_contra h; simp [Matching.weight,h] at hx
    have hi : A i x = 1 := by
      simp only [Matching.weight,hm,↓reduceIte] at hx
      rcases hA.signs i x with e | e
      · exact e
      · omega
    have w1 : i ∈ weakSet P Q cell γ x (cell i) (cell j) := by
      refine mem_filter.mpr ⟨?_,by rw [hm]; exact hw⟩
      rw [← I.blk,mem_block]
      exact ⟨hi,rfl,by rw [hm]⟩
    have w2 := card_pos.mpr ⟨i,w1⟩
    have le (x U V) : o x U V ≤ (block P cell x U V).card := by have := I.weak x U V; omega
    have lt : ∑ x, ∑ U, ∑ V, o x U V < ∑ x, ∑ U, ∑ V, (block P cell x U V).card := by
      refine sum_lt_sum (fun x _ => sum_le_sum fun U _ => sum_le_sum fun V _ => le x U V)
        ⟨x,mem_univ _,sum_lt_sum (fun U _ => sum_le_sum fun V _ => le x U V)
          ⟨cell i,mem_univ _,sum_lt_sum (fun V _ => le _ _ V) ⟨cell j,mem_univ _,?_⟩⟩⟩
      have := I.weak x (cell i) (cell j)
      omega
    omega
  | succ B ih =>
    intro Q a o I hB
    by_cases done : ∀ i j, rho A i j < eta γ → Q.skew i j = 0
    · exact ⟨Q,a,o,I,done⟩
    push Not at done
    obtain ⟨i₀,j₀,hw₀,hne₀⟩ := done
    have : ∃ i j, rho A i j < eta γ ∧ 0 < Q.skew i j := by
      rcases lt_or_gt_of_ne hne₀ with h | h
      · exact ⟨j₀,i₀,by rwa [rho_symm],by rw [Q.skew_antisymm]; omega⟩
      · exact ⟨i₀,j₀,hw₀,h⟩
    obtain ⟨i,j,hw,hs⟩ := this
    obtain ⟨x,-,hx⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℤ))
      (g := Q.weight i j) (by rw [sum_const_zero]; exact hs)
    have hm : Q.mate x i = j := by
      by_contra h; simp [Matching.weight,h] at hx
    have hi : A i x = 1 := by
      simp only [Matching.weight,hm,↓reduceIte] at hx
      rcases hA.signs i x with e | e
      · exact e
      · omega
    subst hm
    have near := I.support x i hi
    obtain ⟨p1,p2⟩ := part x _ _ near i
    have key : ∃ p ∈ block P cell x (cell i) (cell (Q.mate x i)),
        3 * eta γ < rho A i p ∧ 3 * eta γ < rho A i (Q.mate x p) ∧
        ∃ b : ℕ, (b = 0 ∨ (b = 1 ∧ eta γ ≤ rho A p (Q.mate x p))) ∧
          (b = 0 → delta γ * n ≤ 4 * a x (cell i) (cell (Q.mate x i))) := by
      by_cases good : ∃ p ∈ block P cell x (cell i) (cell (Q.mate x i)),
          3 * eta γ < rho A i p ∧ 3 * eta γ < rho A i (Q.mate x p) ∧ eta γ ≤ rho A p (Q.mate x p)
      · obtain ⟨p,h1,h2,h3,h4⟩ := good
        exact ⟨p,h1,h2,h3,1,Or.inr ⟨rfl,h4⟩,by simp⟩
      · push Not at good
        have cnt : ((block P cell x (cell i) (cell (Q.mate x i))).filter fun p =>
            rho A i (Q.mate x p) ≤ 3 * eta γ).card =
            ((block P cell x (cell i) (cell (Q.mate x i))).filter fun p =>
              rho A i (P.mate x p) ≤ 3 * eta γ).card := by
          have e (R : Matching A) (S : Finset (Fin r)) :
              (S.filter fun p => rho A i (R.mate x p) ≤ 3 * eta γ).card =
              ((S.image (R.mate x)).filter fun z => rho A i z ≤ 3 * eta γ).card := by
            rw [filter_image,card_image_of_injective _ (R.inv x).injective]
          rw [e Q,e P,I.im]
        obtain ⟨p,hp,hfar⟩ : ∃ p ∈ block P cell x (cell i) (cell (Q.mate x i)),
            3 * eta γ < rho A i p ∧ 3 * eta γ < rho A i (Q.mate x p) := by
          by_contra! hn
          have sub : block P cell x (cell i) (cell (Q.mate x i)) ⊆
              ((block P cell x (cell i) (cell (Q.mate x i))).filter fun p =>
                rho A i p ≤ 3 * eta γ) ∪
              ((block P cell x (cell i) (cell (Q.mate x i))).filter fun p =>
                rho A i (Q.mate x p) ≤ 3 * eta γ) := by
            intro v hv
            rcases le_or_gt (rho A i v) (3 * eta γ) with k | k
            · exact mem_union_left _ (mem_filter.mpr ⟨hv,k⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hv,hn v hv k⟩)
          have := (card_le_card sub).trans (card_union_le _ _)
          rw [cnt] at this
          omega
        refine ⟨p,hp,hfar.1,hfar.2,0,Or.inl rfl,fun _ => ?_⟩
        have sub : ((block P cell x (cell i) (cell (Q.mate x i))).filter fun p =>
            3 * eta γ < rho A i p ∧ 3 * eta γ < rho A i (P.mate x p) ∧
              eta γ ≤ rho A p (P.mate x p)) ⊆ changed P Q cell x (cell i) (cell (Q.mate x i)) := by
          intro v hv
          obtain ⟨hv,h1,h2,h3⟩ := mem_filter.mp hv
          refine mem_filter.mpr ⟨hv,fun e => ?_⟩
          have := good v hv h1 (by rw [e]; exact h2)
          rw [e] at this
          linarith
        have c1 := (card_le_card sub).trans (I.chg _ _ _)
        have c2 : delta γ/2 * n ≤ 2 * (o x (cell i) (cell (Q.mate x i)) : ℝ) :=
          p1.trans (by exact_mod_cast c1)
        rcases I.pay x _ _ near with e | e
        · rw [e]; linarith
        · exact e
    obtain ⟨p,hp,f1,f2,b,hb,hpay⟩ := key
    rw [← I.blk,mem_block] at hp
    obtain ⟨Q',I'⟩ := I.step hη hi hw hs hp.1 hp.2.1 hp.2.2 f1 f2 b hb hpay
    refine ih Q' _ _ I' ?_
    have extra : ∑ y : Fin c, ∑ U : Word s d, ∑ V : Word s d,
        (if y = x ∧ U = cell i ∧ V = cell (Q.mate x i) then 1 else 0) = 1 := by
      rw [sum_eq_single x,sum_eq_single (cell i),sum_eq_single (cell (Q.mate x i))]
      · simp
      · intro V _ h; simp [h]
      · simp
      · intro U _ h; simp [h]
      · simp
      · intro y _ h; simp [h]
      · simp
    simp only [sum_add_distrib,extra]
    omega

/-- All weak discrepancies vanish after few changes per cell pair. -/
theorem Rounded.cleanup {P : Matching A} (hA : Balanced A) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h : Rounded P cell γ D) : ∃ P' : Matching A,
    (∀ x i, A i x = 1 → Near (cell i) (cell (P'.mate x i))) ∧
    (∀ i j, rho A i j < eta γ → P'.skew i j = 0) ∧
    ∀ U V, ((univ.filter fun p : Fin c × Fin r => A p.2 p.1 = 1 ∧ cell p.2 = U ∧
      cell (P.mate p.1 p.2) = V ∧ P'.mate p.1 p.2 ≠ P.mate p.1 p.2).card : ℝ) ≤
      32 / delta γ * ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, |(P.skew i j : ℝ)| := by
  obtain ⟨n,hn,part⟩ := h.partners
  have hη : 0 < eta γ := div_pos (pow_pos hγ 2) (by norm_num)
  have hδ : 0 < delta γ := div_pos (pow_pos hγ 4) (by norm_num)
  have hδ1 : delta γ ≤ 1 := by
    have := pow_le_one₀ hγ.le hγ1 (n := 4)
    unfold delta
    linarith
  obtain ⟨Q,a,o,I,hz⟩ := Inv.finish hA hη (fun x U V hUV i => (part x U V hUV).2.2 i)
    _ P _ _ (Inv.init h.support) (Nat.le_add_right _ _)
  refine ⟨Q,I.support,hz,fun U V => ?_⟩
  have count : (univ.filter fun p : Fin c × Fin r => A p.2 p.1 = 1 ∧ cell p.2 = U ∧
      cell (P.mate p.1 p.2) = V ∧ Q.mate p.1 p.2 ≠ P.mate p.1 p.2).card =
      ∑ x, (changed P Q cell x U V).card := by
    rw [card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]
    congr 1
    ext p
    simp [changed,block,and_assoc]
  rw [count]
  have one (x) : delta γ * (changed P Q cell x U V).card ≤ 16 * (a x U V : ℝ) := by
    by_cases hUV : Near U V
    · have h1 : ((changed P Q cell x U V).card : ℝ) ≤ 2 * o x U V := by
        exact_mod_cast I.chg x U V
      have h2 : (o x U V : ℝ) ≤ 2 * n := by
        have := I.weak x U V
        have := (part x U V hUV).2.1
        have : o x U V ≤ 2 * n := by omega
        exact_mod_cast this
      have h0 : (0:ℝ) ≤ o x U V := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
      rcases I.pay x U V hUV with e | e
      · rw [e]
        have := mul_le_mul_of_nonneg_right hδ1 h0
        linarith
      · have := mul_le_mul_of_nonneg_left h2 hδ.le
        linarith
    · have : changed P Q cell x U V = ∅ := by
        ext p
        simp only [changed,mem_filter,mem_block,notMem_empty,iff_false]
        rintro ⟨⟨h1,rfl,rfl⟩,-⟩
        exact hUV (h.support x p h1)
      rw [this]
      simp
  have d0 : 0 ≤ disc Q cell γ U V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact abs_nonneg _
    · exact le_rfl
  have d1 : disc P cell γ U V ≤ ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, |P.skew i j| :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
      split
      · exact le_rfl
      · exact abs_nonneg _
  have d2 : ∑ x, (a x U V : ℤ) ≤ ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, |P.skew i j| := by
    have := I.disc U V
    have e : ∑ x, (a x U V : ℤ) ≤ ∑ x, ((a x U V : ℤ) + a x V U) :=
      sum_le_sum fun x _ => by omega
    linarith
  have d3 : (∑ x, (a x U V : ℝ)) ≤ ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, |(P.skew i j : ℝ)| := by
    exact_mod_cast d2
  have tot : delta γ * ∑ x, ((changed P Q cell x U V).card : ℝ) ≤ 16 * ∑ x, (a x U V : ℝ) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun x _ => one x
  have s0 : (0:ℝ) ≤ ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, |(P.skew i j : ℝ)| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  rw [Nat.cast_sum,div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith

end BrualdiShen.Crossing
