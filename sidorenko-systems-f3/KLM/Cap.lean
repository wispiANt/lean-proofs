module

public import KLM.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Finite diagonal tensor bound by two injections, followed by the
seven-term expansion and an integer generating-function estimate. -/
noncomputable section
namespace KLM.Cap
open Finset
open scoped Classical

variable {I K D : Type} [Fintype I] [Fintype K] [Fintype D]

def moment (f w : I → F) : F := ∑ i, w i * f i

lemma delta (a b c : F) :
    (∑ k : Fin 7, ![(1:F),-1,-1,-1,1,1,1] k *
      a ^ (![0,2,0,0,1,1,0] k : ℕ) * b ^ (![0,0,2,0,1,0,1] k : ℕ) *
      c ^ (![0,0,0,2,0,1,1] k : ℕ)) =
    if a+b+c = 0 then 1 else 0 := by
  simp [Fin.sum_univ_succ]
  revert a b c
  decide +kernel

lemma diagonal_bound (low : D → I → F) (A B C : K → I → F) (r : K → F)
    (cover : ∀ k, (∃ d, A k = low d) ∨ (∃ d, B k = low d) ∨ ∃ d, C k = low d)
    (diag : ∀ i j l, (∑ k, r k * A k i * B k j * C k l) =
      if i = l ∧ j = l then 1 else 0) : Fintype.card I ≤ 3 * Fintype.card D := by
  classical
  let M (w : I → F) (d : D) := moment (low d) w
  let supp (w : I → F) := univ.filter (fun i => w i ≠ 0)
  obtain ⟨w,hw,maxw⟩ := exists_max_image (univ.filter (fun w => M w = 0))
    (fun w => #(supp w)) ⟨0, by simp [M, moment, funext_iff]⟩
  have zero : M w = 0 := (mem_filter.mp hw).2
  let S := supp w
  let Z := univ.filter (fun i => w i = 0)
  have splitSize : #Z + #S = Fintype.card I := by
    simpa [Z,S,supp] using card_filter_add_card_filter_not (s := univ) (fun i => w i = 0)
  -- The zero positions cannot carry a nonzero annihilator.
  have first : Fintype.card I ≤ Fintype.card D + #S := by
    let enc (v : I → F) := (M v, fun i : ↥S => v i)
    have inj : Function.Injective enc := by
      intro u v he
      have hm := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      let t := w + (u - v)
      have ht : M t = 0 := by
        funext d
        change moment _ _ = 0
        simp only [t,moment,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,sum_add_distrib,
          sum_sub_distrib]
        change M w d + (M u d - M v d) = 0
        rw [zero, show M u = M v from hm, sub_self, Pi.zero_apply, add_zero]
      have sub : S ⊆ supp t := by
        intro i hi
        have huv : u i = v i := congrFun hs ⟨i,hi⟩
        simpa [supp,t,huv] using (show i ∈ supp w from hi)
      have eq := eq_of_subset_of_card_le sub (maxw t (mem_filter.mpr ⟨mem_univ _,ht⟩))
      funext i
      by_cases hi : i ∈ S
      · exact congrFun hs ⟨i,hi⟩
      have hti : i ∉ supp t := by rwa [← eq]
      have hwi : w i = 0 := by simpa [S,supp] using hi
      simpa [supp,t,hwi,sub_eq_zero] using hti
    have h := Fintype.card_le_of_injective enc inj
    simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,F,ZMod.card,← pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h
  -- Contract first in w, then in v. Store the low y moments and the
  -- coefficients of the low z terms that survive.
  let good (k : K) := ¬ (∃ d, A k = low d) ∧ ¬ (∃ d, B k = low d)
  have last (k : K) (h : good k) : ∃ d, C k = low d :=
    ((cover k).resolve_left h.1).resolve_left h.2
  let coeff (v : I → F) (k : K) := r k * moment (A k) w * moment (B k) v
  let H (v : I → F) (d : D) := ∑ k, if h : good k then
    if (last k h).choose = d then coeff v k else 0 else 0
  have contraction (v : I → F) (l : I) :
      (∑ k, coeff v k * C k l) = w l * v l := by
    calc
      _ = ∑ i, ∑ j, w i * v j * (∑ k, r k * A k i * B k j * C k l) := by
        simp only [coeff,moment,mul_sum,sum_mul]
        conv => rhs; rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        apply sum_congr rfl; intro k _
        ring
      _ = _ := by simp [diag, ite_and]
  have grouped (v : I → F) (l : I) :
      (∑ d, H v d * low d l) = ∑ k, if good k then coeff v k * C k l else 0 := by
    simp only [H,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    by_cases h : good k
    · simp [h,ite_mul]
      exact Or.inl (congrFun (last k h).choose_spec.symm l)
    · simp [h]
  let enc (v : I → F) := (M v,H v,fun i : ↥Z => v i)
  have inj : Function.Injective enc := by
    intro u v he
    have hm : M u = M v := congrArg Prod.fst he
    have hh : H u = H v := congrArg (fun a => a.2.1) he
    funext l
    by_cases hl : w l = 0
    · exact congrFun (congrArg (fun a => a.2.2) he) ⟨l,by simp [Z,hl]⟩
    apply mul_left_cancel₀ hl
    rw [← contraction, ← contraction]
    have eq := (grouped u l).symm.trans ((congrArg (fun q : D → F => ∑ d, q d * low d l) hh).trans (grouped v l))
    have aux : ∀ k, ¬ good k → coeff u k = coeff v k := by
      intro k hk
      by_cases ha : ∃ d, A k = low d
      · obtain ⟨d,hd⟩ := ha
        have hz : moment (A k) w = 0 := hd.symm ▸ (show moment (low d) w = 0 from congrFun zero d)
        simp [coeff,hz]
      have hb : ∃ d, B k = low d := Classical.byContradiction fun hb => hk ⟨ha,hb⟩
      obtain ⟨d,hd⟩ := hb
      simp only [coeff,hd,show moment (low d) u = moment (low d) v from congrFun hm d]
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    refine Eq.trans ?_ (sub_eq_zero.mpr eq)
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro k _
    by_cases hk : good k
    · simp [hk]
    · simp [hk,aux k hk]
  have h := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,F,ZMod.card,← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h
  omega

abbrev Coord (a : ℕ) := Fin (39*a)
abbrev Source (a : ℕ) := Coord a → F

def lowSet (a : ℕ) := univ.filter (fun e : Coord a → Fin 3 => (∑ i, (e i).val) ≤ 26*a)

lemma low_count (a : ℕ) : #(lowSet a) ≤ 3^(36*a) := by
  let f (j : Fin 3) : ℕ := 3^j.val * 5^(2-j.val)
  have hf : ∑ j, f j = 49 := by simp [Fin.sum_univ_succ,f]
  have mass : (∑ e : Coord a → Fin 3, ∏ i, f (e i)) = 49^(39*a) := by
    rw [← Fintype.prod_sum (fun (_ : Coord a) j => f j)]
    simp [hf,Coord]
  let c : ℕ := 3^(26*a) * 5^(52*a)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < c by unfold c; positivity)
  calc
    _ = ∑ _e ∈ lowSet a, c := by simp
    _ ≤ ∑ e ∈ lowSet a, ∏ i, f (e i) := by
      apply sum_le_sum; intro e he
      have hd := (mem_filter.mp he).2
      let d := ∑ i, (e i).val
      have h : (∑ i, (2 - (e i).val)) + d = 78*a := by
        unfold d
        rw [← sum_add_distrib]
        simp_rw [show ∀ i, 2 - (e i).val + (e i).val = 2 from fun i => by omega]
        simp [Coord]; omega
      simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum]
      change c ≤ 3^d * _
      have h₁ : 26*a = d + (26*a-d) := by unfold d; omega
      have h₂ : (∑ i, (2 - (e i).val)) = (26*a-d) + 52*a := by unfold d at *; omega
      unfold c
      rw [h₂,pow_add]
      conv => lhs; rw [h₁,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ ≤ ∑ e : Coord a → Fin 3, ∏ i, f (e i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = 49^(39*a) := mass
    _ ≤ _ := by
      unfold c
      simp only [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

def X : Fin 7 → Fin 3 := ![0,2,0,0,1,1,0]
def Y : Fin 7 → Fin 3 := ![0,0,2,0,1,0,1]
def Z : Fin 7 → Fin 3 := ![0,0,0,2,0,1,1]
def sign : Fin 7 → F := ![1,-1,-1,-1,1,1,1]

lemma cap_bound {a : ℕ} (s : Finset (Source a))
    (cap : ∀ x ∈ s, ∀ y ∈ s, -x-y ∈ s → x = y) :
    #s ≤ 3 * 3^(36*a) := by
  let mono (e : Coord a → Fin 3) (x : ↥s) := ∏ i, x.val i ^ (e i).val
  let block (b : Fin 7 → Fin 3) (k : Coord a → Fin 7) := mono (b ∘ k)
  let low (e : ↥(lowSet a)) := mono e.val
  let r (k : Coord a → Fin 7) := ∏ i, sign (k i)
  have bound := diagonal_bound low (block X) (block Y) (block Z) r
  suffices Fintype.card ↥s ≤ 3 * Fintype.card ↥(lowSet a) by
    simp only [Fintype.card_coe] at this
    exact this.trans (Nat.mul_le_mul_left _ (low_count a))
  apply bound
  · intro k
    have h : (∑ i, (X (k i)).val) + (∑ i, (Y (k i)).val) +
        (∑ i, (Z (k i)).val) ≤ 78*a := by
      rw [← sum_add_distrib,← sum_add_distrib]
      calc
        _ ≤ ∑ _i : Coord a, 2 := sum_le_sum fun i _ =>
          (show ∀ j, (X j).val + (Y j).val + (Z j).val ≤ 2 by decide) (k i)
        _ = _ := by simp [Coord]; omega
    by_cases hx : (∑ i, (X (k i)).val) ≤ 26*a
    · exact .inl ⟨⟨X ∘ k,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,rfl⟩
    by_cases hy : (∑ i, (Y (k i)).val) ≤ 26*a
    · exact .inr (.inl ⟨⟨Y ∘ k,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,rfl⟩)
    have hz : (∑ i, (Z (k i)).val) ≤ 26*a := by omega
    exact .inr (.inr ⟨⟨Z ∘ k,mem_filter.mpr ⟨mem_univ _,hz⟩⟩,rfl⟩)
  · intro x y z
    have poly (i : Coord a) : (∑ j, sign j * x.val i ^ (X j).val *
        y.val i ^ (Y j).val * z.val i ^ (Z j).val) =
        if x.val i + y.val i + z.val i = 0 then 1 else 0 := by
      simpa [sign,X,Y,Z,Fin.sum_univ_succ] using delta (x.val i) (y.val i) (z.val i)
    simp only [r,block,mono,Function.comp_apply,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => sign j * x.val i ^ (X j).val *
      y.val i ^ (Y j).val * z.val i ^ (Z j).val)]
    simp_rw [poly]
    split
    next he => obtain ⟨rfl,rfl⟩ := he; simp [triple]
    next he =>
      have bad : ∃ i, x.val i + y.val i + z.val i ≠ 0 := by
        by_contra! good
        have eq : -x.val-y.val = z.val := by
          funext i
          simp only [Pi.sub_apply,Pi.neg_apply,sub_eq_add_neg,← neg_add]
          exact neg_eq_of_add_eq_zero_right (good i)
        have xy := cap _ x.property _ y.property (eq.symm ▸ z.property)
        have xz : x.val = z.val := by
          rw [← eq,← xy]
          funext i
          exact (show ∀ t : F, t = -t-t by decide) _
        exact he ⟨Subtype.ext xz,Subtype.ext (xy.symm.trans xz)⟩
      obtain ⟨i,hi⟩ := bad
      exact prod_eq_zero (mem_univ i) (if_neg hi)
end KLM.Cap
