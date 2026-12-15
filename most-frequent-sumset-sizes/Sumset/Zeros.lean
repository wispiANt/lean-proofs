module

public import Sumset.Lifts

@[expose] public section

open Finset
namespace Sumsets.Packing

variable {k q h : ℕ} {u v : Row k}

def box (k : ℕ) (r : ℤ) := Fintype.piFinset fun _ : Fin k => Icc (-r) r

lemma mem_box {x : Row k} {r : ℤ} (hr : 0 ≤ r) : x ∈ box k r ↔ radius x ≤ r := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,← abs_le]
  exact ⟨rad_le _ hr,fun h i => (coord _ i).trans h⟩

lemma box_card {r : ℤ} (hr : 0 ≤ r) : ((box k r).card : ℤ) = (2*r+1)^k := by
  simp only [box,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc,
    Nat.cast_pow]
  congr 1
  omega

lemma tuples_card : ((tuples q k).card : ℤ) = (q:ℤ)^k := by
  simp [tuples,Fintype.card_piFinset]

lemma tuples_rad {x : Row k} (hx : x ∈ tuples q k) : radius x ≤ q := by
  apply rad_le _ (by positivity)
  intro i
  have := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  rw [abs_le]
  omega

def C (k : ℕ) : ℤ := (2 * (side k + 1) + 1)^k

lemma Cpos : 0 < C k := by unfold C side; positivity

private lemma pack {ι : Type} (s : Finset ι) (f : Row k → ι) (t : Finset (Row k))
    (hq : 0 < q) (ht : t ⊆ tuples q k)
    (he : ∀ a ∈ s, ∃ y : Row k, (∀ x ∈ t, f (x+y) = a) ∧ radius y ≤ side k * q) :
    (s.card : ℤ) * t.card ≤ C k * (q:ℤ)^k := by
  classical
  choose! y hy hb using he
  let R := (side k + 1) * (q:ℤ)
  have hr : 0 ≤ R := by unfold R side; positivity
  have h : (s ×ˢ t).card ≤ (box k R).card := by
    apply card_le_card_of_injOn (fun p => p.2 + y p.1)
    · rintro ⟨a,x⟩ hp
      obtain ⟨ha,hx⟩ := mem_product.mp hp
      apply (mem_box hr).mpr
      apply rad_le _ hr
      intro i
      change |x i + y a i| ≤ R
      exact (abs_add_le _ _).trans ((add_le_add ((coord x i).trans (tuples_rad (ht hx)))
        ((coord _ i).trans (hb a ha))).trans (by unfold R; linarith))
    · rintro ⟨a,x⟩ hp ⟨b,z⟩ hp' eq
      obtain ⟨ha,hx⟩ := mem_product.mp hp
      obtain ⟨hb',hz⟩ := mem_product.mp hp'
      change x + y a = z + y b at eq
      have e := congrArg f eq
      rw [hy a ha x hx,hy b hb' z hz] at e
      subst b
      rw [add_right_cancel eq]
  rw [card_product] at h
  have hi := Int.ofNat_le.mpr h
  rw [Nat.cast_mul,box_card hr] at hi
  unfold C
  rw [← mul_pow]
  apply hi.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold R
  have : (1:ℤ) ≤ q := by omega
  linarith

def zeros (q : ℕ) (u : Row k) := (tuples q k).filter fun x => dot u x = 0
def common (q : ℕ) (u v : Row k) :=
  (tuples q k).filter fun x => dot u x = 0 ∧ dot v x = 0

lemma zeros_upper (hk : 1 ≤ k) (hq : 0 < q) (hu : 0 < radius u) (huq : radius u ≤ q)
    (hg : univ.gcd u = 1) :
    radius u * (zeros q u).card ≤ C k * (q:ℤ)^(k-1) := by
  have hp := mul_pos (show (0:ℤ) < q by omega) hu
  have h := pack (Icc 1 (q*radius u)) (dot u) (zeros q u) hq (filter_subset _ _) (by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_Icc.mp ha
    obtain ⟨y,hy,hr⟩ := lift_one hu huq hg (a := a) (abs_le.mpr (by omega))
    refine ⟨y,fun x hx => ?_,hr⟩
    rw [dot_plus,(mem_filter.mp hx).2,zero_add,hy])
  rw [Int.card_Icc,add_sub_cancel_right,Int.toNat_of_nonneg hp.le] at h
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by omega)
  rw [← mul_assoc, mul_left_comm (q:ℤ) (C k), ← pow_succ', Nat.sub_add_cancel hk]
  exact h

lemma common_upper (hk : 2 ≤ k) (hq : 0 < q) (ho : Onto u v) (hp : 0 < area u v)
    (hd : area u v ≤ q) (hD : radius u * radius v ≤ 2 * area u v) :
    radius u * radius v * (common q u v).card ≤ C k * (q:ℤ)^(k-2) := by
  have hu := mul_pos (show (0:ℤ) < q by omega) (area_left hp)
  have hv := mul_pos (show (0:ℤ) < q by omega) (area_left (show 0 < area v u by rwa [area_swap]))
  have h := pack (Icc 1 (q*radius u) ×ˢ Icc 1 (q*radius v))
    (fun x => (dot u x,dot v x)) (common q u v) hq (filter_subset _ _) (by
      rintro ⟨a,b⟩ h
      simp only [mem_product,mem_Icc] at h
      obtain ⟨y,hy,hy',hr⟩ := lift_two ho hp hd hD (a := a) (b := b)
        (abs_le.mpr (by omega)) (abs_le.mpr (by omega))
      refine ⟨y,fun x hx => ?_,hr⟩
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
      simp only [dot_plus,h₁,h₂,zero_add,hy,hy'])
  rw [card_product,Nat.cast_mul,Int.card_Icc,Int.card_Icc,add_sub_cancel_right,
    add_sub_cancel_right,Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv.le] at h
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℤ)^2 by positivity)
  rw [mul_left_comm ((q:ℤ)^2) (C k), ← pow_add, Nat.add_sub_of_le hk]
  convert h using 1
  ring

def L (k : ℕ) : ℤ := (3:ℤ)^k * (2*k+1)

lemma Lpos : 0 < L k := by unfold L; positivity

lemma zeros_lower (hk : 1 ≤ k) (hq : 2 ≤ q) (hs : 1 ≤ h) (hu : short h u) :
    (q:ℤ)^(k-1) ≤ L k * h * (zeros q u).card := by
  let m := q/2
  let T := tuples m k
  have hf (a : ℤ) : (T.filter fun x => dot u x = a).card ≤ (zeros q u).card := by
    by_cases he : (T.filter fun x => dot u x = a).Nonempty
    · obtain ⟨y,hy⟩ := he
      obtain ⟨hy,hey⟩ := mem_filter.mp hy
      apply card_le_card_of_injOn (fun x => (x - y) + (fun _ => (m:ℤ)))
      · intro x hx
        obtain ⟨hx,hex⟩ := mem_filter.mp hx
        apply mem_filter.mpr
        constructor
        · apply Fintype.mem_piFinset.mpr
          intro i
          have := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
          have := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
          simp only [mem_Icc,Pi.add_apply,Pi.sub_apply]
          unfold m at *
          omega
        · rw [dot_plus,show dot u (x-y) = dot u x - dot u y by
            simp [dot,mul_sub,sum_sub_distrib],hex,hey,sub_self,zero_add]
          unfold dot
          rw [← sum_mul, hu.2.2,zero_mul]
      · intro x _ z _ e
        exact sub_left_inj.mp (add_right_cancel e)
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      omega
  let B := (k:ℤ)*q*h
  have hB : 0 ≤ B := by unfold B; positivity
  have hT := card_le_mul_card_image_of_maps_to (f := dot u) (s := T) (t := Icc (-B) B)
    (fun x hx => mem_Icc.mpr (abs_le.mp ((dot_bounds u (tuples_rad hx)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (show (m:ℤ) ≤ q by unfold m; omega)
      (Int.natCast_nonneg k)) hu.2.1 (rad_nonneg _) (by positivity)))))
    (zeros q u).card (fun a _ => hf a)
  have H := Int.ofNat_le.mpr hT
  unfold T at H
  rw [tuples_card,Nat.cast_mul,Int.card_Icc,Int.toNat_of_nonneg (by omega)] at H
  have hb : B+1- -B ≤ (2*(k:ℤ)+1)*h*q := by
    unfold B
    have : (1:ℤ) ≤ (h:ℤ)*q := by exact_mod_cast (show 1 ≤ h*q by have := Nat.mul_pos hs (by omega : 0 < q); omega)
    linarith
  have hm : (q:ℤ) ≤ 3*m := by unfold m; omega
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < q by omega)
  rw [← pow_succ,Nat.sub_add_cancel hk]
  calc
    _ ≤ (3*(m:ℤ))^k := pow_le_pow_left₀ (by positivity) hm _
    _ ≤ (3:ℤ)^k * ((zeros q u).card * ((2*(k:ℤ)+1)*h*q)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hb
        (Int.natCast_nonneg _))) (by positivity)
    _ = _ := by unfold L; ring

end Sumsets.Packing
