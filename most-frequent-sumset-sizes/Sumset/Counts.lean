module

public import Sumset.Gaps
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
namespace Sumsets.Four

/- The first variable counts translations. Each positive gap pattern of width w
   therefore contributes exactly max(q-w,0) to the count. -/
def ray (d q : ℕ) : Finset (ℤ × ℤ) :=
  let s := Icc (1 : ℤ) q
  (s ×ˢ s).filter fun (t,a) => t + d*a ≤ q

def plane (e q : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let s := Icc (1 : ℤ) q
  (s ×ˢ s ×ˢ s).filter fun (t,a,b) => t + 2*a + e*b ≤ q

lemma mem_ray {d q : ℕ} (hd : 0 < d) {t a : ℤ} :
    (t,a) ∈ ray d q ↔ 0 < t ∧ 0 < a ∧ t + d*a ≤ q := by
  simp only [ray, mem_filter, mem_product, mem_Icc]
  by_cases h : 0 < a
  · have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ d by omega) h.le
    omega
  · omega

lemma mem_plane {e q : ℕ} (he : 0 < e) {t a b : ℤ} :
    (t,a,b) ∈ plane e q ↔ 0 < t ∧ 0 < a ∧ 0 < b ∧ t + 2*a + e*b ≤ q := by
  simp only [plane, mem_filter, mem_product, mem_Icc]
  by_cases h : 0 < b
  · have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ e by omega) h.le
    omega
  · omega

def R (d q : ℕ) : ℤ := (ray d q).card
def W (e q : ℕ) : ℤ := (plane e q).card

lemma ray_step {d : ℕ} (hd : 0 < d) (q : ℕ) : R d (q+d) = R d q + q := by
  let s := ray d (q+d)
  have h₁ : ((Icc (1:ℤ) q)).card = (s.filter fun x => x.2 = 1).card := by
    apply card_bij (fun t _ => (t,1))
    · intro t ht
      simp only [mem_filter, s, mem_ray hd, Nat.cast_add, mul_one, mem_Icc] at *
      grind
    · simp
    · rintro ⟨t,a⟩ h
      simp only [mem_filter, s, mem_ray hd, Nat.cast_add] at h
      obtain ⟨h,rfl⟩ := h
      rw [mul_one] at h
      exact ⟨t,mem_Icc.mpr (by omega),rfl⟩
  have h₂ : (ray d q).card = (s.filter fun x => ¬ x.2 = 1).card := by
    apply card_bij (fun x _ => (x.1,x.2+1))
    · rintro ⟨t,a⟩ h
      simp only [mem_filter, s, mem_ray hd, Nat.cast_add, mul_add, mul_one] at *
      omega
    · rintro ⟨t,a⟩ _ ⟨u,b⟩ _
      simp
    · rintro ⟨t,a⟩ h
      refine ⟨(t,a-1),?_,by simp⟩
      simp only [mem_filter, s, mem_ray hd, Nat.cast_add, mul_sub, mul_one] at *
      omega
  have h := card_filter_add_card_filter_not (s := s) (fun x => x.2 = 1)
  rw [← h₁, ← h₂, Int.card_Icc] at h
  unfold R
  unfold s at h
  omega

lemma plane_step {e : ℕ} (he : 0 < e) (q : ℕ) : W e (q+e) = W e q + R 2 q := by
  let s := plane e (q+e)
  have h₁ : (ray 2 q).card = (s.filter fun x => x.2.2 = 1).card := by
    apply card_bij (fun x _ => (x.1,x.2,1))
    · rintro ⟨t,a⟩ h
      simp only [mem_filter, s, mem_plane he, mem_ray (by decide : 0 < 2),
        Nat.cast_add, Nat.cast_ofNat, mul_one] at *
      grind
    · rintro ⟨t,a⟩ _ ⟨u,b⟩ _
      simp
    · rintro ⟨t,a,b⟩ h
      simp only [mem_filter, s, mem_plane he, Nat.cast_add] at h
      obtain ⟨h,rfl⟩ := h
      rw [mul_one] at h
      exact ⟨(t,a), (mem_ray (by decide)).mpr (by norm_num; omega), rfl⟩
  have h₂ : (plane e q).card = (s.filter fun x => ¬ x.2.2 = 1).card := by
    apply card_bij (fun x _ => (x.1,x.2.1,x.2.2+1))
    · rintro ⟨t,a,b⟩ h
      simp only [mem_filter, s, mem_plane he, Nat.cast_add, mul_add, mul_one] at *
      omega
    · rintro ⟨t,a,b⟩ _ ⟨u,c,d⟩ _
      simp
    · rintro ⟨t,a,b⟩ h
      refine ⟨(t,a,b-1),?_,by simp⟩
      simp only [mem_filter, s, mem_plane he, Nat.cast_add, mul_sub, mul_one] at *
      omega
  have h := card_filter_add_card_filter_not (s := s) (fun x => x.2.2 = 1)
  rw [← h₁, ← h₂] at h
  unfold R W
  unfold s at h
  omega

private lemma family0 (q : ℕ) :
    (((gaps q).filter fun x => x.2.1 = x.2.2.1).card : ℤ) = W 1 q := by
  unfold W
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2.1,x.2.1,x.2.2))
  · rintro ⟨t,a,b⟩ h
    simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
      mem_gaps, one_mul] at *
    grind
  · rintro ⟨t,a,b⟩ _ ⟨u,d,e⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,a,c),?_,?_⟩ <;>
      simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
        mem_gaps, one_mul, Prod.mk.injEq] at * <;> grind

private lemma family1 (q : ℕ) :
    (((gaps q).filter fun x => x.2.2.1 = x.2.2.2).card : ℤ) = W 1 q := by
  unfold W
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2.2,x.2.1,x.2.1))
  · rintro ⟨t,a,b⟩ h
    simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
      mem_gaps, one_mul] at *
    grind
  · rintro ⟨t,a,b⟩ _ ⟨u,d,e⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,b,a),?_,?_⟩ <;>
      simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
        mem_gaps, one_mul, Prod.mk.injEq] at * <;> grind

private lemma family2 (q : ℕ) :
    (((gaps q).filter fun x => x.2.1 = x.2.2.2).card : ℤ) = W 1 q := by
  unfold W
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2.1,x.2.2,x.2.1))
  · rintro ⟨t,a,b⟩ h
    simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
      mem_gaps, one_mul] at *
    grind
  · rintro ⟨t,a,b⟩ _ ⟨u,d,e⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,a,b),?_,?_⟩ <;>
      simp only [mem_plane (by decide : 0 < 1), Nat.cast_one, mem_filter,
        mem_gaps, one_mul, Prod.mk.injEq] at * <;> grind

private lemma family3 (q : ℕ) :
    (((gaps q).filter fun x => x.2.2.2 = x.2.1 + x.2.2.1).card : ℤ) = W 2 q := by
  unfold W
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2.1,x.2.2,x.2.1+x.2.2))
  · rintro ⟨t,a,b⟩ h
    simp only [mem_plane (by decide : 0 < 2), Nat.cast_ofNat, mem_filter,
      mem_gaps] at *
    grind
  · rintro ⟨t,a,b⟩ _ ⟨u,d,e⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,a,b),?_,?_⟩ <;>
      simp only [mem_plane (by decide : 0 < 2), Nat.cast_ofNat, mem_filter,
        mem_gaps, Prod.mk.injEq] at * <;> grind

private lemma family4 (q : ℕ) :
    (((gaps q).filter fun x => x.2.1 = x.2.2.1 + x.2.2.2).card : ℤ) = W 2 q := by
  unfold W
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2.1+x.2.2,x.2.1,x.2.2))
  · rintro ⟨t,a,b⟩ h
    simp only [mem_plane (by decide : 0 < 2), Nat.cast_ofNat, mem_filter,
      mem_gaps] at *
    grind
  · rintro ⟨t,a,b⟩ _ ⟨u,d,e⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,b,c),?_,?_⟩ <;>
      simp only [mem_plane (by decide : 0 < 2), Nat.cast_ofNat, mem_filter,
        mem_gaps, Prod.mk.injEq] at * <;> grind

private lemma family5 (q : ℕ) :
    (((gaps q).filter fun x => x.2.1 = x.2.2.1 ∧ x.2.2.1 = x.2.2.2).card : ℤ) = R 3 q := by
  unfold R
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2,x.2,x.2))
  · rintro ⟨t,a⟩ h
    simp only [mem_ray (by decide : 0 < 3), Nat.cast_ofNat, mem_filter,
      mem_gaps] at *
    grind
  · rintro ⟨t,a⟩ _ ⟨u,d⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,a),?_,?_⟩ <;>
      simp only [mem_ray (by decide : 0 < 3), Nat.cast_ofNat, mem_filter,
        mem_gaps, Prod.mk.injEq] at * <;> grind

private lemma family6 (q : ℕ) :
    (((gaps q).filter fun x => x.2.1 = x.2.2.1 ∧ x.2.2.2 = x.2.1 + x.2.2.1).card : ℤ) = R 4 q := by
  unfold R
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2,x.2,x.2+x.2))
  · rintro ⟨t,a⟩ h
    simp only [mem_ray (by decide : 0 < 4), Nat.cast_ofNat, mem_filter,
      mem_gaps] at *
    grind
  · rintro ⟨t,a⟩ _ ⟨u,d⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,a),?_,?_⟩ <;>
      simp only [mem_ray (by decide : 0 < 4), Nat.cast_ofNat, mem_filter,
        mem_gaps, Prod.mk.injEq] at * <;> grind

private lemma family7 (q : ℕ) :
    (((gaps q).filter fun x => x.2.2.1 = x.2.2.2 ∧ x.2.1 = x.2.2.1 + x.2.2.2).card : ℤ) = R 4 q := by
  unfold R
  apply congrArg Nat.cast
  symm
  apply card_bij (fun x _ => (x.1,x.2+x.2,x.2,x.2))
  · rintro ⟨t,a⟩ h
    simp only [mem_ray (by decide : 0 < 4), Nat.cast_ofNat, mem_filter,
      mem_gaps] at *
    grind
  · rintro ⟨t,a⟩ _ ⟨u,d⟩ _
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨t,a,b,c⟩ h
    refine ⟨(t,b),?_,?_⟩ <;>
      simp only [mem_ray (by decide : 0 < 4), Nat.cast_ofNat, mem_filter,
        mem_gaps, Prod.mk.injEq] at * <;> grind

set_option maxHeartbeats 2000000 in
theorem decomposition (q : ℕ) :
    (U q : ℤ) = 3 * W 1 q + 2 * W 2 q - 2 * R 3 q - 2 * R 4 q := by
  rw [count_gaps]
  have H : (((gaps q).filter hit).card : ℤ) =
      (((gaps q).filter fun x => x.2.1 = x.2.2.1).card : ℤ) +
      (((gaps q).filter fun x => x.2.2.1 = x.2.2.2).card : ℤ) +
      (((gaps q).filter fun x => x.2.1 = x.2.2.2).card : ℤ) +
      (((gaps q).filter fun x => x.2.2.2 = x.2.1 + x.2.2.1).card : ℤ) +
      (((gaps q).filter fun x => x.2.1 = x.2.2.1 + x.2.2.2).card : ℤ) -
      ((((gaps q).filter fun x => x.2.1 = x.2.2.1 ∧ x.2.2.1 = x.2.2.2).card : ℤ) +
      (((gaps q).filter fun x => x.2.1 = x.2.2.1 ∧ x.2.2.1 = x.2.2.2).card : ℤ) +
      (((gaps q).filter fun x => x.2.1 = x.2.2.1 ∧ x.2.2.2 = x.2.1 + x.2.2.1).card : ℤ) +
      (((gaps q).filter fun x => x.2.2.1 = x.2.2.2 ∧ x.2.1 = x.2.2.1 + x.2.2.2).card : ℤ)) := by
    simp only [natCast_card_filter, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨t,a,b,c⟩ hx
    rw [mem_gaps] at hx
    simp only [hit]
    grind (splits := 40)
  rw [H, family0, family1, family2, family3, family4, family5, family6, family7]
  ring

end Sumsets.Four
