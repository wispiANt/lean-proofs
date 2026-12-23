module

public import Bajnok.Spectrum

@[expose] public section

open Finset
open scoped Pointwise
namespace Bajnok.Wang
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {U V : ℤ → K}

lemma zeros {a b : ℕ} (hu : ∀ i : ℤ, 2-(a : ℤ) ≤ i → i < 1 → U i = 0)
    (hv : ∀ i : ℤ, 0 ≤ i → i < (b : ℤ)-1 → V i = 0)
    {i j : ℤ} (hj : 1 ≤ j) (l : 2-(a : ℤ) ≤ i) (h : i+j ≤ (b : ℤ)-2) :
    F U V j i = 0 := by
  unfold F
  rcases lt_or_ge i 0 with e | e
  · rw [hu i l (by omega),hu (i+1) (by omega) (by omega),zero_mul,zero_mul,sub_zero]
  rw [hv (i+j) (by omega) (by omega),hv (i+j-1) (by omega) (by omega),
    mul_zero,mul_zero,sub_zero]

lemma exp_H {d : ℕ} {c : Fin d → K} (nz : ∀ r, c r ≠ 0)
    (hf : ExpSeq c (F U V 2)) : ExpSeq c (H U V) := by
  obtain ⟨w,hw⟩ := hf
  refine ⟨fun r => w r * c r ^ (-1 : ℤ), fun i => ?_⟩
  rw [H,hw]
  apply sum_congr rfl
  intro r _
  rw [show i-1 = -1+i by omega,zpow_add₀ (nz r),mul_assoc]

lemma first_active (h : U 0 = 0) (sum : (∑ i ∈ range n, U i * V i) ≠ 0)
    (cross : ∀ i, F U V 1 i = 0) : ∃ i, H U V i ≠ 0 := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero sum
  have ex : ∃ k : ℕ, U k * V k ≠ 0 := ⟨m,hm⟩
  classical
  let k := Nat.find ex
  have act : U k * V k ≠ 0 := Nat.find_spec ex
  have pos : 0 < k := by
    by_contra! e
    simp [show k = 0 by omega,h] at act
  have prev : U (k-1 : ℤ) * V (k-1 : ℤ) = 0 := by
    simpa only [Nat.cast_sub pos,Nat.cast_one,not_ne_iff] using Nat.find_min ex (show k-1 < Nat.find ex by change k-1 < k; omega)
  have eq := cross (k-1)
  simp [F] at eq
  have z : U (k-1 : ℤ) = 0 := by
    rcases mul_eq_zero.mp prev with p|p
    · exact p
    by_contra ne
    simp [p,ne,(mul_ne_zero_iff.mp act).2] at eq
  exact ⟨k,by simp [H,F,z,show (k : ℤ)-1+2-1 = k by omega]; exact mul_ne_zero_iff.mp act⟩

/-- Conditions used in the recurrence part of Wang's argument. -/
structure BlockData (n : ℕ) (U V : ℤ → K) : Prop where
  uper : Function.Periodic U (n : ℤ)
  vper : Function.Periodic V (n : ℤ)
  gap : U 0 = 0 ∧ V 0 = 0 ∧ V 1 = 0
  before : U (-1) = 0
  cross : ∀ i, F U V 1 i = 0
  moment : ∃ b : K, b ≠ 0 ∧ ∀ j : ℤ, (∑ i ∈ range n, U i * V (i+j)) = b
  shifts : ∀ k : ℕ, ∃ w : ℕ → K, ∀ i, F U V (k+1) i =
    ∑ t ∈ range k, w t * H U V (i + t + 1)

lemma build_blocks {a b d : ℕ} {c : Fin d → K} (inj : Function.Injective c)
    (nz : ∀ r, c r ≠ 0) (size : d + 4 ≤ a + b) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hu : ∀ i : ℤ, 2-(a : ℤ) ≤ i → i < 1 → U i = 0)
    (hv : ∀ i : ℤ, 0 ≤ i → i < (b : ℤ)-1 → V i = 0)
    (pu : Function.Periodic U (n : ℤ)) (pv : Function.Periodic V (n : ℤ))
    (mom : ∃ r : K, r ≠ 0 ∧ ∀ j : ℤ, (∑ i ∈ range n, U i * V (i+j)) = r)
    (sp : ∀ j, ExpSeq c (F U V j)) : BlockData n U V := by
  let s : ℤ := 2-(a : ℤ)
  have cross : ∀ i, F U V 1 i = 0 :=
    vanish inj nz (sp 1) s (fun i l h => zeros hu hv (by omega) l (by unfold s at h; omega))
  have u := hu 0 (by omega) (by omega)
  refine ⟨pu,pv,⟨u,hv _ le_rfl (by omega),hv _ (by omega) (by omega)⟩,hu _ (by omega) (by omega),cross,mom,?_⟩
  obtain ⟨r,ne,h⟩ := mom
  have nzsum : (∑ i ∈ range n, U i * V i) ≠ 0 := by simpa using (h 0).trans_ne ne
  intro k
  apply span_shifts inj nz (exp_H nz (sp 2)) (first_active u nzsum cross) s _ k (sp _)
  · intro i l h
    unfold s at *
    exact zeros hu hv (by omega) l (by omega)
  · intro i l h
    unfold s at *
    exact zeros hu hv (by omega) (by omega) (by omega)

variable [NeZero n]
local notation "G" => ZMod n

omit [NeZero n] in
lemma sizes {A B : Finset G} {a : G} (u : UniqueAt A B a)
    (bad : (wedge A B).card + 4 ≤ A.card+B.card) :
    3 ≤ A.card ∧ 3 ≤ B.card := by
  let D := (A+B) \ wedge A B
  have ss : wedge A B ⊆ A+B := by
    intro x hx
    obtain ⟨p,hp,q,hq,_,e⟩ := mem_wedge.mp hx
    exact mem_add.mpr ⟨_,hp,_,hq,e⟩
  have e : D.card = (A+B).card - (wedge A B).card := card_sdiff_of_subset ss
  have inc : D ⊆ (A ∩ B).image dbl := by
    intro z hz
    obtain ⟨h,miss⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    by_cases ne : x=y
    · subst y; exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩,rfl⟩
    exact (miss (mem_wedge.mpr ⟨_,hx,_,hy,ne,rfl⟩)).elim
  have b := ordinary A B a u
  have bound : 3 ≤ (A ∩ B).card :=
    le_trans (show 3 ≤ D.card by omega) ((card_le_card inc).trans card_image_le)
  exact ⟨bound.trans (card_le_card inter_subset_left),bound.trans (card_le_card inter_subset_right)⟩

lemma reduction [CharZero K] (χ : Character n K)
    {A B : Finset G} {a : G} (u : UniqueAt A B a)
    (bad : (wedge A B).card + 4 ≤ A.card+B.card) :
    ∃ c w v : G → K, Function.Injective c ∧ (∀ x, c x ≠ 0) ∧ (∀ x, c x ^ n = 1) ∧
      (∀ x y z, c x*c y = c z*c z → x+y = dbl z) ∧
      (∀ x ∈ A, w x ≠ 0) ∧ (∀ x ∈ B, v x ≠ 0) ∧ BlockData n (wave A c w) (wave B c v) := by
  obtain ⟨ha,hb⟩ := sizes u bad
  let c (x : G) := χ.f (x-a)
  let g (z : G) := χ.f (z-dbl a)
  have inj : Function.Injective c := fun _ _ h => sub_left_inj.mp (χ.inj h)
  have nz : ∀ x, c x ≠ 0 := fun _ => χ.nz _
  have root : ∀ x, c x ^ n = 1 := fun _ => χ.root _
  have hg (x y) : g (x+y) = c x * c y := by
    unfold g c dbl
    rw [← χ.add]; congr 1; abel
  have sep (x y) (h : c x*c y = 1) : x+y = dbl a := by
    rw [← hg] at h
    exact sub_eq_zero.mp (χ.inj (h.trans χ.zero.symm))
  have one : c a = 1 := by simp [c,χ.zero]
  obtain ⟨w,wn,wz⟩ := weights A c inj nz (2-A.card)
  obtain ⟨v,vn,vz⟩ := weights B c inj nz 0
  let C := wedge A B
  have freq : Function.Injective (freqs C g) := by
    intro i j e
    exact C.equivFin.symm.injective (Subtype.ext (sub_left_inj.mp (χ.inj e)))
  have sep' (x y z) (h : c x*c y = c z*c z) : x+y = dbl z := by
    rw [← hg,← hg] at h
    exact sub_left_inj.mp (χ.inj h)
  refine ⟨c,w,v,inj,nz,root,sep',wn,vn,build_blocks freq (fun _ => χ.nz _) bad ha hb
    (fun i l h => wz i l (by omega)) (fun i l h => vz i l (by omega))
    (periodic_wave A w nz root) (periodic_wave B v nz root)
    ⟨_,mul_ne_zero (mul_ne_zero (wn a u.1) (vn a u.2.1)) (Nat.cast_ne_zero.mpr (NeZero.ne n)),
      moment w v u nz root one sep⟩ (spectrum w v nz g hg)⟩
end
end Bajnok.Wang
#print axioms Bajnok.Wang.reduction
