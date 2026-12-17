module
public import ZeroSum.Sums
public section
open Finset Combinatorics
namespace ZeroSum
variable {k : ℕ}

theorem splitPair {α : Type} [AddCommMonoid α] (i j : Fin k) (h : j ≠ i)
    (g : Fin k → α) :
    ∑ l, g l = g i + g j + ∑ l ∈ (univ.erase i).erase j, g l := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨h, mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem forward (hk : 3 ≤ k) : homogRegularFamily k 2 ⊆ homogZeroSumRegularFamily k := by
  classical
  let : NeZero k := ⟨by omega⟩
  intro c hc
  obtain ⟨hnz,hfin⟩ := mem_homogRegularFamily_iff.mp hc
  obtain ⟨m,hm₀⟩ := radoNumber_ne_top_iff.mp hfin
  obtain ⟨hm,hsol⟩ := hasMonoSolAt_iff.mp hm₀
  obtain ⟨y,hy,_⟩ := hsol (fun _ => 0)
  simp only [mem_linearEqSolSet_iff,coe_toPNatVec_apply] at hy
  have hy' (l) : 0 < ((y l).val : ℤ) := by exact_mod_cast (y l).property.1
  have pos : ∃ i, 0 < c i := by
    by_contra! h
    exact (sum_neg (s := univ) (f := fun l => c l * ((y l).val : ℤ))
      (fun l _ => mul_neg_of_neg_of_pos (lt_of_le_of_ne (h l) (hnz l)) (hy' l))
      univ_nonempty).ne hy
  have neg : ∃ j, c j < 0 := by
    by_contra! h
    exact (sum_pos (s := univ) (f := fun l => c l * ((y l).val : ℤ))
      (fun l _ => mul_pos (lt_of_le_of_ne (h l) (hnz l).symm) (hy' l))
      univ_nonempty).ne' hy
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,hj⟩ := neg
  have hne : j ≠ i := by rintro rfl; omega
  let p := (c i).toNat
  let r := (-c j).toNat
  have hip : c i = p := by unfold p; omega
  have hjr : c j = -(r : ℤ) := by unfold r; omega
  have hp : 1 ≤ p := by omega
  have hr : 1 ≤ r := by omega
  let T := m+p+r
  have hpT : p ≤ T := by unfold T; omega
  have hrT : r ≤ T := by unfold T; omega
  let L := 1 + ∑ l, (c l).natAbs * T
  obtain ⟨N,hN,H⟩ := profile k T (p*r) L (Nat.mul_pos hp hr) (Nat.le_add_right ..)
  refine mem_homogZeroSumRegularFamily_iff.mpr ⟨hnz, zeroSumRadoNumber_ne_top_iff.mpr ⟨T*N,hasZeroSumSolAt_iff.mpr ⟨Nat.mul_pos (hp.trans hpT) hN,?_⟩⟩⟩
  intro col
  let χ : ℕ → Fin k := fun n => if h : 1 ≤ n ∧ n ≤ T*N then col ⟨n,h⟩ else 0
  obtain ⟨a,d,ha,hd,hdN,haN,hχ⟩ := H χ
  let g := fun n => ((χ n).val : ZMod k)
  let f := fun z => g (z * (p*r*d))
  suffices ∃ x : Fin k → ℕ, (∀ l, 1 ≤ x l ∧ x l ≤ T*N) ∧
      (∑ l, c l * (x l : ℤ)) = 0 ∧ (∑ l, g (x l)) = 0 by
    obtain ⟨x,hx,he,hz⟩ := this
    refine ⟨fun l => ⟨x l,hx l⟩,?_,isZeroSumTuple_iff_sum_zmod_eq_zero.mpr ?_⟩
    · simpa only [mem_linearEqSolSet_iff,coe_toPNatVec_apply] using he
    · refine Eq.trans (sum_congr rfl ?_) hz
      intro l _
      simp only [g,χ,dite_eq_left (hx l)]
  let A := (Icc 1 T).image f
  by_cases h : 3 ≤ A.card
  case neg =>
    obtain ⟨e⟩ : Nonempty (A ↪ Fin 2) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; omega)
    let b : {n : ℕ // 1 ≤ n ∧ n ≤ m} → A := fun n =>
      ⟨f n,mem_image_of_mem _ (mem_Icc.mpr ⟨n.property.1,n.property.2.trans
        (by unfold T; omega)⟩)⟩
    obtain ⟨z,he,hmono⟩ := hsol (fun n => e (b n))
    obtain ⟨v,hv⟩ := isMonoTuple_iff.mp hmono
    refine ⟨fun l => (z l).val * (p*r*d),fun l =>
      ⟨Nat.mul_pos (z l).property.1 (Nat.mul_pos (Nat.mul_pos hp hr) hd),
       Nat.mul_le_mul ((z l).property.2.trans (by unfold T; omega)) hdN⟩,?_,?_⟩
    · simp only [mem_linearEqSolSet_iff,coe_toPNatVec_apply] at he
      simp only [Nat.cast_mul,← mul_assoc,← sum_mul,he,zero_mul]
    · have hh (l) : f (z l) = f (z i) :=
        congrArg Subtype.val (e.injective ((hv l).trans (hv i).symm))
      change ∑ l, f (z l) = 0
      simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  let s := (univ.erase i).erase j
  have hs : s.card = k - 2 := by
    unfold s
    rw [card_erase_of_mem (by simp [hne]),card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨t,ht,hz⟩ := fill hk f h s hs p r (mem_Icc.mpr ⟨hp,hpT⟩) (mem_Icc.mpr ⟨hr,hrT⟩)
  let C := ∑ l ∈ s, c l * (t l : ℤ)
  have hC : C.natAbs ≤ L := by
    refine (Int.natAbs_sum_le s _).trans ?_
    calc
      _ ≤ ∑ l ∈ s, (c l).natAbs * T := by
        apply sum_le_sum
        intro l hl
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (mem_Icc.mp (ht l hl)).2
      _ ≤ ∑ l, (c l).natAbs * T := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ L := Nat.le_add_left _ _
  let u := (-C).toNat
  let v := C.toNat
  have hu : u ≤ L := by unfold u; omega
  have hv : v ≤ L := by unfold v; omega
  let x := fun l => if l = i then r*(p*r*a + u*d) else
    if l = j then p*(p*r*a + v*d) else t l * (p*r*d)
  have xi : x i = r*(p*r*a + u*d) := by simp [x]
  have xj : x j = p*(p*r*a + v*d) := by simp [x,hne]
  have xs (l) (hl : l ∈ s) : x l = t l * (p*r*d) := by
    simp only [s,mem_erase] at hl
    simp [x,hl.1,hl.2.1]
  have bounds (w) (hw : w ≤ L) : 1 ≤ p*r*a + w*d ∧ p*r*a + w*d ≤ N := by
    have := Nat.mul_le_mul_right d hw
    have := Nat.mul_pos (Nat.mul_pos hp hr) ha
    omega
  refine ⟨x, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = i
    · rw [hl,xi]
      exact ⟨Nat.mul_pos hr (bounds u hu).1, Nat.mul_le_mul hrT (bounds u hu).2⟩
    by_cases hl' : l = j
    · rw [hl',xj]
      exact ⟨Nat.mul_pos hp (bounds v hv).1, Nat.mul_le_mul hpT (bounds v hv).2⟩
    have hls : l ∈ s := by simp [s,hl,hl']
    rw [xs l hls]
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (ht l hls)
    exact ⟨Nat.mul_pos h₁ (Nat.mul_pos (Nat.mul_pos hp hr) hd), Nat.mul_le_mul h₂ hdN⟩
  · rw [splitPair i j hne,xi,xj,hip,hjr]
    have he : ∑ l ∈ s, c l * (x l : ℤ) = C * ((p*r*d : ℕ) : ℤ) := by
      unfold C
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      rw [xs l hl, Nat.cast_mul, ← mul_assoc]
    rw [he, show C = (v : ℤ) - (u : ℤ) from (Int.toNat_sub_toNat_neg C).symm]
    push_cast
    ring
  · have hg (z) (hz : z ≤ T) (w) (hw : w ≤ L) : g (z*(p*r*a+w*d)) = f z := by
      unfold f g
      rw [hχ z hz w hw]
    rw [splitPair i j hne,xi,xj,hg r hrT u hu,hg p hpT v hv]
    refine Eq.trans ?_ hz
    apply congrArg (f r + f p + ·)
    exact sum_congr rfl (fun l hl => congrArg g (xs l hl))

end ZeroSum
