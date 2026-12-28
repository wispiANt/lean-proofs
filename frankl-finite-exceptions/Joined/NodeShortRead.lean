module

public import Joined.ModifiedRows
public import Joined.NodeMissingDensity
public import Joined.Short.RecoveryClip
public import Joined.TrialReadCutoff

@[expose] public section

open Finset Window WindowRanks WindowTree WindowShort
open scoped BigOperators
namespace Window.Pairs
noncomputable section

variable {a : Parameters} {b : Split a}

theorem short_residual (q : PrecisionScore a.n) (X : Row a.n) :
    nodeResidual (initialSegment a.n b.m) q.coeff b.K 1 q.intercept X = q.residual b X := by
  simp only [nodeResidual, PrecisionScore.residual, Split.offset, score, prefixCount]
  push_cast
  ring

def shortPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

theorem short_prefix {n : ℕ} (p : Equiv.Perm (Fin n)) (j k : ℤ) :
    (trialSegment (Fin n) true j k).map p.toEmbedding =
      orderedPrefix (p * (shortPerm n).symm) k.toNat := by
  ext x
  simp only [trialSegment, ite_true, trialFront, trialPrefix, orderedPrefix, mem_filter,
    mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  simp only [Equiv.Perm.mul_def,
    Equiv.symm_trans_apply, Equiv.symm_symm]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hy
  · intro hx
    exact ⟨p.symm x,hx,Equiv.apply_symm_apply p x⟩

def shortOrder (b : Split a) : ChainOrders b ≃ ChainOrders b :=
  Equiv.mulRight ((shortPerm b.m).symm,(shortPerm b.N).symm)

theorem short_row (hm : b.m ≤ a.n) (A : Row b.m) (B : Row b.N)
    (ha : A.card = b.K) (hb : B.card = b.g) (p : ChainOrders b) (i : ℤ) :
    embedParts (insideLabel hm) (outsideLabel hm) (trialRead A B true b.m b.N p i) =
      (chainOfOrders (shortOrder b p)).row i := by
  rw [chain_row_prefix hm]
  simp only [embedParts,trialRead,ha,hb,short_prefix]
  rfl

theorem short_cutoff (hm : b.m ≤ a.n) (q : PrecisionScore a.n) (D : Family a.n)
    (Q : ℕ) (δ : ℝ) (A : Row b.m) (B : Row b.N)
    (ha : A.card = b.K) (hb : B.card = b.g) (Z : ChainOrders b → ℤ)
    (hz : ∀ p, Z p ∈ Icc (-(clipM b Q:ℤ)) (clipL b) ∧
      ∀ i ∈ Ioc (-(clipM b Q:ℤ)) (clipL b), i ≤ Z p ↔
        embedParts (insideLabel hm) (outsideLabel hm) (trialRead A B true b.m b.N p i) ∈
          modifiedRows (initialSegment a.n b.m) q.coeff b.K q.intercept δ (δ/(100*Q)) b.P D)
    (p : ChainOrders b) :
    Z p = recoveryCutoff b q D Q δ (shortOrder b p) := by
  classical
  let lo := -(clipM b Q:ℤ)
  let hi := (clipL b:ℤ)
  let pass := fun i => modifiedPass b q D (δ*b.P) (δ/((100*Q:ℕ):ℝ)*b.P)
    (clipM b Q) (clipL b) i ((chainOfOrders (shortOrder b p)).row i)
  have htest (i : ℤ) (hi' : i ∈ Ioc lo hi) : i ≤ Z p ↔ pass i := by
    rw [(hz p).2 i hi',short_row hm A B ha hb]
    obtain ⟨hil,hih⟩ := mem_Ioc.mp hi'
    simp only [modifiedRows,mem_filter,mem_univ,true_and,short_residual,pass,modifiedPass]
    simp only [lo,hi] at hil hih
    simp [not_le.mpr hil,hih,neg_mul]
  let S := insert lo ((Ioc lo hi).filter pass)
  have hne : S.Nonempty := ⟨lo,mem_insert_self _ _⟩
  have hzp : lo ≤ Z p ∧ Z p ≤ hi := mem_Icc.mp (hz p).1
  change Z p = S.max' hne
  apply le_antisymm
  · apply le_max'
    rcases hzp.1.eq_or_lt with h|h
    · rw [← h];exact mem_insert_self _ _
    · have hm' := mem_Ioc.mpr ⟨h,hzp.2⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hm',(htest _ hm').mp le_rfl⟩)
  · apply max'_le
    intro i hi'
    rcases mem_insert.mp hi' with rfl|hi'
    · exact hzp.1
    · exact (htest i (mem_filter.mp hi').1).mpr (mem_filter.mp hi').2

theorem short_moment (hm : b.m ≤ a.n) (q : PrecisionScore a.n) (D : Family a.n)
    (Q : ℕ) (δ : ℝ) (A : Row b.m) (B : Row b.N)
    (ha : A.card = b.K) (hb : B.card = b.g) (Z : ChainOrders b → ℤ)
    (hz : ∀ p, Z p ∈ Icc (-(clipM b Q:ℤ)) (clipL b) ∧
      ∀ i ∈ Ioc (-(clipM b Q:ℤ)) (clipL b), i ≤ Z p ↔
        embedParts (insideLabel hm) (outsideLabel hm) (trialRead A B true b.m b.N p i) ∈
          modifiedRows (initialSegment a.n b.m) q.coeff b.K q.intercept δ (δ/(100*Q)) b.P D)
    (k : ℕ) :
    (𝔼 p, ((Z p).natAbs:ℝ)^k) = expectation (univ : Finset (ChainOrders b))
      (fun o => |(recoveryCutoff b q D Q δ o : ℝ)|^k) := by
  rw [expect_eq_sum_div_card,expectation]
  congr 1
  apply Fintype.sum_equiv (shortOrder b)
  intro p
  rw [short_cutoff hm q D Q δ A B ha hb Z hz p]
  simp

open Classical in
theorem short_density (hm : b.m ≤ a.n) (q : PrecisionScore a.n) (D : Family a.n)
    (lo hi : ℝ) (k l : ℕ) (hd : k+l = a.d) :
    density (productSlice b.m b.N k l) (· ∈ nodeStrip (insideLabel hm) (outsideLabel hm)
      (initialSegment a.n b.m) q.coeff b.K k l q.intercept lo hi D) =
    density (b.rank ((k:ℤ)-b.K)) (fun X => X ∉ D ∧ lo ≤ q.residual b X ∧ q.residual b X ≤ hi) := by
  let p (X : Row a.n) := X ∉ D ∧ lo ≤ q.residual b X ∧ q.residual b X ≤ hi
  let S := productSlice b.m b.N k l
  let R := b.rank ((k:ℤ)-b.K)
  let e := embedParts (insideLabel hm) (outsideLabel hm)
  have hsum (f : Row a.n → ℕ) : ∑ X ∈ R, f X = ∑ Y ∈ S, f (e Y) := by
    unfold S productSlice
    rw [rank_sum_parts hm k l hd,Finset.sum_product]
    rfl
  have hcard : R.card = S.card := by simpa using hsum (fun _ => 1)
  have hf : (R.filter p).card = (S.filter (fun X => p (e X))).card := by
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      hsum (fun X => if p X then 1 else 0)
  unfold density
  rw [hcard,hf]
  congr 3
  ext X
  simp only [nodeStrip,mem_filter,p,e,S,short_residual,and_self_left]

end
end Window.Pairs
