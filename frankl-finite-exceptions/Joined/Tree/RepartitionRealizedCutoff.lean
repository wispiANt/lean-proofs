module

public import Joined.Tree.RepartitionAncestorSeeds
public import Joined.Tree.RepartitionBinaryConservation

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A full finite random experiment uses an independent private
completion at every stage and row. -/
noncomputable def binaryRepartitionCutoff {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g)
    (t : ℕ) (ht : t ≤ d) (p : OrderPair m N)
    (z : Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g) (x : Fin d → Bool) : ℤ :=
  repartitionReadCutoff A (binaryRepartitionRun B s t) p x (z (⟨t,by omega⟩,x))

/-- A pair move uses four distinct private seed addresses. -/
def binaryPairSeedAddresses {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    Bool × Bool ↪ Fin (d+1) × (Fin d → Bool) where
  toFun t := (⟨j.val+(if t.1 then 1 else 0),by have := j.isLt; split <;> omega⟩,
    if t.2 then repartitionPartner j x else x)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun x : Fin (d+1) × (Fin d → Bool) => x.1.val) h
    have h₂ := congrArg Prod.snd h
    have hne := (repartition_partner_involution j).2.1 x
    refine Prod.ext ?_ ?_
    · cases ha : a.1 <;> cases hb : b.1 <;> simp [ha,hb] at h₁ ⊢
    · change (if a.2 then repartitionPartner j x else x) =
          (if b.2 then repartitionPartner j x else x) at h₂
      cases ha : a.2 <;> cases hb : b.2
      · rfl
      · simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at h₂
        exact (hne h₂.symm).elim
      · simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at h₂
        exact (hne h₂).elim
      · rfl

/-- Uniform seed arrays give exactly the four independent private
cutoff laws surrounding any binary pair move. -/
theorem binary_repartition_four_cutoff_laws {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B C : BinaryRepartitionState m N A.K A.g d) (j : Fin d) (x : Fin d → Bool) (p : OrderPair m N)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) (F : ℤ → ℤ → ℤ → ℤ → ℝ) :
    let e := binaryPairSeedAddresses j x
    let y := repartitionPartner j x
    let P (B : BinaryRepartitionState m N A.K A.g d) (x : Fin d → Bool) :=
      privateTrialOrders A.K A.g false (p.1 • B.inside x) (p.2 • B.outside x)
    (𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
      F (repartitionReadCutoff A B p x (z (e (false,false))))
        (repartitionReadCutoff A B p y (z (e (false,true))))
        (repartitionReadCutoff A C p x (z (e (true,false))))
        (repartitionReadCutoff A C p y (z (e (true,true))))) =
      𝔼 a ∈ P B x, 𝔼 b ∈ P B y, 𝔼 c ∈ P C x, 𝔼 d ∈ P C y,
        F (A.clippedCutoff 1 a) (A.clippedCutoff 1 b) (A.clippedCutoff 1 c) (A.clippedCutoff 1 d) := by
  intro e y P
  haveI : Nonempty (RepartitionPrivateSeed m N A.K A.g) :=
    let ⟨p,hp⟩ := private_trial_fixers_nonempty m N A.K A.g false
    ⟨⟨p,hp⟩⟩
  let G (a b c d : RepartitionPrivateSeed m N A.K A.g) :=
    F (repartitionReadCutoff A B p x a) (repartitionReadCutoff A B p y b)
      (repartitionReadCutoff A C p x c) (repartitionReadCutoff A C p y d)
  rw [repartition_four_private_seeds e G]
  let T := A.clippedCutoff 1
  let read (B : BinaryRepartitionState m N A.K A.g d) (x : Fin d → Bool) :=
    repartitionReadCutoff A B p x
  change (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, F (read B x a) (read B y b) (read C x c) (read C y d)) = _
  have h (B : BinaryRepartitionState m N A.K A.g d) (x : Fin d → Bool) (f : ℤ → ℝ) :
      (𝔼 s, f (read B x s)) = 𝔼 q ∈ P B x, f (T q) := repartition_read_cutoff_law A B p x hI hO f
  calc
    _ = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d ∈ P C y, F (read B x a) (read B y b) (read C x c) (T d) :=
      expect_congr rfl fun a _ => expect_congr rfl fun b _ => expect_congr rfl fun c _ =>
        h C y (F (read B x a) (read B y b) (read C x c))
    _ = 𝔼 a, 𝔼 b, 𝔼 c ∈ P C x, 𝔼 d ∈ P C y, F (read B x a) (read B y b) (T c) (T d) :=
      expect_congr rfl fun a _ => expect_congr rfl fun b _ =>
        h C x (fun c => 𝔼 d ∈ P C y, F (read B x a) (read B y b) c (T d))
    _ = 𝔼 a, 𝔼 b ∈ P B y, 𝔼 c ∈ P C x, 𝔼 d ∈ P C y, F (read B x a) (T b) (T c) (T d) :=
      expect_congr rfl fun a _ => h B y
        (fun b => 𝔼 c ∈ P C x, 𝔼 d ∈ P C y, F (read B x a) b (T c) (T d))
    _ = _ := h B x (fun a => 𝔼 b ∈ P B y, 𝔼 c ∈ P C x, 𝔼 d ∈ P C y, F a (T b) (T c) (T d))

set_option maxHeartbeats 900000 in
/-- For the zero-coordinate representative, the realized
before-and-after cutoffs have the stated pair mismatch kernel. -/
theorem binary_repartition_actual_pair_mismatch {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g)
    (j : Fin d) (x : Fin d → Bool) (hx : x j = false) (p : OrderPair m N)
    (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    let y := repartitionPartner j x
    (𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
      cutoffMismatch
        (binaryRepartitionCutoff A B s j.val j.isLt.le p z x+
          binaryRepartitionCutoff A B s j.val j.isLt.le p z y)
        (binaryRepartitionCutoff A B s (j.val+1) (by omega) p z x+
          binaryRepartitionCutoff A B s (j.val+1) (by omega) p z y)) =
      binaryRepartitionPairMismatch A (binaryRepartitionRun B s j.val) j x (s j x) p := by
  intro y
  let D := binaryRepartitionRun B s j.val
  let E := binaryRepartitionRun B s (j.val+1)
  have he : E = binaryRepartitionStep D j (s j) := by
    rw [show E = binaryRepartitionRun B s (j.val+1) from rfl,binary_repartition_run_step _ _ _ j.isLt]
  let G (a b c d : ℤ) := cutoffMismatch (a+b) (c+d)
  have hf := binary_repartition_four_cutoff_laws A D E j x p hI hO G
  have hf' : (𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
      cutoffMismatch
        (binaryRepartitionCutoff A B s j.val j.isLt.le p z x+
          binaryRepartitionCutoff A B s j.val j.isLt.le p z y)
        (binaryRepartitionCutoff A B s (j.val+1) (by omega) p z x+
          binaryRepartitionCutoff A B s (j.val+1) (by omega) p z y)) =
      𝔼 a ∈ privateTrialOrders A.K A.g false (p.1 • D.inside x) (p.2 • D.outside x),
      𝔼 b ∈ privateTrialOrders A.K A.g false (p.1 • D.inside y) (p.2 • D.outside y),
      𝔼 c ∈ privateTrialOrders A.K A.g false (p.1 • E.inside x) (p.2 • E.outside x),
      𝔼 d' ∈ privateTrialOrders A.K A.g false (p.1 • E.inside y) (p.2 • E.outside y),
        cutoffMismatch (A.clippedCutoff 1 a+A.clippedCutoff 1 b) (A.clippedCutoff 1 c+A.clippedCutoff 1 d') := by
    exact hf
  have haddr : repartitionPairAddress j x = x := by simp [repartitionPairAddress,hx]
  have hy : y j = true := by simp [y,repartitionPartner,hx]
  have haddr' : repartitionPairAddress j y = x := (repartition_pair_address_spec j x).2.trans haddr
  let I := D.inside x ∪ D.inside y
  let O := D.outside x ∪ D.outside y
  let L := repartitionHalfRead I (repartition_stage_union_card j D.inside D.insideSize D.insideDisjoint x) (s j x).1
  let R := repartitionHalfRead O (repartition_stage_union_card j D.outside D.outsideSize D.outsideDisjoint x) (s j x).2
  have hi₁ : E.inside x = L := by
    rw [he]
    simp only [binaryRepartitionStep,repartitionStageRows,hx,Bool.false_eq_true,ite_false,haddr,L,y,I]
  have ho₁ : E.outside x = R := by
    rw [he]
    simp only [binaryRepartitionStep,repartitionStageRows,hx,Bool.false_eq_true,ite_false,haddr,R,y,O]
  have hi₂ : E.inside y = I \ L := by
    rw [he]
    simp only [binaryRepartitionStep,repartitionStageRows,hy,ite_true,haddr',L,I,y]
  have ho₂ : E.outside y = O \ R := by
    rw [he]
    simp only [binaryRepartitionStep,repartitionStageRows,hy,ite_true,haddr',R,O,y]
  have hperm {m : ℕ} (p : Equiv.Perm (Fin m)) (S T : Row m) :
      p • (S \ T) = (p • S) \ (p • T) := by
    simp only [← image_smul]
    exact image_sdiff S T p.injective
  have hdi : Disjoint (D.inside x) (D.inside y) := D.insideDisjoint
    (Ne.symm ((repartition_partner_involution j).2.1 x))
  have hdo : Disjoint (D.outside x) (D.outside y) := D.outsideDisjoint
    (Ne.symm ((repartition_partner_involution j).2.1 x))
  have hIY : p.1 • I \ p.1 • D.inside x = p.1 • D.inside y := by
    rw [← hperm]
    exact congrArg (p.1 • ·) (union_sdiff_cancel_left hdi)
  have hOY : p.2 • O \ p.2 • D.outside x = p.2 • D.outside y := by
    rw [← hperm]
    exact congrArg (p.2 • ·) (union_sdiff_cancel_left hdo)
  rw [hf',hi₁,ho₁,hi₂,ho₂,hperm,hperm]
  simp only [binaryRepartitionPairMismatch,privateCutoffAtSplit,
    ← show I = D.inside x ∪ D.inside (repartitionPartner j x) from rfl,
    ← show O = D.outside x ∪ D.outside (repartitionPartner j x) from rfl,
    hIY,hOY,L,R,y,D]


set_option maxHeartbeats 850000 in
/-- Averaging the actual pair mismatch over the two independent
seed tables gives the very same common-union disagreement rate at
every stage and for every pair. -/
theorem binary_repartition_actual_pair_cost {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (j : Fin d) (x : Fin d → Bool)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    let y := repartitionPartner j x
    (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g),
      𝔼 p : OrderPair m N,
      𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
        cutoffMismatch
          (binaryRepartitionCutoff A B s j.val j.isLt.le p z x+
            binaryRepartitionCutoff A B s j.val j.isLt.le p z y)
          (binaryRepartitionCutoff A B s (j.val+1) (by omega) p z x+
            binaryRepartitionCutoff A B s (j.val+1) (by omega) p z y)) =
      privateDisagreementProbability A := by
  intro y
  have hbase (x : Fin d → Bool) (hx : x j = false) :
      (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g),
        𝔼 p : OrderPair m N,
        𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
          cutoffMismatch
            (binaryRepartitionCutoff A B s j.val j.isLt.le p z x+
              binaryRepartitionCutoff A B s j.val j.isLt.le p z (repartitionPartner j x))
            (binaryRepartitionCutoff A B s (j.val+1) (by omega) p z x+
              binaryRepartitionCutoff A B s (j.val+1) (by omega) p z (repartitionPartner j x))) =
        privateDisagreementProbability A := by
    refine (expect_congr rfl fun s _ => expect_congr rfl fun p _ =>
      binary_repartition_actual_pair_mismatch A B s j x hx p (by omega) (by omega)).trans ?_
    exact binary_repartition_history_pair_cost A B j x hI hO hclip
  cases hx : x j
  · exact hbase x hx
  · have hy : y j = false := by simp [y,repartitionPartner,hx]
    have h := hbase y hy
    rw [(repartition_partner_involution j).1 x] at h
    exact (expect_congr rfl fun s _ => expect_congr rfl fun p _ => expect_congr rfl fun z _ => by
      rw [add_comm (binaryRepartitionCutoff A B s j.val j.isLt.le p z x),
        add_comm (binaryRepartitionCutoff A B s (j.val+1) (by omega) p z x)]).trans h

set_option maxHeartbeats 850000 in
/-- Total cutoff is conserved through the actual binary
repartition with probability tending to one whenever the actual
private pair disagreement tends to zero. The finite bound
contains one factor for the fixed number of stages and rows. -/
theorem binary_repartition_actual_conservation {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (hI : 2*A.K+4*A.M ≤ m) (hO : 2*A.g+4*A.M ≤ N) (hclip : A.L ≤ A.M) :
    (𝔼 s : (Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g),
      𝔼 p : OrderPair m N,
      𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
        cutoffMismatch (∑ x, binaryRepartitionCutoff A B s 0 (by omega) p z x)
          (∑ x, binaryRepartitionCutoff A B s d le_rfl p z x)) ≤
      ((d : ℝ)*2^d)*privateDisagreementProbability A := by
  let S := Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g
  let P := OrderPair m N
  let Z := Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g
  let Ω := S × P × Z
  let w (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹
  let T (i : ℕ) (o : Ω) (x : Fin d → Bool) :=
    if h : i ≤ d then binaryRepartitionCutoff A B o.1 i h o.2.1 o.2.2 x else 0
  have hw (o : Ω) (_ : o ∈ univ) : 0 ≤ w o := by dsimp only [w]; positivity
  have hT (i : ℕ) (hi : i ≤ d) (o : Ω) (x : Fin d → Bool) :
      T i o x = binaryRepartitionCutoff A B o.1 i hi o.2.1 o.2.2 x := dif_pos hi
  have hmean (F : Ω → ℝ) : (∑ o, w o*F o) = 𝔼 s : S, 𝔼 p : P, 𝔼 z : Z, F (s,p,z) := by
    calc
      _ = 𝔼 o : Ω, F o := by rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
      _ = _ := by
        rw [← univ_product_univ,expect_product]
        exact expect_congr rfl fun s _ => by rw [← univ_product_univ,expect_product]
  have hpair (j : Fin d) (x : Fin d → Bool) :
      (∑ o, w o*cutoffMismatch (T j.val o x+T j.val o (repartitionPartner j x))
        (T (j.val+1) o x+T (j.val+1) o (repartitionPartner j x))) ≤ privateDisagreementProbability A := by
    rw [hmean]
    simp only [hT j.val j.isLt.le,hT (j.val+1) (by omega)]
    exact (binary_repartition_actual_pair_cost A B j x hI hO hclip).le
  have h := repartition_binary_conservation_bound univ w hw T (privateDisagreementProbability A) hpair
  rw [hmean] at h
  simpa only [hT 0 (Nat.zero_le d),hT d le_rfl] using h


end WindowTree
