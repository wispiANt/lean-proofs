module

public import Recht.Gram
public import Recht.Verify

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht.Four
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable (X : Letter → Mat d K)

def slack := -(∑ i, X i)
def W (i : Letter) (a : Ix) := word X (basis i a)
def Q (M : Table) (i : Letter) (Y : Mat d K) :=
  quad (fun a b => (entry M a b : ℝ)) (W X i) Y

lemma identity (h : ∀ i, (X i)ᴴ = X i) {D e : Int} {G H : Table}
    (v : blank (collect (diff D e G H)) = true) :
    (∑ i, Q X G i (1 + X i)) + Q X H 0 (slack X) =
      (D : ℝ) • ((24:ℝ) • (1 : Mat d K) - (e:ℝ) • F₄ (fun i => 1 + X i)) := by
  have h0 := checked X _ v
  have h1 : ev X [([], -24*D)] = ((-24:ℝ)*D) • (1 : Mat d K) := by simp [ev,word]
  have h2 (i : Letter) : ev X [([],1),([i],1)] = 1 + X i := by simp [ev,word]
  have h3 : ev X (indices.map fun i => ([i],-1)) = slack X := by
    rw [ev_map,indices,← Fin.sum_univ_def]
    simp [word,slack]
  simp only [diff,ev_append,ev_distinct,h1,indices,ev_flat,ev_gram X h,h2,
    show ev X ((List.finRange 4).map fun i => ([i],-1)) = slack X from h3,Int.cast_mul] at h0
  unfold Q W
  have aux {a b c d : Mat d K} (h : a+b+c+d = 0) : c+d = -(a+b) := by
    rw [add_assoc (a+b)] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [aux h0]
  module

lemma joint (x : d → K) (ha : ∀ i, (1 + X i) *ᵥ x = 0)
    (hs : slack X *ᵥ x = 0) : x = 0 := by
  have g : (∑ i, (1 + X i)) *ᵥ x = 0 := by
    simp [sum_mulVec,ha]
  have e : (∑ i, (1 + X i)) + slack X = (4:ℝ) • (1 : Mat d K) := by
    simp only [slack,sum_add_distrib,Letter,sum_const,card_univ,Fintype.card_fin]
    module
  have z : ((4:ℝ) • (1 : Mat d K)) *ᵥ x = 0 := by rw [← e,add_mulVec,g,hs,add_zero]
  simpa [smul_mulVec] using z

lemma hasLetter : ∀ i j : Letter, ∃ a, Active true a ∧ basis i a = [j] := by
  unfold Active
  decide +kernel

lemma hasEmpty : ∀ i : Letter, Active false 0 ∧ basis i 0 = [] := by
  unfold Active
  decide +kernel

lemma sos {G H : Table} {dg dh : Nat} {fg fh : Factors} {skip : Bool}
    (hd : 0 < dg) (he : 0 < dh) (g : Good dg skip fg G) (h : Good dh false fh H)
    (ha : ∀ i, 0 ≤ 1 + X i) (hs : 0 ≤ slack X) :
    Cert ((∑ i, Q X G i (1 + X i)) + Q X H 0 (slack X))
      (fun x => if skip then ∀ j, X j *ᵥ x = 0 else x = 0) := by
  have cg := certSum fun i => gram_cert (W X i) (ha i) hd g
  have ch := gram_cert (W X 0) hs he h
  refine (cg.add ch).change rfl ?_
  intro x hx
  cases skip
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply joint X
    · intro i
      simpa [W,(hasEmpty i).2,word] using hx.1 i 0 (hasEmpty i).1
    · simpa [W,(hasEmpty 0).2,word] using hx.2 0 (hasEmpty 0).1
  · simp only [↓reduceIte]
    intro j
    apply joint X
    · intro i
      obtain ⟨a,ha,hb⟩ := hasLetter i j
      simpa [W,hb,word] using hx.1 i a ha
    · obtain ⟨a,_,hb⟩ := hasLetter 0 j
      simpa [W,hb,word] using hx.2 a (by simp [Active])

theorem bounds {A : Fin 4 → Mat d K} (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) : Bounds A := by
  let Z := fun i => (4:ℝ) • A i - 1
  have h (i) : (Z i)ᴴ = Z i := by simp [Z,herm (ha i)]
  have eq (i) : 1 + Z i = (4:ℝ) • A i := by unfold Z; abel
  have hv (i) : 0 ≤ 1 + Z i := by rw [eq]; exact scalePos (by norm_num) (ha i)
  have hr : 0 ≤ slack Z := by
    convert scalePos (show (0:ℝ) ≤ 4 by norm_num) (sub_nonneg.mpr hs) using 1
    simp only [slack,Z,sum_sub_distrib,← smul_sum,sum_const,card_univ,Fintype.card_fin,S]
    module
  have up := identity Z h upper_check
  have lo := identity Z h lower_check
  simp only [eq,F_scale,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at up lo
  constructor
  · refine ((sos Z (by decide : 0 < GpD) (by decide : 0 < HpD) Gp_good Hp_good hv hr).scale
      (show (0:ℝ) < 1/(10000*256) by norm_num)).change ?_ ?_
    · simp only [eq,up]
      simp only [rate,Nat.cast_ofNat]
      module
    · intro x hx i
      have e : ((4:ℝ) • A i - 1) *ᵥ x = 0 := hx i
      rw [sub_mulVec,one_mulVec,smul_mulVec,sub_eq_zero] at e
      calc
        _ = (1/4:ℝ) • ((4:ℝ) • (A i *ᵥ x)) := by module
        _ = _ := by rw [e]; norm_num
  · refine ((sos Z (by decide : 0 < GmD) (by decide : 0 < HmD) Gm_good Hm_good hv hr).scale
      (show (0:ℝ) < 1/(2000*256) by norm_num)).change ?_ (fun _ hx => hx)
    simp only [eq,lo]
    simp only [rate,Nat.cast_ofNat]
    module
