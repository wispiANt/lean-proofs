module

public import Shen.Structure.Correction.Parity
public import Shen.Structure.Correction.CellFill
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {r s d : ℕ} {cell : Fin r → Word s d} {G : Corner r → Prop}
  {S : Fin r → Fin r → Prop}

/-- The circulation between cells. -/
def cellFlow (cell : Fin r → Word s d) (F : Chain r) (U V : Word s d) : ℤ :=
  ∑ i ∈ cellOf cell U, ∑ j ∈ cellOf cell V, F i j

theorem sum_edge {W M : Type*} [Fintype W] [DecidableEq W] [AddCommGroup M] (a b : W) (K : W → W → M) :
    ∑ U, ∑ V, Circulation.edge a b U V • K U V = K a b - K b a := by
  have h (a b : W) : ∑ U, ∑ V, (if U = a ∧ V = b then (1:ℤ) else 0) • K U V = K a b := by
    rw [sum_eq_single a (fun U _ h => by simp [h]) (by simp),
      sum_eq_single b (fun V _ h => by simp [h]) (by simp)]
    simp
  simp only [Circulation.edge,sub_smul,sum_sub_distrib]
  rw [h]
  congr 1
  convert h b a using 4

theorem chain_apply {ι : Type*} (s : Finset ι) (F : ι → Chain r) (a b : Fin r) :
    (∑ i ∈ s, F i) a b = ∑ i ∈ s, F i a b := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,← ih]; rfl

theorem chain_sum (p : Fin r → Fin r → ℕ) :
    ∑ i, ∑ j, p i j • arc i j = fun a b => (p a b : ℤ) - p b a := by
  funext a b
  have e : (∑ i, ∑ j, p i j • arc i j) a b = ∑ i, ∑ j, (p i j : ℤ) * Circulation.edge i j a b := by
    rw [chain_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [chain_apply]
    exact sum_congr rfl fun j _ => nsmul_eq_mul _ _
  rw [e]
  simp only [Circulation.edge,mul_sub,sum_sub_distrib]
  have h (a b : Fin r) : ∑ i, ∑ j, (p i j : ℤ) * (if a = i ∧ b = j then 1 else 0) = p a b := by
    rw [sum_eq_single a (fun U _ h => by simp [h.symm]) (by simp),
      sum_eq_single b (fun V _ h => by simp [h.symm]) (by simp)]
    simp
  rw [h]
  congr 1
  rw [← h b a]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg _ (if_congr and_comm rfl rfl)

theorem two_nsmul_inj {F F' : Chain r} (h : F + F = F' + F') : F = F' := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [Pi.add_apply] at this
  omega

theorem loop_double {M : Type*} [AddCommGroup M] (a b c d l : M) :
    a - -a + (b - -b) + (c - -c) + (d - -d) + (l + l) = a + b + c + d + l + (a + b + c + d + l) := by
  abel

/-- Positive part of an antisymmetric flow. -/
def plus (F : Chain r) (i j : Fin r) : ℕ := (F i j).toNat

set_option maxHeartbeats 1000000 in
/-- Exact integral filling of every small circulation with near strong
support and even positive mass. The list Λ fills the cell circulation. -/
theorem fill (H : Filler cell G S) (hs : 0 < s) (hd : 0 < d) (hr : 0 < r) {F : Chain r}
    (anti : ∀ i j, F j i = -F i j) (zero : ∀ i, ∑ j, F i j = 0)
    (supp : ∀ i j, F i j ≠ 0 → S i j ∧ Near (cell i) (cell j)) {K B N : ℕ}
    (hK : ∀ U, (cellOf cell U).card ≤ K) (hB : ∀ i, ∑ j, plus F i j ≤ B)
    (hB' : ∀ j, ∑ i, plus F i j ≤ B)
    (even : Even (∑ i, ∑ j, plus F i j)) (Λ : List (Fin 4 → Word s d))
    (near : ∀ q ∈ Λ, Near (q 0) (q 1) ∧ Near (q 1) (q 2) ∧ Near (q 2) (q 3) ∧ Near (q 3) (q 0))
    (total : ∀ U V, (Λ.map fun q => loopChain q U V).sum = cellFlow cell F U V)
    (count : ∀ U, Λ.countP (fun q => ∃ t, q t = U) ≤ N) :
    Span G F fun _ => 2060 * (2*(K*B)) + 8241 * N + (1236 * (K*B) + s * (1236 * (2*d+1))) := by
  obtain ⟨R⟩ := H.frame ⟨0,hr⟩
  set p := plus F with hp
  have pF (i j) : (p i j : ℤ) - p j i = F i j := by
    simp only [hp,plus,anti i j]
    omega
  have cells (f : Fin r → ℕ) (W : Word s d) (hf : ∀ i, f i ≤ B) :
      ∑ i, (if W = cell i then f i else 0) ≤ K*B := by
    have e : (univ.filter fun i => W = cell i) = cellOf cell W := filter_congr fun _ _ => eq_comm
    rw [← sum_filter,e]
    refine (sum_le_sum fun i _ => hf i).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hK W)
  let n : Word s d → ℕ := fun U => ∑ i, if U = cell i then ∑ j, p i j else 0
  -- edges
  have e1 : Span G (∑ i, ∑ j, p i j • (arc i j - R.spoke i + R.spoke j -
      R.pass (cell i) (cell j) + R.tri (cell i))) fun _ => 2060 * (2*(K*B)) := by
    refine (Span.sum univ _ (fun i v => ∑ j, p i j *
      if v ∈ two cell (cell i) (cell j) then 2060 else 0) fun i _ => Span.sum univ _ _
        fun j _ => ?_).mono fun v => ?_
    · by_cases h : F i j = 0
      · have : p i j = 0 := by simp [hp,plus,h]
        rw [this,zero_smul]
        exact Span.zero _
      · exact Span.nsmul (R.edge_fill H (supp i j h).1 (supp i j h).2) _
    · calc
        _ ≤ ∑ i, ∑ j, 2060 * ((if cell v = cell i then p i j else 0) +
            if cell v = cell j then p i j else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          simp only [mem_two]
          by_cases x : cell v = cell i <;> by_cases y : cell v = cell j <;>
            simp only [x,y,or_true,true_or,or_false,false_or,↓reduceIte] <;> omega
        _ = 2060 * (∑ i, (if cell v = cell i then ∑ j, p i j else 0) +
            ∑ j, if cell v = cell j then ∑ i, p i j else 0) := by
          simp only [← mul_sum,sum_add_distrib]
          congr 2
          · refine sum_congr rfl fun i _ => ?_
            split <;> simp
          · rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            split <;> simp
        _ ≤ _ := by
          have a := cells _ (cell v) hB
          have b := cells _ (cell v) hB'
          exact Nat.mul_le_mul_left _ (by omega)
  -- loops of cells
  have e2 : Span G (Λ.map fun q => R.pass (q 0) (q 1) + R.pass (q 1) (q 2) + R.pass (q 2) (q 3) +
      R.pass (q 3) (q 0)).sum fun _ => 8241 * N := by
    refine (Span.list Λ _ (fun q v => if v ∈ region cell q then 8241 else 0) fun q hq =>
      R.quad_fill H q (near q hq).1 (near q hq).2.1 (near q hq).2.2.1 (near q hq).2.2.2).mono
        fun v => ?_
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 8241 (count (cell v)))
    clear total count near
    induction Λ with
    | nil => simp
    | cons q Λ ih =>
      have sw : v ∈ region cell q ↔ ∃ t, q t = cell v := by
        simp only [region,mem_filter,mem_univ,true_and]
        exact exists_congr fun _ => eq_comm
      rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
      by_cases h : ∃ t, q t = cell v
      · simp only [sw.mpr h,h,decide_true,↓reduceIte]; omega
      · simp only [mt sw.mp h,h,decide_false,↓reduceIte]; simp
  -- triangles
  have e3 := (R.parity H hs hd n (K*B) (fun U => cells _ U hB) (by
    have : ∑ U, n U = ∑ i, ∑ j, p i j := by
      simp only [n]
      rw [sum_comm]
      simp
    rwa [this])).neg H.flip
  have spokes : ∑ i, ∑ j, p i j • (R.spoke i - R.spoke j) = 0 := by
    simp only [smul_sub,sum_sub_distrib]
    rw [sum_comm (f := fun i j => p i j • R.spoke j)]
    simp only [← sum_smul,← sum_sub_distrib]
    refine sum_eq_zero fun i _ => ?_
    have : (∑ j, p i j : ℕ) = ∑ j, p j i := by
      have h := zero i
      simp only [← pF,sum_sub_distrib] at h
      exact_mod_cast sub_eq_zero.mp h
    rw [this,sub_self]
  have tris : ∑ i, ∑ j, p i j • R.tri (cell i) = ∑ U, n U • R.tri U := by
    simp only [← sum_smul]
    have e (U : Word s d) : n U • R.tri U =
        ∑ i, if U = cell i then (∑ j, p i j) • R.tri (cell i) else 0 := by
      rw [sum_smul]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : U = cell i
      · rw [ite_eq_left h,ite_eq_left h,h]
      · rw [ite_eq_right h,ite_eq_right h,zero_smul]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq' univ (cell i) fun _ => (∑ j, p i j) • R.tri (cell i)]
    simp
  have passes : ∑ i, ∑ j, p i j • R.pass (cell i) (cell j) = (Λ.map fun q =>
      R.pass (q 0) (q 1) + R.pass (q 1) (q 2) + R.pass (q 2) (q 3) + R.pass (q 3) (q 0)).sum := by
    apply two_nsmul_inj
    have l : ∑ i, ∑ j, p i j • R.pass (cell i) (cell j) + ∑ i, ∑ j, p i j •
        R.pass (cell i) (cell j) = ∑ i, ∑ j, F i j • R.pass (cell i) (cell j) := by
      have swap : ∑ i, ∑ j, p i j • R.pass (cell i) (cell j) =
          ∑ i, ∑ j, -(p j i • R.pass (cell i) (cell j)) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [R.pass_anti (cell i) (cell j),smul_neg]
      conv_lhs => rw [swap]
      conv_lhs => arg 1; rw [← swap]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← pF,sub_smul,natCast_zsmul,natCast_zsmul,sub_eq_add_neg]
    have m : ∑ i, ∑ j, F i j • R.pass (cell i) (cell j) =
        ∑ U, ∑ V, cellFlow cell F U V • R.pass U V := by
      have inner (i : Fin r) : ∑ j, F i j • R.pass (cell i) (cell j) =
          ∑ V, (∑ j ∈ cellOf cell V, F i j) • R.pass (cell i) V := by
        rw [← sum_fiberwise univ cell]
        refine sum_congr rfl fun V _ => ?_
        rw [sum_smul]
        exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      simp only [inner]
      rw [← sum_fiberwise univ cell]
      refine sum_congr rfl fun U _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun V _ => ?_
      rw [cellFlow,sum_smul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [l,m]
    simp only [← total]
    clear total count near e2
    induction Λ with
    | nil => simp
    | cons q Λ ih =>
      simp only [List.map_cons,List.sum_cons,add_smul,sum_add_distrib,ih]
      have se (a b : Word s d) : ∑ U, ∑ V, Circulation.edge a b U V • R.pass U V =
          R.pass a b - R.pass b a := sum_edge a b R.pass
      simp only [loopChain,add_smul,sum_add_distrib,se]
      rw [R.pass_anti (q 0) (q 1),R.pass_anti (q 1) (q 2),R.pass_anti (q 2) (q 3),
        R.pass_anti (q 3) (q 0)]
      exact loop_double _ _ _ _ _
  have h := (e1.add e2).add e3
  convert h using 1
  have expand : ∑ i, ∑ j, p i j • (arc i j - R.spoke i + R.spoke j -
      R.pass (cell i) (cell j) + R.tri (cell i)) = ∑ i, ∑ j, p i j • arc i j -
      ∑ i, ∑ j, p i j • (R.spoke i - R.spoke j) - ∑ i, ∑ j, p i j • R.pass (cell i) (cell j) +
      ∑ i, ∑ j, p i j • R.tri (cell i) := by
    simp only [← sum_sub_distrib,← sum_add_distrib,← smul_sub,← smul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    abel
  rw [expand,spokes,passes,tris,chain_sum]
  simp only [pF]
  abel

end BrualdiShen.Crossing
