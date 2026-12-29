module

public import GeneralPosition.Multilinear

@[expose] public section

open Matrix
namespace Cascade.Generic
noncomputable section
variable {I B L : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype L] [DecidableEq L] {J : Finset I} (block : I → B)
    (S : Order J L → Signs J B) (t : L)
    (g : ↥(Jᶜ) ↪ I)

def stackMinor (g : ↥(Jᶜ) ↪ I) (p : Params I L) : Matrix ↥(Jᶜ) ↥(Jᶜ) ℝ :=
  Matrix.of fun i j => p.1 (g i) j.val

theorem choose_stack (hn : ∃ p, total block S t p ≠ 0) :
    ∃ p, total block S t p ≠ 0 ∧ (stackMinor g p).det ≠ 0 := by
  let F := fun b : Bool => if b then total block S t else
    fun p => (stackMinor g p).det
  have hp (b) : LinePoly (F b) := by
    cases b
    · apply LinePoly.det (stackMinor g)
      intro i j x y
      exact ⟨Polynomial.C (x.1 (g i) j.val) + Polynomial.X * Polynomial.C (y.1 (g i) j.val),
        fun t => by simp [stackMinor]; ring⟩
    exact total_poly block S t
  have he (b) : ∃ p, F b p ≠ 0 := by
    cases b
    · let p : Params I L := (fun i j => if h : j ∈ Jᶜ then
          if i = g ⟨j,h⟩ then 1 else 0 else 0,0)
      have hid : stackMinor g p = 1 := by
        ext i j
        simp [stackMinor,p,Matrix.one_apply]
      exact ⟨p,show (stackMinor g p).det ≠ 0 by rw [hid,det_one]; exact one_ne_zero⟩
    exact hn
  obtain ⟨p,hp⟩ := (LinePoly.simultaneous F hp he).nonempty
  exact ⟨p,hp true,hp false⟩

def evalRow (J : Finset I) (p : Params I L) (u : L) (i : I) :=
  ∑ j ∈ Jᶜ, p.2 u j * p.1 i j

omit [Fintype L] [DecidableEq L] in
theorem dual (p : Params I L) (h : (stackMinor g p).det ≠ 0) :
    ∃ v : ↥(Jᶜ) → I → ℝ,
      (∀ w : I → ℝ, ∃ c : ↥(Jᶜ) → ℝ, ∀ i ∈ Jᶜ, w i = (∑ k, c k • v k) i) ∧
      ∀ k i, ∑ j ∈ Jᶜ, v k j * p.1 (g i) j = if i = k then 1 else 0 := by
  let M := stackMinor g p
  let v := fun (k : ↥(Jᶜ)) (j : I) => if hj : j ∈ Jᶜ then M⁻¹ ⟨j,hj⟩ k else 0
  refine ⟨v,fun w => ?_,fun k i => ?_⟩
  · let z := fun j : ↥(Jᶜ) => w j.val
    refine ⟨M *ᵥ z,fun i hi => ?_⟩
    have he : M⁻¹ *ᵥ M *ᵥ z = z := by
      rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),one_mulVec]
    simpa [v,-Finset.mem_compl,hi,Finset.sum_apply,mulVec,dotProduct,z,mul_comm] using
      (congrFun he ⟨i,hi⟩).symm
  · rw [← Finset.sum_coe_sort]
    have he := congrArg (fun A : Matrix ↥(Jᶜ) ↥(Jᶜ) ℝ => A i k)
      (mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h))
    simpa [M,v,-Finset.mem_compl,Matrix.mul_apply,Matrix.one_apply,stackMinor,mul_comm] using he

theorem row_balance (p : Params I L)
    (h : ∀ i ∈ Jᶜ, ∑ l, frozen block l (S l) p * p.2 (l none) i = 0) (a : I) :
    ∑ u, total block S u p * evalRow J p u a = 0 := by
  classical
  have he : ∑ u, total block S u p * evalRow J p u a =
      ∑ l, frozen block l (S l) p * evalRow J p (l none) a := by
    simp only [total,Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [he]
  simp only [evalRow,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => by rw [← Finset.sum_mul,h i hi,zero_mul]

theorem coloured [Nonempty ↥(Jᶜ)] (hn : ∃ p, total block S t p ≠ 0)
    (h : ∀ p : Params I L, ∀ i ∈ Jᶜ, ∑ l, frozen block l (S l) p * p.2 (l none) i = 0) :
    ∃ c : L → ↥(Jᶜ), ∀ k : ↥(Jᶜ), ∃ p : Params I L,
      total block S t p ≠ 0 ∧
      (∀ u i, evalRow J p u (g i) = if i = Function.update c t k u then 1 else 0) ∧
      ∃ u, u ≠ t ∧ c u = k ∧ total block S u p ≠ 0 := by
  classical
  obtain ⟨p,hp,hm⟩ := choose_stack block S t g hn
  obtain ⟨v,hv,he⟩ := dual g p hm
  obtain ⟨q,hq,hnq,hc⟩ := total_basis block p S t v hv hp (Finset.univ.erase t)
    (Finset.notMem_erase _ _)
  have hcol (u : L) : ∃ k, u ≠ t → q.2 u = v k := by
    by_cases hu : u = t
    · exact ⟨Classical.arbitrary _,fun h => (h hu).elim⟩
    obtain ⟨k,hk⟩ := hc u (by simp [hu])
    exact ⟨k,fun _ => hk⟩
  choose c hc' using hcol
  refine ⟨c,fun k => ?_⟩
  let r := replace q t (v k)
  have hr : total block S t r ≠ 0 := by
    rw [total_congr block r S t (q := q) rfl (by intro u hu; simp [r,replace,hu])]
    exact hnq
  have heval (u i) : evalRow J r u (g i) = if i = Function.update c t k u then 1 else 0 := by
    by_cases hu : u = t
    · simpa [hu,evalRow,r,replace,hq] using he k i
    simpa [hu,evalRow,r,replace,hq,hc' u hu] using he (c u) i
  refine ⟨r,hr,heval,?_⟩
  by_contra! hf
  have hs := row_balance block S r (h r) (g k)
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) ?_,heval] at hs
  · exact hr (by simpa using hs)
  intro u _ hu
  by_cases heq : c u = k
  · rw [hf u hu heq,zero_mul]
  simp [heval,hu,Ne.symm heq]

end
end Cascade.Generic
