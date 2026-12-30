module
public import Ekns.Trade

@[expose] public section
namespace EKNS
open Finset

theorem trade_not_lift {k : ℕ} {a b c : Fin k}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ OneSymbol (trade a b) := by
  rintro ⟨d,U,inter,_,gen⟩
  have const : (fun _ => a) ∈ trade a b := by
    apply mem_union_left
    apply mem_retained.mpr
    have eq : supp a (fun _ => a) = univ := by ext; simp
    rw [eq]
    apply mem_sdiff.mpr
    refine ⟨mem_union_right _ (mem_high.mpr (by simp [I])), fun h => ?_⟩
    have := del_size _ h
    simp [I] at this
  obtain ⟨s,hs,hd⟩ := (gen _).mp const
  obtain ⟨i,hi,_⟩ := inter s hs s hs
  have e : a = d := hd i hi
  subst d
  let x : Word 8 k := fun j => if j ∈ D 0 then a else b
  let y : Word 8 k := fun j => if j = 2 then c else x j
  have sx : supp a x = D 0 := by
    ext j
    by_cases h : j ∈ D 0 <;> simp [x,h,ab.symm]
  have sy : supp a y = D 0 := by
    ext j
    by_cases h : j = 2
    · subst j
      simp [y,ac.symm,show (2 : I) ∉ D 0 by decide]
    simp only [mem_supp,y,ite_eq_right h]
    rw [← mem_supp,sx]
  have hx : x ∈ trade a b := by
    apply mem_union_right
    refine (mem_added ab).mpr ⟨0,sx,fun j hj => ?_⟩
    exact ite_eq_right (fun h => disjoint_left.mp (DE_dis 0) h hj)
  obtain ⟨t,ht,tx⟩ := (gen x).mp hx
  have hy : y ∈ trade a b := (gen y).mpr ⟨t,ht,fun j hj => by
    rw [← mem_supp,sy,← sx,mem_supp]
    exact tx j hj⟩
  rcases mem_union.mp hy with h|h
  · have low := keep_size _ (mem_retained.mp h)
    rw [sy,D_size] at low
    omega
  obtain ⟨j,eq,hb⟩ := (mem_added ab).mp h
  have hj := D_inj (eq.symm.trans sy)
  subst j
  exact bc (by simpa [y] using (hb 2 (by decide)).symm)

theorem eight (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset (Word 8 k), Largest A ∧ ¬ OneSymbol A := by
  classical
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  let pool := (univ : Finset (Finset (Word 8 k))).filter Admissible
  have valid := trade_valid ab
  have mem (B : Finset (Word 8 k)) : B ∈ pool ↔ Admissible B := by simp [pool]
  obtain ⟨A,hA,best⟩ := exists_max_image pool Finset.card ⟨_,(mem _).mpr valid⟩
  by_cases lift : OneSymbol A
  · refine ⟨trade a b,⟨valid,fun B hB => ?_⟩,trade_not_lift ab ac bc⟩
    rw [trade_count ab]
    exact (best B ((mem _).mpr hB)).trans (lift_bound lift)
  exact ⟨A,⟨(mem _).mp hA,fun B hB => best B ((mem _).mpr hB)⟩,lift⟩

theorem disproof :
    ¬ (∀ n k : ℕ, 1 ≤ n → 3 ≤ k → ∀ A : Finset (Word n k),
      Largest A → OneSymbol A) := by
  intro h
  obtain ⟨A,hA,bad⟩ := eight 3 le_rfl
  exact bad (h 8 3 (by decide) le_rfl A hA)

end EKNS
