module

public import EK.MarksFinite
public import EK.LargeMarksConstants

@[expose] public section


open Finset EMC EK.Counting EK.Finite.Mark
namespace EK.Marks.Large

theorem coeffs64 (k : Nat) (hk : 64 ≤ k) :
    let t := params64
    let N := 4*k-1
    1+MixedScalar.shift N k ≤ val t.A ∧
    MixedScalar.bound N (↑(k-1 : ℕ)) k ^ 2 ≤ val t.B2 ∧
    1+MixedScalar.shift N (↑(k+1 : ℕ)) ≤ val t.C ∧
    MixedScalar.bound N k (↑(k+1 : ℕ)) ^ 2 ≤ val t.D2 ∧
    (4*(k:ℝ)/(3*k+1))*P k ≤ val t.p ∧
    P k*(3*k+1)/(3*k-1) ≤ val t.z*(276/100)*P k ∧
    0 < (276/100:ℝ) ∧ 0 < P k := by
  have hk' : (64:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h₁,h₂⟩ := lower hk'
  obtain ⟨h₃,h₄⟩ := upper hk'
  have hP : 0 < P k := by
    unfold P Finite.A Finite.n
    push_cast
    apply sub_pos.mpr ((div_lt_one (by positivity)).mpr _)
    linarith
  dsimp only
  push_cast [Nat.cast_sub (by omega : 1 ≤ 4*k), Nat.cast_sub (by omega : 1 ≤ k)]
  norm_num [Finite.Mark.val,params64,S]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,hP⟩
  · unfold P Finite.A Finite.n
    push_cast
    field_simp
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hk' hP.le]

theorem bound {k : ℕ} (hk : 64 ≤ k) {F : Family k} (hf : NoFour F)
    {i j : Point k} (hij : i ≠ j)
    (ha : (Finite.A k:ℝ) + 276/100*density (univ \ F) (k+1) ≤ density F k)
    (ho : 0 < outside F i j) :
    capP F-r F i j+3/5*x F i j ≤ 515/1000 := by
  obtain ⟨L,u,h⟩ := densities_of_bounds (by omega : 4 ≤ k) hf hij
    (t:=params64) (D:=276/100) (coeffs64 k hk) ha ho
  have he : val params64.g = 515/1000 := by norm_num [Finite.Mark.val,params64,S]
  rw [← he]
  exact bound_of_tree passed (by norm_num [Finite.Mark.val,params64,S])
    (by norm_num [Finite.Mark.val,params64,S]) (by decide +kernel) h

end EK.Marks.Large

namespace EK.Marks

theorem large (k : ℕ) (hk : 64 ≤ k) {F : Family k}
    (hf : NoFour F) (hu : Up F) (he : ∅ ∉ F) (hs : EK.Shifted F)
    (big : target k ≤ F.card) (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    (∃ M : Finset (Point k), M.card = 2 ∧ F = EK.marked k M) ∨
    ∃ (i : Point k) (x : ℝ), let c := coeff k (ind F)
                            let Z := 515/1000 - 13/5*x
                            0 ≤ x ∧ x ≤ 1/4 ∧ 0 ≤ c i ∧ c i ≤ 3*k/(4*(k:ℝ)+1) ∧
                            c i ≤ Z+4*x ∧ (∀ a, a ≠ i → c a ≤ Z) := by
  let i : Point k := ⟨0,by omega⟩
  let j : Point k := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have ha : (Finite.A k:ℝ) + 276/100*density (univ \ F) (k+1) ≤ density F k := by
    obtain ⟨ht,_,_,_⟩ := Cap.count (by omega : 4 ≤ k) hf hu
    linarith only [Slope.large_bound hk hf hu big hy,ht]
  have ho : 0 ≤ outside F i j := avg_nonneg' _ (ind_nn _)
  rcases ho.eq_or_lt with h | h
  · have hm := card_pair hij
    exact Or.inl ⟨_,hm,recover_outside_avg (by omega) hm hf he big
      (by norm_num : (0:ℝ) < 276/100) ha h.symm⟩
  · have ha' := le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 276/100) (density_nonneg _ _))) ha
    obtain ⟨h₀,hp,hi,hh,hx,hx'⟩ := coeffs_of_bound (by omega : 4 ≤ k) hs
      (i:=i) (j:=j) rfl rfl ha' (Large.bound hk hf hij ha h)
    exact Or.inr ⟨i,x F i j,hx,hx',h₀,hp,hi,hh⟩

end EK.Marks
