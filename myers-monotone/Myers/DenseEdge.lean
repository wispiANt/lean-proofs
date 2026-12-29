module

public import Myers.DenseBase

@[expose] public section

namespace Myers.K7.Central
variable {s h m : ℕ} (H : Central s h m) (o : Bool)
include H

theorem T_center : T s h (W s m) ≤ W s m := by
  have hl := H.lo
  have hh := H.hi
  rw [(formula false s h).T_step _ _ (Bpos _ _).le (step_R s h m H.pos (by omega))]
  split
  · unfold W B; exact_mod_cast R_mono s (show h-(m+1) ≤ m by omega)
  · exact (Bpos _ _).le

theorem half_A {x y : ℚ} (hx : W s m/2 ≤ x) (hy : W s m ≤ y) :
    D o s h - U o s h y ≤ 2*A o s h x y := by
  have hw : 0 < W s m := Bpos _ _
  have ht := ((formula o s h).T_anti _ _ hw.le hy).trans H.T_center
  have ha := A_scale o s h (show 0 ≤ W s m/2 by linarith) (hw.le.trans hy)
    (by linarith) hw ht
  rw [f,I_top_R] at ha
  apply le_of_mul_le_mul_left _ hw
  change W s m * ((R (2*s+o.toNat) h : ℚ) - _) ≤ _
  linarith only [ha,mul_le_mul_of_nonneg_left (A_mono o s h y hx) hw.le]

theorem edge {u b : ℚ} (hu : 0 ≤ u) (hu' : u ≤ W s m)
    (hb : W s m ≤ b) (hb' : b ≤ 2*W s m) : Good o s h (u+b) b := by
  have hw : 0 < W s m := Bpos _ _
  have hd : 0 < D o s h := Bpos _ _
  have ht : 0 < b-W s m/2 := by linarith
  have h₁ := H.half_A o (x:=u+b-(b-W s m/2)) (y:=b) (by linarith) hb
  have h₂ := H.half_A o (x:=b-(b-W s m/2)) (y:=u+b) (by linarith) (by linarith)
  have h₃ := H.growth o ht (hw.le.trans hb) 36 (by norm_num;linarith)
  have h₄ := H.growth o (hw.trans_le hb) (by linarith : 0 ≤ u+b) 36 (by norm_num;linarith)
  have h₅ := H.growth o hw (by linarith : 0 ≤ u+b+b) 82 (by norm_num;linarith)
  refine ⟨b-W s m/2,ht.le,by linarith,by linarith,?_⟩
  rw [F]
  linarith only [H.center o,H.mass o,(H.bounds o).2,h₁,h₂,h₃,h₄,h₅,hd]
end Myers.K7.Central
