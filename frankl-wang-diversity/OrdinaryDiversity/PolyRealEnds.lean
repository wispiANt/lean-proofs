module

public import OrdinaryDiversity.PolyReal
public import OrdinaryDiversity.Polynomial

@[expose] public section

namespace FranklWang.Barrier
noncomputable section

def sR (r : Nat) (e : ℝ) := (1-r*e)/4
def LR (r : Nat) (e : ℝ) := sR r e*(sR r e-e)/((1-e)*(1-2*e))
def cutR (i : Nat) := (cut i : ℝ)/S

theorem satOne (w : Noise) : Sat w (q 1) 1 := by simpa using satq w 1
theorem real_s {w : Noise} {b : A} {e : ℝ} (r : Nat) (he : Sat w b e) :
    Sat w (divN (q 1-scale r b) 4) (sR r e) := by
  simpa only [Int.cast_ofNat,sR] using ((satOne w).sub (he.times r)).divide 4

theorem real_L {w : Noise} {a b : A} {e : ℝ} {r : Nat}
    (hs : Sat w a (sR r e)) (he : Sat w b e) :
    Sat w (a*(a-b)/((q 1-b)*(q 1-scale 2 b))) (LR r e) := by
  have h2 : Sat w (scale 2 b) (2*e) := by simpa only [Int.cast_ofNat] using he.scale' 2
  exact (hs.mul (hs.sub he)).div (((satOne w).sub he).mul ((satOne w).sub h2))

theorem scaled_e {e : ℝ} (hl : 0 ≤ e) (hh : e ≤ 1/200) :
    ((0 : Int) : ℝ) ≤ S*e ∧ S*e ≤ ((5000000000 : Int) : ℝ) := by
  unfold S; push_cast; constructor <;> linarith

theorem start_real {r : Nat} (hr : r < 4) {e : ℝ} (hl : 0 ≤ e) (hh : e ≤ 1/200) :
    edgeR 0 r e < LR r e ∧ F d (sR r e) e < LR r e ∧ F b0 (sR r e) e < LR r e ∧
    ∀ i : Nat, 1 ≤ i → i ≤ 6 →
      LR r e < edgeR i r e ∧ edgeR (i-1) r e < edgeR i r e ∧
        F (row i) (sR r e) e < edgeR i r e := by
  have h : ∃ t, verify (start r) t ⟨0,0,0,5000000000⟩ = true := by
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨_,start0⟩
    · exact ⟨_,start1⟩
    · exact ⟨_,start2⟩
    · exact ⟨_,start3⟩
  obtain ⟨t,hv⟩ := h
  obtain ⟨w,a,b,_,he,g⟩ := liftBox (x := 0) hv ⟨by simp,by simp,scaled_e hl hh⟩
  simp only [start,Bool.and_eq_true,List.all_eq_true] at g
  have hs := real_s r he
  have hL := real_L hs he
  refine ⟨hL.gt (edge_sound 0 r he) g.1.1.1,hL.gt (poly_sound d hs he).1 g.1.1.2,
    hL.gt (poly_sound b0 hs he).1 g.1.2,?_⟩
  intro i hi hj
  have f := g.2 i (by simp; omega)
  have z := edge_sound i r he
  exact ⟨z.gt hL f.1.1,z.gt (edge_sound (i-1) r he) f.1.2,z.gt (poly_sound (row i) hs he).1 f.2⟩

theorem finish_real {i : Nat} (hi : i ≤ 6) {t e h : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ e) (hh : e ≤ 1/200)
    (hend : h = 1/2 ∨ h = 1/2-e/2) :
    let p := cutR i+t*e
    if i = 6 then h < F b6 h e else h < F (row i) p e + Q i h - Q i p := by
  have cert : ∃ tree, verify (finish i) tree ⟨0,1000000000000,0,5000000000⟩ = true := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,finish0⟩
    · exact ⟨_,finish1⟩
    · exact ⟨_,finish2⟩
    · exact ⟨_,finish3⟩
    · exact ⟨_,finish4⟩
    · exact ⟨_,finish5⟩
    · exact ⟨_,finish6⟩
  obtain ⟨tree,hv⟩ := cert
  obtain ⟨w,a,b,ha,he,g⟩ := liftBox (x := t) hv
    ⟨by unfold S; push_cast; linarith,by unfold S; push_cast; linarith,scaled_e hl hh⟩
  have hh' : ∃ z ∈ [half,half-divN b 2], Sat w z h := by
    rcases hend with rfl | rfl
    · exact ⟨_,List.mem_cons_self,half_sound w⟩
    · refine ⟨half-divN b 2,by simp,?_⟩
      simpa only [Int.cast_ofNat] using (half_sound w).sub (he.divide 2)
  obtain ⟨z,hz,hs⟩ := hh'
  have gc := List.all_eq_true.mp g z hz
  have hp := (satraw w (cut i)).add (ha.mul he)
  dsimp only at gc ⊢
  split_ifs at gc ⊢
  · exact (poly_sound b6 hs he).1.gt hs gc
  exact (((poly_sound (row i) hp he).1.add (cubic_sound i hs he).1).sub
    (cubic_sound i hp he).1).gt hs gc

end
end FranklWang.Barrier
