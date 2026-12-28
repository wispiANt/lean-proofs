module

public import ManyBox

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded.Bands
variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Bands} {E L : Fr}

def many (B : Bands) (E L : Fr) : Bool :=
  ((nat 7).mul (E.add L)).le (nat 2) &&
  B.left.all (fun c => (c.manyHi B.h (nat 0)).le E && c.manyLo.le L) &&
  B.right.all (fun c => (c.cost.manyHi B.h c.dh).le E && c.cost.manyLo.le L)

lemma pick (e : B.Covers P (Large.price P.clock)) (ok : B.many E L)
    (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (hw : v < a+w) :
    ∃ c : Costs, ∃ s : Fr, c.Covers P (Large.price P.clock) v ∧ slope a w v ≤ s.val ∧
      (c.manyHi B.h s).val ≤ E.val ∧ c.manyLo.val ≤ L.val := by
  simp only [many,Bool.and_eq_true,List.all_eq_true,vle] at ok
  rcases le_or_gt v a with h|h
  · obtain ⟨c,hc,he⟩ := e.left v hv hz h
    exact ⟨c,nat 0,he,by simp [(P.left h).2],ok.1.2 c hc⟩
  obtain ⟨xs,c,ys,eq,hc,_⟩ := e.right v h v le_rfl hw
  exact ⟨c.cost,c.dh,hc.cost,hc.slope,ok.2 c (by rw [eq]; simp)⟩

theorem many_ok (hr : 34 ≤ r) (hw : a+w ≤ 3/4)
    (S : P.SmallTail (Large.price P.clock))
    (e : B.Covers P (Large.price P.clock)) (ok : B.many E L) :
    P.Many (Large.price P.clock) (5/r) E.val L.val := by
  have hr' : (34:ℝ) ≤ r := by exact_mod_cast hr
  have hp := P.rank_pos
  have h1 : 5/(r:ℝ) ≤ 5/34 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr'
  have he (v) (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (ht : v < a+w) :
      eta P.clock v ≤ 5/r := (le_div_iff₀' hp).mpr (S.active v hv hz ht).2
  refine ⟨⟨by positivity,by linarith⟩,E.nn,L.nn,he,?_,?_,?_⟩
  · intro p hp' v hv hz ht
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp'.2⟩
    obtain ⟨c,s,hc,hs,hb,_⟩ := pick e ok hv' hz ht
    exact (Costs.many_high hc hv' hp' hv.2.le hw hs e.range.2
      ((he v hv' hz ht).trans (by linarith))).trans hb
  · intro p hp' hz ht
    obtain ⟨c,s,hc,_,_,hl⟩ := pick e ok hp' hz ht
    exact (Costs.many_low hc hp').trans hl
  · have h2 : (↑(r-1-2:ℕ):ℝ)*(5/r) ≤ 5 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show r-1-2 ≤ r by omega))
        (by positivity : (0:ℝ) ≤ 5/r)).trans_eq (mul_div_cancel₀ _ hp.ne')
    have hs : Real.sqrt ((↑(r-1-2:ℕ):ℝ)*(5/r)/(1-5/r)) ≤ 5/2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,(div_le_iff₀ (by linarith : 0 < 1-5/(r:ℝ))).mpr (by linarith)⟩
    simp only [many,Bool.and_eq_true] at ok
    have h := ok.1.1
    simp only [vle,vmul,vadd,vnat,Nat.cast_ofNat] at h
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) (add_nonneg E.nn L.nn)).trans
      (by linarith)

end AllColours.Bounded.Bands
