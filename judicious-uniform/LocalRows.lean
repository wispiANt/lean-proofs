module

public import LocalTail

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded.Bands

def small (B : Bands) (E L : Fr) :=
  B.left.all (fun c => c.small B.h 6 E L) && B.right.all (fun z => z.cost.small B.h 6152 E L)

variable {r : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Bands}
    {R : ℝ → ℝ} {E L : Fr}

lemma small_pick (e : B.Covers P R) (ok : B.small E L)
    (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (hw : v < a+w) :
    ∃ c : Costs, c.Covers P R v ∧ c.small B.h (if v ≤ a then 6 else 6152) E L := by
  simp only [small,Bool.and_eq_true,List.all_eq_true] at ok
  split
  next h =>
    obtain ⟨c,hc,g⟩ := e.left v hv hz h
    exact ⟨c,g,ok.1 c hc⟩
  next h =>
    obtain ⟨xs,c,ys,eq,hc,_⟩ := e.right v (lt_of_not_ge h) v le_rfl hw
    exact ⟨_,hc.cost,ok.2 c (by rw [eq]; simp)⟩

lemma small_row (e : B.Covers P R) (ok : B.small E L) (S : P.SmallTail R)
    (j : ℕ) (hi : 12+j < r-1) :
    P.Row R 1 (12+j) ((E.val+L.val)*decay j) := by
  refine .direct (E.val*decay j) (L.val*decay j) (mul_nonneg E.nn (decay_nn _))
    (add_mul _ _ _).symm.le ?_ ?_
  · intro p hp v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge v P.z with g|g
    · rw [P.early_left R g]; exact mul_nonneg E.nn (decay_nn j)
    rcases le_or_gt (a+w) v with h|h
    · rw [P.early_right R h hv.2.le (by omega : 2 ≤ 1+(12+j))]
      exact mul_nonneg E.nn (decay_nn j)
    obtain ⟨c,hc,hk⟩ := small_pick e ok hv' g h
    simp only [Costs.small,Bool.and_eq_true,vle,vmul,vnat] at hk
    have hx := (S.active v hv' g h).2
    have he := hc.hi.trans hc.one
    have hb := Costs.local_prob hc e.range.2 hx j
    let Y := (mass12 (c.tailScale B.h)).val * decay j
    have hy : 0 ≤ Y := mul_nonneg (Fr.nn _) (decay_nn j)
    have ho := P.ord_cap hy hv' hi he hx hb
    have ht : (↑((r-1-1).choose (12+j)):ℝ) * P.ord (12+j) v +
        (↑((r-1-1).choose (12+j)):ℝ) * P.extra R (12+j) p v ≤
        (↑(if v ≤ a then 6 else 6152 : ℕ):ℝ) * Y := by
      split
      next hl => simpa only [P.no_extra R hl,mul_zero,add_zero,Nat.cast_ofNat] using ho
      next =>
        have hd := P.extra_cap R hy hv' hp hv.2.le (S.price p hp) he
          (hb _ ⟨P.en hv',le_rfl⟩)
        push_cast
        linarith only [ho,hd]
    simp only [Data.early,mult,Nat.sub_self,pow_zero,div_one,Nat.cast_one,mul_one,
      show 1+(12+j)-1 = 12+j by omega,mul_assoc,mul_add (↑((r-1-1).choose (12+j)):ℝ)]
    apply (mul_le_mul_of_nonneg_left ht (P.pn hv')).trans
    apply (mul_le_mul_of_nonneg_right hc.pref (mul_nonneg (Nat.cast_nonneg _) hy)).trans
    simpa only [mul_assoc,Y] using mul_le_mul_of_nonneg_right hk.1 (decay_nn j)
  · intro p hp
    rcases lt_or_ge p P.z with g|g
    · rw [P.late_left R g]; exact mul_nonneg L.nn (decay_nn j)
    rcases le_or_gt (a+w) p with h|h
    · rw [P.late_right R h (by decide : 1 ≤ 1)]; exact mul_nonneg L.nn (decay_nn j)
    obtain ⟨c,hc,hk⟩ := small_pick e ok hp g h
    simp only [Costs.small,Bool.and_eq_true,vle,vmul] at hk
    have hm := Costs.local_prob hc e.range.2 (S.active p hp g h).2 j _ ⟨P.en hp,le_rfl⟩
    rw [P.late_mass R hp (.inl (by omega)),pow_one]
    apply (mul_le_mul hc.late hm (Binomial.nn _ _ ⟨P.en hp,hc.hi.trans hc.one⟩) c.late.nn).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hk.2 (decay_nn j)

end AllColours.Bounded.Bands
