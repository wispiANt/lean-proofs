module
public import KSUModels
@[expose] public section
namespace Pin
open Finset KS KSRandom KSLocal KSApprox KSAttachment KSScalar KSAssembly Filter Topology
noncomputable section
variable {n K : ℕ} {p c q ε η δ z : ℝ}
abbrev ratio (T : Finset (Fin n)) : ℝ := (T.card:ℝ)/n

theorem ratio_le (hn : 0 < (n:ℝ)) {S T : Finset (Fin n)} (h : S ⊆ T) : ratio S ≤ ratio T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) hn.le

theorem fit_bound (hc : 0 < c) (hne : c ≠ Real.exp 1) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ E : Net (Fin n), Fit (c/n) δ E →
      score c (alpha c) (beta c) - δ ≤ ratio (D E) - ratio (touched E) →
      min ((D E).card:ℝ) (Y E).card ≤ (alpha c + ε)*n := by
  obtain ⟨η,hη,pick⟩ := pick_approx hc hne he
  have hd : 0 < η/4 := by positivity
  refine ⟨_,hd,?_⟩
  filter_upwards [valid hc.le,zero_approx hc.le hd,two_approx hc.le hd] with n hn h0 h2
  intro E h l
  obtain ⟨a,b,d,e,t⟩ := h
  have cnt (T : Finset (Fin n)) : T.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have close (A B : Finset (Fin n)) (r : |ratio A - (1-c/n)^B.card| ≤ η/4) :
      |ratio A - KSScalar.g c (ratio B)| ≤ η :=
    (abs_sub_le _ _ _).trans ((add_le_add r (h0 _ (cnt B))).trans (by linarith))
  have cnt' (A B C D : Finset (Fin n)) (r : A.card + B.card = C.card + D.card) :
      ratio A + ratio B = ratio C + ratio D := by
    unfold ratio
    rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,r]
  have f := cnt' _ _ _ _ (free_count E)
  have j := cnt' _ _ _ _ (joint_count E)
  have y := cnt' _ _ _ _ (free_rev_count E)
  have w : either E ⊆ wide E := union_subset
    (fun i hi => mem_union_left _ (mem_free.mpr (up _ _ hi))) subset_union_right
  have r := pick (ratio (D E)) (ratio (Y E)) (ratio (either E)) (ratio (wide E)) (ratio (both E))
    (ratio_mem hn.1 _).1 (ratio_mem hn.1 _).1 (ratio_mem hn.1 _).1
    (ratio_le hn.1 inter_subset_left) (ratio_le hn.1 subset_union_left)
    (ratio_le hn.1 subset_union_right) (ratio_le hn.1 w) (ratio_mem hn.1 _).2
    (cnt' _ _ _ _ ((Nat.add_comm _ _).trans (card_union_add_card_inter _ _)))
  apply (div_le_iff₀ hn.1).mp
  rw [← min_div_div_right hn.1.le]
  apply r
  simp only [error,max_le_iff]
  rw [show ratio (wide E) + ratio (both E) - ratio (D E) = ratio (free (rev E)) by linarith, show ratio (wide E) + ratio (both E) - ratio (Y E) = ratio (free E) by linarith, show ratio (wide E) + ratio (both E) - ratio (either E) = ratio (joint E) by linarith]
  refine ⟨close _ _ a,close _ _ b,close _ _ d,close _ _ e,?_⟩
  have q := (abs_le.mp (h2 _ (cnt (D E)))).1
  unfold ratio at *
  linarith

def Low (c δ : ℝ) : Event := fun _ E =>
  score c (alpha c) (beta c) - δ ≤ ratio (D E) - ratio (touched E)

theorem low_mask {E : Net (Fin n)} (hn : 0 < (n:ℝ)) (h : Low c δ n E)
    (A B : Finset (Fin n)) : Low c δ n (mask E A B) := by
  have m : nu (mask E A B) ≤ nu E := by
    obtain ⟨M,a,e⟩ := maximum (mask E A B)
    rw [← e]
    exact Matching.le_nu ⟨fun _ g => (a.edge _ g).1,a.left,a.right⟩
  apply h.trans
  unfold ratio
  rw [← sub_div,← sub_div,div_le_div_iff_of_pos_right hn]
  have r (F : Net (Fin n)) : ((D F).card:ℝ) + nu F = n + ((touched F).card:ℝ) := by
    have a := deficit F
    rw [Fintype.card_fin] at a
    exact_mod_cast a
  linarith [r E,r (mask E A B),Nat.cast_le (α := ℝ) |>.mpr m]

theorem low_typ (hc : 0 < c) (hd : 0 < δ) : U.Typical c (Low c δ) := by
  intro z hz
  have ha : 0 < δ/3 := by positivity
  obtain ⟨t,ht⟩ := ((tendsto_lower hc).eventually
    (lt_mem_nhds (sub_lt_self _ ha))).exists
  obtain ⟨K,hK⟩ := (ULocal.good_tail hc.le t ha (half_pos hz)).exists
  filter_upwards [valid hc.le,hK,ULocal.double_tail hc.le t ha (half_pos hz)] with n hn g u
  refine (mass_mono hn.2.1 hn.2.2.le ?_).trans
    ((U.union hn.2.1 hn.2.2.le _ _).trans ((add_le_add g u).trans (by linarith)))
  intro s
  apply Not.imp_symm
  rw [not_or,not_lt,not_lt]
  rintro ⟨a,b⟩
  have sub : good (U.net s) K t ⊆ senders (U.net s) t := by
    classical
    exact filter_subset _ _
  have q := ratio_le hn.1 sub
  have r := message_ratio hn.1 (U.net s) t
  unfold Low ratio touched
  unfold ratio at q
  linarith

theorem thin_mask (hc : 0 < c) (hne : c ≠ Real.exp 1) (he : 0 < ε) (hz : 0 < z) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ A B : Finset (Fin n),
      A.card ≤ 2*K ∧ B.card ≤ 2*K ∧
      mass (c/n) (fun s => (alpha c + ε)*n <
        min ((D (graph A B s)).card:ℝ) (Y (graph A B s)).card) ≤ z := by
  obtain ⟨δ,hd,sel⟩ := fit_bound hc hne he
  let η := z/18*δ^2
  obtain ⟨K,hK⟩ := Pin.choose hc (show 0 < η by unfold η; positivity)
  refine ⟨K,?_⟩
  filter_upwards [valid hc.le,hK,sel,low_typ hc hd _ (half_pos hz)] with n hn h r l
  obtain ⟨A,B,a,b,g⟩ := h
  have f := g.fit hn.2.1 hn.2.2.le hn.1 hd
  refine ⟨A,B,a,b,(mass_mono hn.2.1 hn.2.2.le ?_).trans
    ((U.union hn.2.1 hn.2.2.le _ _).trans ((add_le_add l f).trans ?_))⟩
  · intro s w
    by_contra! bad
    exact w.not_ge (r _ bad.2 (low_mask hn.1 bad.1 A B))
  · unfold η
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith
end
end Pin
