module
public import CrossMany.Reduction
public import CrossMany.Window
@[expose] public section
noncomputable section
open EF EF.Weighted Unequal Finset
variable {r n t u : ℕ} {F G : Fin r → Family n} {p : Fin r → ℝ}

-- Generalized from EF.Reachable.recover and Unequal.from_shifted.
theorem CrossMany.recover_shifts (h : Reachable F G) (hr : 2 ≤ r) (slack : u+2 ≤ n) (hu : UnionBound u F)
    (hd : ∀ i, Downward (F i)) (hn : u < n) {a : Fin r → ℕ}
    {C : PointSet n} (hs : n-C.card + ∑ i, a i = u)
    (he : ∀ i, G i = ball C (a i)) :
    ∃ V : PointSet n, V.card = C.card ∧ ∀ i, F i = ball V (a i) := by
  induction h generalizing C with
  | refl => exact ⟨C,rfl,he⟩
  | @next H x y h hxy ih =>
    obtain ⟨hc,hd',_⟩ := h.invariants hu hd (1 : ℕ)
    simp_rw [shift_eq_three] at he
    obtain ⟨W,hw,hf⟩ := ThreeWise.General.unshiftGeneral hr (Or.inr slack) hc hd' hs hn he
    obtain ⟨V,hv,hf⟩ := ih (C := W) (by rwa [hw]) hf
    exact ⟨V,hv.trans hw,hf⟩

namespace CrossMany
variable {w : Fin r → ℝ}

theorem from_right (hw : ∀ i, 0 < w i) (hr : 2 ≤ r) (ht : 2 ≤ t) (hn : t ≤ n)
    (h : ∀ H : Fin r → Family n, UnionBound (n-t) H → (∀ i, (H i).Nonempty) →
      (∀ i, Downward (H i)) → (∀ i, Right (H i)) → Dom w n t H → HasCover t H) :
    Goal w n t := by
  intro F hu _ hd hbig
  obtain ⟨G,hg,hright⟩ := shift_exists F
  have inv (q : ℝ) := hg.invariants hu hd q
  obtain ⟨hc,hd',_⟩ := inv 1
  have big : Dom w n t G := by
    have e : total w G = total w F := prod_congr rfl fun i _ => (inv (w i)).2.2 i
    intro d hd; rw [e]; exact hbig d hd
  have ne (i) := ne_of_pos (row_pos hw (big.pos hw hn) i)
  obtain ⟨d,hdd,_,V,hv,he⟩ := exact_cover hw hn big (h G hc ne hd' hright big)
  obtain ⟨h1,h2,h3⟩ := mem_data.mp hdd
  obtain ⟨W,hW,hf⟩ := recover_shifts hg hr (by omega) hu hd (by omega) (by rw [hv,h3]; omega) he
  exact ⟨n-d.1,by omega,W,by omega,d.2,by omega,fun i => (hf i).subset⟩


def oddsVec (p : Fin r → ℝ) := fun i => odds (p i)

theorem goal_rigid (hp : Valid p) (hn : t ≤ n) (g : Goal (oddsVec p) n t)
    (hf : Best p t F) : IsBlock t F := by
  have hw (i) : 0 < oddsVec p i := odds_pos (hp i)
  have hu := (cross_iff hn F).mp hf.1
  have h0 (i) := (hp i).1
  have dom : Dom (oddsVec p) n t (fun i => dual (F i)) := by
    intro d hd
    obtain ⟨C,_,hC⟩ := exists_subset_card_eq (show d.1 ≤ (univ : PointSet n).card by
      simpa using (mem_data.mp hd).2.1)
    have m : Model d (fun i => omissions C (d.2 i)) := ⟨C,hC,fun _ => rfl⟩
    have a := hf.2 _ (model_cross hn hd m)
    unfold score at a
    rw [model_measure h0 (mem_data.mp hd).2.1 m,measure_eq h0,value_eq h0 (mem_data.mp hd).2.1] at a
    exact le_of_mul_le_mul_left a (prod_pos fun i _ => pow_pos (h0 i) _)
  obtain ⟨d,hd,_,C,hC,h⟩ := exact_cover hw hn dom (all_cover hw hn g hu dom)
  refine ⟨d,hd,C,hC,fun i => ?_⟩
  simpa only [dual_dual,← dual_omissions] using congrArg dual (h i)

/-- A failure of coverage, including a tuple merely tying the best block.
The preceding dimension already has the full domination property. -/
structure Obstruction (p : Fin r → ℝ) (t n : ℕ) (G : Fin r → Family (n+1)) : Prop where
  prev : Goal (oddsVec p) n t
  size : t ≤ n
  union : UnionBound (n+1-t) G
  ne : ∀ i, (G i).Nonempty
  down : ∀ i, Downward (G i)
  right : ∀ i, Right (G i)
  dom : Dom (oddsVec p) (n+1) t G
  bad : ¬ HasCover t G

theorem induction_step (hr : 2 ≤ r) (hp : Valid p) (ht : 2 ≤ t)
    (hn : t ≤ n)
    (step : ∀ m, ∀ U : Fin r → Family (m+1), Obstruction p t m U → False) :
    Goal (oddsVec p) n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n
    · apply from_right (fun i => odds_pos (hp i)) hr ht hn
      intro G hu ne hd hs hb
      by_contra bad
      exact step n G ⟨ih h,h,hu,ne,hd,hs,hb,bad⟩
    rw [show t = n+1 by omega]
    intro G hu ne hd _
    refine ⟨0,by simp,univ,by simp,fun _ => 0,by simp,?_⟩
    intro i B hB
    choose X hx using ne
    have hh := hu (Function.update X i B) (fun j => by
      by_cases he : j = i
      · subst j; simpa
      simpa [he] using hx j)
    have le : B ⊆ univ.biUnion (Function.update X i B) :=
      fun x h => mem_biUnion.mpr ⟨i,mem_univ _,by simpa⟩
    exact mem_ball.mpr ((card_le_card inter_subset_left).trans
      ((card_le_card le).trans (hh.trans (by omega))))

def NoObstruction : Prop :=
  ∀ r t n : ℕ, 2 ≤ r → 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∀ p : Fin r → ℝ, Valid p → ε ≤ drift p → H r ε ^ 100 ≤ t →
      ∀ U : Fin r → Family (n+1), Obstruction p t n U → False

theorem rigid_of_no_obstruction (h : NoObstruction) : Rigidity := by
  intro r n t hr ht hn ε he p hp hd big F hf
  obtain ⟨θ,hθ,_⟩ := root_unique hr hp (he.trans_le hd)
  have hH : r ≤ H r ε := by exact_mod_cast (cutoff_gaps hr hp hθ he hd).1
  have t2 := (hr.trans hH).trans ((le_self_pow₀ (by omega : 1 ≤ H r ε)
    (show 100 ≠ 0 by decide)).trans big)
  exact goal_rigid hp hn (induction_step hr hp t2 hn
    (fun m => h r t m hr ht ε he p hp hd big)) hf

theorem theorem_one_of_no_obstruction (h : NoObstruction) : TheoremOne :=
  theorem_one_of_rigidity (rigid_of_no_obstruction h)
end CrossMany
