module

public import FW.Singleton

@[expose] public section

/-! The induction above five and reduction from arbitrary rows to shifted downsets. -/
namespace FW
open Finset Cells
noncomputable section
variable {n : ℕ} {F : Fin 3 → Family n}

def Common (F : Fin 3 → Family n) : Prop :=
  ∃ a : ℕ, a ≤ 1 ∧ ∃ C : PointSet n, C.card = 2+3*a ∧ ∀ i, F i = ball C a

def value (n : ℕ) (F : Fin 3 → Family n) := total (e n) (fun i => mass Q (F i))

def Sharp (n : ℕ) := ∀ F : Fin 3 → Family n, UnionBound (n-2) F →
  (∀ i, (F i).Nonempty) → 3 ≤ value n F → Common F

def Ready (n : ℕ) := ∀ F : Fin 3 → Family n, UnionBound (n-2) F →
  (∀ i, (F i).Nonempty) → (∀ i, Downward (F i)) → (∀ i, Right (F i)) →
  3 ≤ value n F → Common F

theorem exponent_range (n : ℕ) : (9:ℝ)/20 ≤ e n ∧ e n < 1 := by
  unfold e exponent
  split
  · norm_num [Exp.real]
  · have : n ≤ 26 := by omega
    interval_cases n <;> norm_num [early,Exp.real]

theorem epos (n : ℕ) : 0 < e n := lt_of_lt_of_le (by norm_num) (exponent_range n).1

theorem ball_dual (C : PointSet n) :
    dual (ball C 0) = star C ∧ dual (ball C 1) = four C := by
  have eq (X : PointSet n) : Xᶜ ∩ C = C \ X := by ext; simp [and_comm]
  constructor
  · ext X; simp [star,eq,sdiff_eq_empty_iff_subset]
  ext X; simp [four,eq]

theorem Common.mass_eq (h : Common F) (i : Fin 3) : mass Q (F i) = P^2 := by
  obtain ⟨a,ha,C,hC,h⟩ := h
  have he := mass_dual P (dual (F i))
  rw [dual_dual,h i] at he
  rw [h i]
  apply he.trans
  interval_cases a
  · rw [(ball_dual C).1,mass_star,hC]
  rw [(ball_dual C).2,mass_four_P hC]

theorem Common.value_eq (h : Common F) : value n F = 3 := by
  have hp := P_pos
  simp [value,total,normPow,h.mass_eq,div_self (pow_pos hp 2).ne']

theorem Sharp.upper (h : Sharp n) (hu : UnionBound (n-2) F) (hne : ∀ i, (F i).Nonempty) :
    value n F ≤ 3 := by
  rcases le_total (value n F) 3 with he|he
  · exact he
  exact (h F hu hne he).value_eq.le

theorem from_ready (hn : 2 ≤ n) (h : Ready n) : Sharp n := by
  intro F hu hne hv
  obtain ⟨G,hr,hu',hd,hs,hg,hm⟩ := shifted_reduction hn (F := fun i => dual (F i))
    ((cross_iff hn _).mpr (by simpa using hu)) (fun i => (hne i).image _)
  simp only [dual_dual] at hr
  have hmass (i) : mass Q (F i) ≤ mass Q (G i) ∧
      (mass Q (F i) = mass Q (G i) ↔ Downward (F i)) := by
    have he := mass_dual P (dual (F i))
    rw [dual_dual] at he
    specialize hm i
    rw [← he,dual_dual] at hm
    exact hm
  have hl := fun i => (hmass i).1
  have hn0 := fun i => mass_nonneg Q_pos.le Q_lt_one.le (F i)
  have hg' := h G hu' hg hs hd (hv.trans (total_mono (epos n).le hn0 hl))
  have df (i) : Downward (F i) := by
    apply (hmass i).2.mp
    apply le_antisymm (hl i)
    by_contra! hlt
    exact (total_strict (epos n) hn0 hl hlt).not_ge (hg'.value_eq.le.trans hv)
  have he : (fun i => closure (F i)) = F := by
    funext i
    apply Subset.antisymm _ (sub_closure _)
    intro X hx
    obtain ⟨Y,hy,hxy⟩ := mem_biUnion.mp hx
    exact df i Y hy X (mem_powerset.mp hxy)
  rw [he] at hr
  obtain ⟨a,ha,hc⟩ := hg'
  exact ⟨a,ha,hr.recover hn hu df hc⟩

theorem absent_ball (C : PointSet n) (a : ℕ) : absent (ball (liftSet C) a) = ball C a := by
  ext X
  rw [mem_absent,mem_ball,liftSet,liftSet,← map_inter,card_map,mem_ball]

theorem present_ball (C : PointSet n) (a : ℕ) : present (ball (liftSet C) a) = ball C a := by
  ext X
  have hh : withLast X ∩ liftSet C = liftSet X ∩ liftSet C := by
    ext i
    by_cases hi : i = Fin.last n
    · subst i; simp
    simp [withLast,hi]
  rw [mem_present,mem_ball,hh,liftSet,liftSet,← map_inter,card_map,mem_ball]

theorem lift_common {G : Fin 3 → Family (n+1)} (he : ∀ i, present (G i) = absent (G i))
    (hc : Common (fun i => absent (G i))) : Common G := by
  obtain ⟨a,ha,C,hC,h⟩ := hc
  refine ⟨a,ha,liftSet C,by rw [liftSet,card_map,hC],fun i => ?_⟩
  have h1 : absent (G i) = ball C a := h i
  conv_lhs => rw [split_family (G i)]
  rw [he,h1]
  conv_rhs => rw [split_family (ball (liftSet C) a),absent_ball,present_ball]

theorem successor (hn : 5 ≤ n) (ih : Sharp n) : Sharp (n+1) := by
  apply from_ready (by omega)
  intro G hc hne hd hr hv
  have hp : ∀ i, (present (G i)).Nonempty := by
    intro i
    by_contra h
    exact (singleton_sum hn hc hne hr h).not_ge hv
  have hs (j : Fin 3) : UnionBound (n-2)
      (fun i => if i = j then present (G i) else absent (G i)) := by
    rw [show n+1-2 = n-2+1 by omega] at hc
    exact hc.sections j
  have ha (i) := (hp i).mono (hd i).nested
  have hb (j) : total (e n) (fun i => if i = j then mass Q (present (G i))
      else mass Q (absent (G i))) ≤ 3 := by
    have h := ih.upper (hs j) (fun i => by split;exact hp i;exact ha i)
    simpa only [value,apply_ite (mass Q)] using h
  have he := step_nonempty hn hr hd hp hb hv
  have hu := hs 0
  simp only [he,ite_self] at hu
  have hm (i) : mass Q (G i) = mass Q (absent (G i)) := by
    rw [mass_split,he]; ring
  simp only [value,hm] at hv
  have hb' := ih.upper hu ha
  have hh := mean_transfer (epos (n+1))
    (show e (n+1) ≤ e n from by
      obtain ⟨_,_,hc⟩ := certified n hn
      exact (domain hc).ex.properties.2.1)
    (fun i => mass_nonneg Q_pos.le Q_lt_one.le (absent (G i))) hb'
  exact lift_common he (ih _ hu ha (hh.2 hv).ge)

end
end FW
