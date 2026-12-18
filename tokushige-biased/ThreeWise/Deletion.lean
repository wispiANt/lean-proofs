module

public import ThreeWise.Divisible

@[expose] public section

open Finset
namespace ThreeWise
variable {n u : ℕ} {E : Family (n+1)} {X Y Z : Finset (Fin n)}

theorem proper_upper (he : Normal E) (hy : Y ∈ lower E) (hs : X ⊂ Y) : X ∈ upper E := by
  obtain ⟨i,hi,hx⟩ := (ssubset_iff_of_subset hs.1).mp hs
  have hit : i.castSucc ∈ liftSet Y := (mem_map' Fin.castSuccEmb).mpr hi
  have h := he.right _ (mem_lower.mp hy) _ hit _ (Fin.castSucc_lt_last i) (last_not _)
  apply mem_upper.mpr
  apply he.down _ h
  apply insert_subset_insert
  intro j hj
  refine mem_erase.mpr ⟨?_,map_subset_map.mpr hs.1 hj⟩
  rintro rfl
  exact hx ((mem_map' Fin.castSuccEmb).mp hj)

theorem lower_cross (hc : Cross (u+1) E E E) :
    Cross (u+1) (lower E) (lower E) (lower E) := by
  intro X hx Y hy Z hz
  have h := hc _ (mem_lower.mp hx) _ (mem_lower.mp hy) _ (mem_lower.mp hz)
  rwa [liftSet,liftSet,liftSet,← map_union,← map_union,card_map] at h

private theorem tight_pair (he : Normal E) (hc : Cross (u+1) E E E)
    (hx : X ∈ lower E) (hy : Y ∈ lower E) (hz : Z ∈ lower E)
    (ht : (X ∪ Y ∪ Z).card = u+1) : X ∉ upper E ∧ Disjoint X Y := by
  have h := section_cross hc
  constructor
  · intro hx'
    have := h X hx' Y hy Z hz
    omega
  refine disjoint_left.mpr ?_
  intro i hi hj
  have hh := h _ (proper_upper he hx (erase_ssubset hi)) _ hy _ hz
  have eq : X.erase i ∪ Y = X ∪ Y := by
    ext j
    simp only [mem_union,mem_erase]
    grind
  rw [eq] at hh
  omega

def part (E : Family (n+1)) (P : ℕ → Prop) [DecidablePred P] :=
  (lower E).filter fun X => X ∈ upper E ∨ P X.card

variable (P : ℕ → Prop) [DecidablePred P]

theorem part_down (he : Normal E) : Down (part E P) := by
  intro A ha B hb
  obtain ⟨hl,hu⟩ := mem_filter.mp ha
  apply mem_filter.mpr
  refine ⟨(lower_normal he).down A hl B hb,?_⟩
  by_cases h : A ⊆ B
  · rwa [Subset.antisymm hb h]
  exact Or.inl (proper_upper he hl ⟨hb,h⟩)

theorem part_right (he : Normal E) : Right (part E P) := by
  intro A ha i hi j hij hj
  obtain ⟨hl,hu⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨(lower_normal he).right A hl i hi j hij hj,?_⟩
  rcases hu with h|h
  · exact Or.inl (upper_right he.right A h i hi j hij hj)
  right
  rw [card_insert_of_notMem (by simp [hj]),card_erase_of_mem hi,
    Nat.sub_add_cancel (card_pos.mpr ⟨_,hi⟩)]
  exact h

theorem part_cross (he : Normal E) (hc : Cross (u+1) E E E)
    (hP : ∀ a b c, P a → P b → P c → a+b+c ≠ u+1) :
    Cross u (part E P) (part E P) (part E P) := by
  intro A ha B hb C hd
  obtain ⟨a,pa⟩ := mem_filter.mp ha
  obtain ⟨b,pb⟩ := mem_filter.mp hb
  obtain ⟨c,pc⟩ := mem_filter.mp hd
  by_contra! ht
  have eq := le_antisymm (lower_cross hc A a B b C c) ht
  obtain ⟨h1,d1⟩ := tight_pair he hc a b c eq
  obtain ⟨h2,d2⟩ := tight_pair he hc b c a (by rwa [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl])
  obtain ⟨h3,d3⟩ := tight_pair he hc c a b (by rwa [show C ∪ A ∪ B = A ∪ B ∪ C by ac_rfl])
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d3.symm,d2⟩),
    card_union_of_disjoint d1] at eq
  exact hP _ _ _ (pa.resolve_left h1) (pb.resolve_left h2) (pc.resolve_left h3) eq

theorem part_union (E : Family (n+1)) :
    part E P ∪ part E (fun i => ¬P i) = lower E := by
  ext X
  simp only [part,mem_filter,mem_union]
  tauto

theorem part_inter (he : Normal E) :
    part E P ∩ part E (fun i => ¬P i) = upper E := by
  ext X
  have hs : X ∈ upper E → X ∈ lower E := fun h => upper_subset he.down h
  simp only [part,mem_filter,mem_inter]
  tauto

theorem part_sum (he : Normal E) :
    (part E P).card + (part E (fun i => ¬P i)).card = E.card := by
  rw [← card_union_add_card_inter,part_union,part_inter P he,section_card]

theorem part_anti (he : Normal E) {A B : Family n}
    (h : A ∪ B = lower E) (h' : A ∩ B = upper E)
    (hn : X ∉ B) (hy : Y ∈ A) (hs : X ⊂ Y) : False := by
  have hit : Y ∈ lower E := h ▸ mem_union.mpr (Or.inl hy)
  have hu := proper_upper he hit hs
  rw [← h'] at hu
  exact hn (mem_inter.mp hu).2

variable {t a b : ℕ} {A B : Family n}

private theorem cap_order (he : Normal E) (hu : A ∪ B = lower E) (hi : A ∩ B = upper E)
    (ha : A = ball (initial n (t+3*a)) a) (hb : B = ball (initial n (t+3*b)) b)
    (hna : t+3*a ≤ n) (hnb : t+3*b ≤ n) : b ≤ a := by
  by_contra! lt
  let U := initial n (t+3*a)
  let V := initial n (t+3*b)
  have sub : U ⊆ V := by
    intro i h
    simp only [U,V,initial,mem_filter,mem_univ,true_and] at h ⊢
    omega
  obtain ⟨R,hr,er⟩ := exists_subset_card_eq
    (show a ≤ U.card by rw [initial_card hna]; omega)
  have hsize : b-a+2 ≤ (V \ U).card := by
    rw [card_sdiff_of_subset sub,initial_card hnb,initial_card hna]
    omega
  obtain ⟨T,ht,et⟩ := exists_subset_card_eq hsize
  obtain ⟨S,hs,es⟩ := exists_subset_card_eq (show b-a+1 ≤ T.card by omega)
  obtain ⟨ht',hd⟩ := subset_sdiff.mp ht
  have ds : Disjoint S U := Disjoint.mono_left hs hd
  have dr : Disjoint R S := Disjoint.mono_left hr ds.symm
  have dr' : Disjoint R T := Disjoint.mono_left hr hd.symm
  have hn : R ∪ S ∉ B := by
    rw [hb,mem_ball,inter_eq_left.mpr (union_subset (hr.trans sub) (hs.trans ht')),
      card_union_of_disjoint dr]
    omega
  have hm : R ∪ T ∈ A := by
    rw [ha,mem_ball]
    have e : (R ∪ T) ∩ U = R := by
      ext i
      have h1 : i ∈ R → i ∈ U := fun h => hr h
      have h2 : i ∈ T → i ∉ U := fun h => disjoint_left.mp hd h
      simp only [mem_inter,mem_union]
      tauto
    rw [e,er]
  have hss : R ∪ S ⊂ R ∪ T := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨union_subset_union (Subset.refl _) hs,?_⟩
    intro eq
    have := congrArg card eq
    rw [card_union_of_disjoint dr,card_union_of_disjoint dr'] at this
    omega
  exact part_anti he hu hi hn hm hss

theorem D_pos (n t : ℕ) : 0 < D n t :=
  lt_of_lt_of_le (Nat.mul_pos (by positivity : 0 < 2^(n-t-3*0)) (S_positive (t+3*0) 0))
    (radius_le (by omega))

theorem value_step (ht : t ≤ n) (ha : 3*a ≤ n-t) : value (n+1) t a = 2*value n t a := by
  unfold value
  rw [show n+1-t-3*a = n-t-3*a+1 by omega,pow_succ]
  ring

theorem D_step (ht : t ≤ n) (hm : (n+1-t)%3 ≠ 0) : D (n+1) t = 2*D n t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    have ha' := mem_radii.mp ha
    have h : 3*a ≤ n-t := by omega
    rw [value_step ht h]
    exact Nat.mul_le_mul_left _ (radius_le h)
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (radii n t) ⟨0,by simp⟩ (value n t)
  change D n t = _ at he
  have ht' := mem_radii.mp ha
  rw [he,← value_step ht ht']
  exact radius_le (by omega)

def SingleBound (n t : ℕ) :=
  ∀ E : Family n, Right E → Down E → Cross (n-t) E E E →
    E.card ≤ D n t ∧ (E.card = D n t → SingleForm t E)

private theorem part_step (ht : t ≤ n) (hm : (n+1-t)%3 ≠ 0)
    (ih : SingleBound n t) (he : Normal E) (hc : Cross (n+1-t) E E E) :
    E.card ≤ D (n+1) t ∧ (E.card = D (n+1) t → SingleForm t E) := by
  let P := fun i => 3*i < n+1-t
  let Q := fun i => ¬ P i
  have hc' : Cross (n-t+1) E E E := by rwa [show n-t+1 = n+1-t by omega]
  obtain ⟨la,ea⟩ := ih (part E P) (part_right _ he) (part_down _ he)
    (part_cross _ he hc' (by unfold P; intros; omega))
  obtain ⟨lb,eb⟩ := ih (part E Q) (part_right _ he) (part_down _ he)
    (part_cross _ he hc' (by unfold Q P; intros; omega))
  have hs : (part E P).card + (part E Q).card = E.card := part_sum P he
  rw [D_step ht hm]
  refine ⟨by omega,fun eq => ?_⟩
  obtain ⟨a,ha,va,fa⟩ := ea (by omega)
  obtain ⟨b,hb,_,fb⟩ := eb (by omega)
  rw [mem_radii] at ha hb
  have hu : part E P ∪ part E Q = lower E := part_union P E
  have hi : part E P ∩ part E Q = upper E := part_inter P he
  have ab := cap_order he hu hi fa fb (by omega) (by omega)
  have ba := cap_order he (by rw [union_comm]; exact hu : part E Q ∪ part E P = lower E)
    (by rw [inter_comm]; exact hi) fb fa (by omega) (by omega)
  have e := le_antisymm ab ba
  subst b
  rw [fa,fb,union_idempotent] at hu
  rw [fa,fb,inter_self] at hi
  exact ⟨a,mem_radii.mpr (by omega),by rw [value_step ht ha,va,D_step ht hm],
    free_lift (by omega) hu.symm (hi.symm.trans hu)⟩

theorem shifted_single (ht : 0 < t) (htn : t ≤ n) : SingleBound n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro E hr hd hc
    rcases E.eq_empty_or_nonempty with h|⟨X,hx⟩
    · rw [h,card_empty]
      exact ⟨Nat.zero_le _,fun he => ((D_pos _ _).ne he).elim⟩
    have he : Normal E := ⟨hr,hd,hd X hx _ (empty_subset _)⟩
    by_cases hm : (n+1-t)%3 = 0
    · exact divisible ht htn hm he hc
    have hn : t ≤ n := by omega
    exact part_step hn hm (ih hn) he hc

end ThreeWise
