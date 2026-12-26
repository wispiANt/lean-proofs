module

public import KSStability

@[expose] public section
open Finset KS KSAttachment
namespace KSRandom
noncomputable section
variable {U : Type} [Fintype U] [DecidableEq U]

theorem rev_free (E : U → U → Prop) (v : U) :
    v ∈ D (rev E) ↔ ¬ Hit E v := by
  rw [mem_D,hit_iff_increment]
  obtain ⟨lo,hi⟩ := nu_dropCol E v
  constructor
  · rintro ⟨M,m,eq,free⟩ inc
    have h : Matching (rev (dropCol E v)) M :=
      ⟨fun a ha => ⟨m.edge _ ha,free a ha⟩,m.left,m.right⟩
    have b := h.le_nu
    rw [nu_rev] at eq b
    omega
  · intro no
    obtain ⟨M,h,eq⟩ := maximum (rev (dropCol E v))
    rw [nu_rev] at eq
    refine ⟨M,⟨fun a ha => (h.edge _ ha).1,h.left,h.right⟩,?_,fun a ha => (h.edge _ ha).2⟩
    rw [nu_rev]
    omega

def target (v : U) (s : Finset (U × U)) := D (net (s \ col v)) ×ˢ ({v} : Finset U)

theorem mix_drop (v : U) (s t : Finset (U × U)) :
    dropCol (net (mix (col v) s t)) v = net (s \ col v) := by
  funext i j
  by_cases h : j = v <;> simp [dropCol, net,h]

theorem mix_edge (v i : U) (s t : Finset (U × U)) :
    net (mix (col v) s t) i v ↔ (i,v) ∈ t := by simp [net]

theorem rev_zero (v : U) (s t : Finset (U × U)) :
    v ∈ D (rev (net (mix (col v) s t))) ↔ Disjoint (target v s) t := by
  rw [rev_free,disjoint_left]
  unfold Hit
  rw [mix_drop]
  constructor
  · intro h
    rintro ⟨x,j⟩ hx e
    obtain ⟨dx,jv⟩ := mem_product.mp hx
    change j ∈ ({v} : Finset U) at jv
    obtain rfl := mem_singleton.mp jv
    exact h ⟨x,(mix_edge _ _ _ _).mpr e,mem_D.mp dx⟩
  · rintro h ⟨x,e,d⟩
    exact h (a := (x,v)) (mem_product.mpr ⟨mem_D.mpr d,mem_singleton_self _⟩)
      ((mix_edge _ _ _ _).mp e)

theorem star_zero (p : ℝ) (v : U) (s : Finset (U × U)) :
    avg p (fun t => ind (v ∈ D (rev (net (mix (col v) s t))))) =
      (1-p)^rows (s \ col v) := by
  simp_rw [rev_zero]
  rw [avg_zero]
  simp [target,rows]

def lost (v : U) (s : Finset (U × U)) (i : U) :=
  D (net (s \ col v)) \ D (net (mix (col v) s {(i,v)}))

def touch (v : U) (s : Finset (U × U)) := v ∈ nbr (net s) (D (net s))

theorem touch_two (v : U) (s t : Finset (U × U))
    (h : touch v (mix (col v) s t)) : 2 ≤ (target v s ∩ t).card := by
  unfold touch at h
  rw [nbr_D_iff_compatible,mix_drop] at h
  obtain ⟨x,y,ne,ex,ey,M,m,eq,f⟩ := h
  apply one_lt_card.mpr
  refine ⟨(x,v),mem_inter.mpr ⟨mem_product.mpr ⟨?_,mem_singleton_self _⟩,
    (mix_edge _ _ _ _).mp ex⟩,(y,v),mem_inter.mpr ⟨mem_product.mpr ⟨?_,mem_singleton_self _⟩,
    (mix_edge _ _ _ _).mp ey⟩,fun e => ne (congrArg Prod.fst e)⟩
  · exact mem_D.mpr ⟨M,m,eq,fun a ha => (f a ha).1⟩
  · exact mem_D.mpr ⟨M,m,eq,fun a ha => (f a ha).2⟩

theorem missed_pair (v : U) (s t : Finset (U × U))
    (h : 2 ≤ (target v s ∩ t).card) (no : ¬ touch v (mix (col v) s t)) :
    ∃ x y, y ∈ (lost v s x).erase x ∧ (x,v) ∈ t ∧ (y,v) ∈ t := by
  obtain ⟨⟨x,j⟩,a,⟨y,k⟩,b,ne⟩ := one_lt_card.mp h
  simp only [mem_inter,target,mem_product,mem_singleton] at a b
  obtain ⟨⟨dx,hj⟩,ex⟩ := a
  subst j
  obtain ⟨⟨dy,hk⟩,ey⟩ := b
  subst k
  have xy : x ≠ y := by rintro rfl; exact ne rfl
  refine ⟨x,y,mem_erase.mpr ⟨xy.symm,mem_sdiff.mpr ⟨dy,?_⟩⟩,ex,ey⟩
  intro surv
  have hit : Exposed (dropCol (net (mix (col v) s {(x,v)})) v) x := by
    rw [mix_drop]; exact mem_D.mp dx
  have compat := single_hit ((mix_edge v x s {(x,v)}).mpr (mem_singleton_self _))
    (by intro i e; simpa using (mix_edge _ _ _ _).mp e) hit (mem_D.mp surv)
  rw [mix_drop] at compat
  apply no
  rw [touch,nbr_D_iff_compatible,mix_drop]
  exact ⟨x,y,xy,(mix_edge _ _ _ _).mpr ex,(mix_edge _ _ _ _).mpr ey,compat⟩

def pairCost (v : U) (s : Finset (U × U)) :=
  ∑ i, ((lost v s i).erase i).card

theorem pair_upper {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (v : U) (s : Finset (U × U)) :
    avg p (fun t => ind (2 ≤ (target v s ∩ t).card) - ind (touch v (mix (col v) s t))) ≤
    p^2 * pairCost v s := by
  let f := fun i j (t : Finset (U × U)) =>
    ind (cylinder {(i,v),(j,v)} ∅ t)
  let g := fun i (t : Finset (U × U)) => ∑ j ∈ (lost v s i).erase i, f i j t
  have non (i j : U) (t) : 0 ≤ f i j t := (ind_bounds _).1
  have pos (i t) : 0 ≤ g i t := sum_nonneg fun j _ => non i j t
  refine (avg_mono hp hp' (g := fun t => ∑ i, g i t) ?_).trans ?_
  · intro t
    have z := sum_nonneg (s := univ) (fun i _ => pos i t)
    by_cases h : 2 ≤ (target v s ∩ t).card
    · rw [ind_yes h]
      by_cases a : touch v (mix (col v) s t)
      · rwa [ind_yes a,sub_self]
      rw [ind_no a,sub_zero]
      obtain ⟨x,y,hy,ex,ey⟩ := missed_pair v s t h a
      refine le_trans ?_ (single_le_sum (fun i _ => pos i t) (mem_univ x))
      refine le_trans ?_ (single_le_sum (fun j _ => non x j t) hy)
      exact (ind_yes (show cylinder {(x,v),(y,v)} ∅ t from ⟨insert_subset ex (singleton_subset_iff.mpr ey), by simp⟩)).symm.le
    rw [ind_no h]
    exact (sub_le_self _ (ind_bounds _).1).trans z
  rw [avg_sum,pairCost,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i _
  unfold g
  rw [avg_sum]
  calc
    _ = ∑ _j ∈ (lost v s i).erase i, p^2 := by
      apply sum_congr rfl
      intro j hj
      have ne : (i,v) ≠ (j,v) := fun e => (mem_erase.mp hj).1 (congrArg Prod.fst e.symm)
      unfold f
      rw [avg_cyl p _ _ (by simp),card_pair ne,card_empty,pow_zero,mul_one]
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

def sole (v i : U) (t : Finset (U × U)) :=
  cylinder {(i,v)} ((col v).erase (i,v)) t

theorem sole_iff (v i : U) (t : Finset (U × U)) :
    sole v i t ↔ t ∩ col v = {(i,v)} := by
  simp only [sole,cylinder,singleton_subset_iff,disjoint_left]
  constructor
  · rintro ⟨h,d⟩
    ext j
    rw [mem_inter,mem_singleton]
    exact ⟨fun a => by_contra fun ne => d (mem_erase.mpr ⟨ne,a.2⟩) a.1,
      by rintro rfl; exact ⟨h,by simp⟩⟩
  · intro h
    have a (j) : j ∈ t ∧ j ∈ col v ↔ j = (i,v) := by rw [← mem_inter,h,mem_singleton]
    exact ⟨((a _).mpr rfl).1,fun j hj e => (mem_erase.mp hj).1
      ((a j).mp ⟨e,(mem_erase.mp hj).2⟩)⟩

theorem pair_lower {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (v : U) (s : Finset (U × U)) :
    p*(1-p)^Fintype.card U * pairCost v s ≤
      avg p (fun t => |(rows (s \ col v) : ℝ) - rows (mix (col v) s t)|) := by
  let f := fun i t => ind (sole v i t) * ((lost v s i).erase i).card
  calc
    _ ≤ ∑ i, avg p (f i) := by
      rw [pairCost,Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro i _
      unfold f sole
      rw [avg_mul_right,avg_cyl p _ _ (by simp),card_singleton,pow_one,
        card_erase_of_mem (show (i,v) ∈ col v by simp),card_col]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (sub_le_self _ hp) (Nat.sub_le _ _)) hp)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← avg_sum]
      apply avg_mono hp hp'
      intro t
      by_cases h : ∃ i, sole v i t
      · obtain ⟨i,hi⟩ := h
        rw [sum_eq_single_of_mem i (mem_univ _)]
        · unfold f
          rw [ind_yes hi, one_mul]
          have eq : mix (col v) s t = mix (col v) s {(i,v)} := by
            rw [mix,mix,(sole_iff _ _ _).mp hi,inter_eq_left.mpr
              (singleton_subset_iff.mpr (show (i,v) ∈ col v by simp))]
          rw [eq]
          have sub : D (net (mix (col v) s {(i,v)})) ⊆ D (net (s \ col v)) := by
            rw [← mix_drop v s {(i,v)}]
            exact D_delete_cols _ (· ≠ v)
          have H := (card_le_card (erase_subset i (lost v s i))).trans_eq
            (card_sdiff_of_subset sub)
          apply le_trans _ (le_abs_self _)
          unfold rows
          rw [← Nat.cast_sub (card_le_card sub)]
          exact Nat.cast_le.mpr H
        intro j _ ne
        have no : ¬sole v j t := fun hj => ne (congrArg Prod.fst (singleton_injective
          (((sole_iff _ _ _).mp hj).symm.trans ((sole_iff _ _ _).mp hi))))
        exact mul_eq_zero_of_left (ind_no no) _
      · push Not at h
        simp only [f,ind_no (h _),zero_mul,sum_const_zero,abs_nonneg]

def probTwo (p : ℝ) (k : ℕ) := 1 - (1-p)^k - k*p*(1-p)^(k-1)

theorem local_error {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (v : U) (s : Finset (U × U)) :
    |avg p (fun t => ind (touch v (mix (col v) s t))) - probTwo p (rows (s \ col v))| ≤
      p / (1-p)^Fintype.card U *
      avg p (fun t => |(rows (s \ col v) : ℝ) - rows (mix (col v) s t)|) := by
  have ht : probTwo p (rows (s \ col v)) =
      avg p (fun t => ind (2 ≤ (target v s ∩ t).card)) := by
    rw [avg_two]
    simp [probTwo,rows,target]
  have le (t : Finset (U × U)) : ind (touch v (mix (col v) s t)) ≤
      ind (2 ≤ (target v s ∩ t).card) := by
    by_cases h : touch v (mix (col v) s t)
    · rw [ind_yes h, ind_yes (touch_two v s t h)]
    exact (ind_no h).le.trans (ind_bounds _).1
  rw [ht,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (avg_mono hp hp'.le le)),← avg_sub]
  refine (pair_upper hp hp'.le v s).trans ?_
  have q : 0 < (1-p)^Fintype.card U := pow_pos (sub_pos.mpr hp') _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_lower hp hp'.le v s) (div_nonneg hp q.le))
  exact le_of_eq (by field_simp)

theorem sum_error {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    (∑ v : U, avg p (fun s => |avg p (fun t => ind (touch v (mix (col v) s t))) -
       probTwo p (rows (s \ col v))|)) ≤
    p / (1-p)^Fintype.card U * changeSum p (rows (U := U)) := by
  rw [changeSum,mul_sum]
  apply sum_le_sum
  intro v _
  refine (avg_mono hp hp'.le (local_error hp hp' v)).trans ?_
  rw [avg_mul]
  have eq (s t : Finset (U × U)) : mix (col v) s t \ col v = s \ col v := by
    ext x
    by_cases h : x.2 = v <;> simp [h]
  have h := resample p (col v) (fun s => |(rows (s \ col v) : ℝ) - rows s|)
  simp_rw [eq] at h
  rw [h]

theorem sum_ind (S : Finset U) : (∑ i, ind (i ∈ S)) = S.card := by
  classical
  have h : (∑ i, ind (i ∈ S)) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by
    apply sum_congr rfl; intro i _; by_cases h : i ∈ S <;> simp [ind,h]
  rw [h, ← sum_filter]
  simp

#print axioms sum_error
end
end KSRandom
