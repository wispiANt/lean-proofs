module

public import Weighted.Cover

@[expose] public section

open Finset
namespace Weighted
variable {n : ℕ} {H : Family n} {C : ℝ}

lemma degree_le (H : Family n) (x : Fin n) : deg H x ≤ delta H :=
  Finset.le_sup (mem_univ x)

lemma degree_sum (H : Family n) (S : PointSet n) :
    ∑ x ∈ S, deg H x ≤ #S * delta H := by
  simpa using sum_le_sum (s := S) (fun i _ => degree_le H i)

lemma regular_delta {S : PointSet n} {r : ℕ} (hs : supp H ⊆ S)
    (ne : S.Nonempty) (reg : ∀ i ∈ S, deg H i = r) : delta H = r := by
  obtain ⟨i,hi⟩ := ne
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ((reg i hi) ▸ degree_le H i)
  by_cases hj : j ∈ S
  · exact (reg _ hj).le
  have : H.filter (fun X => j ∈ X) = ∅ :=
    filter_false_of_mem fun T ht jt => hj (hs (in_supp ht jt))
  simp [deg,this]

lemma six_bound (h : TripleSystem H) {S : PointSet n}
    (sz : #S = 6) (sub : supp H ⊆ S) :
    #H ≤ 10 ∧ (#H = 10 → ∀ T ∈ S.powersetCard 3, T ∈ H ↔ S \ T ∉ H) := by
  let G := H.image (fun T => S \ T)
  have m : ∀ T ∈ H, T ⊆ S := fun T ht => (in_supp ht).trans sub
  have c : #G = #H := by
    apply card_image_of_injOn
    intro T ht U hu e
    simpa only [Finset.sdiff_sdiff_eq_self (m T ht), Finset.sdiff_sdiff_eq_self (m U hu)]
      using congrArg (fun X => S \ X) e
  have d : Disjoint H G := by
    apply disjoint_left.mpr
    intro T ht hg
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hg
    exact h.meet _ ht U hu (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  have a : H ∪ G ⊆ S.powersetCard 3 := by
    intro T ht
    rcases mem_union.mp ht with ht|ht
    · exact mem_powersetCard.mpr ⟨m _ ht,h.size _ ht⟩
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset (m _ hu),sz,h.size _ hu]⟩
  have b := card_le_card a
  rw [card_union_of_disjoint d,c,card_powersetCard,sz] at b
  change #H + #H ≤ 20 at b
  refine ⟨by omega,fun e T ht => ⟨fun t u => h.meet _ t _ u
    (disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i),fun u => ?_⟩⟩
  have eq := eq_of_subset_of_card_le a (by
    rw [card_union_of_disjoint d,c,e,card_powersetCard,sz]; decide)
  rw [← eq] at ht
  rcases mem_union.mp ht with t|t
  · exact t
  obtain ⟨U,hu,rfl⟩ := mem_image.mp t
  rw [Finset.sdiff_sdiff_eq_self (m _ hu)] at u
  contradiction

lemma total (h : TripleSystem H) {S : PointSet n} (sub : supp H ⊆ S) :
    ∑ i ∈ S, deg H i = #H * 3 := by
  rw [incidences]
  have e : ∀ T ∈ H, #(S ∩ T) = 3 := fun T ht => by
    rw [inter_eq_right.mpr ((in_supp ht).trans sub),h.size _ ht]
  rw [sum_congr rfl e,sum_const,smul_eq_mul]

lemma rank_three_classify (n7 : 7 ≤ n) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (size : ∀ T ∈ H, #T = 3) (meet : Cross H H)
    (att : 7 - 3*C ≤ score C H) : Plane H ∨ C = 3/2 ∧ Six H := by
  unfold score at att
  have pos : 0 < score C H := by unfold score; linarith
  have enough : ∀ m : ℕ, #H ≤ 2 * delta H → #H ≤ delta H + m → 5 ≤ m := by
    intro m a b
    by_contra! sm
    have u : (#H : ℝ) ≤ 2 * (delta H : ℝ) := by exact_mod_cast a
    have v : (#H : ℝ) ≤ (delta H : ℝ) + 4 := by exact_mod_cast (by omega : #H ≤ delta H + 4)
    by_cases e : 4 ≤ delta H
    · have w : (4:ℝ) ≤ delta H := by exact_mod_cast e
      nlinarith
    have w : (delta H : ℝ) ≤ 3 := by exact_mod_cast (by omega : delta H ≤ 3)
    unfold score at pos
    by_cases c : 2 ≤ C
    · nlinarith [Nat.cast_nonneg (α := ℝ) (delta H)]
    nlinarith
  have h : TripleSystem H := by
    refine ⟨size,meet,?_⟩
    intro x y
    by_contra! q
    have cov : ∀ T ∈ H, x ∈ T ∨ y ∈ T := fun T ht => or_iff_not_imp_left.mpr (q T ht)
    have ub : #H ≤ 2 * delta H := by
      have u : side H x ⊆ H.filter (fun T => y ∈ T) := by
        intro T ht
        obtain ⟨t,xt⟩ := side_mem.mp ht
        exact mem_filter.mpr ⟨t,q T t xt⟩
      have e : deg H x + #(side H x) = #H := card_filter_add_card_filter_not (fun T => x ∈ T)
      have l : #(side H x) ≤ deg H y := card_le_card u
      have := degree_le H x
      have := degree_le H y
      omega
    have big : ∀ i, 5 ≤ #(side H i) := by
      intro i
      have e : deg H i + #(side H i) = #H := card_filter_add_card_filter_not (fun T => i ∈ T)
      have := degree_le H i
      exact enough _ ub (by omega)
    obtain ⟨z,xz,yz,hz⟩ := triangle_of_cover meet size cov big
    have tri : 2 * #H ≤ deg H x + deg H y + deg H z := by
      unfold deg
      rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,
        mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro T ht
      have := cov _ ht
      have := hz _ ht
      split_ifs <;> grind
    have l : 2 * (#H : ℝ) ≤ 3 * delta H := by
      have := degree_le H x
      have := degree_le H y
      have := degree_le H z
      exact_mod_cast (by omega : 2 * #H ≤ 3 * delta H)
    unfold score at pos
    nlinarith [Nat.cast_nonneg (α := ℝ) (delta H)]
  by_cases hs : 7 ≤ #(supp H)
  · left
    apply h.plane hs
    intro x hx y hy
    by_contra un
    obtain ⟨sev,Z,sub,sz,low⟩ := h.missing hs hx hy un
    have s := total h (Subset.rfl : supp H ⊆ supp H)
    rw [← sum_sdiff sub, sum_congr (s₁ := Z) rfl low,sum_const,smul_eq_mul,sz] at s
    have l := degree_sum H (supp H \ Z)
    rw [card_sdiff_of_subset sub,sz,sev] at l
    have v : (#H : ℝ) * 3 ≤ 4 * delta H + 6 := by
      exact_mod_cast (by omega : #H * 3 ≤ 4 * delta H + 6)
    have w := degree_sum H (supp H)
    rw [total h (Subset.rfl),sev] at w
    have u : (#H : ℝ) * 3 ≤ 7 * delta H := by exact_mod_cast w
    by_cases e : 3 ≤ delta H
    · have d : (3:ℝ) ≤ delta H := by exact_mod_cast e
      nlinarith
    have d : (delta H : ℝ) ≤ 2 := by exact_mod_cast (by omega : delta H ≤ 2)
    nlinarith
  right
  obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ (supp H))
    (by omega : #(supp H) ≤ 6) (by simpa using (show 6 ≤ n by omega))
  obtain ⟨b,eq⟩ := six_bound h sz sub
  have l := degree_sum H S
  rw [total h sub,sz] at l
  have u : (#H : ℝ) ≤ 2 * delta H := by exact_mod_cast (by omega : #H ≤ 2 * delta H)
  have v : (#H : ℝ) ≤ 10 := by exact_mod_cast b
  have c : C < 2 := by
    unfold score at pos
    nlinarith [Nat.cast_nonneg (α := ℝ) (delta H)]
  have d : (5:ℝ) ≤ delta H := by nlinarith
  have ce : C = 3/2 := by nlinarith
  have he : #H = 10 := by exact_mod_cast (show (#H : ℝ) = 10 by nlinarith)
  have de : delta H = 5 := by exact_mod_cast (show (delta H : ℝ) = 5 by nlinarith)
  refine ⟨ce,S,sz,sub,he,?_,eq he⟩
  apply (sum_eq_sum_iff_of_le (fun i (_ : i ∈ S) => (degree_le H i).trans de.le)).mp
  rw [total h sub,he,sum_const,smul_eq_mul,sz]

theorem rank_three (n7 : 7 ≤ n) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (size : ∀ T ∈ H, #T = 3) (meet : Cross H H) :
    score C H ≤ 7 - 3*C ∧
      (score C H = 7 - 3*C ↔ Plane H ∨ C = 3/2 ∧ Six H) := by
  have rev : Plane H ∨ C = 3/2 ∧ Six H → score C H = 7 - 3*C := by
    rintro (p|⟨rfl,S,sz,sub,b,reg,-⟩)
    · have d := regular_delta (Subset.rfl : supp H ⊆ supp H)
        (card_pos.mp (by rw [p.seven]; decide)) p.regular
      rw [score,d,p.lines]; push_cast; ring
    rw [score,b,regular_delta sub (card_pos.mp (by rw [sz]; decide)) reg]
    norm_num
  have fwd := rank_three_classify n7 lo hi size meet
  exact ⟨le_of_not_gt fun g => g.ne (rev (fwd g.le)).symm,
    fun e => fwd e.ge,rev⟩
end Weighted
