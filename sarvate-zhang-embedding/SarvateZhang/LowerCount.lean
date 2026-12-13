module

public import SarvateZhang.Leave

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

noncomputable section

private def tally {V : Type*} (D : Blocks V) (f : Finset V → ℕ) : ℕ :=
  (D.map f).sum

private theorem tally_congr {V : Type*} (D : Blocks V) (f g : Finset V → ℕ)
    (h : ∀ b ∈ D, f b = g b) : tally D f = tally D g := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons b D ih =>
    simp only [tally, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [h b (by simp), ih (fun c hc => h c (by simp [hc]))]

private theorem tally_add {V : Type*} (D : Blocks V) (f g : Finset V → ℕ) :
    tally D (fun b => f b + g b) = tally D f + tally D g := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons b D ih => simp only [tally, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; omega

private theorem tally_sum {V I : Type*} (D : Blocks V) (S : Finset I)
    (f : I → Finset V → ℕ) : tally D (fun b => ∑ i ∈ S, f i b) = ∑ i ∈ S, tally D (f i) := by
  induction D using Multiset.induction_on with
  | empty => simp [tally]
  | cons b D ih => simp only [tally, Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib] at ih ⊢; rw [ih]

private theorem tally_const {V : Type*} (D : Blocks V) (k : ℕ) :
    tally D (fun _ => k) = k * D.card := by
  induction D using Multiset.induction_on with
  | empty => simp [tally]
  | cons b D ih => simp [tally, Nat.mul_comm k, Nat.add_mul, Nat.add_comm]

private theorem tally_filter {V : Type*} (D : Blocks V) (p : Finset V → Prop) [DecidablePred p]
    (f : Finset V → ℕ) : tally (D.filter p) f = tally D (fun b => if p b then f b else 0) := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons b D ih =>
    unfold tally at ih ⊢
    by_cases h : p b <;> simp [h, ih]

private theorem tally_indicator {V : Type*} (D : Blocks V) (p : Finset V → Prop) [DecidablePred p]
    (k : ℕ) : tally D (fun b => if p b then k else 0) = k * (D.filter p).card := by
  rw [← tally_filter, tally_const]

private theorem point_score {V : Type*} [DecidableEq V] (D : Blocks V) (T : Finset V) (x : V) :
    (∑ y ∈ T.erase x, pairMultiplicity D x y) =
      tally D (fun b => if x ∈ b then ((T ∩ b).erase x).card else 0) := by
  classical
  have hp (y : V) : pairMultiplicity D x y = tally D (fun b => if x ∈ b ∧ y ∈ b then 1 else 0) := by
    rw [tally_indicator, one_mul]; rfl
  simp_rw [hp]
  rw [← tally_sum]
  apply tally_congr
  intro b _
  by_cases hx : x ∈ b
  · simp only [hx, true_and, ite_true]
    rw [← Finset.sum_filter]
    have he : (T.erase x).filter (· ∈ b) = (T ∩ b).erase x := by ext y; simp [and_assoc]
    simp [he]
  · simp [hx]

private theorem cross_score {V : Type*} [DecidableEq V] (D : Blocks V) (S T : Finset V)
    (hST : Disjoint S T) :
    (∑ x ∈ S, ∑ y ∈ T.erase x, pairMultiplicity D x y) =
      tally D (fun b => (S ∩ b).card * (T ∩ b).card) := by
  classical
  simp_rw [point_score]
  rw [← tally_sum]
  apply tally_congr
  intro b _
  have he (x : V) (hx : x ∈ S) : (T ∩ b).erase x = T ∩ b :=
    Finset.erase_eq_of_notMem (fun h => Finset.disjoint_left.mp hST hx (Finset.mem_inter.mp h).1)
  rw [Finset.sum_congr rfl (fun x hx => by rw [he x hx]), ← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter]

private theorem internal_score {V : Type*} [DecidableEq V] (D : Blocks V) (T : Finset V) :
    (∑ x ∈ T, ∑ y ∈ T.erase x, pairMultiplicity D x y) =
      tally D (fun b => (T ∩ b).card * ((T ∩ b).card - 1)) := by
  classical
  simp_rw [point_score]
  rw [← tally_sum]
  apply tally_congr
  intro b _
  rw [← Finset.sum_filter]
  have he : T.filter (· ∈ b) = T ∩ b := by ext x; simp
  simp only [he]
  rw [Finset.sum_const_nat (fun x hx => Finset.card_erase_of_mem hx)]

variable {m n s lam : ℕ}

private def olds (i : Fin m) : Finset (OldNew m n s) :=
  Finset.univ.map ⟨fun j : Fin n => Sum.inl (i, j), by simp [Function.Injective]⟩

private def news : Finset (OldNew m n s) := Finset.univ.map Function.Embedding.inr

@[simp] private theorem inl_olds (i : Fin m) (x : Fin m × Fin n) :
    (Sum.inl x : OldNew m n s) ∈ olds i ↔ x.1 = i := by
  rcases x with ⟨g, j⟩
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst (Sum.inl.inj ha)).symm
  · rintro rfl
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

@[simp] private theorem inr_not_olds (i : Fin m) (x : Fin s) :
    (Sum.inr x : OldNew m n s) ∉ olds i := by simp [olds, Finset.mem_map]

@[simp] private theorem inr_news (x : Fin s) : (Sum.inr x : OldNew m n s) ∈ news := by
  simp [news, Finset.mem_map]

@[simp] private theorem inl_not_news (x : Fin m × Fin n) :
    (Sum.inl x : OldNew m n s) ∉ news := by simp [news, Finset.mem_map]

private theorem disjoint_regions (i : Fin m) : Disjoint (olds (n := n) (s := s) i) news := by
  rw [Finset.disjoint_left]
  rintro (x | x) <;> simp

private def meets (i : Fin m) (b : Finset (OldNew m n s)) : Prop :=
  ∃ j : Fin n, Sum.inl (i, j) ∈ b

private def groups (D : Blocks (OldNew m n s)) (i : Fin m) : Blocks (OldNew m n s) := by
  classical exact D.filter (meets i)

private def pureNew (D : Blocks (OldNew m n s)) : Blocks (OldNew m n s) := by
  classical exact D.filter (· ⊆ news)

private def countNew (b : Finset (OldNew m n s)) : ℕ := (news ∩ b).card

private def types (D : Blocks (OldNew m n s)) (i : Fin m) (k : ℕ) : Blocks (OldNew m n s) :=
  (groups D i).filter (fun b => countNew b = k)

/-- Number of leave triples with one point of group i and two new points. -/
def groupEdges (D : Blocks (OldNew m n s)) (i : Fin m) : ℕ := (types D i 2).card

/-- Number of those triples incident with a specified new point. -/
def groupNewDegree (D : Blocks (OldNew m n s)) (i : Fin m) (x : Fin s) : ℕ :=
  vertexMultiplicity (types D i 2) (Sum.inr x)

private theorem local_shape {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    {i : Fin m} {b : Finset (OldNew m n s)} (hb : b ∈ groups D i) :
    (olds i ∩ b).card + countNew b = 3 ∧ countNew b ≤ 2 := by
  classical
  obtain ⟨hb, j, hj⟩ := Multiset.mem_filter.mp hb
  have he : (olds i ∩ b) ∪ (news ∩ b) = b := by
    ext v
    cases v with
    | inr x => simp
    | inl x =>
      simp only [Finset.mem_union, Finset.mem_inter, inl_olds, inl_not_news, false_and, or_false]
      exact ⟨And.right, fun hx => ⟨same_group_of_mem_leave hD hb hx hj, hx⟩⟩
  have hd : Disjoint (olds i ∩ b) (news ∩ b) :=
    (disjoint_regions i).mono Finset.inter_subset_left Finset.inter_subset_left
  have ht := Finset.card_union_of_disjoint hd
  rw [he, isTripleSystem_iff_mem.mp hD.1 b hb] at ht
  have ho : 0 < (olds i ∩ b).card := Finset.card_pos.mpr ⟨Sum.inl (i, j), by simp [hj]⟩
  exact ⟨ht.symm, by unfold countNew; omega⟩

private theorem tally_partition {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (f : Finset (OldNew m n s) → ℕ) :
    tally D f = (∑ i, tally (groups D i) f) + tally (pureNew D) f := by
  classical
  simp only [groups, pureNew, tally_filter]
  rw [← tally_sum, ← tally_add]
  apply tally_congr
  intro b hb
  by_cases h : ∃ x : Fin m × Fin n, Sum.inl x ∈ b
  · obtain ⟨⟨i,j⟩, hj⟩ := h
    have hi : meets i b := ⟨j, hj⟩
    have hn : ¬ b ⊆ news := fun hs => inl_not_news (i, j) (hs hj)
    rw [Finset.sum_eq_single i]
    · simp [hi, hn]
    · intro g _ hgi
      have hg : ¬ meets g b := by
        rintro ⟨k, hk⟩
        exact hgi (same_group_of_mem_leave hD hb hk hj)
      simp [hg]
    · simp
  · have hn : b ⊆ news := by
      rintro (x | x) hx
      · exact (h ⟨x, hx⟩).elim
      · simp
    have hg (i : Fin m) : ¬ meets i b := fun ⟨j, hj⟩ => h ⟨(i, j), hj⟩
    simp [hg, hn]

private theorem group_pair {D : Blocks (OldNew m n s)}
    (x : Fin m × Fin n) (y : OldNew m n s) :
    pairMultiplicity (groups D x.1) (Sum.inl x) y = pairMultiplicity D (Sum.inl x) y := by
  classical
  unfold groups pairMultiplicity
  rw [Multiset.filter_filter]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro b _
  exact ⟨And.left, fun h => ⟨h, ⟨x.2, h.1⟩⟩⟩

private theorem group_new_point_score {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (i : Fin m) (x : Fin s) :
    (∑ y ∈ news.erase (Sum.inr x), pairMultiplicity (groups D i) (Sum.inr x) y) =
      groupNewDegree D i x := by
  classical
  rw [point_score]
  unfold groupNewDegree vertexMultiplicity types
  rw [Multiset.filter_filter, ← one_mul ((Multiset.filter _ _).card), ← tally_indicator]
  apply tally_congr
  intro b hb
  have hs := (local_shape hD hb).2
  by_cases hx : Sum.inr x ∈ b
  · have he : Sum.inr x ∈ news ∩ b := by simp [hx]
    simp only [hx, ite_true, Finset.card_erase_of_mem he]
    by_cases hk : countNew b = 2 <;> simp only [hx, true_and, hk, ite_true, ite_false] <;>
      change countNew b - 1 = _ <;> omega
  · simp [hx]

/-- The mixed pairs at x split between two-old and one-old triples. -/
theorem group_new_incidence {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (i : Fin m) (x : Fin s) :
    n * lam = 2 * vertexMultiplicity (types D i 1) (Sum.inr x) + groupNewDegree D i x := by
  classical
  let G := groups D i
  have hp (y : OldNew m n s) (hy : y ∈ (olds i).erase (Sum.inr x)) :
      pairMultiplicity G (Sum.inr x) y = lam := by
    have hy' := (Finset.mem_erase.mp hy).2
    cases y with
    | inr y => exact (inr_not_olds i y hy').elim
    | inl y =>
      change pairMultiplicity (groups D i) (Sum.inr x) (Sum.inl y) = lam
      rw [pairMultiplicity_comm, show i = y.1 from ((inl_olds i y).mp hy').symm,
        group_pair, hD.2 _ _ (by simp)]
      rfl
  have ht := point_score G (olds i) (Sum.inr x)
  rw [Finset.sum_const_nat hp, Finset.erase_eq_of_notMem (inr_not_olds i x)] at ht
  have hd : (olds (n := n) (s := s) i).card = n := by simp [olds]
  rw [hd] at ht
  rw [ht]
  unfold groupNewDegree vertexMultiplicity types
  rw [Multiset.filter_filter, Multiset.filter_filter, ← tally_indicator,
    ← one_mul ((Multiset.filter _ _).card), ← tally_indicator, ← tally_add]
  apply tally_congr
  intro b hb
  have hs := local_shape hD hb
  rw [Finset.erase_eq_of_notMem (fun h => inr_not_olds i x (Finset.mem_inter.mp h).1)]
  by_cases hx : Sum.inr x ∈ b
  · have hk : 0 < countNew b := Finset.card_pos.mpr ⟨Sum.inr x, by simp [hx]⟩
    rcases (show countNew b = 1 ∨ countNew b = 2 by omega) with h | h <;> simp [hx, h] <;> omega
  · simp [hx]

theorem group_new_degree_odd_of_leave {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (h : OpenClass m n lam) (i : Fin m) (x : Fin s) : groupNewDegree D i x % 2 = 1 := by
  obtain ⟨_, _, hn, hl⟩ := h
  have hp : (n * lam) % 2 = 1 := by
    rw [Nat.mul_mod, show n % 2 = 1 by omega, show lam % 2 = 1 by omega]
  have he := group_new_incidence hD i x
  omega

private theorem sum_new_points (f : OldNew m n s → ℕ) :
    ∑ x ∈ news, f x = ∑ x : Fin s, f (Sum.inr x) := by simp [news]

/-- Summing the group degrees counts each group edge twice. -/
theorem sum_group_new_degree {D : Blocks (OldNew m n s)} (i : Fin m) :
    (∑ x, groupNewDegree D i x) = 2 * groupEdges D i := by
  classical
  let E := types D i 2
  have ht (x : Fin s) : groupNewDegree D i x = tally E (fun b => if Sum.inr x ∈ b then 1 else 0) := by
    rw [tally_indicator, one_mul]
    rfl
  simp_rw [ht]
  rw [← tally_sum, show groupEdges D i = E.card by rfl, ← tally_const]
  apply tally_congr
  intro b hb
  have he := (Multiset.mem_filter.mp hb).2
  have hsum : (∑ x : Fin s, if Sum.inr x ∈ b then (1 : ℕ) else 0) = countNew b := by
    rw [← sum_new_points (fun x => if x ∈ b then (1 : ℕ) else 0), ← Finset.sum_filter]
    have hf : news.filter (· ∈ b) = news ∩ b := by ext x; simp
    simp [hf, countNew]
  rw [hsum, he]

private theorem new_pair_sum {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    {x : OldNew m n s} (hx : x ∈ news) :
    (∑ y ∈ news.erase x, pairMultiplicity D x y) = (s - 1) * lam := by
  have hp (y : OldNew m n s) (hy : y ∈ news.erase x) : pairMultiplicity D x y = lam := by
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_erase.mp hy).2
    exact hD.2 _ _ (Finset.mem_erase.mp hy).1.symm
  rw [Finset.sum_const_nat hp, Finset.card_erase_of_mem hx]
  simp [news]

/-- At each new point the group degrees fit in its new-pair budget. -/
theorem new_vertex_budget {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (x : Fin s) :
    (∑ i, groupNewDegree D i x) ≤ (s - 1) * lam := by
  classical
  have ht := tally_partition hD (fun b =>
    if Sum.inr x ∈ b then ((news ∩ b).erase (Sum.inr x)).card else 0)
  simp_rw [← point_score] at ht
  rw [new_pair_sum hD (inr_news x)] at ht
  simp_rw [group_new_point_score hD] at ht
  omega

theorem group_edges_lower {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (h : OpenClass m n lam) (i : Fin m) : s ≤ 2 * groupEdges D i := by
  rw [← sum_group_new_degree]
  calc
    s = ∑ _ : Fin s, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun x _ => by have := group_new_degree_odd_of_leave hD h i x; omega

theorem group_count_budget {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (h : OpenClass m n lam) (hs : 0 < s) : m ≤ (s - 1) * lam := by
  let x : Fin s := ⟨0, hs⟩
  calc
    m = ∑ _ : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ i, groupNewDegree D i x := Finset.sum_le_sum fun i _ => by
      have := group_new_degree_odd_of_leave hD h i x
      omega
    _ ≤ _ := new_vertex_budget hD x

theorem twice_choose (t : ℕ) : 2 * t.choose 2 = t * (t - 1) := by
  have he : (t * (t - 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h | h
    · simp [h]
    · have : (t - 1) % 2 = 0 := by omega
      simp [this]
  rw [Nat.choose_two_right]
  omega

private theorem group_new_total {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    (∑ x ∈ news, ∑ y ∈ news.erase x, pairMultiplicity (groups D i) x y) = 2 * groupEdges D i := by
  rw [sum_new_points]
  simp_rw [group_new_point_score hD]
  exact sum_group_new_degree i

/-- The residual new-pair budget is exactly the pairs in new-only triples. -/
theorem new_edge_partition {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) :
    lam * s.choose 2 = (∑ i, groupEdges D i) + 3 * (pureNew D).card := by
  classical
  have ht := tally_partition hD (fun b => (news ∩ b).card * ((news ∩ b).card - 1))
  simp_rw [← internal_score] at ht
  have hs : (∑ x ∈ news, ∑ y ∈ news.erase x, pairMultiplicity D x y) = s * ((s - 1) * lam) := by
    rw [Finset.sum_const_nat (fun _ hx => new_pair_sum hD hx)]
    simp [news]
  rw [hs] at ht
  simp_rw [group_new_total hD] at ht
  have hp : pureNew D ≤ D := Multiset.filter_le _ _
  have htotal := sum_pairMultiplicity_ordered (pureNew D) (hD.1.of_le hp) news
    (fun b hb => (Multiset.mem_filter.mp hb).2)
  rw [← Finset.mul_sum, htotal] at ht
  have he : 2 * (lam * s.choose 2) = s * ((s - 1) * lam) := by
    rw [show 2 * (lam * s.choose 2) = lam * (2 * s.choose 2) by ring, twice_choose]; ring
  omega

/-- At two new points no pair can be assigned to a new-only triple. -/
theorem two_new_edge_total {D : Blocks (OldNew m n 2)} (hD : IsLeave lam D) :
    (∑ i, groupEdges D i) = lam := by
  classical
  have he : pureNew D = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb => by
    obtain ⟨hbD, hsub⟩ := Multiset.mem_filter.mp hb
    have ht := Finset.card_le_card hsub
    rw [isTripleSystem_iff_mem.mp hD.1 b hbD] at ht
    have hc : (news : Finset (OldNew m n 2)).card = 2 := by simp [news]
    omega
  have ht := new_edge_partition hD
  rw [he] at ht
  simpa using ht.symm

theorem new_edge_budget {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) :
    (∑ i, groupEdges D i) ≤ lam * s.choose 2 := by
  have := new_edge_partition hD
  omega

theorem new_edge_residual_dvd {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) :
    3 ∣ lam * s.choose 2 - ∑ i, groupEdges D i := by
  refine ⟨(pureNew D).card, ?_⟩
  have := new_edge_partition hD
  omega

private theorem local_block_count {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    (groups D i).card = (types D i 0).card + (types D i 1).card + groupEdges D i := by
  classical
  unfold groupEdges types
  rw [← one_mul (Multiset.card (groups D i)), ← tally_const,
    ← one_mul ((Multiset.filter _ _).card), ← tally_indicator,
    ← one_mul ((Multiset.filter _ _).card), ← tally_indicator,
    ← one_mul ((Multiset.filter _ _).card), ← tally_indicator, ← tally_add, ← tally_add]
  apply tally_congr
  intro b hb
  have hk := (local_shape hD hb).2
  interval_cases (countNew b) <;> simp_all

private theorem local_cross_total {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    lam * n * s = 2 * (types D i 1).card + 2 * groupEdges D i := by
  classical
  have hp (x : OldNew m n s) (hx : x ∈ olds i) :
      (∑ y ∈ news.erase x, pairMultiplicity (groups D i) x y) = s * lam := by
    cases x with
    | inr x => exact (inr_not_olds i x hx).elim
    | inl x =>
      have hi := (inl_olds i x).mp hx
      have hpair (y : OldNew m n s) (hy : y ∈ news) :
          pairMultiplicity (groups D i) (Sum.inl x) y = lam := by
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
        rw [← hi, group_pair, hD.2 _ _ (by simp)]
        rfl
      rw [Finset.erase_eq_of_notMem (inl_not_news x), Finset.sum_const_nat hpair]
      simp [news]
  have ht := cross_score (groups D i) (olds i) news (disjoint_regions i)
  rw [Finset.sum_const_nat hp] at ht
  have hc : (olds (n := n) (s := s) i).card = n := by simp [olds]
  rw [hc] at ht
  rw [show lam * n * s = n * (s * lam) by ring, ht]
  unfold groupEdges types
  rw [← tally_indicator, ← tally_indicator, ← tally_add]
  apply tally_congr
  intro b hb
  obtain ⟨hs, hk⟩ := local_shape hD hb
  change (olds i ∩ b).card * countNew b = _
  interval_cases (countNew b) <;> simp_all

private theorem local_old_total {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    lam * n.choose 2 = 3 * (types D i 0).card + (types D i 1).card := by
  classical
  let S := olds (n := n) (s := s) i
  have hc : S.card = n := by simp [S, olds]
  have hp (x : OldNew m n s) (hx : x ∈ S) :
      (∑ y ∈ S.erase x, pairMultiplicity (groups D i) x y) = (n - 1) * lam := by
    have hpair (y : OldNew m n s) (hy : y ∈ S.erase x) : pairMultiplicity (groups D i) x y = lam := by
      obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
      cases x with
      | inr x => exact (inr_not_olds i x hx).elim
      | inl x =>
        cases y with
        | inr y => exact (inr_not_olds i y hyS).elim
        | inl y =>
          have hi := (inl_olds i x).mp hx
          have hj := (inl_olds i y).mp hyS
          rw [← hi, group_pair, hD.2 _ _ hne.symm]
          simp [leaveMultiplicity, hi, hj]
    rw [Finset.sum_const_nat hpair, Finset.card_erase_of_mem hx, hc]
  have ht := internal_score (groups D i) S
  rw [Finset.sum_const_nat hp, hc] at ht
  have he : tally (groups D i) (fun b => (S ∩ b).card * ((S ∩ b).card - 1)) =
      6 * (types D i 0).card + 2 * (types D i 1).card := by
    unfold types
    rw [← tally_indicator, ← tally_indicator, ← tally_add]
    apply tally_congr
    intro b hb
    obtain ⟨hs, hk⟩ := local_shape hD hb
    change (olds i ∩ b).card * ((olds i ∩ b).card - 1) = _
    interval_cases (countNew b) <;> simp_all
  have h2 : 2 * (lam * n.choose 2) = n * ((n - 1) * lam) := by
    rw [show 2 * (lam * n.choose 2) = lam * (2 * n.choose 2) by ring, twice_choose]; ring
  omega

/-- Using at most all within-group pairs leaves a lower bound on group edges. -/
theorem old_pair_budget {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    lam * n * s ≤ lam * (n * (n - 1)) + 2 * groupEdges D i := by
  have hc := local_cross_total hD i
  have ho := local_old_total hD i
  have ht : lam * (n * (n - 1)) = 2 * (lam * n.choose 2) := by rw [← twice_choose]; ring
  omega

/-- The pair contributions of each group together are a multiple of three. -/
theorem group_pair_congruence {D : Blocks (OldNew m n s)} (hD : IsLeave lam D) (i : Fin m) :
    3 ∣ lam * (n.choose 2 + n * s) + groupEdges D i := by
  refine ⟨(groups D i).card, ?_⟩
  have hc := local_cross_total hD i
  have ho := local_old_total hD i
  rw [Nat.mul_add, ← Nat.mul_assoc, local_block_count hD]
  omega

/-- The quadratic that must be nonnegative at any working size. -/
def extraPolynomial (m n z : ℤ) : ℤ := z * (z - 1) - m * n * (z - n + 1)

/-- The ordered pair budget gives the polynomial exclusion over integers. -/
theorem extra_polynomial_nonneg_of_leave {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (hl : 0 < lam) (hn : 0 < n) : 0 ≤ extraPolynomial m n s := by
  unfold extraPolynomial
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun i _ => old_pair_budget hD i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hb := Nat.mul_le_mul_left 2 (new_edge_budget hD)
  rw [show 2 * (lam * s.choose 2) = lam * (2 * s.choose 2) by ring, twice_choose] at hb
  have ht : lam * (m * n * s) ≤ lam * (m * (n * (n - 1)) + s * (s - 1)) := by
    calc
      _ = m * (lam * n * s) := by ring
      _ ≤ m * (lam * (n * (n - 1))) + 2 * ∑ i, groupEdges D i := hs
      _ ≤ m * (lam * (n * (n - 1))) + lam * (s * (s - 1)) := Nat.add_le_add_left hb _
      _ = _ := by ring
  have hnat := Nat.le_of_mul_le_mul_left ht hl
  by_cases hs0 : 0 < s
  · have hz := (show ((m * n * s : ℕ) : ℤ) ≤ ↑(m * (n * (n - 1)) + s * (s - 1)) by exact_mod_cast hnat)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ s by omega)] at hz
    linarith only [hz, show (s : ℤ) * (s - 1) - (m : ℤ) * n * (s - n + 1) =
      (m : ℤ) * (n * (n - 1)) + s * (s - 1) - m * n * s by ring]
  · have hs0' : s = 0 := by omega
    subst s
    have h1 : 0 ≤ (m : ℤ) := by positivity
    have h2 : 0 ≤ (n : ℤ) := by positivity
    have h3 : 0 ≤ (n : ℤ) - 1 := by omega
    simpa using (show 0 ≤ (0 : ℤ) * (0 - 1) - (m : ℤ) * n * (0 - n + 1) by
      convert mul_nonneg (mul_nonneg h1 h2) h3 using 1; ring)

#print axioms group_new_incidence
#print axioms group_new_degree_odd_of_leave
#print axioms sum_group_new_degree
#print axioms new_vertex_budget
#print axioms group_edges_lower
#print axioms group_count_budget
#print axioms new_edge_partition
#print axioms two_new_edge_total
#print axioms new_edge_budget
#print axioms old_pair_budget
#print axioms extra_polynomial_nonneg_of_leave
#print axioms group_pair_congruence
#print axioms new_edge_residual_dvd

end

end SarvateZhang
