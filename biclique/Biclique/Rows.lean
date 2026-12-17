module
public import Biclique.Hall
@[expose] public section
namespace Biclique.Rows
open Finset
open scoped Classical

variable {I C Γ : Type} [Fintype I] [Fintype C] [Fintype Γ]
  {k n r s E m : ℕ}

/-- The two error allowances bound the exceptional rows and the rounding
error in the quadratic avoidance estimate, respectively. -/
private theorem gap {a q u : ℕ} (hn : 0 < n) (hk : 0 < k)
    (small : 128*r*r*s*E < k) (total : a+q = k)
    (many : k ≤ 4*r*a) (hu : u ≤ n)
    (cover : k*u ≤ (a+E)*n)
    (avoid : a*n^2 ≤ k*u^2 + 2*E*n^2) : 8*r*s*q < k := by
  have h1 : a*n ≤ a*u + 3*E*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [avoid, Nat.mul_le_mul_right u cover,
      Nat.mul_le_mul_left (E*n) hu]
  have h2 : a*q ≤ 4*E*k := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have h3 := Nat.mul_le_mul_left (E*n) (show a ≤ k by omega)
    have h4 := Nat.mul_le_mul_left (a*n) total.le
    linarith only [h3, h4, Nat.mul_le_mul_right k h1, Nat.mul_le_mul_left a cover]
  by_contra! h
  have h3 := Nat.mul_le_mul many h
  have h4 := Nat.mul_le_mul_left (32*r*r*s) h2
  linarith only [h3,h4,Nat.mul_lt_mul_of_pos_right small hk]

private theorem count_groups (g : C → Γ) (hn : Fintype.card Γ = n)
    (size : ∀ j, (univ.filter fun c => g c = j).card*n ≤ k+3*n)
    (err : n*(3+m) ≤ E) (Q : Finset C)
    (J : Finset Γ) (hj : ∀ j ∉ J, (Q.filter fun c => g c = j).card ≤ m) :
    Q.card*n ≤ J.card*k + E*n := by
  have h1 : (Q.filter fun c => g c ∈ J).card*n ≤ J.card*(k+3*n) := by
    rw [← sum_card_fiberwise_eq_card_filter, sum_mul]
    calc
      _ ≤ ∑ _j ∈ J, (k+3*n) := by
        apply sum_le_sum
        intro j _
        exact (Nat.mul_le_mul_right n (card_le_card (filter_subset_filter _
          (subset_univ Q)))).trans (size j)
      _ = _ := by simp
  have h2 : (Q.filter fun c => g c ∉ J).card ≤ n*m := by
    have h : (Q.filter fun c => g c ∉ J) = Q.filter fun c => g c ∈ Jᶜ := by ext; simp
    rw [h, ← sum_card_fiberwise_eq_card_filter]
    calc
      _ ≤ ∑ _j ∈ Jᶜ, m := sum_le_sum fun j h => hj j (mem_compl.mp h)
      _ = Jᶜ.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Jᶜ.card_le_univ.trans_eq hn)
  have h3 := card_filter_add_card_filter_not (s := Q) fun c => g c ∈ J
  linarith only [Nat.mul_le_mul_right n h3.ge,
    h1, Nat.mul_le_mul_right n h2, Nat.mul_le_mul_right n err,
    Nat.mul_le_mul_right n (J.card_le_univ.trans_eq hn)]

omit [Fintype C] in
private theorem sum_cost (picked : I → Finset C) (budget : ∑ i, (picked i).card ≤ 2*k)
    (P : Finset I) {b : ℕ} (hf : ∀ i ∈ P, b ≤ (picked i).card) :
    P.card * b ≤ 2*k := by
  calc
    _ = ∑ _i ∈ P, b := by simp
    _ ≤ ∑ i ∈ P, (picked i).card := sum_le_sum hf
    _ ≤ _ := (sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le (picked i).card)).trans budget

private theorem many_rows (hc : Fintype.card C = k) (hk : 0 < k)
    (allowed picked : I → Finset C)
    (width : ∀ i, 5*k ≤ 6*r*(allowed i).card)
    (budget : ∑ i, (picked i).card ≤ 2*k)
    (dense : (univ.filter fun i => (allowed i \ picked i).card ≤ 4*r).card ≤ 1)
    (free : ∀ i, 0 < (allowed i \ picked i).card)
    {P : Finset I} {Q : Finset C} (size : k < P.card + Q.card)
    (block : ∀ i ∈ P, ∀ c ∈ Q, c ∈ allowed i → c ∈ picked i) :
    k ≤ 4*r*Qᶜ.card := by
  have hq := card_add_card_compl Q
  rw [hc] at hq
  have outside (i) (hi : i ∈ P) : (allowed i \ picked i).card ≤ Qᶜ.card := by
    apply card_le_card
    intro c h
    obtain ⟨ha,hp⟩ := mem_sdiff.mp h
    exact mem_compl.mpr fun h => hp (block i hi c h ha)
  have hp : 4*r < P.card := by
    by_contra! h
    have one : P.card ≤ 1 := by
      refine le_trans (card_le_card ?_) dense
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(outside i hi).trans (by omega)⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    have := outside i hi
    have := free i
    omega
  by_contra! h
  have expensive : P.card*k ≤ 2*r*(2*k) := by
    calc
      _ = ∑ _i ∈ P, k := by simp
      _ ≤ ∑ i ∈ P, 2*r*(picked i).card := by
        apply sum_le_sum
        intro i hi
        have h1 : (allowed i).card ≤ Qᶜ.card + (picked i).card :=
          card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (outside i hi) _)
        linarith only [width i, h, Nat.mul_le_mul_left r h1]
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_univ_sum_of_nonneg
          (fun i => Nat.zero_le (picked i).card)).trans budget)
  linarith only [expensive,Nat.mul_lt_mul_of_pos_right hp hk]

/-- Quantitative assumptions on the menus of the rows of a single second word.
The parameter E counts rows or colors, and m is the cutoff for a group. -/
structure Distribution (g : C → Γ) (allowed : I → Finset C)
    (k n r s E m : ℕ) : Prop where
  rows : Fintype.card I = k
  colors : Fintype.card C = k
  groups : Fintype.card Γ = n
  positive : 0 < n
  small : 128*r*r*s*E < k
  rounding : n*(3+m) ≤ E
  cutoff : 2*k ≤ m*E
  size : ∀ j, (univ.filter fun c => g c = j).card*n ≤ k+3*n
  width : ∀ i, 5*k ≤ 6*r*(allowed i).card
  whole : ∀ i, ∀ c ∈ allowed i, ∀ d, g d = g c → d ∈ allowed i
  avoidance : ∀ J : Finset Γ,
    (univ.filter fun i => ¬ ∃ c ∈ allowed i, g c ∈ J).card*n^2 ≤
      k*Jᶜ.card^2 + E*n^2

/-- Choose m and E for an avoidance error of at most A rows.
This sufficient threshold is independent of the residue class of k. -/
theorem parameters {A : ℕ} (hr : 0 < r) (hs : 0 < s)
    (large : 256*r*r*s*(1 + A + n*(3+1024*r*r*s)) ≤ k) :
    ∃ E m : ℕ, A ≤ E ∧ 128*r*r*s*E < k ∧ n*(3+m) ≤ E ∧ 2*k ≤ m*E := by
  let t := 256*r*r*s
  have ht : 0 < t := by unfold t; positivity
  let E := k/t
  have h : 1 + A + n*(3+1024*r*r*s) ≤ E :=
    (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_comm _ _).trans_le large)
  have h1 : E*t ≤ k := Nat.div_mul_le_self _ _
  have h2 : t ≤ E*t := Nat.le_mul_of_pos_left t (by omega)
  have h3 : k < (E+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self E)
  refine ⟨E,1024*r*r*s,by omega,?_,by omega,?_⟩
  · unfold t at h1 h2 ht
    linarith only [h1,h2,ht]
  · unfold t at h2 h3
    linarith only [h2,h3]

variable {g : C → Γ} {allowed : I → Finset C}

private theorem few_colors (D : Distribution g allowed k n r s E m)
    (picked : I → Finset C)
    (budget : ∑ i, (picked i).card ≤ 2*k)
    {P : Finset I} {Q : Finset C}
    (many : k ≤ 4*r*Qᶜ.card)
    (size : k < P.card + Q.card)
    (block : ∀ i ∈ P, ∀ c ∈ Q, c ∈ allowed i → c ∈ picked i) :
    8*r*s*Q.card < k := by
  have hk := Nat.zero_lt_of_lt D.small
  let J := univ.filter fun j => m ≤ (Q.filter fun c => g c = j).card
  have hq := card_add_card_compl Q
  rw [D.colors] at hq
  have hj := card_add_card_compl J
  rw [D.groups] at hj
  refine gap D.positive hk D.small (by omega) many (show Jᶜ.card ≤ n by omega) ?_ ?_
  · have count := count_groups g D.groups D.size D.rounding Q J (by
      intro j h
      exact le_of_not_ge fun hc => h (mem_filter.mpr ⟨mem_univ _,hc⟩))
    linarith only [count,congrArg (· * n) hq,congrArg (· * k) hj]
  let hits := fun i => ∃ c ∈ allowed i, g c ∈ J
  have expensive : (P.filter hits).card*m ≤ 2*k := by
    apply sum_cost picked budget
    intro i hi
    obtain ⟨hip,c,hc,hj⟩ := mem_filter.mp hi
    refine le_trans (mem_filter.mp hj).2 (card_le_card ?_)
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    exact block i hip d hd (D.whole i c hc d he)
  have hm : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*E from
    lt_of_lt_of_le (by omega) D.cutoff)
  have paid : (P.filter hits).card ≤ E := Nat.le_of_mul_le_mul_right
    (expensive.trans (D.cutoff.trans_eq (Nat.mul_comm _ _))) hm
  have count := card_filter_add_card_filter_not (s := P) hits
  have skip : (P.filter fun i => ¬hits i).card*n^2 ≤ k*Jᶜ.card^2 + E*n^2 :=
    (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (subset_univ P)))).trans
      (D.avoidance J)
  have ha : Qᶜ.card ≤ (P.filter fun i => ¬hits i).card + E := by omega
  linarith only [skip, Nat.mul_le_mul_right (n^2) ha]

/-- A failed matching, with at most one dense and no full row, forces
at least k/(4rs) touched rows on any board with the stated frequencies. -/
theorem right_hall (D : Distribution g allowed k n r s E m)
    (picked : I → Finset C)
    (budget : ∑ i, (picked i).card ≤ 2*k)
    (dense : (univ.filter fun i => (allowed i \ picked i).card ≤ 4*r).card ≤ 1)
    (free : ∀ i, 0 < (allowed i \ picked i).card)
    (failure : ∀ e : I ≃ C, ∃ i, e i ∈ allowed i → e i ∈ picked i)
    (board : Finset I)
    (freq : ∀ c, 3*k ≤ 8*r*s*(board.filter fun i => c ∈ allowed i).card) :
    k ≤ 4*r*s*(board.filter fun i => 0 < (picked i).card).card := by
  obtain ⟨P,Q,hsize,hblock⟩ := rectangle (D.rows.trans D.colors.symm)
    (fun i c => c ∈ allowed i → c ∈ picked i) failure
  rw [D.colors] at hsize
  have many := many_rows D.colors (Nat.zero_lt_of_lt D.small) allowed picked
    D.width budget dense free hsize hblock
  have few := few_colors D picked budget many hsize hblock
  have hp := card_add_card_compl P
  rw [D.rows] at hp
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < Q.card by omega)
  have h : (board.filter fun i => c ∈ allowed i).card ≤
      (board.filter fun i => 0 < (picked i).card).card + Q.card := by
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add ?_
      (show Pᶜ.card ≤ Q.card by omega))
    apply card_le_card
    intro i hi
    obtain ⟨h,hp⟩ := mem_sdiff.mp hi
    obtain ⟨hb,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hb,card_pos.mpr ⟨c,hblock i (notMem_compl.mp hp) c hc ha⟩⟩
  linarith only [freq c, few, Nat.mul_le_mul_left (8*r*s) h]

/-- Extend a prescribed cell by blocking the rest of its row. -/
theorem extend (D : Distribution g allowed k n r s E m)
    (hs : 0 < s)
    (board : Finset I)
    (freq : ∀ c, 3*k ≤ 8*r*s*(board.filter fun i => c ∈ allowed i).card)
    (i : I) (c : C) (hc : c ∈ allowed i) :
    ∃ e : I ≃ C, e i = c ∧ ∀ j, e j ∈ allowed j := by
  have he : 0 < E := lt_of_lt_of_le (Nat.mul_pos D.positive (by omega)) D.rounding
  have bound : 128*r*r*s < k :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ he) D.small
  have large : 4*r*s < k := by
    have h := Nat.mul_le_mul_right s (Nat.le_self_pow (by decide : 2 ≠ 0) r)
    linarith only [h,bound]
  have wide (j) : 4*r < (allowed j).card := by
    by_contra! h
    linarith only [D.width j, Nat.mul_le_mul_left (6*r) h,bound,
      Nat.le_mul_of_pos_right (128*r*r) hs]
  let picked : I → Finset C := fun j => if j = i then (allowed i).erase c else ∅
  have off (j) (h : j ≠ i) : picked j = ∅ := by simp [picked,h]
  have budget : ∑ j, (picked j).card ≤ 2*k := by
    rw [sum_eq_single i]
    · have := (picked i).card_le_univ.trans_eq D.colors
      omega
    · intro j _ h
      simp [off j h]
    · simp
  have dense : (univ.filter fun j => (allowed j \ picked j).card ≤ 4*r).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (card_singleton i).le
    intro j hj
    by_contra h
    have hji := mt mem_singleton.mpr h
    have := (mem_filter.mp hj).2
    simp [off j hji,not_le.mpr (wide j)] at this
  have free (j) : 0 < (allowed j \ picked j).card := by
    by_cases h : j = i
    · subst j
      exact card_pos.mpr ⟨c,mem_sdiff.mpr ⟨hc,by simp [picked]⟩⟩
    · simpa [off j h] using Nat.zero_lt_of_lt (wide j)
  by_contra! fail
  have failure (e : I ≃ C) : ∃ j, e j ∈ allowed j → e j ∈ picked j := by
    by_contra! h
    have he : e i = c := by
      by_contra ne
      exact (h i).2 (by simpa [picked] using And.intro ne (h i).1)
    obtain ⟨j,hj⟩ := fail e he
    exact hj (h j).1
  have ht := right_hall D picked budget dense free failure board freq
  have one : (board.filter fun j => 0 < (picked j).card).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (card_singleton i).le
    intro j hj
    by_contra h
    have := (mem_filter.mp hj).2
    simp [off j (mt mem_singleton.mpr h)] at this
  exact large.not_ge (ht.trans ((Nat.mul_le_mul_left _ one).trans_eq (mul_one _)))

end Biclique.Rows
