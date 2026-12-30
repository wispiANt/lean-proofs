module
public import Mathlib.Tactic.Linarith
public import HY.ExchangeCount
public import HY.IncidenceLocal

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T e A B : Finset α}
  {E : Finset (Finset α)} {x y w : α}

theorem twin_priv (d : Twin E T w A B) : priv E T w = {A,B} := by
  ext f
  simp only [priv,star,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨hf,wf⟩,p⟩
    exact d.only hf ⟨d.a.1,wf,(private_iff d.a.1 wf).mp p⟩
  · rintro (rfl|rfl)
    · exact ⟨⟨d.ha,d.a.2.1⟩,(private_iff d.a.1 d.a.2.1).mpr d.a.2.2⟩
    exact ⟨⟨d.hb,d.b.2.1⟩,(private_iff d.b.1 d.b.2.1).mpr d.b.2.2⟩

theorem twin_of_pair (S : State V E T) (wt : w ∈ T)
    (fr : freq (profile E T w) 1 = 2) :
    ∃ A B, Twin E T w A B ∧ (feeders E T A).card ≤ (feeders E T B).card := by
  have cp : (priv E T w).card = 2 := ((S.spec (S.opt.1 wt)).2.2 1 (by decide)).symm.trans fr
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp cp
  have a : A ∈ priv E T w := by rw [eq]; simp
  have b : B ∈ priv E T w := by rw [eq]; simp
  obtain ⟨a,pa⟩ := mem_filter.mp a
  obtain ⟨ha,wa⟩ := mem_filter.mp a
  obtain ⟨b,pb⟩ := mem_filter.mp b
  obtain ⟨hb,wb⟩ := mem_filter.mp b
  have d : Twin E T w A B := by
    refine ⟨ha,hb,ab,⟨wt,wa,(private_iff wt wa).mp pa⟩,
      ⟨wt,wb,(private_iff wt wb).mp pb⟩,?_⟩
    intro f hf fa fb
    by_contra! no
    obtain ⟨q,qt,qf⟩ := S.opt.2.1 f hf
    have wf : w ∈ f := (no q qt qf) ▸ qf
    have fp : f ∈ priv E T w := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hf,wf⟩,(private_iff wt wf).mpr no⟩
    simp [eq,fa,fb] at fp
  rcases le_total (feeders E T A).card (feeders E T B).card with ab|ba
  · exact ⟨A,B,d,ab⟩
  exact ⟨B,A,d.symm,ba⟩

theorem twin_dark (S : State V E T) (d : Twin E T w A B) : w ∉ lamps E T := by
  intro hw
  obtain ⟨C,c⟩ := mem_lamps.mp hw
  have eq := (light_iff S.opt d.a.1).mp c
  have sz := congrArg card eq
  rw [twin_priv d,card_pair d.ne,card_singleton] at sz
  contradiction

theorem twin_feeders (S : State V E T) (d : Twin E T w A B) :
    (feeders E T A).card ∈ List.range 9 := by
  have dark := twin_dark S d
  have red0 : red E T A = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨ya,yl⟩ := mem_inter.mp hy
    exact dark ((d.a.2.2 y (lamps_sub yl) ya) ▸ yl)
  have j := (private_iff d.a.1 d.a.2.1).mpr d.a.2.2
  rw [List.mem_range,feeders_card S.lin d.ha]
  have sum : (∑ z ∈ A \ T, ((incoming E T z).card - lightBit E T A)) ≤ ∑ _z ∈ A \ T, 2 := by
    refine sum_le_sum fun z hz => ?_
    obtain ⟨za,zt⟩ := mem_sdiff.mp hz
    have lt := incoming_lt S d.ha za zt j red0
    rw [(S.spec ((S.five A d.ha).1 za)).2.2 _ (by decide)] at lt
    have ub := (card_le_card (filter_subset (fun f => mult T f = 1) (star E z))).trans
      (S.bd z ((S.five A d.ha).1 za))
    omega
  simp [outside_card S d.ha,j] at sum
  omega

theorem double_pair (d : Double T e w x) : e ∩ T = {w,x} := by
  ext y
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · exact fun h => d.2.2.2.2.2 _ h.2 h.1
  rintro (rfl|rfl)
  · exact ⟨d.1,d.2.2.2.1⟩
  exact ⟨d.2.1,d.2.2.2.2.1⟩

theorem neighbor_card (S : State V E T) (d : Twin E T w A B) :
    (neighbors E T w).card = ((star E w).filter fun f => mult T f = 2 ∧ red E T f = 1).card := by
  have dark := twin_dark S d
  have get : ∀ x ∈ neighbors E T w, ∃ e ∈ E, Double T e w x :=
    fun _ hx => (mem_filter.mp hx).2.2
  choose g hg dg using get
  refine card_bij g ?_ (fun x hx y hy eq => (dg x hx).other (eq.symm ▸ dg y hy)) ?_
  · intro x hx
    have dbl := dg x hx
    have lit : x ∈ lamps E T := mem_lamps.mpr (mem_filter.mp hx).2.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg x hx,dbl.1⟩,?_,?_⟩
    · rw [mult,double_pair dbl,card_pair dbl.2.2.1]
    refine card_eq_one.mpr ⟨x,?_⟩
    ext y
    rw [mem_singleton,mem_inter]
    constructor
    · rintro ⟨ye,yl⟩
      exact (dbl.2.2.2.2.2 _ (lamps_sub yl) ye).resolve_left (fun eq => dark (eq ▸ yl))
    rintro rfl
    exact ⟨dbl.2.1,lit⟩
  intro e he
  obtain ⟨he,m,r⟩ := mem_filter.mp he
  obtain ⟨he,we⟩ := mem_filter.mp he
  obtain ⟨x,xe⟩ := card_eq_one.mp r
  have xel : x ∈ e ∩ lamps E T := by rw [xe]; simp
  obtain ⟨xe',xl⟩ := mem_inter.mp xel
  have wx : w ≠ x := fun eq => dark (eq.symm ▸ xl)
  have pair : ({w,x} : Finset α) = e ∩ T := eq_of_subset_of_card_le
    (insert_subset (mem_inter.mpr ⟨we,d.a.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr
      ⟨xe',lamps_sub xl⟩))) (by rw [card_pair wx]; exact m.le)
  have dbl : Double T e w x := by
    refine ⟨we,xe',wx,d.a.1,lamps_sub xl,fun q qt qe => ?_⟩
    have hq := mem_inter.mpr ⟨qe,qt⟩
    rwa [← pair,mem_insert,mem_singleton] at hq
  have hx : x ∈ neighbors E T w := mem_filter.mpr ⟨lamps_sub xl,mem_lamps.mp xl,e,he,dbl⟩
  exact ⟨x,hx,common_edge_unique S.lin (hg x hx) he wx (dg x hx).1 we (dg x hx).2.1 xe'⟩

theorem pair_lower (S : State V E T) :
    -(2 * exchangePrice) * ((mates E T w).card : ℤ) ≤ pairTerm E T w := by
  unfold pairTerm
  dsimp only
  by_cases hw : w ∈ T ∧ freq (profile E T w) 1 = 2
  · rw [ite_eq_left hw]
    obtain ⟨A,B,d,ord⟩ := twin_of_pair S hw.1 hw.2
    have spec := S.spec (S.opt.1 hw.1)
    have rr : (neighbors E T w).card ∈ List.range (freq (profile E T w) 2 + 1) := by
      rw [neighbor_card S d,List.mem_range,Nat.lt_succ_iff,spec.2.2 2 (by decide)]
      exact card_le_card fun f hf =>
        mem_filter.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2.1⟩
    have bc := twin_bounds S.five S.opt S.bd d
    dsimp only at bc
    have kc := pair_check _ spec.1 hw.2 _ (twin_feeders S d) _ (twin_feeders S d.symm)
      ord _ rr _ (List.mem_range.mpr (Nat.lt_succ_of_le bc.1))
      (fun ha => ⟨(bc.2 ha).1,fun eq => Nat.sub_le_iff_le_add.mp ((bc.2 ha).2 eq)⟩)
    have pc : (∑ f ∈ star E w, if mult T f = 1 then
        privatePrice (profile E T w) (feeders E T f).card else 0) =
        privatePrice (profile E T w) (feeders E T A).card +
        privatePrice (profile E T w) (feeders E T B).card := by
      rw [← sum_filter,show (star E w).filter (fun f => mult T f = 1) = {A,B}
        from twin_priv d,sum_pair d.ne]
    have nc : (∑ f ∈ star E w, if mult T f = 2 ∧ red E T f = 1 then
        neighborPrice (profile E T w) else 0) =
        ((neighbors E T w).card : ℤ) * neighborPrice (profile E T w) := by
      rw [← sum_filter,neighbor_card S d,sum_const,nsmul_eq_mul]
    rw [sum_add_distrib,pc,nc,mates_eq d]
    unfold twoCost at kc
    rw [neg_mul,mul_right_comm (2 : ℤ)]
    omega
  rw [ite_eq_right hw]
  exact mul_nonpos_of_nonpos_of_nonneg (by decide) (by omega)

theorem double_le_freq (S : State V E T) (xt : x ∈ T) :
    (doublesAt E T x).card ≤ freq (profile E T x) 2 := by
  rw [(S.spec (S.opt.1 xt)).2.2 2 (by decide)]
  refine card_le_card fun f hf => ?_
  obtain ⟨hf,y,d⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,d.1⟩,by rw [mult,double_pair d,card_pair d.2.2.1]⟩

theorem third_pos (a : ℕ) : 0 ≤ thirdPrice a := by
  unfold thirdPrice
  dsimp only
  split_ifs <;> decide

theorem marked_payment (S : State V E T) (he : e ∈ E) (m : Marked E T e) :
    (∑ x ∈ e, exchangeTerm E T x e) ≤ -(6 * exchangePrice) := by
  obtain ⟨u,v,A,B,z,d,a,b,za,zb⟩ := m
  have hm : Marked E T e := ⟨u,v,A,B,z,d,a,b,za,zb⟩
  have third := third_bound S.five S.lin S.opt he d hm
  have := double_le_freq S a.1
  have := double_le_freq S b.1
  have diff : ((feeders E T e).card : ℤ) - 2 * ((freq (profile E T u) 2 : ℤ) - 1) +
      (((feeders E T e).card : ℤ) - 2 * ((freq (profile E T v) 2 : ℤ) - 1)) ≤ 0 := by omega
  have ub := mul_nonpos_of_nonpos_of_nonneg diff (third_pos (feeders E T e).card)
  rw [add_mul] at ub
  have sub : e ∩ T ⊆ e := inter_subset_left
  rw [← sum_subset sub (fun x xe no => by
      have xt : x ∉ T := fun h => no (mem_inter.mpr ⟨xe,h⟩)
      simp [exchangeTerm,xt]),double_pair d,sum_pair d.2.2.1]
  simp only [exchangeTerm,a.1,b.1,hm,↓reduceIte]
  omega


theorem exchange_upper (S : State V E T) :
    (∑ x ∈ V, ∑ e ∈ star E x, exchangeTerm E T x e) ≤
      -(2 * exchangePrice) * ((3 * (markedEdges E T).card : ℕ) : ℤ) := by
  have incidence : (∑ x ∈ V, ∑ e ∈ star E x, exchangeTerm E T x e) =
      ∑ e ∈ E, ∑ x ∈ e, exchangeTerm E T x e := by
    simp only [star,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f hf => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (S.five f hf).1]
  rw [incidence]
  calc
    _ ≤ ∑ e ∈ E, (if Marked E T e then -(6 * exchangePrice) else 0) := by
      refine sum_le_sum fun f hf => ?_
      by_cases m : Marked E T f
      · rw [ite_eq_left m]
        exact marked_payment S hf m
      simp [exchangeTerm,m]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,markedEdges]
      push_cast
      rw [mul_comm,← mul_assoc]
      congr 1

theorem exchange_le (h : Five V E) (l : Linear E) (bd : Bounded V E 3) (supp : support E = V) :
    (∑ T ∈ minima V E, ∑ x ∈ V, ∑ e ∈ star E x, exchangeTerm E T x e) ≤
      ∑ T ∈ minima V E, ∑ x ∈ V, pairTerm E T x := by
  have state : ∀ T ∈ minima V E, State V E T :=
    fun T ht => ⟨h,l,bd,supp,mem_minima.mp ht⟩
  calc
    _ ≤ ∑ T ∈ minima V E, -(2 * exchangePrice) * ((3 * (markedEdges E T).card : ℕ) : ℤ) :=
      sum_le_sum fun T ht => exchange_upper (state T ht)
    _ = ∑ U ∈ minima V E, ∑ w ∈ V, -(2 * exchangePrice) * ((mates E U w).card : ℤ) := by
      simp only [← mul_sum,← Nat.cast_sum]
      rw [exchange_count h l,← mul_sum]
    _ ≤ _ := sum_le_sum fun U hu => sum_le_sum fun _ _ => pair_lower (state U hu)

end HenningYeo.Prices
