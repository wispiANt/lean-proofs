module

public import BollobasScott.RankFour

@[expose] public section

/-! Reductions using concentrated extensions and the cost of assigning separated vertices. -/

namespace BollobasScott
open Finset

/-- For each fixed positive density, the guarantee on graphs having a
nonempty core with that density of short extensions. -/
def ConcentratedGood (k s r h : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
      M ≤ H.card → (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) →
      (∃ T : Finset V, T.Nonempty ∧ δ * H.card < ((extensions H h T).card : ℝ)) →
      Feasible k H (ε * H.card)

theorem good_iff_concentrated {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hsr : s ≤ r) (hh : 1 ≤ h) (hr : r ≤ 2*h+1) :
    Good k s r ↔ ConcentratedGood k s r h := by
  constructor
  · intro g ε hε _ _
    obtain ⟨M,hg⟩ := g ε hε
    exact ⟨M,fun V _ _ H hm hsize _ => hg V H hm hsize⟩
  · intro g ε hε
    obtain ⟨δ,hδ,M,small⟩ := core_positive hk hs hsr hh hr ε hε
    obtain ⟨N,big⟩ := g ε hε δ hδ
    refine ⟨max M N, fun V _ _ H hm hsize => ?_⟩
    by_cases high : ∃ T : Finset V, T.Nonempty ∧ δ * H.card < ((extensions H h T).card : ℝ)
    · exact big V H ((le_max_right _ _).trans hm) hsize high
    · exact small V H ((le_max_left _ _).trans hm) hsize
        (fun T ht => le_of_not_gt fun hx => high ⟨T,ht,hx⟩)

end BollobasScott

namespace BollobasScott.Hub
open Finset
noncomputable section

/-- Rank four restricted to hypergraphs with two linear-degree vertices and a linear
family of short extensions (equivalent to `Good 2 1 4` by `four_iff_several`). -/
def SeveralHeavy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Hypergraph X), M ≤ H.card →
    (∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4) →
    (∃ T : Finset X, T.Nonempty ∧ δ*H.card < ((extensions H 2 T).card : ℝ)) →
    (∃ v w, v ≠ w ∧ δ*H.card < (Reserve.degree H v : ℝ) ∧
      δ*H.card < (Reserve.degree H w : ℝ)) → Feasible 2 H (ε*H.card)

theorem four_iff_several : Good 2 1 4 ↔ SeveralHeavy := by
  constructor
  · intro g ε hε _ _
    obtain ⟨M,h⟩ := g ε hε
    exact ⟨M,fun X _ _ H hm hs _ _ => h X H hm hs⟩
  intro g
  apply (good_iff_concentrated (h := 2) le_rfl le_rfl (by decide) (by decide) (by decide)).mpr
  intro ε hε δ hδ
  obtain ⟨η,hη,N,h⟩ := one_heavy_four_epsilon hε
  obtain ⟨M,hg⟩ := g ε hε (min δ η) (lt_min hδ hη)
  refine ⟨max M N,?_⟩
  rintro X _ _ H hm hs ⟨T,hT,hl⟩
  obtain ⟨v,hv⟩ := hT
  have hd : δ*H.card < (Reserve.degree H v : ℝ) := by
    refine hl.trans_le (Nat.cast_le.mpr (card_le_card ?_))
    intro e he
    obtain ⟨he,hsub,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,hsub hv⟩
  by_cases high : ∃ w, w ≠ v ∧ η*H.card < (Reserve.degree H w : ℝ)
  · obtain ⟨w,hw,hw'⟩ := high
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left δ η) (Nat.cast_nonneg H.card (α := ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right δ η) (Nat.cast_nonneg H.card (α := ℝ))
    exact hg X H (by omega) hs ⟨T,⟨v,hv⟩,h₁.trans_lt hl⟩
      ⟨v,w,Ne.symm hw,h₁.trans_lt hd,h₂.trans_lt hw'⟩
  exact h X H v (by omega) hs fun w hw => le_of_not_gt fun h' => high ⟨w,hw,h'⟩

end
end BollobasScott.Hub

/-! ## Reserving independent vertices in a large family of one-vertex extensions -/
namespace BollobasScott.Reserve
open Finset
variable {V : Type} [DecidableEq V]

/-- The vertices completing T to an edge. Simplicity gives one edge per leaf. -/
def leaves [Fintype V] (H : Hypergraph V) (T : Finset V) :=
  univ.filter fun v => v ∉ T ∧ insert v T ∈ H

theorem leaves_bounds [Fintype V] (H : Hypergraph V) (T : Finset V) :
    (extensions H 2 T).card ≤ 1 + (leaves H T).card ∧ (leaves H T).card ≤ H.card := by
  have sub : extensions H 2 T ⊆ {T} ∪ (leaves H T).image (fun v => insert v T) := by
    intro e he
    obtain ⟨he,ht,hd⟩ := mem_filter.mp he
    by_cases h : (e \ T).card = 0
    · rw [card_sdiff_of_subset ht] at h
      exact mem_union_left _ (mem_singleton.mpr (eq_of_subset_of_card_le ht (by omega)).symm)
    obtain ⟨v,hv⟩ := card_eq_one.mp (show (e \ T).card = 1 by omega)
    have hn := (mem_sdiff.mp (show v ∈ e \ T by rw [hv]; simp)).2
    have hvt : insert v T = e := by rw [← singleton_union, ← hv, sdiff_union_of_subset ht]
    exact mem_union_right _ (mem_image.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,hn,hvt.symm ▸ he⟩,hvt⟩)
  refine ⟨(card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by simp) card_image_le)), ?_⟩
  apply card_le_card_of_injOn (fun v => insert v T)
  · exact fun v hv => (mem_filter.mp hv).2.2
  · intro v hv w _ eq
    change insert v T = insert w T at eq
    have h : v ∈ insert w T := by rw [← eq]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (mem_filter.mp hv).2.1

theorem incidence_bound {H : Hypergraph V} (S : Finset V) {r : ℕ}
    (hr : ∀ e ∈ H, e.card ≤ r) : ∑ v ∈ S, degree H v ≤ r * H.card := by
  simp only [degree,card_filter]
  rw [sum_comm,mul_comm]
  refine le_trans (b := ∑ _e ∈ H, r) (sum_le_sum fun e he => ?_) (by simp)
  rw [← card_filter]
  exact (card_le_card fun v hv => (mem_filter.mp hv).2).trans (hr e he)

private def closed (H : Hypergraph V) (v : V) :=
  {v} ∪ (H.filter fun e => v ∈ e).biUnion id

private theorem greedy {H : Hypergraph V} {r L : ℕ} (S : Finset V)
    (hr : ∀ e ∈ H, e.card ≤ r) (hd : ∀ v ∈ S, degree H v ≤ L) :
    ∃ U ⊆ S, separated H U ∧ S.card ≤ U.card * (1 + L*r) := by
  classical
  let F := S.powerset.filter (separated H)
  have hF : F.Nonempty := ⟨∅, by simp [F,separated]⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image F card hF
  obtain ⟨hs,hsep⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hs
  have cover : S ⊆ U.biUnion (closed H) := by
    intro v hv
    by_contra hn
    have hvu : v ∉ U := fun h => hn (mem_biUnion.mpr ⟨v,h,mem_union_left _ (mem_singleton_self _)⟩)
    have larger : separated H (insert v U) := by
      intro e he
      by_cases hve : v ∈ e
      · have hsub : e ∩ insert v U ⊆ {v} := by
          intro w hw
          obtain ⟨hw,hi⟩ := mem_inter.mp hw
          rcases mem_insert.mp hi with h | h
          · exact mem_singleton.mpr h
          · exact (hn (mem_biUnion.mpr ⟨w,h,mem_union_right _ (mem_biUnion.mpr
              ⟨e,mem_filter.mpr ⟨he,hw⟩,hve⟩)⟩)).elim
        exact (card_le_card hsub).trans (by simp)
      · apply le_trans (card_le_card ?_) (hsep e he)
        intro w hw
        obtain ⟨hw,hi⟩ := mem_inter.mp hw
        exact mem_inter.mpr ⟨hw,(mem_insert.mp hi).resolve_left (by rintro rfl; contradiction)⟩
    have := hmax (insert v U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hus),larger⟩)
    rw [card_insert_of_notMem hvu] at this
    omega
  refine ⟨U,hus,hsep,?_⟩
  calc
    _ ≤ ∑ v ∈ U, (closed H v).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _v ∈ U, (1 + L*r) := by
      refine sum_le_sum fun v hv => (card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _e ∈ H.filter (fun e => v ∈ e), r :=
          sum_le_sum fun e he => hr e (mem_filter.mp he).1
        _ = degree H v * r := by simp [degree]
        _ ≤ _ := Nat.mul_le_mul_right _ (hd v (hus hv))
    _ = _ := by simp

/-- Quantitative extraction. At most rm/(L+1) leaves have degree above L.
A maximal separated subset covers the others by neighborhoods of size ≤ 1+Lr. -/
theorem extract [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hr : ∀ e ∈ H, e.card ≤ r) (T : Finset V) (L : ℕ) :
    ∃ U ⊆ leaves H T, separated H U ∧ (∀ v ∈ U, degree H v ≤ L) ∧ U.card ≤ H.card ∧
      (L+1) * (extensions H 2 T).card ≤
        (L+1) * (1 + U.card * (1 + L*r)) + r * H.card := by
  let S := (leaves H T).filter fun v => degree H v ≤ L
  have hd : ∀ v ∈ S, degree H v ≤ L := fun _ hv => (mem_filter.mp hv).2
  obtain ⟨U,hu,hsep,hcover⟩ := greedy S hr hd
  have hs : S ⊆ leaves H T := filter_subset _ _
  have hu' := hu.trans hs
  obtain ⟨hlo,hhi⟩ := leaves_bounds H T
  refine ⟨U,hu',hsep,fun v hv => hd v (hu hv),(card_le_card hu').trans hhi,?_⟩
  have high : (L+1) * (leaves H T \ S).card ≤ r * H.card := by
    refine le_trans ?_ (incidence_bound (leaves H T \ S) hr)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => Nat.lt_of_not_ge fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
  have htot := card_sdiff_add_card_eq_card hs
  have ub : (extensions H 2 T).card ≤ 1 + U.card * (1 + L*r) + (leaves H T \ S).card := by omega
  exact (Nat.mul_le_mul_left (L+1) ub).trans (by rw [mul_add]; exact Nat.add_le_add_left high _)

end BollobasScott.Reserve

/-! ## Fractional assignment and its weighted test

A row of the assignment matrix is a probability distribution. The weighted
test is homogeneous, so weights may be arbitrary nonnegative reals. -/
namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {V : Type} {k : ℕ}

def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {z | (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, z i = 1}

def pureRow (j : Fin k) (i : Fin k) : ℝ := if j = i then 1 else 0

theorem pure_mem (j : Fin k) : pureRow j ∈ simplex k := by
  refine ⟨fun i => ?_, by simp [pureRow]⟩
  unfold pureRow
  split <;> simp

theorem compact_simplex (k : ℕ) : IsCompact (simplex k) := by
  have h : IsCompact {z : Fin k → ℝ | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  exact h.inter_right (isClosed_eq
    (continuous_finsetSum univ (f := fun (i : Fin k) (z : Fin k → ℝ) => z i) (fun i _ => continuous_apply i))
    continuous_const)

def mix (x y : V → Fin k → ℝ) (t : ℝ) (v : V) (i : Fin k) :=
  (1-t) * x v i + t * y v i

private theorem mix_mem {x y : V → Fin k → ℝ} {t : ℝ}
    (hx : ∀ v, x v ∈ simplex k) (hy : ∀ v, y v ∈ simplex k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∀ v, mix x y t v ∈ simplex k := by
  intro v
  have h := sub_nonneg.mpr ht'
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨xa,xb⟩ := (hx v).1 i
    obtain ⟨ya,yb⟩ := (hy v).1 i
    unfold mix
    exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_left xb h,
      mul_le_mul_of_nonneg_left yb ht]⟩
  · simp only [mix,sum_add_distrib,← mul_sum,(hx v).2,(hy v).2]
    ring

/-- B i is the load already fixed in color i, minus the allowed budget. -/
def excess (U : Finset V) (B : Fin k → ℝ) (a x : V → Fin k → ℝ) (i : Fin k) :=
  B i + ∑ v ∈ U, x v i * a v i

def Fractional (U : Finset V) (B : Fin k → ℝ) (a : V → Fin k → ℝ) :=
  ∃ x : V → Fin k → ℝ, (∀ v, x v ∈ simplex k) ∧ ∀ i, excess U B a x i ≤ 0

/-- Test every color price vector and every choice of lower bounds on the
per-vertex minimum costs. Taking the actual minima is the strongest test. -/
def Prices (U : Finset V) (B : Fin k → ℝ) (a : V → Fin k → ℝ) :=
  ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) → ∀ z : V → ℝ,
    (∀ v ∈ U, ∀ i, z v ≤ w i * a v i) → ∑ i, w i * B i + ∑ v ∈ U, z v ≤ 0

private theorem price_sum (U : Finset V) (B w : Fin k → ℝ) (a x : V → Fin k → ℝ) :
    ∑ i, w i * excess U B a x i =
      ∑ i, w i * B i + ∑ v ∈ U, ∑ i, x v i * (w i * a v i) := by
  simp only [excess,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring

private theorem tangent (x y : ℝ) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * y + y^2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
    rcases le_total 0 (x+y) with g | g
    · rw [max_eq_left g]; exact le_of_eq (by ring)
    · rw [max_eq_right g]; nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_right h]
    rcases le_total 0 (x+y) with g | g
    · rw [max_eq_left g]
      simpa using pow_le_pow_left₀ g (by linarith : x+y ≤ y) 2
    · rw [max_eq_right g]; simpa using sq_nonneg y

private theorem move_down (x y : Fin k → ℝ)
    (neg : ∑ i, max (x i) 0 * y i ≤ 0)
    (hmin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∑ i, max (x i) 0 ^ 2 ≤ ∑ i, max (x i + t*(y i - x i)) 0 ^ 2) :
    ∀ i, x i ≤ 0 := by
  let P := ∑ i, max (x i) 0 ^ 2
  let Q := ∑ i, (y i - x i)^2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  intro j
  by_contra! hj
  have hP : 0 < P := lt_of_lt_of_le (pow_pos (lt_of_lt_of_le hj (le_max_left _ _)) 2)
    (single_le_sum (f := fun i => max (x i) 0 ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  let t := P/(P+Q)
  have ht : 0 < t := div_pos hP (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < P+Q)).mpr (by linarith)
  have small : t * Q ≤ P := calc
    _ ≤ t * (P+Q) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ = P := div_mul_cancel₀ _ (by positivity)
  have upper (i : Fin k) :
      max (x i + t*(y i - x i)) 0 ^ 2 ≤ max (x i) 0 ^ 2 +
        (2*t) * (max (x i) 0 * y i - max (x i) 0 ^ 2) + t^2 * (y i - x i)^2 := by
    refine (tangent _ _).trans (le_of_eq ?_)
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have h := (hmin t ht.le ht').trans (sum_le_sum (s := univ) fun i _ => upper i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at h
  change P ≤ P + 2*t*((∑ i, max (x i) 0 * y i)-P) + t^2*Q at h
  linarith only [h,mul_le_mul_of_nonneg_left neg ht.le,
    mul_le_mul_of_nonneg_left small ht.le,mul_pos ht hP]

/-- Minimize squared positive excess on the product of simplices.
An infeasible minimum gives separating prices equal to the positive excesses. -/
theorem fractional_iff_prices (hk : 0 < k) (U : Finset V) (B : Fin k → ℝ)
    (a : V → Fin k → ℝ) : Fractional U B a ↔ Prices U B a := by
  constructor
  · rintro ⟨x,hx,he⟩ w hw z hz
    have nonpos : ∑ i, w i * excess U B a x i ≤ 0 :=
      sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (he i)
    rw [price_sum] at nonpos
    refine le_trans (add_le_add_right (sum_le_sum ?_) _) nonpos
    intro v hv
    calc
      z v = ∑ i, x v i * z v := by rw [← sum_mul,(hx v).2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz v hv i) ((hx v).1 i).1
  intro hp
  let S := {x : V → Fin k → ℝ | ∀ v, x v ∈ simplex k}
  have compact : IsCompact S := isCompact_pi_infinite fun _ => compact_simplex k
  have ne : S.Nonempty := ⟨fun _ => pureRow ⟨0,hk⟩, fun _ => pure_mem _⟩
  let f (x : V → Fin k → ℝ) := ∑ i, max (excess U B a x i) 0 ^ 2
  have cont : Continuous f := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.pow
    apply Continuous.max _ continuous_const
    apply Continuous.add continuous_const
    apply continuous_finsetSum
    intro v _
    have ev : Continuous (fun x : V → Fin k → ℝ => x v) := continuous_apply v
    have ei : Continuous (fun z : Fin k → ℝ => z i) := continuous_apply i
    exact (ei.comp ev).mul continuous_const
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ne cont.continuousOn
  let w i := max (excess U B a x i) 0
  have best (v : V) : ∃ j : Fin k, ∀ i, w j * a v j ≤ w i * a v i := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => w i * a v i) ⟨⟨0,hk⟩,mem_univ _⟩
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  choose c hc using best
  let y v := pureRow (c v)
  have hprice : ∑ i, w i * excess U B a y i ≤ 0 := by
    rw [price_sum]
    apply hp w (fun i => le_max_right _ _)
    intro v _ i
    simpa [y,pureRow,ite_mul] using hc v i
  refine ⟨x,hx,move_down _ _ hprice ?_⟩
  intro t ht hu
  have h : f x ≤ f (mix x y t) := hmin (show mix x y t ∈ S from
    mix_mem hx (fun _ => pure_mem _) ht hu)
  refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  have heq : excess U B a (mix x y t) i =
      excess U B a x i + t * (excess U B a y i - excess U B a x i) := by
    simp only [excess,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring
  rw [heq]

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
variable {V : Type} {k : ℕ}

/-- Deterministic rounding. At each vertex choose a color minimizing
the inner product with the discrepancy accumulated so far. -/
theorem round_rows (hk : 0 < k) (U : Finset V) (a x : V → Fin k → ℝ)
    (hx : ∀ v, x v ∈ simplex k) {L : ℝ}
    (ha : ∀ v ∈ U, ∀ i, a v i ∈ Set.Icc 0 L) :
    ∃ c : V → Fin k, ∑ i, (∑ v ∈ U, (pureRow (c v) i - x v i) * a v i)^2 ≤
        U.card * ((k : ℝ) * L^2) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hk⟩, by simp⟩
  | @insert v U hv ih =>
    obtain ⟨c,hc⟩ := ih (fun w hw => ha w (mem_insert_of_mem hw))
    let d (i : Fin k) := ∑ w ∈ U, (pureRow (c w) i - x w i) * a w i
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => d i * a v i) ⟨⟨0,hk⟩,mem_univ _⟩
    let z (i : Fin k) := (pureRow j i - x v i) * a v i
    have cross : ∑ i, d i * z i ≤ 0 := by
      have hb : d j * a v j ≤ ∑ i, x v i * (d i * a v i) := calc
        _ = ∑ i, x v i * (d j * a v j) := by rw [← sum_mul,(hx v).2,one_mul]
        _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) ((hx v).1 i).1
      have he (i) : d i * z i = pureRow j i * (d i * a v i) - x v i * (d i * a v i) := by
        unfold z; ring
      simp_rw [he]
      rw [sum_sub_distrib]
      simpa [pureRow,ite_mul] using sub_nonpos.mpr hb
    have sq : ∑ i, z i ^ 2 ≤ (k : ℝ)*L^2 := by
      refine le_trans (b := ∑ _i : Fin k, L^2) (sum_le_sum fun i _ => ?_) (by simp)
      obtain ⟨ha0,haL⟩ := ha v (mem_insert_self _ _) i
      obtain ⟨hx0,hx1⟩ := (hx v).1 i
      obtain ⟨hp0,hp1⟩ := (pure_mem j).1 i
      have hu : z i ≤ L :=
        (mul_le_of_le_one_left ha0 (by linarith : pureRow j i - x v i ≤ 1)).trans haL
      have hl : -L ≤ z i := by
        unfold z
        nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ pureRow j i - x v i by linarith) ha0]
      nlinarith
    refine ⟨Function.update c v j, ?_⟩
    have heq (i : Fin k) :
        (∑ w ∈ insert v U, (pureRow (Function.update c v j w) i - x w i) * a w i) ^ 2 =
          (d i)^2 + 2*(d i * z i) + z i ^ 2 := by
      rw [sum_insert hv,Function.update_self]
      have he : (∑ w ∈ U, (pureRow (Function.update c v j w) i - x w i) * a w i) = d i := by
        refine sum_congr rfl fun w hw => ?_
        rw [Function.update_of_ne (by rintro rfl; contradiction : w ≠ v)]
      rw [he]
      unfold z
      ring
    simp_rw [heq]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    change ∑ i, (d i)^2 ≤ _ at hc
    linarith only [cross,sq,hc]

theorem round_prices (hk : 0 < k) {U : Finset V} {B : Fin k → ℝ}
    {a : V → Fin k → ℝ} (hp : Prices U B a) {L E : ℝ}
    (ha : ∀ v ∈ U, ∀ i, a v i ∈ Set.Icc 0 L)
    (hE : 0 ≤ E) (hvar : U.card * ((k : ℝ) * L^2) ≤ E^2) :
    ∃ c : V → Fin k, ∀ i, excess U B a (fun v => pureRow (c v)) i ≤ E := by
  obtain ⟨x,hx,he⟩ := (fractional_iff_prices hk U B a).mpr hp
  obtain ⟨c,hc⟩ := round_rows hk U a x hx ha
  refine ⟨c, fun i => ?_⟩
  have hi : (∑ v ∈ U, (pureRow (c v) i - x v i) * a v i)^2 ≤ E^2 :=
    (single_le_sum (f := fun i => (∑ v ∈ U, (pureRow (c v) i - x v i) * a v i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hc.trans hvar)
  have hd : (∑ v ∈ U, (pureRow (c v) i - x v i) * a v i) ≤ E := by nlinarith
  simp only [sub_mul,sum_sub_distrib] at hd
  specialize he i
  unfold excess at *
  linarith only [hd,he]

end BollobasScott.Reserve

/-! ## Exact cost of completing a partial coloring -/
namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {k : ℕ}

def outside (U : Finset V) (b : V → Fin k) (i : Fin k) (e : Finset V) : ℝ :=
  if ∀ w ∈ e \ U, b w = i then 1 else 0

def fixedLoad (H : Hypergraph V) (U : Finset V) (b : V → Fin k) (i : Fin k) :=
  ∑ e ∈ H, if e ∩ U = ∅ then outside U b i e else 0

def charge (H : Hypergraph V) (U : Finset V) (b : V → Fin k) (v : V) (i : Fin k) :=
  ∑ e ∈ H, if e ∩ U = {v} then outside U b i e else 0

def finish (U : Finset V) (b c : V → Fin k) (w : V) := if w ∈ U then c w else b w

theorem charge_bound (H : Hypergraph V) (U : Finset V) (b : V → Fin k) (v : V) (i : Fin k) :
    charge H U b v i ∈ Set.Icc (0 : ℝ) (degree H v) := by
  constructor
  · apply sum_nonneg
    intro e _
    unfold outside
    split_ifs <;> norm_num
  · rw [degree, ← sum_boole]
    apply sum_le_sum
    intro e _
    by_cases h : e ∩ U = {v}
    · have hv : v ∈ e := (mem_inter.mp (show v ∈ e ∩ U by rw [h]; simp)).1
      simp only [ite_eq_left h, ite_eq_left hv, outside]
      split <;> norm_num
    · simp only [ite_eq_right h]
      split <;> norm_num

private theorem one_edge {U e : Finset V} (b c : V → Fin k) (i : Fin k)
    (he : (e ∩ U).card ≤ 1) :
    (if ∀ w ∈ e, finish U b c w = i then (1 : ℝ) else 0) =
      (if e ∩ U = ∅ then outside U b i e else 0) +
      ∑ v ∈ U, pureRow (c v) i * (if e ∩ U = {v} then outside U b i e else 0) := by
  have hiff : (∀ w ∈ e, finish U b c w = i) ↔
      (∀ w ∈ e \ U, b w = i) ∧ ∀ w ∈ e ∩ U, c w = i := by
    constructor
    · intro h
      constructor
      · intro w hw
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hw
        simpa [finish,hb] using h w ha
      · intro w hw
        obtain ⟨ha,hb⟩ := mem_inter.mp hw
        simpa [finish,hb] using h w ha
    · rintro ⟨h,g⟩ w hw
      unfold finish
      split
      · next hwu => exact g w (mem_inter.mpr ⟨hw,hwu⟩)
      · next hwu => exact h w (mem_sdiff.mpr ⟨hw,hwu⟩)
  rw [if_congr hiff rfl rfl]
  by_cases hn : e ∩ U = ∅
  · simp [hn,outside]
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (e ∩ U).card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    omega)
  have hvu : v ∈ U := (mem_inter.mp (show v ∈ e ∩ U by rw [hv]; simp)).2
  rw [ite_eq_right hn,zero_add,sum_eq_single_of_mem v hvu]
  · simp only [hv,mem_singleton,forall_eq,ite_true,pureRow,outside]
    split_ifs <;> simp_all
  · intro w _ hw
    have hnw : e ∩ U ≠ {w} := by simpa [hv] using Ne.symm hw
    rw [ite_eq_right hnw,mul_zero]

theorem finish_count [Fintype V] {H : Hypergraph V} {U : Finset V}
    (hs : separated H U) (b c : V → Fin k) (i : Fin k) :
    (internal H (univ.filter fun w => finish U b c w = i) : ℝ) =
      fixedLoad H U b i + ∑ v ∈ U, pureRow (c v) i * charge H U b v i := by
  rw [internal,← sum_boole]
  unfold fixedLoad charge
  simp only [mul_sum]
  rw [sum_comm (s := U),← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  refine Eq.trans ?_ (one_edge b c i (hs e he))
  have hiff : (e ⊆ univ.filter fun w => finish U b c w = i) ↔
      ∀ w ∈ e, finish U b c w = i := by simp [Finset.subset_iff]
  split_ifs <;> first | rfl | solve_by_elim [hiff.mp,hiff.mpr]

/-- All prices are evaluated on the same coloring outside U. -/
def CanAssign (H : Hypergraph V) (U : Finset V) (k : ℕ) (budget : ℝ) :=
  ∃ b : V → Fin k, Prices U (fun i => fixedLoad H U b i - budget) (charge H U b)

theorem complete [Fintype V] {H : Hypergraph V} {U : Finset V}
    (hk : 0 < k) (hs : separated H U) {L : ℕ} (hd : ∀ v ∈ U, degree H v ≤ L)
    {x E : ℝ} (hp : CanAssign H U k (target k H + x))
    (hE : 0 ≤ E) (hvar : U.card * ((k : ℝ) * (L : ℝ)^2) ≤ E^2) :
    Feasible k H (x + E) := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := round_prices hk hb
    (fun v hv i => ⟨(charge_bound H U b v i).1,
      (charge_bound H U b v i).2.trans (Nat.cast_le.mpr (hd v hv))⟩) hE hvar
  refine ⟨finish U b c, fun i => ?_⟩
  rw [finish_count hs]
  specialize hc i
  unfold excess at hc
  linarith only [hc]

theorem necessary [Fintype V] {H : Hypergraph V} {U : Finset V}
    (hk : 0 < k) (hs : separated H U) {x : ℝ} (hf : Feasible k H x) :
    CanAssign H U k (target k H + x) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨b,(fractional_iff_prices hk _ _ _).mp ⟨fun v => pureRow (b v),fun _ => pure_mem _,
    fun i => ?_⟩⟩
  have h := finish_count hs b b i
  have hh : finish U b b = b := by ext; simp [finish]
  rw [hh] at h
  unfold excess
  linarith only [h,hb i]

end
end BollobasScott.Reserve

/-! ## A finite two-color price test -/
namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {V : Type}

def ratio (a : V → Fin 2 → ℝ) (v : V) := a v 1 / (a v 0 + a v 1)

def breaks (U : Finset V) (a : V → Fin 2 → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (U.image (ratio a)))

def bill (U : Finset V) (B : Fin 2 → ℝ) (a : V → Fin 2 → ℝ) (x : ℝ) :=
  x*B 0 + (1-x)*B 1 + ∑ v ∈ U, min (x*a v 0) ((1-x)*a v 1)

private theorem ratio_bounds {a : V → Fin 2 → ℝ} {v : V} (ha : ∀ i, 0 ≤ a v i) :
    ratio a v ∈ Set.Icc (0:ℝ) 1 := by
  have h := ha 0
  have h' := ha 1
  unfold ratio
  rcases (add_nonneg h h').eq_or_lt with hz|hz
  · simp [← hz]
  exact ⟨by positivity,(div_le_iff₀ hz).mpr (by linarith)⟩

private theorem bill_bound {U : Finset V} {B : Fin 2 → ℝ} {a : V → Fin 2 → ℝ}
    (ha : ∀ v ∈ U, ∀ i, 0 ≤ a v i) (h : ∀ x ∈ breaks U a, bill U B a x ≤ 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : bill U B a x ≤ 0 := by
  let D := breaks U a
  have hl : (D.filter (· ≤ x)).Nonempty :=
    ⟨0,mem_filter.mpr ⟨by simp [D,breaks],hx.1⟩⟩
  have hu : (D.filter (x ≤ ·)).Nonempty :=
    ⟨1,mem_filter.mpr ⟨by simp [D,breaks],hx.2⟩⟩
  obtain ⟨l,hl,hl'⟩ := exists_max_image _ id hl
  obtain ⟨u,hu,hu'⟩ := exists_min_image _ id hu
  obtain ⟨hl,hlx⟩ := mem_filter.mp hl
  obtain ⟨hu,hxu⟩ := mem_filter.mp hu
  let f v := if ratio a v ≤ x then 0 else a v 0
  let g v := if ratio a v ≤ x then a v 1 else 0
  let A := B 0 + ∑ v ∈ U, f v
  let C := B 1 + ∑ v ∈ U, g v
  have eq (y : ℝ) (hy : l ≤ y) (hy' : y ≤ u) : bill U B a y = y*A + (1-y)*C := by
    have aux (v) (hv : v ∈ U) :
        min (y*a v 0) ((1-y)*a v 1) = y*f v + (1-y)*g v := by
      have hm : ratio a v ∈ D := by simp [D,breaks,mem_image_of_mem _ hv]
      have hn := ha v hv 0
      have hn' := ha v hv 1
      rcases (add_nonneg hn hn').eq_or_lt with hz|hz
      · unfold f g
        simp [show a v 0 = 0 by linarith,show a v 1 = 0 by linarith]
      by_cases hs : ratio a v ≤ x
      · have ht : ratio a v ≤ y := le_trans (hl' _ (mem_filter.mpr ⟨hm,hs⟩)) hy
        have hs' := (div_le_iff₀ hz).mp ht
        rw [min_eq_right (by linarith)]
        simp [f,g,hs]
      have ht : y ≤ ratio a v := le_trans hy' (hu' _ (mem_filter.mpr ⟨hm,le_of_not_ge hs⟩))
      have hs' := (le_div_iff₀ hz).mp ht
      rw [min_eq_left (by linarith)]
      simp [f,g,hs]
    unfold bill A C
    rw [sum_congr rfl aux,sum_add_distrib,← mul_sum,← mul_sum]
    ring
  rw [eq x hlx hxu]
  rcases le_total A C with hs | hs
  · have hb := h l hl
    rw [eq l le_rfl (hlx.trans hxu)] at hb
    linarith only [hb,mul_nonneg (sub_nonneg.mpr hlx) (sub_nonneg.mpr hs)]
  have hb := h u hu
  rw [eq u (hlx.trans hxu) le_rfl] at hb
  linarith only [hb,mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hs)]

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {V : Type}

private theorem two {U : Finset V} {B : Fin 2 → ℝ} {a : V → Fin 2 → ℝ}
    (h : Prices U B a) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : bill U B a x ≤ 0 := by
  let w (i : Fin 2) := if i = 0 then x else 1-x
  have hw (i) : 0 ≤ w i := by unfold w; split; exact hx.1; exact sub_nonneg.mpr hx.2
  have h' := h w hw (fun v => min (x*a v 0) ((1-x)*a v 1)) (by
    intro v _ i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _)
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide,sum_insert (by decide),sum_singleton] at h'
  exact h'

/-- Only the two endpoints and one price ratio per row need be tested. -/
theorem prices_iff_breaks {U : Finset V} {B : Fin 2 → ℝ} {a : V → Fin 2 → ℝ}
    (ha : ∀ v ∈ U, ∀ i, 0 ≤ a v i) :
    Prices U B a ↔ ∀ x ∈ breaks U a, bill U B a x ≤ 0 := by
  constructor
  · intro h x hx
    apply two h
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨le_rfl,zero_le_one⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ratio_bounds (ha v hv)
  intro h w hw z hz
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide,sum_insert (by decide),sum_singleton]
  let t := w 0 + w 1
  rcases (add_nonneg (hw 0) (hw 1)).eq_or_lt with ht|ht
  · have hz' : ∑ v ∈ U, z v ≤ 0 := sum_nonpos fun v hv =>
      (hz v hv 0).trans (by rw [show w 0 = 0 by linarith [hw 0,hw 1],zero_mul])
    rw [show w 0 = 0 by linarith [hw 0,hw 1],show w 1 = 0 by linarith [hw 0,hw 1]]
    simpa using hz'
  let x := w 0/t
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (hw 0) ht.le,
    (div_le_iff₀ ht).mpr (by linarith [hw 1])⟩
  have hb := mul_nonpos_of_nonneg_of_nonpos ht.le (bill_bound ha h hx)
  have he : t*x = w 0 := mul_div_cancel₀ _ ht.ne'
  have he' : t*(1-x) = w 1 := by rw [mul_sub,mul_one,he]; unfold t; ring
  change t * bill U B a x ≤ 0 at hb
  unfold bill at hb
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc t (1-x),he,he',mul_sum] at hb
  refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) hb
  intro v hv
  rcases le_total (x*a v 0) ((1-x)*a v 1) with hc|hc
  · rw [min_eq_left hc,← mul_assoc,he]; exact hz v hv 0
  rw [min_eq_right hc,← mul_assoc,he']; exact hz v hv 1

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {V : Type} [DecidableEq V]

private theorem charge_nat (H : Hypergraph V) (U : Finset V) (b : V → Fin 2) (v : V) (i : Fin 2) :
    ∃ j ≤ degree H v, charge H U b v i = j := by
  let j := (H.filter fun e => e ∩ U = {v} ∧ ∀ w ∈ e \ U, b w = i).card
  have he : charge H U b v i = j := by
    unfold charge outside j
    rw [← sum_boole]
    simp only [ite_and]
  exact ⟨j,Nat.cast_le (α := ℝ) |>.mp (he ▸ (charge_bound H U b v i).2),he⟩

/-- At degree bound L, the same finite list of ratios works for every
hypergraph and every outside coloring, independently of the edge count. -/
theorem assign_two_iff {H : Hypergraph V} {U : Finset V} {L : ℕ} (budget : ℝ)
    (hd : ∀ v ∈ U, degree H v ≤ L) :
    CanAssign H U 2 budget ↔ ∃ b : V → Fin 2, ∀ j ≤ max 1 L, ∀ l ≤ max 1 L,
      bill U (fun i => fixedLoad H U b i - budget) (charge H U b)
        ((j:ℝ)/(j+l)) ≤ 0 := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun j _ l _ => two hb ?_⟩
    rcases (show 0 ≤ (j:ℝ)+l by positivity).eq_or_lt with h|h
    · rw [← h,div_zero]; exact ⟨le_rfl,zero_le_one⟩
    exact ⟨by positivity,(div_le_iff₀ h).mpr (by simp)⟩
  rintro ⟨b,hb⟩
  refine ⟨b,(prices_iff_breaks (fun v _ i => (charge_bound H U b v i).1)).mpr ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · simpa using hb 0 (by omega) 1 (by omega)
  rcases mem_insert.mp hx with rfl|hx
  · simpa using hb 1 (by omega) 0 (by omega)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,he⟩ := charge_nat H U b v 0
  obtain ⟨j,hj,he'⟩ := charge_nat H U b v 1
  rw [ratio,he,he',add_comm (l:ℝ)]
  exact hb j (hj.trans ((hd v hv).trans (le_max_right _ _)))
    l (hl.trans ((hd v hv).trans (le_max_right _ _)))

end
end BollobasScott.Reserve

/-! ## Separating the cases with many one-vertex extensions -/
namespace BollobasScott.Reserve
open Finset

theorem linear_reserve {r : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (β : ℝ) (M : ℕ), 0 < β ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
      M ≤ H.card → (∀ e ∈ H, e.card ≤ r) → ∀ T : Finset V,
      δ * H.card < ((extensions H 2 T).card : ℝ) →
      ∃ U ⊆ leaves H T, separated H U ∧ (∀ v ∈ U, degree H v ≤ L) ∧ β * H.card ≤ U.card := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4*r/δ)
  obtain ⟨M,hM⟩ := exists_nat_gt (4/δ)
  let C := 1 + (L : ℝ)*r
  have hc : 0 < C := by unfold C; positivity
  refine ⟨L,δ/(2*C),M,by positivity,?_⟩
  intro V _ _ H hm hr T ht
  obtain ⟨U,hu,hsep,hd,_,h⟩ := extract hr T L
  refine ⟨U,hu,hsep,hd,?_⟩
  have h1 : 4 < (H.card : ℝ)*δ := (div_lt_iff₀ hδ).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hl : 4*r < ((L : ℝ)+1)*δ := by linarith [(div_lt_iff₀ hδ).mp hL]
  have hc' : ((L : ℝ)+1) * (extensions H 2 T).card ≤
      ((L : ℝ)+1) * (1 + (U.card : ℝ)*C) + r * (H.card : ℝ) := by
    unfold C; exact_mod_cast h
  have hp : 0 < (L : ℝ)+1 := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*C)).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith only [hc', mul_lt_mul_of_pos_left ht hp, mul_lt_mul_of_pos_left h1 hp,
    mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg H.card : (0:ℝ) ≤ H.card)]

/-- A fixed positive fraction of independent leaves must be left for the
assignment step. No prices are chosen until the outside colors are fixed. -/
def Priced (k s r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∀ β : ℝ, 0 < β → ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V), M ≤ H.card →
    (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) → ∀ T : Finset V, T.Nonempty →
    ∀ U ⊆ leaves H T, separated H U → (∀ v ∈ U, degree H v ≤ L) → β * H.card ≤ U.card →
    CanAssign H U k (target k H + ε*H.card)

theorem priced_of_good {k s r : ℕ} (hk : 0 < k) (hg : Good k s r) : Priced k s r := by
  intro ε hε _ _ _
  obtain ⟨M,g⟩ := hg ε hε
  exact ⟨M,fun V _ _ H hm hs _ _ _ _ sep _ _ => necessary hk sep (g V H hm hs)⟩

theorem concentrated_of_priced {k s r : ℕ} (hk : 0 < k) (hg : Priced k s r) :
    ConcentratedGood k s r 2 := by
  intro ε hε δ hδ
  obtain ⟨L,β,M,hβ,extractU⟩ := linear_reserve (r := r) hδ
  obtain ⟨N,g⟩ := hg (ε/2) (by positivity) L β hβ
  obtain ⟨P,hP⟩ := exists_nat_gt (((k : ℝ) * (L : ℝ)^2) / (ε/2)^2)
  refine ⟨max M (max N P), ?_⟩
  rintro V _ _ H hm hs ⟨T,ht,hlarge⟩
  obtain ⟨U,hu,hsep,hd,hsize⟩ :=
    extractU V H (by omega) (fun e he => (hs e he).2) T hlarge
  have hp := g V H (by omega) hs T ht U hu hsep hd hsize
  have hv : (U.card : ℝ) * (k * (L : ℝ)^2) ≤ (ε/2 * H.card)^2 := by
    have h1 : (k : ℝ) * (L : ℝ)^2 ≤ H.card * (ε/2)^2 :=
      ((div_lt_iff₀ (by positivity : 0 < (ε/2)^2)).mp
        (hP.trans_le (Nat.cast_le.mpr (by omega : P ≤ H.card)))).le
    have h2 := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hu |>.trans (leaves_bounds H T).2)
    exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans (le_of_eq (by ring))
  rw [show ε * (H.card : ℝ) = ε/2 * H.card + ε/2 * H.card by ring]
  exact complete hk hsep hd hp (by positivity) hv

theorem split_at_one {k s r : ℕ} (hk : 0 < k) :
    Good k s r ↔ Priced k s r ∧ CoreGood k s r 2 := by
  constructor
  · intro hg
    refine ⟨priced_of_good hk hg, fun ε hε => ?_⟩
    obtain ⟨M,g⟩ := hg ε hε
    exact ⟨1,one_pos,M,fun V _ _ H hm hs _ => g V H hm hs⟩
  · rintro ⟨hp,hs⟩ ε hε
    obtain ⟨δ,hδ,M,g⟩ := hs ε hε
    obtain ⟨N,h⟩ := concentrated_of_priced hk hp ε hε δ hδ
    refine ⟨max M N,fun V _ _ H hm hsize => ?_⟩
    by_cases hb : ∃ T : Finset V, T.Nonempty ∧ δ * H.card < ((extensions H 2 T).card : ℝ)
    · exact h V H (by omega) hsize hb
    · exact g V H (by omega) hsize (fun T ht => le_of_not_gt fun hx => hb ⟨T,ht,hx⟩)

theorem five_iff_prices {k : ℕ} (hk : 2 ≤ k) : Good k 1 5 ↔ Priced k 1 5 := by
  rw [split_at_one (by omega : 0 < k)]
  exact and_iff_left (core_positive hk le_rfl (by decide) (by decide) (by decide))

end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

/-- One independent random update. Inside its support the colors may
be arbitrarily correlated. Vertices outside all supports keep their colors. -/
structure Block (V : Type) (k : ℕ) where
  S : Finset V
  Ω : Type
  fin : Fintype Ω
  w : Ω → ℝ
  nn : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1
  paint : Ω → V → Fin k

attribute [local instance] Block.fin

def update (B : Block V k) (o : B.Ω) (b : V → Fin k) (v : V) :=
  if v ∈ B.S then B.paint o v else b v

def avg : List (Block V k) → (V → Fin k) → ((V → Fin k) → ℝ) → ℝ
  | [], b, f => f b
  | B :: R, b, f => ∑ o, B.w o * avg R (update B o b) f

def energy (d : Finset V → ℝ) (R : List (Block V k)) : ℝ :=
  (R.map fun B => (d B.S)^2).sum

def Sensitive (d : Finset V → ℝ) (f : (V → Fin k) → ℝ) :=
  ∀ S b c, (∀ v ∉ S, b v = c v) → f b ≤ f c + d S

private theorem stable {d : Finset V → ℝ} {f : (V → Fin k) → ℝ}
    (hf : Sensitive d f) (R : List (Block V k)) : Sensitive d (fun b => avg R b f) := by
  induction R with
  | nil => exact hf
  | cons B R ih =>
    intro S b c h
    simp only [avg]
    refine le_trans (sum_le_sum (s := univ) (fun o _ =>
      mul_le_mul_of_nonneg_left (ih S (update B o b) (update B o c)
        (by intro v hv; simp [update,h _ hv])) (B.nn o))) ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,B.total,one_mul,le_refl]

omit [DecidableEq V] in
private theorem variance_step (B : Block V k) (f : B.Ω → ℝ) (c D : ℝ)
    (h : ∀ i j, f i ≤ f j + D) :
    ∑ i, B.w i * (f i-c)^2 ≤ (∑ i, B.w i * f i - c)^2 + D^2 := by
  let m := ∑ i, B.w i * f i
  have h₁ (i) : f i ≤ m + D := by
    have ht := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h i j) (B.nn j)
    simp only [mul_add,sum_add_distrib,← sum_mul,B.total,one_mul] at ht
    exact ht
  have h₂ (i) : m ≤ f i + D := by
    have ht := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j i) (B.nn j)
    rw [← sum_mul,B.total,one_mul] at ht
    exact ht
  have aux (i) : (f i-c)^2 ≤ (m-c)^2 + D^2 + (f i - m)*(2*(m-c)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr (h₁ i)) (sub_nonneg.mpr (h₂ i))]
  have ht := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (aux i) (B.nn i)
  simp only [mul_add,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,← sum_mul,
    B.total,one_mul] at ht
  change _ ≤ (m-c)^2 + D^2
  dsimp [m] at *
  linarith only [ht]

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

attribute [local instance] Block.fin
variable {I : Type}

/-- Method of conditional expectations. Choose each block to control
the sum of squared deviations of all remaining conditional averages. -/
private theorem potential (J : Finset I) (f : I → (V → Fin k) → ℝ)
    (d : Finset V → ℝ) (hf : ∀ i ∈ J, Sensitive d (f i)) (c : I → ℝ)
    (R : List (Block V k)) (b : V → Fin k) :
    ∃ a : V → Fin k, (∀ v, (∀ B ∈ R, v ∉ B.S) → a v = b v) ∧
      (∑ i ∈ J, (f i a-c i)^2) ≤
        (∑ i ∈ J, (avg R b (f i)-c i)^2) + J.card * energy d R := by
  induction R generalizing b with
  | nil => exact ⟨b,fun _ _ => rfl,by simp [avg,energy]⟩
  | cons B R ih =>
    let F (o : B.Ω) (i : I) := avg R (update B o b) (f i)
    let g o := ∑ i ∈ J, (F o i-c i)^2
    have aux (i) (hi : i ∈ J) :
        ∑ o, B.w o*(F o i-c i)^2 ≤ (avg (B::R) b (f i)-c i)^2 + (d B.S)^2 := by
      apply variance_step B (fun o => F o i) (c i) (d B.S)
      intro o u
      exact stable (hf i hi) R B.S _ _ (fun v hv => by simp [update,hv])
    have ne : (univ : Finset B.Ω).Nonempty := by
      by_contra hn
      have ht := B.total
      rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
      exact zero_ne_one ht
    obtain ⟨o,_,ho⟩ := exists_min_image univ g ne
    have hb : g o ≤ ∑ u, B.w u * g u := by
      have ht := sum_le_sum (s := univ) fun u hu => mul_le_mul_of_nonneg_left (ho u hu) (B.nn u)
      rwa [← sum_mul,B.total,one_mul] at ht
    have hh := sum_le_sum aux
    rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    have step := hb.trans (by simpa only [g,mul_sum] using hh :
      ∑ u, B.w u * g u ≤ (∑ i ∈ J, (avg (B::R) b (f i)-c i)^2) + J.card*(d B.S)^2)
    obtain ⟨a,ha,h⟩ := ih (update B o b)
    refine ⟨a,fun v hv => ?_,?_⟩
    · rw [ha v (fun B' h' => hv B' (List.mem_cons_of_mem B h')),update,
        ite_eq_right (hv B (List.mem_cons_self ..))]
    change _ ≤ g o + J.card * energy d R at h
    rw [show energy d (B::R) = (d B.S)^2 + energy d R by simp [energy]]
    linarith only [h,step]

theorem simultaneous_blocks (J : Finset I) (f : I → (V → Fin k) → ℝ)
    (d : Finset V → ℝ) (hf : ∀ i ∈ J, Sensitive d (f i))
    (R : List (Block V k)) (b : V → Fin k) {E : ℝ} (he : 0 ≤ E)
    (hs : J.card * energy d R ≤ E^2) :
    ∃ a : V → Fin k, (∀ v, (∀ B ∈ R, v ∉ B.S) → a v = b v) ∧
      ∀ i ∈ J, f i a ≤ avg R b (f i) + E := by
  obtain ⟨a,ha,h⟩ := potential J f d hf (fun i => avg R b (f i)) R b
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add] at h
  refine ⟨a,ha,fun i hi => ?_⟩
  have ht := (single_le_sum (f := fun j => (f j a - avg R b (f j))^2)
    (fun j _ => sq_nonneg _) hi).trans (h.trans hs)
  by_contra! hn
  exact ht.not_gt (pow_lt_pow_left₀ (by linarith : E < f i a - avg R b (f i)) he (by decide : 2 ≠ 0))

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

/-- A linear price comparison. -/
abbrev Form (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] ℝ

private def coord (i : Fin k) : Form k where
  toFun w := w i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def meetRay (f : Form k) (x y : Fin k → ℝ) :=
  (f x - f y)⁻¹ • ((-f y) • x + f x • y)

private theorem meet_eval (f g : Form k) (x y : Fin k → ℝ) :
    g (meetRay f x y) = (f x - f y)⁻¹ * (-f y * g x + f x * g y) := by
  simp [meetRay,smul_eq_mul]; ring

private theorem meet_mem {f : Form k} {x y : Fin k → ℝ} (hx : 0 < f x) (hy : f y < 0)
    (h₁ : x ∈ simplex k) (h₂ : y ∈ simplex k) : meetRay f x y ∈ simplex k := by
  have hd : 0 < f x - f y := by linarith
  have hn (i) : 0 ≤ meetRay f x y i := by
    simp only [meetRay,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hd.le) (add_nonneg
      (mul_nonneg (neg_nonneg.mpr hy.le) (h₁.1 i).1) (mul_nonneg hx.le (h₂.1 i).1))
  have hs : ∑ i, meetRay f x y i = 1 := by
    simp only [meetRay,Pi.smul_apply,Pi.add_apply,smul_eq_mul,← mul_sum,sum_add_distrib,
      h₁.2,h₂.2,mul_one]
    rw [show -f y + f x = f x - f y by ring,inv_mul_cancel₀ hd.ne']
  exact ⟨fun i => ⟨hn i,(single_le_sum (fun j _ => hn j) (mem_univ i)).trans hs.le⟩,hs⟩

private theorem multiplier (D : Finset (Fin k → ℝ)) (f g : Form k)
    (hn : ∀ x ∈ D, f x ≤ 0 → g x ≤ 0)
    (hc : ∀ x ∈ D, ∀ y ∈ D, 0 < f x → f y < 0 → g (meetRay f x y) ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x ∈ D, g x ≤ t * f x := by
  let S := D.filter fun x => 0 < f x ∧ 0 < g x
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image S (fun x => g x / f x) hs
    obtain ⟨hx,hf,hg⟩ := mem_filter.mp hx
    have ht : 0 < g x / f x := by positivity
    refine ⟨_,ht.le,fun y hy => ?_⟩
    rcases lt_trichotomy (f y) 0 with h | h | h
    · have hb := hc x hx y hy hf h
      rw [meet_eval] at hb
      have hd : 0 < (f x - f y)⁻¹ := inv_pos.mpr (by linarith)
      have h' := nonpos_of_mul_nonpos_right hb hd
      rw [div_mul_eq_mul_div,le_div_iff₀ hf]
      linarith
    · rw [h,mul_zero]; exact hn y hy h.le
    rcases le_or_gt (g y) 0 with hl|hl
    · exact hl.trans (mul_nonneg ht.le h.le)
    exact (div_le_iff₀ h).mp (hm y (mem_filter.mpr ⟨hy,h,hl⟩))
  refine ⟨0,le_rfl,fun x hx => ?_⟩
  rw [zero_mul]
  rcases le_or_gt (f x) 0 with h|h
  · exact hn x hx h
  exact le_of_not_gt fun h' => hs ⟨x,mem_filter.mpr ⟨hx,h,h'⟩⟩

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

/-- Clip the nonnegative orthant by finitely many homogeneous halfspaces.
Each cut keeps old feasible rays and adds normalized crossings. -/
theorem finite_support (C : Finset (Form k)) :
    ∃ D : Finset (Fin k → ℝ),
      (∀ x ∈ D, x ∈ simplex k ∧ ∀ f ∈ C, f x ≤ 0) ∧
      ∀ g : Form k, (∀ x ∈ D, g x ≤ 0) → ∀ w : Fin k → ℝ,
        (∀ i, 0 ≤ w i) → (∀ f ∈ C, f w ≤ 0) → g w ≤ 0 := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨univ.image pureRow,?_,?_⟩
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ⟨pure_mem _,by simp⟩
    intro g h w hw _
    have he : w = ∑ i, w i • pureRow i := by
      ext j
      simp [Finset.sum_apply,pureRow,mul_ite]
    conv_lhs => rw [he,map_sum]
    apply sum_nonpos
    intro i _
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (h _ (mem_image_of_mem _ (mem_univ _)))
  | @insert f C _ ih =>
    obtain ⟨D,hd,base⟩ := ih
    let P := D.filter fun x => 0 < f x
    let N := D.filter fun x => f x < 0
    let U := D.filter fun x => f x ≤ 0
    let K := (P ×ˢ N).image fun z => meetRay f z.1 z.2
    refine ⟨U ∪ K,?_,?_⟩
    · intro v hv
      rcases mem_union.mp hv with h | h
      · obtain ⟨hv,hg⟩ := mem_filter.mp h
        exact ⟨(hd v hv).1,(forall_mem_insert _ _ _).mpr ⟨hg,(hd v hv).2⟩⟩
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hp⟩ := mem_filter.mp (mem_product.mp hxy).1
      obtain ⟨hy,hn⟩ := mem_filter.mp (mem_product.mp hxy).2
      have ht : 0 < f x - f y := by linarith
      refine ⟨meet_mem hp hn (hd x hx).1 (hd y hy).1,(forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
      · rw [meet_eval,show -f y*f x + f x*f y = 0 by ring,mul_zero]
      intro g hg
      rw [meet_eval]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) ((hd x hx).2 g hg))
        (mul_nonpos_of_nonneg_of_nonpos hp.le ((hd y hy).2 g hg)))
    intro g h w hw hf
    obtain ⟨t,ht,hg⟩ := multiplier D f g
      (fun x hx hx' => h x (mem_union_left K (mem_filter.mpr ⟨hx,hx'⟩)))
      (fun x hx y hy hp hn => h _ (mem_union_right U (mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hx,hp⟩,mem_filter.mpr ⟨hy,hn⟩⟩,rfl⟩)))
    rw [forall_mem_insert] at hf
    have hs := hf
    have he := base (g - t • f) (by
      intro x hx
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonpos]; exact hg x hx)
      w hw hs.2
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonpos] at he
    exact he.trans (mul_nonpos_of_nonneg_of_nonpos ht hs.1)

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

def quote (hk : 0 < k) (w a : Fin k → ℝ) : ℝ :=
  univ.inf' ⟨⟨0,hk⟩,mem_univ _⟩ (fun i => w i * a i)

theorem quote_le (hk : 0 < k) (w a : Fin k → ℝ) (i : Fin k) : quote hk w a ≤ w i * a i :=
  inf'_le _ (mem_univ _)

theorem le_quote (hk : 0 < k) (w a : Fin k → ℝ) (z : ℝ)
    (h : ∀ i, z ≤ w i * a i) : z ≤ quote hk w a :=
  le_inf' _ _ fun i _ => h i

def invoice (hk : 0 < k) (U : Finset V) (B w : Fin k → ℝ) (a : V → Fin k → ℝ) :=
  ∑ i, w i * B i + ∑ v ∈ U, quote hk w (a v)

abbrev Row (k L : ℕ) := Fin k → Fin (L+1)

def rowCost {L : ℕ} (t : Row k L) (i : Fin k) : ℝ := (t i).val

private def cell {L : ℕ} (m : Row k L → Fin k) : Finset (Form k) := by
  classical
  exact (univ : Finset (Row k L × Fin k)).image fun z =>
    rowCost z.1 (m z.1) • coord (m z.1) - rowCost z.1 z.2 • coord z.2

private theorem cell_iff {L : ℕ} (m : Row k L → Fin k) (w : Fin k → ℝ) :
    (∀ f ∈ cell m, f w ≤ 0) ↔ ∀ t i, w (m t) * rowCost t (m t) ≤ w i * rowCost t i := by
  classical
  simp only [cell,forall_mem_image,mem_univ,true_implies,Prod.forall,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,sub_nonpos]
  constructor <;> intro h t i <;> specialize h t i <;>
    simp only [coord,LinearMap.coe_mk,AddHom.coe_mk] at * <;> linarith

/-- The same finite set tests all instances with k colors and integral
row costs in [0,L]. Neither the row count nor the budget enters the set. -/
def PriceTest (hk : 0 < k) (L : ℕ) (D : Finset (Fin k → ℝ)) :=
  (∀ w ∈ D, w ∈ simplex k) ∧
  ∀ (X : Type) (U : Finset X) (B : Fin k → ℝ) (a : X → Fin k → ℝ),
    (∀ v ∈ U, ∀ i, ∃ n : ℕ, n ≤ L ∧ a v i = n) →
      (Prices U B a ↔ ∀ w ∈ D, invoice hk U B w a ≤ 0)

theorem finite_prices (hk : 0 < k) (L : ℕ) : ∃ D, PriceTest hk L D := by
  classical
  choose K hK hlin using fun m : Row k L → Fin k => finite_support (cell m)
  let D := univ.biUnion K
  have hd (w) (hw : w ∈ D) : w ∈ simplex k := by
    obtain ⟨m,_,h⟩ := mem_biUnion.mp hw
    exact (hK m w h).1
  refine ⟨D,hd,?_⟩
  intro X U B a ha
  constructor
  · intro h w hw
    exact h w (fun i => ((hd w hw).1 i).1) (fun v => quote hk w (a v))
      (fun v _ i => quote_le hk w (a v) i)
  intro h w hw z hz
  have ex (t : Row k L) : ∃ j, ∀ i, w j * rowCost t j ≤ w i * rowCost t i := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => w i * rowCost t i)
      ⟨⟨0,hk⟩,mem_univ _⟩
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  choose m hm using ex
  have repr (v : X) : ∃ t : Row k L, v ∈ U → ∀ i, rowCost t i = a v i := by
    by_cases hv : v ∈ U
    · choose n hn he using ha v hv
      exact ⟨fun i => ⟨n i,by have := hn i; omega⟩,fun _ i => (he i).symm⟩
    exact ⟨fun _ => ⟨0,by omega⟩,fun h => (hv h).elim⟩
  choose t ht using repr
  let j v := m (t v)
  let g : Form k := (∑ i, B i • coord i) + ∑ v ∈ U, a v (j v) • coord (j v)
  have eval (u : Fin k → ℝ) : g u = ∑ i, u i * B i + ∑ v ∈ U, u (j v) * a v (j v) := by
    simp only [g,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      coord,LinearMap.coe_mk,AddHom.coe_mk]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => mul_comm _ _)
      (sum_congr rfl fun v _ => mul_comm _ _)
  have bound (u) (hu : u ∈ K m) : g u ≤ 0 := by
    rw [eval]
    refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (h u
      (mem_biUnion.mpr ⟨m,mem_univ _,hu⟩))
    intro v hv
    apply le_quote
    intro i
    have hi := (cell_iff m u).mp (hK m u hu).2 (t v) i
    rw [ht v hv,ht v hv] at hi
    exact hi
  have h' := hlin m g bound w hw ((cell_iff m w).mpr hm)
  rw [eval] at h'
  exact (add_le_add le_rfl (sum_le_sum (fun v hv => hz v hv (j v)))).trans h'

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

def bestCost (hk : 0 < k) (H : Hypergraph V) (U : Finset V) (w : Fin k → ℝ) (b : V → Fin k) :=
  invoice hk U (fixedLoad H U b) w (charge H U b)

def influence (H : Hypergraph V) (S : Finset V) : ℝ := ∑ v ∈ S, (degree H v : ℝ)

variable [Fintype V] {U : Finset V} {H : Hypergraph V}

def weighted (H : Hypergraph V) (w : Fin k → ℝ) (b : V → Fin k) :=
  ∑ i, w i * (internal H (univ.filter fun v => b v = i) : ℝ)

private theorem weighted_finish (hs : separated H U) (b c : V → Fin k) (w : Fin k → ℝ) :
    weighted H w (finish U b c) = (∑ i, w i * fixedLoad H U b i) +
      ∑ v ∈ U, w (c v) * charge H U b v (c v) := by
  unfold weighted
  simp_rw [finish_count hs,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by simp [pureRow,ite_mul,mul_ite]

theorem bestCost_min (hk : 0 < k) (hs : separated H U) (b : V → Fin k) (w : Fin k → ℝ) :
    (∀ c, bestCost hk H U w b ≤ weighted H w (finish U b c)) ∧
    ∃ c, weighted H w (finish U b c) ≤ bestCost hk H U w b := by
  constructor
  · intro c
    rw [weighted_finish hs]
    exact add_le_add le_rfl (sum_le_sum fun v _ => quote_le hk w (charge H U b v) (c v))
  have ex (v : V) : ∃ j, ∀ i, w j * charge H U b v j ≤ w i * charge H U b v i := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => w i * charge H U b v i)
      ⟨⟨0,hk⟩,mem_univ _⟩
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  choose c hc using ex
  refine ⟨c,?_⟩
  rw [weighted_finish hs]
  exact add_le_add le_rfl (sum_le_sum fun v _ => le_quote hk w (charge H U b v) _ (hc v))

private theorem change_count (H : Hypergraph V) (S : Finset V)
    (b c : V → Fin k) (h : ∀ v ∉ S, b v = c v) (i : Fin k) :
    (internal H (univ.filter fun v => b v = i) : ℝ) ≤
      (internal H (univ.filter fun v => c v = i) : ℝ) + influence H S := by
  unfold influence degree internal
  simp_rw [← sum_boole]
  rw [sum_comm (s := S),← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hn (v : V) (_ : v ∈ S) : 0 ≤ (if v ∈ e then (1:ℝ) else 0) := by split <;> simp
  by_cases hd : Disjoint S e
  · have he : (e ⊆ univ.filter fun v => b v = i) → (e ⊆ univ.filter fun v => c v = i) := by
      intro he v hv
      exact mem_filter.mpr ⟨mem_univ _,(h v (fun hm => disjoint_left.mp hd hm hv)).symm.trans
        (mem_filter.mp (he hv)).2⟩
    split_ifs <;> first | exact False.elim (by solve_by_elim) | linarith [sum_nonneg hn]
  obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hd
  have hv' := single_le_sum hn hv
  rw [ite_eq_left he] at hv'
  split_ifs <;> linarith

theorem bestCost_sensitive (hk : 0 < k) (hs : separated H U) {w : Fin k → ℝ}
    (hw : w ∈ simplex k) : Sensitive (influence H) (bestCost hk H U w) := by
  intro S b b' h
  obtain ⟨c,hc⟩ := (bestCost_min hk hs b' w).2
  refine ((bestCost_min hk hs b w).1 c).trans (le_trans ?_ (add_le_add hc le_rfl))
  have hd (v) (hv : v ∉ S) : finish U b c v = finish U b' c v := by simp [finish,h _ hv]
  have ht := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (change_count H S _ _ hd i) (hw.1 i).1
  simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul] at ht
  exact ht

end
end BollobasScott.Reserve

namespace BollobasScott.Reserve
open Finset
noncomputable section
variable {k : ℕ} {V : Type} [DecidableEq V]

def IndependentSupports (R : List (Block V k)) : Prop :=
  R.Pairwise (fun B C => Disjoint B.S C.S)

theorem energy_bound {R : List (Block V k)} {H : Hypergraph V}
    {r b : ℕ} {Δ : ℝ} (hd : 0 ≤ Δ) (hr : ∀ e ∈ H, e.card ≤ r)
    (hs : IndependentSupports R) (hb : ∀ B ∈ R, B.S.card ≤ b)
    (hv : ∀ B ∈ R, ∀ v ∈ B.S, (degree H v : ℝ) ≤ Δ) :
    energy (influence H) R ≤ b*Δ * (r * (H.card:ℝ)) := by
  have aux (L : List (Block V k)) (hl : IndependentSupports L)
      (hc : ∀ B ∈ L, B.S.card ≤ b) (hg : ∀ B ∈ L, ∀ v ∈ B.S, (degree H v : ℝ) ≤ Δ) :
      ∃ S : Finset V, (∀ v ∈ S, ∃ B ∈ L, v ∈ B.S) ∧
        energy (influence H) L ≤ b*Δ * influence H S := by
    induction L with
    | nil => exact ⟨∅,by simp,by simp [energy,influence]⟩
    | cons B L ih =>
      obtain ⟨hsep,hl⟩ := List.pairwise_cons.mp hl
      obtain ⟨S,hS,h⟩ := ih hl (fun C hm => hc C (List.mem_cons_of_mem B hm))
        (fun C hm => hg C (List.mem_cons_of_mem B hm))
      have dis : Disjoint B.S S := by
        intro s h₁ h₂ v hv
        obtain ⟨C,hm,he⟩ := hS v (h₂ hv)
        exact (disjoint_left.mp (hsep C hm) (h₁ hv) he).elim
      refine ⟨B.S ∪ S,?_,?_⟩
      · intro v hv
        rcases mem_union.mp hv with u|u
        · exact ⟨B,List.mem_cons_self ..,u⟩
        obtain ⟨C,hm,he⟩ := hS v u
        exact ⟨C,List.mem_cons_of_mem B hm,he⟩
      have ht : influence H B.S ≤ b*Δ := by
        refine (sum_le_sum (hg B (List.mem_cons_self ..))).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc B (List.mem_cons_self ..))) hd
      have hn : 0 ≤ influence H B.S := sum_nonneg fun _ _ => by positivity
      rw [show energy (influence H) (B::L) = (influence H B.S)^2 + energy (influence H) L
          by simp [energy],
        show influence H (B.S ∪ S) = influence H B.S + influence H S from sum_union dis,
        mul_add,sq]
      exact add_le_add (mul_le_mul_of_nonneg_right ht hn) h
  obtain ⟨S,_,h⟩ := aux R hs hb hv
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold influence
  exact_mod_cast incidence_bound S hr
private theorem integral_charge (H : Hypergraph V) (U : Finset V) (b : V → Fin k) (v : V) (i : Fin k) :
    ∃ j ≤ degree H v, charge H U b v i = j := by
  let j := (H.filter fun e => e ∩ U = {v} ∧ ∀ w ∈ e \ U, b w = i).card
  have he : charge H U b v i = j := by
    unfold charge outside j
    rw [← sum_boole]
    simp only [ite_and]
  exact ⟨j,Nat.cast_le (α := ℝ) |>.mp (he ▸ (charge_bound H U b v i).2),he⟩

/-- One coloring works simultaneously for all prices. The expectation
uses the same distribution of outside colors for every test. -/
theorem assign_of_expected_prices [Fintype V] {L : ℕ} {D : Finset (Fin k → ℝ)}
    {hk : 0 < k} (ht : PriceTest hk L D) {H : Hypergraph V} {U : Finset V}
    (hs : separated H U) (hd : ∀ v ∈ U, degree H v ≤ L)
    (R : List (Block V k)) (b : V → Fin k) {T E : ℝ} (he : 0 ≤ E)
    (hv : D.card * energy (influence H) R ≤ E^2)
    (hm : ∀ w ∈ D, avg R b (bestCost hk H U w) ≤ T) :
    ∃ a : V → Fin k, (∀ v, (∀ B ∈ R, v ∉ B.S) → a v = b v) ∧
      Prices U (fun i => fixedLoad H U a i - (T+E)) (charge H U a) := by
  obtain ⟨a,ha,h⟩ := simultaneous_blocks D (bestCost hk H U) (influence H)
    (fun w hw => bestCost_sensitive hk hs (ht.1 w hw)) R b he hv
  refine ⟨a,ha,(ht.2 V U _ _ ?_).mpr ?_⟩
  · intro v hv i
    obtain ⟨n,hn,heq⟩ := integral_charge H U a v i
    exact ⟨n,hn.trans (hd v hv),heq⟩
  intro w hw
  have hh := (h w hw).trans (add_le_add (hm w hw) le_rfl)
  unfold bestCost invoice at hh
  unfold invoice
  simp only [mul_sub,sum_sub_distrib,← sum_mul,(ht.1 w hw).2,one_mul]
  linarith only [hh]

theorem finish_expected [Fintype V] {L : ℕ} {D : Finset (Fin k → ℝ)}
    {hk : 0 < k} (ht : PriceTest hk L D) {H : Hypergraph V} {U : Finset V}
    (hs : separated H U) (hd : ∀ v ∈ U, degree H v ≤ L)
    (R : List (Block V k)) (b : V → Fin k) {x E Z : ℝ} (he : 0 ≤ E)
    (hv : D.card * energy (influence H) R ≤ E^2)
    (hm : ∀ w ∈ D, avg R b (bestCost hk H U w) ≤ target k H + x)
    (hz : 0 ≤ Z) (hr : U.card * (k * (L:ℝ)^2) ≤ Z^2) : Feasible k H (x+E+Z) := by
  obtain ⟨a,_,h⟩ := assign_of_expected_prices ht hs hd R b he hv hm
  rw [add_assoc (target k H)] at h
  exact complete hk hs hd ⟨a,h⟩ hz hr

end
end BollobasScott.Reserve
