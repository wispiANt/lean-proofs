module
public import KSUglobal
public import KSDoubleWitness

@[expose] public section

/-!
# The ordinary Karp–Sipser packing prediction

A simple undirected graph on n labelled vertices is sampled using exactly
one Bernoulli variable for each pair i < j. Its packing number counts
vertices covered by disjoint edges and cycles. Isolates are counted only
among the labels remaining after all degree-one deletions.
-/
namespace U
open KS KSRandom KSAttachment KSAssembly Finset Filter Topology
noncomputable section
variable {n : ℕ} {c : ℝ}

/-- One coordinate for each possible undirected edge, with no loops. -/
abbrev Edge (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  unfold Edge; rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]

/-- The endpoints can be read in either order. -/
def graph (s : Finset (Edge n)) (i j : Fin n) :=
  ∃ e ∈ s, e.val = (i,j) ∨ e.val = (j,i)

def edgeMap (n : ℕ) : Edge n ↪ Fin n × Fin n := ⟨Subtype.val,Subtype.val_injective⟩

theorem graph_proj (s : Board n) : graph (KSRect.proj (edgeMap n) s) = U.net s := by
  funext i j
  apply propext
  constructor
  · rintro ⟨⟨⟨u,v⟩,lt⟩,hm,eq | eq⟩ <;> simp only [Prod.mk.injEq] at eq
    · obtain ⟨rfl,rfl⟩ := eq
      exact ⟨ne_of_lt lt,by rw [key,min_eq_left lt.le,max_eq_right lt.le]; exact (mem_filter.mp hm).2⟩
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨ne_of_gt lt,by rw [key,min_eq_right lt.le,max_eq_left lt.le]; exact (mem_filter.mp hm).2⟩
  rintro ⟨ne,h⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [key,min_eq_left lt.le,max_eq_right lt.le] at h
    exact ⟨⟨(i,j),lt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,.inl rfl⟩
  rw [key,min_eq_right lt.le,max_eq_left lt.le] at h
  exact ⟨⟨(j,i),lt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,.inr rfl⟩

open scoped Classical in
def probability (n : ℕ) (p : ℝ) (A : (Fin n → Fin n → Prop) → Prop) : ℝ :=
  ∑ s : Finset (Edge n), if A (graph s) then
    p ^ s.card * (1-p) ^ (n.choose 2 - s.card) else 0

theorem probability_eq (n : ℕ) (p : ℝ) (A : (Fin n → Fin n → Prop) → Prop) :
    probability n p A = mass p (fun s : Board n => A (U.net s)) := by
  classical
  have h : probability n p A = mass p (fun s : Finset (Edge n) => A (graph s)) := by
    unfold probability mass
    rw [powerset_univ]
    apply sum_congr rfl
    intro s _
    simp only [weight,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,edge_card]
  rw [h,← avg_ind,← KSRect.proj_avg p (edgeMap n)]
  simp_rw [graph_proj,avg_ind]

theorem normalized (n : ℕ) (p : ℝ) : probability n p (fun _ => True) = 1 := by
  rw [probability_eq,← avg_ind]
  simp [ind]

theorem typical_zero : Typical 0 Exact := by
  intro z hz
  refine Eventually.of_forall fun n => ?_
  have eq : U.net (∅ : Board n) = KSRandom.net (∅ : Board n) := by
    funext i j
    simp [U.net,KSRandom.net]
  have ex : Exact n (U.net (∅ : Board n)) := by rw [eq]; exact empty_exact n
  rw [zero_div,← avg_ind]
  refine le_trans ?_ hz.le
  conv_rhs => rw [← avg_const (V := Fin n × Fin n) 0 0]
  unfold avg
  apply sum_le_sum
  intro s _
  by_cases h : s = ∅
  · subst s
    simp [ind_no (not_not.mpr ex)]
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h
  rw [weight,prod_eq_zero hx (by rfl),zero_mul,zero_mul,zero_mul]

/-- Convert a double-cover matching estimate into the packing statement.
The cap at one changes only finitely many small values of n. -/
theorem limit_of_typical (hc : 0 ≤ c) (h : Typical c Exact) :
    Tendsto (fun n : ℕ => probability n (min 1 (c/n)) KSDouble.Attains) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [valid hc,h _ (half_pos he)] with n hn hl
  rw [min_eq_right hn.2.2.le,probability_eq]
  simp_rw [KSDouble.attains_iff (U.sym _) (U.irr _)]
  rw [mass_compl] at hl
  have up : mass (c/n) (fun s : Board n => Exact n (U.net s)) ≤ 1 := by
    rw [← avg_ind]
    exact (avg_mono hn.2.1 hn.2.2.le (g := fun _ => 1)
      (fun s => (ind_bounds _).2)).trans (avg_const _ _).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- In the subcritical regime, with high probability every legal order
attains the exact packing upper bound. -/
theorem exact_subcritical (c : ℝ) (hc : 0 ≤ c) (he : c < Real.exp 1) :
    Tendsto (fun n : ℕ => probability n (min 1 (c/n)) KSDouble.Attains) atTop (𝓝 1) := by
  apply limit_of_typical hc
  rcases hc.eq_or_lt with h | h
  · subst c
    exact typical_zero
  exact exact_of_bounds h he.ne (sub_robust h he) (sub_thin h he)

/-- The probability in the theorem is unchanged if we explicitly ask for
a single packing witnessing the equality for all terminal peeling orders. -/
theorem witness_probability (n : ℕ) (p : ℝ) :
    probability n p (fun E =>
      ∃ (S : Finset (Fin n)) (σ : Equiv.Perm ↥S), (∀ x : ↥S, E x (σ x)) ∧ (∀ x, σ x ≠ x) ∧
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          S.card + isolates H (2*k) = n) =
      probability n p KSDouble.Attains := by
  rw [probability_eq,probability_eq]
  congr 1
  funext s
  apply propext
  refine ⟨?_,KSDouble.attains_witness (U.irr _)⟩
  rintro ⟨S,σ,edge,_,all⟩ H k q h
  have w : KSDouble.Packing (U.net s) S := ⟨σ,edge⟩
  have le := w.le_nu
  have eq := all H k q h
  obtain ⟨T,t,ht⟩ := KSDouble.packing_max (U.net s)
  have b := KSDouble.packing_bound (U.sym _) (U.irr _) q t
  rw [Fintype.card_fin,ht] at b
  rw [KSDouble.packingNumber_eq_nu (U.sym _)] at b ⊢
  omega

end
end U
