module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sigma

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Fin.Rotate

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

-- Integral conventions adapted from YusterAllK, YAK/Statement.lean.
namespace YK3

open Finset

variable {V : Type*}

/-- `x 0 → x 1 → ⋯ → x (k - 1) → x 0` is a directed `k`-cycle on `k` distinct vertices
(`finRotate k i` is `i + 1`, and `0` for the last `i`). -/
def IsDirCycle (D : Digraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  Function.Injective x ∧ ∀ i, D.Adj (x i) (x (finRotate k i))

/-- The arc set of the cycle `x 0 → x 1 → ⋯ → x (k - 1) → x 0`. -/
def cycleArcs [DecidableEq V] {k : ℕ} (x : Fin k → V) : Finset (V × V) :=
  univ.image fun i => (x i, x (finRotate k i))

/-- `U` meets every directed `k`-cycle in at least one arc. -/
def IsCover (k : ℕ) (D : Digraph V) (U : Finset (V × V)) : Prop :=
  ∀ x : Fin k → V, IsDirCycle D x → ∃ i, (x i, x (finRotate k i)) ∈ U

/-- `P` is a family of arc sets of directed `k`-cycles, pairwise arc-disjoint. -/
def IsPacking [DecidableEq V] (k : ℕ) (D : Digraph V) (P : Finset (Finset (V × V))) : Prop :=
  (∀ C ∈ P, ∃ x : Fin k → V, IsDirCycle D x ∧ C = cycleArcs x) ∧
    (P : Set (Finset (V × V))).PairwiseDisjoint id

/-- `τ_k`: the fewest arcs meeting every directed `k`-cycle. -/
noncomputable def tau (k : ℕ) (D : Digraph V) : ℕ := sInf {n | ∃ U, IsCover k D U ∧ U.card = n}

/-- `ν_k`: the most pairwise arc-disjoint directed `k`-cycles. -/
noncomputable def nu [Fintype V] [DecidableEq V] (k : ℕ) (D : Digraph V) : ℕ := by
  classical exact ((univ : Finset (Finset (Finset (V × V)))).filter (IsPacking k D)).sup card

open scoped Classical
noncomputable section

def Oriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

variable [DecidableEq V]

/-- A finite support of cycle arc sets with nonnegative weights and unit capacities. -/
def Fractional (k : ℕ) (D : Digraph V) (P : Finset (Finset (V × V)))
    (w : Finset (V × V) → ℝ) : Prop :=
  (∀ A ∈ P, ∃ x : Fin k → V, IsDirCycle D x ∧ A = cycleArcs x) ∧
  (∀ A ∈ P, 0 ≤ w A) ∧ ∀ e, (∑ A ∈ P, if e ∈ A then w A else 0) ≤ 1

/-- For some b > 0 and every sufficiently large n, an oriented graph on n vertices has
cover number at least C times the value of every fractional packing plus b n².
The same graph satisfies the integral inequality with the same b. -/
def Gap (k : ℕ) (C : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Digraph (Fin n), Oriented D ∧
    (∀ P w, Fractional k D P w → C * (∑ A ∈ P, w A) + b * n^2 ≤ tau k D) ∧
    C * nu k D + b * n^2 ≤ tau k D

def threshold (k : ℕ) : ℝ :=
  (k : ℝ) / 2 / (1 - 1 / (18 * (2 * (k : ℝ) + 1)))

def Target : Prop := ∀ k : ℕ, 3 ≤ k → ∀ C : ℝ, 0 < C → C < threshold k → Gap k C

lemma integral_fractional {k : ℕ} {D : Digraph V} {P : Finset (Finset (V × V))}
    (h : IsPacking k D P) : Fractional k D P (fun _ => 1) := by
  refine ⟨h.1, fun _ _ => zero_le_one, fun e => ?_⟩
  rw [← sum_filter]
  have hs : (P.filter (fun A => e ∈ A)).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨hb, hf⟩ := mem_filter.mp hb
    by_contra hn
    exact disjoint_left.mp (h.2 ha hb hn) he hf
  simpa using (Nat.cast_le.mpr hs : ((P.filter (fun A => e ∈ A)).card : ℝ) ≤ (↑(1 : ℕ) : ℝ))

lemma weak_duality [Fintype V] {k : ℕ} {D : Digraph V}
    {P : Finset (Finset (V × V))} {w : Finset (V × V) → ℝ}
    (h : Fractional k D P w) (x : V × V → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ y : Fin k → V, IsDirCycle D y → 1 ≤ ∑ i, x (y i, y (finRotate k i))) :
    ∑ A ∈ P, w A ≤ ∑ e, x e := by
  calc
    _ ≤ ∑ A ∈ P, (∑ e ∈ A, x e) * w A := by
      apply sum_le_sum
      intro A ha
      apply le_mul_of_one_le_left (h.2.1 A ha)
      obtain ⟨y, hy, rfl⟩ := h.1 A ha
      rw [cycleArcs, sum_image fun i _ j _ hij => hy.1 (Prod.mk.inj hij).1]
      exact hc y hy
    _ = ∑ A ∈ P, ∑ e, x e * (if e ∈ A then w A else 0) := by
      apply sum_congr rfl
      intro A _
      simp [sum_mul, mul_ite]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hx e) (h.2.2 e)

lemma integral_bound [Fintype V] {k : ℕ} {D : Digraph V} {C b : ℝ}
    (h : ∀ P w, Fractional k D P w → C * (∑ A ∈ P, w A) + b ≤ tau k D) :
    C * nu k D + b ≤ tau k D := by
  have hne : ((univ : Finset (Finset (Finset (V × V)))).filter (IsPacking k D)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩
  obtain ⟨P, hP, hcard⟩ := exists_mem_eq_sup _ hne card
  unfold nu
  rw [hcard]
  simpa using h P _ (integral_fractional (mem_filter.mp hP).2)

lemma threshold_gt (k : ℕ) (hk : 3 ≤ k) : (k : ℝ) / 2 < threshold k := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) < 1 - 1 / (18 * (2 * (k : ℝ) + 1)) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith
  unfold threshold
  rw [lt_div_iff₀ hd, mul_sub, mul_one]
  exact sub_lt_self _ (by have : (0 : ℝ) < k := by linarith
                          positivity)

theorem all_half_of_target (ht : Target) (k : ℕ) (hk : 3 ≤ k) : Gap k (k / 2) :=
  ht k hk _ (by have : 0 < k := by omega
                positivity) (threshold_gt k hk)

theorem triangle_of_target (ht : Target) : Gap 3 (3/2) := by
  simpa using all_half_of_target ht 3 (by decide)

theorem triangle_range_of_target (ht : Target) (C : ℝ) (hc : 0 < C)
    (hlt : C < 189/125) : Gap 3 C := by
  apply ht 3 (by decide) C hc
  convert hlt using 1
  norm_num [threshold]

def edge {k : ℕ} (v : Fin k → V) (i : Fin k) := (v i, v (finRotate k i))

omit [DecidableEq V] in
lemma closed_sum {k : ℕ} (v : Fin k → V) (p : V → ℝ) :
    ∑ i, (p (edge v i).1 - p (edge v i).2) = 0 := by
  simp only [edge, sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.sum_comp (finRotate k) (fun i => p (v i))).symm)

/-- Matching all but one marked position suffices to recover the last edge.
The other word may repeat vertices and edges. -/
theorem recover_edge {k : ℕ} (z w : Fin k → V) (a b : Fin k)
    (hne : (edge z a).1 ≠ (edge z a).2)
    (h : ∀ f : V × V → ℝ, ∑ i ∈ univ.erase a, f (edge z i) =
      ∑ i ∈ univ.erase b, f (edge w i)) : edge z a = edge w b := by
  have eq (p : V → ℝ) :
      p (edge z a).1 - p (edge z a).2 = p (edge w b).1 - p (edge w b).2 := by
    have hz := closed_sum z p
    have hw := closed_sum w p
    rw [← add_sum_erase _ _ (mem_univ a)] at hz
    rw [← add_sum_erase _ _ (mem_univ b)] at hw
    have hh := h (fun e => p e.1 - p e.2)
    linarith
  apply Prod.ext
  · have hh := eq (fun v => if (edge z a).1 = v then 1 else 0)
    by_contra hn
    simp [hne, hn] at hh
    split at hh <;> norm_num at hh
  · have hh := eq (fun v => if (edge z a).2 = v then 1 else 0)
    by_contra hn
    simp [Ne.symm hne, hn] at hh
    split at hh <;> norm_num at hh

omit [DecidableEq V] in
theorem two_unrestricted {k : ℕ} (hk : 0 < k) {D : Digraph V}
    (loopless : ∀ v, ¬ D.Adj v v) {z : Fin k → V} (hz : IsDirCycle D z)
    (w : Fin k → V) (x : V × V → ℝ)
    (high : 1 ≤ ∑ i, x (edge z i)) (low : ∑ i, x (edge w i) < 1) :
    ∃ i j, i ≠ j ∧ (∀ b, edge z i ≠ edge w b) ∧ (∀ b, edge z j ≠ edge w b) := by
  classical
  have other (a : Fin k) : ∃ i, i ≠ a ∧ ∀ b, edge z i ≠ edge w b := by
    by_contra! bad
    let s := univ.erase a
    have sel : ∀ i, ∃ b, i ≠ a → edge z i = edge w b := by
      intro i
      by_cases hi : i = a
      · exact ⟨a, fun h => (h hi).elim⟩
      obtain ⟨b, hb⟩ := bad i hi
      exact ⟨b, fun _ => hb⟩
    choose g hg using sel
    have inj : Set.InjOn g (s : Set (Fin k)) := by
      intro i hi j hj he
      apply hz.1
      exact congrArg Prod.fst ((hg i (mem_erase.mp hi).1).trans
        ((congrArg (edge w) he).trans (hg j (mem_erase.mp hj).1).symm))
    have hc : (univ \ s.image g).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_image_of_injOn inj]
      simp [s, card_erase_of_mem]
      omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hc
    have hm (f : V × V → ℝ) : ∑ i ∈ univ.erase a, f (edge z i) =
        ∑ i ∈ univ.erase b, f (edge w i) := by
      rw [erase_eq _ b, ← hb, Finset.sdiff_sdiff_eq_self (subset_univ _), sum_image inj]
      exact sum_congr rfl fun i hi => congrArg f (hg i (mem_erase.mp hi).1)
    have hn : (edge z a).1 ≠ (edge z a).2 := by
      intro he
      have ha : D.Adj (edge z a).1 (edge z a).2 := hz.2 a
      rw [he] at ha
      exact loopless _ ha
    have he := recover_edge z w a b hn hm
    rw [← add_sum_erase _ _ (mem_univ a), he, hm x, add_sum_erase _ (fun i => x (edge w i)) (mem_univ b)] at high
    exact low.not_ge high
  obtain ⟨i, _, hi⟩ := other ⟨0,hk⟩
  obtain ⟨j, hj, hh⟩ := other i
  exact ⟨i,j,Ne.symm hj,hi,hh⟩

section Amplify
variable [Fintype V] {k q : ℕ} {D : Digraph V}

def liftGraph {n : ℕ} (D : Digraph V) (f : V × Fin q ↪ Fin n) : Digraph (Fin n) where
  Adj a b := ∃ u v : V × Fin q, D.Adj u.1 v.1 ∧ f u = a ∧ f v = b

omit [DecidableEq V] [Fintype V] in
lemma oriented_lift {n : ℕ} (f : V × Fin q ↪ Fin n) (h : Oriented D) :
    Oriented (liftGraph D f) := by
  have asym : ∀ a b, (liftGraph D f).Adj a b → ¬ (liftGraph D f).Adj b a := by
    rintro _ _ ⟨u,v,hu,rfl,rfl⟩ ⟨w,z,hw,he,hf⟩
    rw [f.injective he, f.injective hf] at hw
    exact h.2 _ _ hu hw
  exact ⟨fun v h' => asym v v h' h', asym⟩

lemma lift_tau {n : ℕ} (f : V × Fin q ↪ Fin n) (hk : 0 < k) (hq : 0 < q)
    (h : Oriented D) : q^2 * tau k D ≤ tau k (liftGraph D f) := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  obtain ⟨U, hU, hc⟩ : ∃ U, IsCover k (liftGraph D f) U ∧ #U = tau k (liftGraph D f) :=
    Nat.sInf_mem (s := {m | ∃ U, IsCover k (liftGraph D f) U ∧ #U = m})
      ⟨_, univ, fun _ _ => ⟨⟨0, hk⟩, mem_univ _⟩, rfl⟩
  let g (s : V → Fin q) (v : V) := f (v, s v)
  let A (s : V → Fin q) := univ.filter fun e : V × V =>
    e.1 ≠ e.2 ∧ (g s e.1, g s e.2) ∈ U
  have ht (s) : tau k D ≤ #(A s) := by
    refine Nat.sInf_le ⟨A s, fun y hy => ?_, rfl⟩
    obtain ⟨i, hi⟩ := hU (g s ∘ y)
      ⟨fun _ _ he => hy.1 (Prod.mk.inj (f.injective he)).1,
        fun j => ⟨(y j, _), (y (finRotate k j), _), hy.2 j, rfl, rfl⟩⟩
    have hn : y i ≠ y (finRotate k i) := by
      intro he
      have ha := hy.2 i
      rw [he] at ha
      exact h.1 _ ha
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hn, hi⟩⟩
  let S := (univ.sigma A) ×ˢ (univ : Finset (Fin q × Fin q))
  let T := (univ : Finset (V → Fin q)) ×ˢ U
  let code (a : (Σ _ : V → Fin q, V × V) × (Fin q × Fin q)) :=
    ((fun v => if v = a.1.2.1 then a.2.1 else if v = a.1.2.2 then a.2.2 else a.1.1 v),
      (g a.1.1 a.1.2.1, g a.1.1 a.1.2.2))
  have bound : #S ≤ #T := by
    apply card_le_card_of_injOn code
    · intro a ha
      exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp
        (mem_sigma.mp (mem_product.mp ha).1).2).2.2⟩
    rintro ⟨⟨s,u,v⟩,a,b⟩ hs ⟨⟨t,w,z⟩,c,d⟩ _ he
    have hn : u ≠ v := (mem_filter.mp (mem_sigma.mp (mem_product.mp hs).1).2).2.1
    obtain ⟨heq, hh⟩ := Prod.mk.inj he
    obtain ⟨hu,hv⟩ := Prod.mk.inj hh
    obtain ⟨rfl,hsu⟩ := Prod.mk.inj (f.injective hu)
    obtain ⟨rfl,hsv⟩ := Prod.mk.inj (f.injective hv)
    have ha : a = c := by simpa using congrFun heq u
    have hb : b = d := by simpa [Ne.symm hn] using congrFun heq v
    have hst : s = t := by
      funext i
      by_cases hi : i = u
      · exact hi.symm ▸ hsu
      by_cases hj : i = v
      · exact hj.symm ▸ hsv
      simpa [hi,hj] using congrFun heq i
    rw [hst,ha,hb]
  simp only [S,T, card_product, card_sigma, card_univ, Fintype.card_prod,
    Fintype.card_fin] at bound
  rw [← hc]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V → Fin q))
  calc
    _ = (∑ _ : V → Fin q, tau k D) * (q*q) := by simp [pow_two, mul_assoc,mul_comm]
    _ ≤ _ := (Nat.mul_le_mul_right _ (sum_le_sum (fun s _ => ht s))).trans bound

def WalkCover (k : ℕ) (D : Digraph V) (x : V × V → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ y : Fin k → V, (∀ i, D.Adj (y i) (y (finRotate k i))) →
    1 ≤ ∑ i, x (edge y i)

omit [DecidableEq V] in
lemma lift_frac {n : ℕ} (f : V × Fin q ↪ Fin n) {x : V × V → ℝ} (hx : WalkCover k D x)
    {P w} (hp : Fractional k (liftGraph D f) P w) :
    ∑ A ∈ P, w A ≤ (q : ℝ)^2 * ∑ e, x e := by
  classical
  let pair (e : V × V) (a : Fin q × Fin q) := (f (e.1,a.1), f (e.2,a.2))
  let y (b : Fin n × Fin n) := ∑ e, ∑ a, if pair e a = b then x e else 0
  have hy (b) : 0 ≤ y b := sum_nonneg fun e _ => sum_nonneg fun a _ => by
    split
    · exact hx.1 e
    · exact le_rfl
  have cost : ∑ b, y b = (q : ℝ)^2 * ∑ e, x e := by
    unfold y
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    rw [sum_comm]
    simp [Fintype.card_prod, pow_two]
  rw [← cost]
  apply weak_duality hp y hy
  intro z hz
  have pre (i) : ∃ u, f u = z i := by
    obtain ⟨u,_,_,hu,_⟩ := hz.2 i
    exact ⟨u,hu⟩
  choose u hu using pre
  have adj (i) : D.Adj (u i).1 (u (finRotate k i)).1 := by
    obtain ⟨a,b,hab,ha,hb⟩ := hz.2 i
    rw [f.injective (ha.trans (hu i).symm), f.injective (hb.trans (hu _).symm)] at hab
    exact hab
  apply (hx.2 (fun i => (u i).1) adj).trans
  apply sum_le_sum
  intro i _
  let e := ((u i).1, (u (finRotate k i)).1)
  let a := ((u i).2, (u (finRotate k i)).2)
  have he : pair e a = (z i, z (finRotate k i)) := Prod.ext (hu i) (hu _)
  change x e ≤ y _
  unfold y
  refine le_trans ?_ (single_le_sum (f := fun c => ∑ d,
    if pair c d = (z i, z (finRotate k i)) then x c else 0)
    (fun c _ => sum_nonneg fun _ _ => by split <;> first | exact hx.1 c | exact le_rfl) (mem_univ e))
  refine le_trans ?_ (single_le_sum (f := fun d =>
    if pair e d = (z i, z (finRotate k i)) then x e else 0)
    (fun _ _ => by split <;> first | exact hx.1 e | exact le_rfl) (mem_univ a))
  rw [ite_eq_left he]

/-- All large orders follow from one finite unweighted witness. -/
theorem amplify (hk : 0 < k) (ho : Oriented D) (hv : 0 < Fintype.card V)
    {x : V × V → ℝ} (hx : WalkCover k D x) {C : ℝ} (hc : 0 ≤ C)
    (gap : C * (∑ e, x e) < tau k D) : Gap k C := by
  let h := Fintype.card V
  let δ := (tau k D : ℝ) - C * (∑ e, x e)
  have hd : 0 < δ := sub_pos.mpr gap
  have hh : (0 : ℝ) < h := by exact_mod_cast hv
  refine ⟨δ / (4 * (h : ℝ)^2), by positivity, 2*h, ?_⟩
  intro n hn
  let l := n / h
  have hl : 0 < l := Nat.div_pos (by omega) hv
  obtain ⟨f⟩ : Nonempty (V × Fin l ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      exact Nat.div_mul_le_self n h)
  refine ⟨liftGraph D f, oriented_lift f ho, ?_⟩
  suffices H : ∀ P w, Fractional k (liftGraph D f) P w →
      C * (∑ A ∈ P, w A) + δ / (4 * (h : ℝ)^2) * n^2 ≤ tau k (liftGraph D f) from
    ⟨H, integral_bound H⟩
  intro P w hp
  have hnl : n ≤ 2*l*h := by
    have hr : n%h < h := Nat.mod_lt n hv
    have hm : l*h + n%h = n := by rw [mul_comm, add_comm]; exact Nat.mod_add_div n h
    have hb : h ≤ l*h := Nat.le_mul_of_pos_left h hl
    rw [mul_assoc]
    omega
  have hr : (n : ℝ) ≤ 2*l*h := by exact_mod_cast hnl
  have hs : (n : ℝ)^2 ≤ (2*(l : ℝ)*h)^2 := by gcongr
  have he : δ / (4 * (h : ℝ)^2) * n^2 ≤ (l : ℝ)^2 * δ := by
    apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ δ / (4 * (h : ℝ)^2) by positivity)).trans
    apply le_of_eq
    field_simp
    norm_num
  calc
    _ ≤ C * ((l : ℝ)^2 * ∑ e, x e) + (l : ℝ)^2 * δ :=
      add_le_add (mul_le_mul_of_nonneg_left (lift_frac f hx hp) hc) he
    _ = (l : ℝ)^2 * tau k D := by unfold δ; rw [mul_sub]; linarith
    _ ≤ _ := by exact_mod_cast lift_tau f hk hl ho
end Amplify

/-- A frozen separated graph. Labels off its arcs can be taken to be zero. -/
structure Base (k : ℕ) where
  size : ℕ
  graph : Digraph (Fin size)
  oriented : Oriented graph
  label : Fin size × Fin size → ℝ
  nonneg : ∀ e, 0 ≤ label e

namespace Base
variable {k : ℕ} (B : Base k)

def marked (z : Fin k → Fin B.size) :=
  IsDirCycle B.graph z ∧ 1 ≤ ∑ i, B.label (edge z i)

def bad (w : Fin k → Fin B.size) :=
  (∀ i, B.graph.Adj (w i) (w (finRotate k i))) ∧ ∑ i, B.label (edge w i) < 1

/-- Only marked cycles whose images are simple in the frozen graph are needed. -/
structure Stage where
  size : ℕ
  pos : 0 < size
  graph : Digraph (Fin size)
  oriented : Oriented graph
  proj : Fin size → Fin B.size
  map : ∀ u v, graph.Adj u v → B.graph.Adj (proj u) (proj v)

variable {B}
namespace Stage
def label (S : Stage B) (e : Fin S.size × Fin S.size) : ℝ :=
  if S.graph.Adj e.1 e.2 then B.label (S.proj e.1, S.proj e.2) else 0

def expensive (S : Stage B) (C : ℝ) : Prop :=
  ∀ U : Finset (Fin S.size × Fin S.size),
    (∀ z : Fin k → Fin S.size, IsDirCycle S.graph z → B.marked (S.proj ∘ z) →
      ∃ i, edge z i ∈ U) → C * (∑ e, S.label e) < U.card

def realizes (S : Stage B) (w : Fin k → Fin B.size) : Prop :=
  ∃ z : Fin k → Fin S.size, (∀ i, S.graph.Adj (z i) (z (finRotate k i))) ∧ S.proj ∘ z = w

lemma finish (S : Stage B) {C : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (h : S.expensive C)
    (clean : ∀ w, B.bad w → ¬ S.realizes w) : Gap k C := by
  have hx : WalkCover k S.graph S.label := by
    constructor
    · intro e
      unfold label
      split
      · apply B.nonneg
      · exact le_rfl
    intro z hz
    have eq (i) : S.label (edge z i) = B.label (edge (S.proj ∘ z) i) := by
      simp only [label, edge, hz i, ↓reduceIte, Function.comp_apply]
    simp_rw [eq]
    by_contra! low
    exact clean _ ⟨fun i => S.map _ _ (hz i),low⟩ ⟨z,hz,rfl⟩
  apply amplify hk S.oriented (by simpa using S.pos) hx hc
  obtain ⟨U, hU, he⟩ : ∃ U, IsCover k S.graph U ∧ #U = tau k S.graph :=
    Nat.sInf_mem (s := {m | ∃ U, IsCover k S.graph U ∧ #U = m})
      ⟨_, univ, fun _ _ => ⟨⟨0, hk⟩, mem_univ _⟩, rfl⟩
  rw [← he]
  exact h U fun z hz _ => hU z hz
end Stage

variable (B)
/-- Interface for a sparse lift followed by equalization of costs.
Each stage can use a different fiber size. -/
def Step (C : ℝ) : Prop :=
  ∀ S : Stage B, S.expensive C → ∀ w, B.bad w →
    (∀ z, B.marked z → ∃ i j, i ≠ j ∧ (∀ b, edge z i ≠ edge w b) ∧
      (∀ b, edge z j ≠ edge w b)) →
    ∃ T : Stage B, T.expensive C ∧ ¬ T.realizes w ∧ ∀ v, T.realizes v → S.realizes v

theorem erase_all {C : ℝ} (hk : 0 < k) (hc : 0 ≤ C)
    (start : ∃ S : Stage B, S.expensive C) (step : B.Step C) : Gap k C := by
  classical
  have aux (F : Finset (Fin k → Fin B.size)) :
      ∃ S : Stage B, S.expensive C ∧ ∀ w ∈ F, B.bad w → ¬ S.realizes w := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨S,hs⟩ := start
      exact ⟨S,hs,by simp⟩
    | @insert w F _ ih =>
      obtain ⟨S,hs,free⟩ := ih
      by_cases hw : B.bad w
      · obtain ⟨T,ht,absent,proj⟩ := step S hs w hw (fun z hz =>
          two_unrestricted hk B.oriented.1 hz.1 w B.label hz.2 hw.2)
        refine ⟨T,ht,?_⟩
        intro v hv hb hv'
        rcases mem_insert.mp hv with rfl | hv
        · exact absent hv'
        · exact free v hv hb (proj v hv')
      · refine ⟨S,hs,?_⟩
        intro v hv hb
        rcases mem_insert.mp hv with rfl | hv
        · exact (hw hb).elim
        · exact free v hv hb
  obtain ⟨S,hs,free⟩ := aux univ
  exact S.finish hk hc hs fun v => free v (mem_univ v)
end Base

namespace Base
variable {k : ℕ} {B : Base k}

/-- A single new coordinate obstructs lifts of the specified image word. -/
structure Restriction (S T : Stage B) (w : Fin k → Fin B.size) where
  t : ℕ
  M : Digraph (Fin t)
  noWalk : ∀ a : Fin k → Fin t, (∀ i, M.Adj (a i) (a (finRotate k i))) → False
  parent : Fin T.size → Fin S.size
  coord : Fin T.size → Fin t
  over : ∀ u, S.proj (parent u) = T.proj u
  maps : ∀ u v, T.graph.Adj u v → S.graph.Adj (parent u) (parent v)
  restricted : ∀ u v, T.graph.Adj u v → (∃ i, (T.proj u,T.proj v) = edge w i) →
    M.Adj (coord u) (coord v)

lemma Restriction.erases {S T : Stage B} {w} (r : Restriction S T w) :
    ¬ T.realizes w ∧ ∀ v, T.realizes v → S.realizes v := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact r.noWalk (r.coord ∘ z) fun i => r.restricted _ _ (hz i) ⟨i,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨r.parent ∘ z,fun i => r.maps _ _ (hz i),funext fun i => r.over (z i)⟩
end Base

def Construction : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ C : ℝ, 0 < C → C < threshold k →
    ∃ B : Base k, (∃ S : B.Stage, S.expensive C) ∧ B.Step C

theorem target_of_construction (h : Construction) : Target := by
  intro k hk C hc hlt
  obtain ⟨B,start,step⟩ := h k hk C hc hlt
  exact B.erase_all (by omega) hc.le start step

end
end YK3

namespace YK3
open Finset
open scoped Classical

lemma Gap.mono {k : ℕ} {C C' : ℝ} (h : Gap k C) (le : C' ≤ C) : Gap k C' := by
  obtain ⟨b,hb,N,h⟩ := h
  refine ⟨b,hb,N,?_⟩
  intro n hn
  obtain ⟨D,ho,hf,_⟩ := h n hn
  have H : ∀ P w, Fractional k D P w → C' * (∑ A ∈ P, w A) + b * n^2 ≤ tau k D := by
    intro P w hp
    exact (add_le_add_left (mul_le_mul_of_nonneg_right le (sum_nonneg hp.2.1)) _).trans
      (hf P w hp)
  exact ⟨D,ho,H,integral_bound H⟩

theorem triangle_all_of_target (ht : Target) (C : ℝ) (hlt : C < 189/125) : Gap 3 C := by
  by_cases hc : 0 < C
  · exact triangle_range_of_target ht C hc hlt
  exact (triangle_of_target ht).mono (by linarith)

section Rounding
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Penalize each fully retained mark by the total cost. -/
noncomputable def score (w : E → ℝ) (F : Finset (Finset E)) (p : E → ℝ) : ℝ :=
  ∑ e, w e * p e - (∑ e, w e) * ∑ A ∈ F, ∏ e ∈ A, p e

lemma score_split (w : E → ℝ) (F : Finset (Finset E)) (p : E → ℝ) (i : E) :
    score w F p = (1-p i) * score w F (Function.update p i 0) +
      p i * score w F (Function.update p i 1) := by
  let a := Function.update p i 0
  let b := Function.update p i 1
  have lin : ∑ e, w e * p e = (1-p i) * (∑ e, w e * a e) + p i * ∑ e, w e * b e := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e = i
    · simp [a,b,he,mul_comm]
    simp [a,b,he]
    linarith
  have prod : (∑ A ∈ F, ∏ e ∈ A, p e) = (1-p i) * (∑ A ∈ F, ∏ e ∈ A, a e) +
      p i * ∑ A ∈ F, ∏ e ∈ A, b e := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases hi : i ∈ A
    · rw [prod_eq_zero hi (show a i = 0 by simp [a]), mul_zero, zero_add,
        ← mul_prod_erase A b hi, show b i = 1 by simp [b], one_mul, ← mul_prod_erase A p hi]
      congr 1
      exact prod_congr rfl fun j hj => by simp [b,(mem_erase.mp hj).1]
    have ha : (∏ e ∈ A, a e) = ∏ e ∈ A, p e := prod_congr rfl fun j hj => by
      simp [a, show j ≠ i by rintro rfl; contradiction]
    have hb : (∏ e ∈ A, b e) = ∏ e ∈ A, p e := prod_congr rfl fun j hj => by
      simp [b, show j ≠ i by rintro rfl; contradiction]
    rw [ha,hb]
    linarith
  unfold score
  rw [lin,prod]
  unfold a b
  linarith

lemma score_round (w : E → ℝ) (F : Finset (Finset E)) (p : E → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset E) :
    ∃ q : E → ℝ, score w F p ≤ score w F q ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      ∀ i ∈ s, q i = 0 ∨ q i = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq,hb,hs⟩ := ih
    have sel : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ score w F q ≤ score w F (Function.update q i t) := by
      by_cases h : score w F q ≤ score w F (Function.update q i 0)
      · exact ⟨0,Or.inl rfl,h⟩
      refine ⟨1,Or.inr rfl,?_⟩
      by_contra! hn
      have eq := score_split w F q i
      have h1 := mul_nonneg (sub_nonneg.mpr (hb i).2) (sub_nonneg.mpr (le_of_not_ge h))
      have h2 := mul_nonneg (hb i).1 (sub_nonneg.mpr hn.le)
      by_cases hz : q i = 0
      · simp [hz] at eq
        exact h eq.le
      have hh := mul_pos (lt_of_le_of_ne (hb i).1 (Ne.symm hz)) (sub_pos.mpr hn)
      linarith
    obtain ⟨t,ht,he⟩ := sel
    refine ⟨_,hq.trans he,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · rcases ht with rfl | rfl <;> simp [hj]
      simpa [hj] using hb j
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using ht
    simpa [show j ≠ i by rintro rfl; contradiction] using hs j hj

/-- Deterministic rounding of the retained arcs.
The vertex indices are held fixed, so this bound can be averaged over them. -/
theorem retained_bound (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (F : Finset (Finset E))
    (p : E → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (H : ℝ) (hH : 0 ≤ H)
    (opt : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) → ∑ i ∈ U, w i ≤ H) :
    score w F p ≤ H := by
  obtain ⟨q,he,hq,hb⟩ := score_round w F p hp univ
  let U := univ.filter (fun i => q i = 1)
  have lin : ∑ i, w i * q i = ∑ i ∈ U, w i := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    rcases hb i hi with h | h <;> simp [h]
  have hn (A : Finset E) : 0 ≤ ∏ i ∈ A, q i := by
    by_cases ha : A ⊆ U
    · rw [prod_eq_one (fun i hi => (mem_filter.mp (ha hi)).2)]
      exact zero_le_one
    obtain ⟨i,hi,hu⟩ := not_subset.mp ha
    have hz := (hb i (mem_univ _)).resolve_right fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [prod_eq_zero hi hz]
  apply he.trans
  unfold score
  rw [lin]
  have ht : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  by_cases good : ∀ A ∈ F, ¬ A ⊆ U
  · exact (sub_le_self _ (mul_nonneg ht (sum_nonneg fun A _ => hn A))).trans (opt U good)
  push Not at good
  obtain ⟨A,ha,hu⟩ := good
  have h1 : 1 ≤ ∑ A ∈ F, ∏ i ∈ A, q i := by
    have h := single_le_sum (f := fun A => ∏ i ∈ A, q i) (fun B _ => hn B) ha
    rwa [prod_eq_one (fun i hi => (mem_filter.mp (hu hi)).2)] at h
  have h2 : ∑ i ∈ U, w i ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i
  exact (sub_nonpos.mpr (h2.trans (le_mul_of_one_le_right ht h1))).trans hH
end Rounding
end YK3
