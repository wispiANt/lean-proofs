module

public import RainbowP4.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Products of edge densities without a rainbow three-edge path.
The palette at a vertex records colors of original degree at least three.
This lets us account for deletion directly in the ordered edge count.
All palette masses are vertex counts until the final division by n.

* `product_upper` uses the common quadratic bound for the palette counts.
* `product_theorem` gives the sharp estimate for even m ≥ 2 and all m ≥ 8.
* `seven` gives the separate sharp estimate for m = 7. -/

open Finset
open scoped Classical
noncomputable section
namespace RainbowP4

variable {m n : ℕ}

private def ind (p : Prop) : ℝ := if p then 1 else 0

private lemma ind0 (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

private lemma row (g : SimpleGraph (Fin n)) (u : Fin n) :
    ∑ v, ind (g.Adj u v) = (g.degree u : ℝ) := by
  simp [ind, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

private lemma count (g : SimpleGraph (Fin n)) :
    ∑ u, ∑ v, ind (g.Adj u v) = 2 * (g.edgeFinset.card : ℝ) := by
  simp_rw [row]
  exact_mod_cast g.sum_degrees_eq_twice_card_edges

lemma density_bounds (g : SimpleGraph (Fin n)) : 0 ≤ density g ∧ density g ≤ 1 := by
  refine ⟨by unfold density; positivity, ?_⟩
  unfold density
  rw [← count]
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  calc
    _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold ind; split <;> norm_num
    _ = _ := by simp [sq]

private def pal (G : Fin m → SimpleGraph (Fin n)) (v : Fin n) :=
  univ.filter fun i => 3 ≤ (G i).degree v

private lemma fresh {g : SimpleGraph (Fin n)} {u : Fin n} (h : 3 ≤ g.degree u)
    (v w : Fin n) : ∃ a, g.Adj u a ∧ a ≠ v ∧ a ≠ w := by
  by_contra! hn
  have sub : g.neighborFinset u ⊆ {v,w} := by
    intro a ha
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (hn a (by simpa using ha))
  have := (card_le_card sub).trans (card_insert_le v {w})
  rw [SimpleGraph.card_neighborFinset_eq_degree, card_singleton] at this
  omega

variable {G : Fin m → SimpleGraph (Fin n)}

private lemma noWalk (h : Free G) {i j k : Fin m} {u v : Fin n}
    (e : (G j).Adj u v) (hi : i ∈ pal G u) (hk : k ∈ pal G v)
    (ij : i ≠ j) (jk : j ≠ k) : i = k := by
  obtain ⟨a, ea, av, _⟩ := fresh (mem_filter.mp hi).2 v v
  obtain ⟨d, ed, du, da⟩ := fresh (mem_filter.mp hk).2 u a
  exact by_contra fun ik => h ij jk ik ea.symm e ed av da.symm du.symm

private lemma forced (h : Free G) {i : Fin m} {u v : Fin n}
    (e : (G i).Adj u v) (hu : 2 < (pal G u).card) (hv : i ∈ pal G v) :
    (pal G v).card = 1 := by
  suffices pal G v = {i} by rw [this, card_singleton]
  apply Subset.antisymm _ (singleton_subset_iff.mpr hv)
  intro k hk
  apply mem_singleton.mpr
  by_contra ki
  have sub : pal G u ⊆ {i,k} := by
    intro j hj
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr fun ji => noWalk h e hj hk ji (Ne.symm ki)
  have := (card_le_card sub).trans (card_insert_le i {k})
  rw [card_singleton] at this
  omega

private def small (p : Finset (Fin m)) (i : Fin m) := ind (i ∈ p ∧ p.card ≤ 2)
private def single (p : Finset (Fin m)) (i : Fin m) := ind (i ∈ p ∧ p.card = 1)
private def big (p : Finset (Fin m)) := ind (2 < p.card)

private lemma budget (p : Finset (Fin m)) :
    (∑ i, small p i) + (∑ i, single p i) + 2 * big p ≤ 2 := by
  have aux (q : Prop) : (∑ i, ind (i ∈ p ∧ q)) = if q then (p.card : ℝ) else 0 := by
    by_cases h : q <;> simp [ind, h]
  unfold small single big
  rw [aux, aux]
  unfold ind
  by_cases h : p.card ≤ 2
  · have hh : (p.card : ℝ) ≤ 2 := by exact_mod_cast h
    by_cases e : p.card = 1
    · norm_num [e]
    simp [h, e, not_lt.mpr h, hh]
  · norm_num [h, lt_of_not_ge h, show p.card ≠ 1 by omega]

private def lost (g : SimpleGraph (Fin n)) (u v : Fin n) :=
  ind (g.degree u < 3 ∧ g.Adj u v)

private lemma loss (g : SimpleGraph (Fin n)) :
    ∑ u, ∑ v, lost g u v ≤ 2 * (n : ℝ) := by
  calc
    _ ≤ ∑ _u : Fin n, (2 : ℝ) := by
      apply sum_le_sum
      intro u _
      by_cases h : g.degree u < 3
      · simp only [lost, h, true_and, row]
        exact_mod_cast (show g.degree u ≤ 2 by omega)
      · simp [lost, ind, h]
    _ = _ := by simp [mul_comm]

private lemma pointwise (h : Free G) (i : Fin m) (u v : Fin n) :
    ind ((G i).Adj u v) ≤
      ind ((G i).Adj u v) * (small (pal G u) i * small (pal G v) i) +
      big (pal G u) * single (pal G v) i +
      single (pal G u) i * big (pal G v) +
      lost (G i) u v + lost (G i) v u := by
  have aux {p q r s t : Prop} (a : p ∨ q ∨ r ∨ s ∨ t) :
      1 ≤ ind p + ind q + ind r + ind s + ind t := by
    have hp := ind0 p
    have hq := ind0 q
    have hr := ind0 r
    have hs := ind0 s
    have ht := ind0 t
    have one (w : Prop) (hw : w) : ind w = 1 := by simp [ind, hw]
    rcases a with a|a|a|a|a <;> linarith [one _ a]
  by_cases e : (G i).Adj u v
  · rw [show ind ((G i).Adj u v) = 1 by simp [ind, e]]
    have mul (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
      by_cases hp : p <;> simp [ind, hp]
    unfold small single big lost
    simp only [one_mul, mul]
    apply aux
    by_cases hu : i ∈ pal G u
    · by_cases hv : i ∈ pal G v
      · rcases le_or_gt (pal G u).card 2 with a|a
        · rcases le_or_gt (pal G v).card 2 with b|b
          · exact .inl ⟨⟨hu,a⟩,hv,b⟩
          · exact .inr (.inr (.inl ⟨⟨hu,forced h e.symm b hu⟩,b⟩))
        exact .inr (.inl ⟨a,hv,forced h e a hv⟩)
      exact .inr (.inr (.inr (.inr ⟨by simpa [pal] using hv,e.symm⟩)))
    exact .inr (.inr (.inr (.inl ⟨by simpa [pal] using hu,e⟩)))
  · simp only [ind, ite_eq_right e]
    unfold small single big lost ind
    positivity

private lemma rectangle (f g : Fin n → ℝ) :
    ∑ u, ∑ v, f u * g v = (∑ u, f u) * ∑ v, g v := by
  simp_rw [← mul_sum, ← sum_mul]

private def coreCount (G : Fin m → SimpleGraph (Fin n)) (i : Fin m) :=
  ∑ u, ∑ v, ind ((G i).Adj u v) * (small (pal G u) i * small (pal G v) i)

private lemma edgesCore (h : Free G) (i : Fin m) :
    2 * ((G i).edgeFinset.card : ℝ) ≤
      coreCount G i +
      2 * (∑ u, big (pal G u)) * (∑ u, single (pal G u) i) + 4 * n := by
  rw [← count]
  have he := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ => pointwise h i u v
  simp only [sum_add_distrib] at he
  unfold coreCount
  rw [rectangle (fun u => big (pal G u)) (fun u => single (pal G u) i),
      rectangle (fun u => single (pal G u) i) (fun u => big (pal G u))] at he
  have hl := loss (G i)
  have hr := hl
  rw [sum_comm] at hr
  linarith

private lemma edges (h : Free G) (i : Fin m) :
    2 * ((G i).edgeFinset.card : ℝ) ≤
      (∑ u, small (pal G u) i)^2 +
      2 * (∑ u, big (pal G u)) * (∑ u, single (pal G u) i) + 4 * n := by
  refine (edgesCore h i).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [sq, ← rectangle]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply mul_le_of_le_one_left (mul_nonneg (ind0 _) (ind0 _))
  unfold ind
  split <;> norm_num

lemma rate_bounds (hm : 2 ≤ m) : 0 ≤ rate m ∧ rate m ≤ 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rate
  refine ⟨le_max_of_le_left (by positivity), max_le ?_ ?_⟩
  · apply div_le_of_le_mul₀ (by positivity) zero_le_one
    nlinarith
  · apply div_le_of_le_mul₀ (by linarith) zero_le_one
    linarith

/-- The chord on [0,z] and a single square give a common bound. -/
private lemma chord (hm : 2 ≤ m) {x z a : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) (ha : 0 ≤ a) :
    (2*z-x)^2 + 2*a*x ≤ rate m * (m*z+a)^2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 4 ≤ rate m * (m : ℝ)^2 :=
    (div_le_iff₀ (by positivity : 0 < (m : ℝ)^2)).mp (le_max_left _ _)
  have h₂ : 1 ≤ rate m * (2*(m : ℝ)-1) :=
    (div_le_iff₀ (by linarith : 0 < 2*(m : ℝ)-1)).mp (le_max_right _ _)
  have h0 := (rate_bounds hm).1
  have z0 := hx.trans hz
  rcases le_total (2*a) (3*z) with h|h
  · calc
      _ ≤ 4*z^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hz)]
      _ ≤ rate m * (m*z)^2 := by rw [mul_pow, ← mul_assoc]; gcongr
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ z^2+2*a*z := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]
      _ ≤ rate m * (2*(m : ℝ)-1) * (z^2+2*a*z) := le_mul_of_one_le_left (by positivity) h₂
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ h0
        nlinarith only [sq_nonneg (((m : ℝ)-1)*z-a)]

/-- AM-GM in unit-mean form, via the tangent to exp at zero. -/
private lemma amgm (f : Fin m → ℝ) (h : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ m) :
    ∏ i, f i ≤ 1 := by
  calc
    _ ≤ ∏ i, Real.exp (f i - 1) := prod_le_prod₀ (fun i _ => h i)
      fun i _ => by linarith [Real.add_one_le_exp (f i - 1)]
    _ = Real.exp (∑ i, (f i - 1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := by rw [Real.exp_le_one_iff, sum_sub_distrib]; simpa using sub_nonpos.mpr hs

private lemma telescope (a b : Fin m → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, a i ≤ b i + ε) (s : Finset (Fin m)) :
    ∏ i ∈ s, a i ≤ (∏ i ∈ s, b i) + s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have pa := prod_nonneg (s := s) fun j _ => (ha j).1
    have pb := prod_nonneg (s := s) fun j _ => hb j
    have pu : ∏ j ∈ s, a j ≤ 1 := prod_le_one₀ (fun j _ => (ha j).1) (fun j _ => (ha j).2)
    rcases le_total (b i) 1 with h1|h1
    · linarith only [mul_le_mul_of_nonneg_right (h i) pa, mul_le_mul_of_nonneg_left ih (hb i),
        mul_le_mul_of_nonneg_left pu he,
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ (s.card : ℝ)*ε by positivity)]
    · linarith only [mul_le_mul_of_nonneg_right (ha i).2 pa, ih,
        mul_le_mul_of_nonneg_right h1 pb, he]

/-- Finite upper bound, including odd color counts. -/
theorem product_upper (hm : 2 ≤ m) (hn : 0 < n) (h : Free G) :
    ∏ i, density (G i) ≤ rate m ^ m + 4 * m / n := by
  let S (i : Fin m) := ∑ u, small (pal G u) i
  let X (i : Fin m) := ∑ u, single (pal G u) i
  let A := ∑ u, big (pal G u)
  let Z (i : Fin m) := (S i + X i) / 2
  let f (i : Fin m) := (m * Z i + A) / n
  have hA : 0 ≤ A := sum_nonneg fun _ _ => ind0 _
  have hX (i) : 0 ≤ X i := sum_nonneg fun _ _ => ind0 _
  have hZ (i) : X i ≤ Z i := by
    have : X i ≤ S i := by
      apply sum_le_sum
      intro u _
      unfold single small ind
      split_ifs <;> first | norm_num; done | grind
    unfold Z
    linarith
  have hf (i) : 0 ≤ f i := by
    have := (hX i).trans (hZ i)
    unfold f
    positivity
  have total : (∑ i, S i) + (∑ i, X i) + 2*A ≤ 2*n := by
    have hb := sum_le_sum (s := univ) fun u _ => budget (pal G u)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb
    unfold S X A
    rw [sum_comm, sum_comm (f := fun i u => single (pal G u) i)]
    linarith
  have hs : ∑ i, f i ≤ m := by
    unfold f Z
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), sum_add_distrib, ← mul_sum, ← sum_mul,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α := ℝ) m)]
  have hd := (rate_bounds hm).1
  have each (i) : density (G i) ≤ rate m * f i ^ 2 + 4 / n := by
    have hc := chord hm (hX i) (hZ i) hA
    rw [show 2 * Z i - X i = S i by unfold Z; ring] at hc
    have he : 2 * ((G i).edgeFinset.card : ℝ) ≤ S i ^ 2 + 2*A*X i + 4*n := edges h i
    unfold density f
    field_simp
    linarith
  have ht := telescope (fun i => density (G i)) (fun i => rate m * f i ^ 2)
    (by positivity : (0 : ℝ) ≤ 4 / n) (fun i => density_bounds _) (fun i => by positivity)
    each univ
  rw [prod_mul_distrib, prod_const, prod_pow, card_univ, Fintype.card_fin] at ht
  have hp := amgm f hf hs
  have hp0 := prod_nonneg (s := univ) fun i _ => hf i
  have hp2 : (∏ i, f i)^2 ≤ 1 := by nlinarith
  refine ht.trans (add_le_add (mul_le_of_le_one_right (pow_nonneg hd m) hp2) ?_)
  exact le_of_eq (by ring)

/-! Rounded witnesses. Each color has a clique C and all edges between C
and a common independent set T. Unused vertices are isolated. -/

def joinGraph (C T : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u ∈ C ∧ v ∈ C ∨ u ∈ C ∧ v ∈ T ∨ u ∈ T ∧ v ∈ C)
  symm := ⟨by intro u v; grind⟩
  loopless := ⟨by intro u; simp⟩

lemma join_count {C T : Finset (Fin n)} (dis : ∀ u ∈ C, u ∉ T) :
    2 * ((joinGraph C T).edgeFinset.card : ℝ) =
      (C.card : ℝ)^2 + 2*C.card*T.card - C.card := by
  let c (u : Fin n) := ind (u ∈ C)
  let t (u : Fin n) := ind (u ∈ T)
  have point (u v) : ind ((joinGraph C T).Adj u v) =
      c u * c v + c u * t v + t u * c v - (if u = v then c u else 0) := by
    by_cases e : u = v
    · subst v
      by_cases hu : u ∈ C
      · simp [joinGraph, c, t, ind, hu, dis u hu]
      simp [joinGraph, c, t, ind, hu]
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp [joinGraph, c, t, ind, hu, hv, dis u hu, dis v hv, e]
    · simp [joinGraph, c, t, ind, hu, hv, e]
    · simp [joinGraph, c, t, ind, hu, hv, e]
    · simp [joinGraph, c, t, ind, hu, hv, e]
  rw [← count]
  simp only [point, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [rectangle c c, rectangle c t, rectangle t c]
  have size (p : Finset (Fin n)) : ∑ u, ind (u ∈ p) = (p.card : ℝ) := by
    have eq (u : Fin n) : ind (u ∈ p) = if u ∈ p then 1 else 0 := by
      by_cases h : u ∈ p <;> simp [ind,h]
    simp [eq]
  have hc : ∑ u, c u = (C.card : ℝ) := size C
  have ht : ∑ u, t u = (T.card : ℝ) := size T
  rw [hc, ht]
  ring

private lemma blocks (b q t : ℕ) (fit : (b+t)*q ≤ n) :
    ∃ (C : ℕ → Finset (Fin n)) (T : Finset (Fin n)),
      T.card = t*q ∧ (∀ j < b, (C j).card = q) ∧
      (∀ j < b, ∀ u ∈ C j, u ∉ T) ∧
      ∀ i j u, u ∈ C i → u ∈ C j → i = j := by
  let C (j : ℕ) := univ.filter fun u : Fin n => j*q ≤ u.val ∧ u.val < (j+1)*q
  let T := univ.filter fun u : Fin n => b*q ≤ u.val ∧ u.val < (b+t)*q
  have size (l r : ℕ) (hr : r ≤ n) :
      (univ.filter fun u : Fin n => l ≤ u.val ∧ u.val < r).card = r-l := by
    have bound : ∀ a ∈ Ico l r, a < n := fun _ ha => lt_of_lt_of_le (mem_Ico.mp ha).2 hr
    rw [show (univ.filter fun u : Fin n => l ≤ u.val ∧ u.val < r) =
        (Ico l r).attachFin bound by ext; simp [mem_attachFin], card_attachFin, Nat.card_Ico]
  refine ⟨C, T, ?_, ?_, ?_, ?_⟩
  · unfold T
    rw [size _ _ fit, add_mul, Nat.add_sub_cancel_left]
  · intro j hj
    unfold C
    rw [size _ _ ((Nat.mul_le_mul_right q (show j+1 ≤ b+t by omega)).trans fit),
      add_mul, one_mul, Nat.add_sub_cancel_left]
  · intro j hj u hu ht
    exact (not_lt_of_ge ((Nat.mul_le_mul_right q hj).trans (mem_filter.mp ht).2.1))
      (mem_filter.mp hu).2.2
  · intro i j u hi hj
    have aux {a d : ℕ} (ha : u ∈ C a) (hd : u ∈ C d) : d ≤ a := by
      by_contra! h
      exact (not_lt_of_ge ((Nat.mul_le_mul_right q h).trans (mem_filter.mp hd).2.1))
        (mem_filter.mp ha).2.2
    exact le_antisymm (aux hj hi) (aux hi hj)

private lemma witnesses (n b t : ℕ) (r : Fin m → ℕ) (hr : ∀ i, r i < b)
    (rule : (t = 0 ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → r i = r j → r j = r k → False)
      ∨ Function.Injective r) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      ∀ i, density (G i) =
        ((1 + 2*(t : ℝ)) * (↑(n / (b+t)) : ℝ)^2 - ↑(n / (b+t))) / (n : ℝ)^2 := by
  let q := n / (b+t)
  obtain ⟨C,T,ht,hc,dis,uniq⟩ := blocks b q t (Nat.mul_div_le n (b+t))
  refine ⟨fun i => joinGraph (C (r i)) T, ?_, ?_⟩
  · intro i j k ij jk ik a u v d e f g _ _ _
    have left (hu : u ∈ C (r j)) : r i = r j := by
      apply uniq _ _ u _ hu
      have := dis _ (hr j) u hu
      change a ≠ u ∧ _ at e
      rcases e.2 with h|h|h
      · exact h.2
      · exact (this h.2).elim
      · exact h.2
    have right (hv : v ∈ C (r j)) : r j = r k := by
      apply uniq _ _ v hv
      have := dis _ (hr j) v hv
      rcases g.2 with h|h|h
      · exact h.1
      · exact h.1
      · exact (this h.1).elim
    rcases rule with ⟨h0,hrule⟩|inj
    · have empty := card_eq_zero.mp (show T.card = 0 by simp [ht,h0])
      apply hrule i j k ij jk ik
      · apply left
        rcases f.2 with h|h|h
        · exact h.1
        · exact h.1
        · exact False.elim (by simpa [empty] using h.1)
      · apply right
        rcases f.2 with h|h|h
        · exact h.2
        · exact False.elim (by simpa [empty] using h.2)
        · exact h.2
    · rcases f.2 with h|h|h
      · exact ij (inj (left h.1))
      · exact ij (inj (left h.1))
      · exact jk (inj (right h.2))
  · intro i
    unfold density
    rw [join_count (dis _ (hr i)), hc _ (hr i), ht, Nat.cast_mul]
    unfold q
    ring

private lemma rounding (hn : 0 < n) {l : ℕ} (hl : 0 < l)
    {a : ℝ} (ha : 0 ≤ a) (hal : a ≤ l) :
    |(a * (↑(n/l) : ℝ)^2 - ↑(n/l)) / (n : ℝ)^2 - a / (l : ℝ)^2| ≤ (3 : ℝ) / n := by
  let q : ℝ := ↑(n/l)
  have q0 : 0 ≤ q := by unfold q; positivity
  have q1 : q ≤ n := by unfold q; exact_mod_cast Nat.div_le_self n l
  have low : l * q ≤ (n : ℝ) := by unfold q; exact_mod_cast Nat.mul_div_le n l
  have high : (n : ℝ) ≤ l * q + l := by
    have := Nat.mod_add_div n l
    have := Nat.mod_lt n hl
    unfold q
    exact_mod_cast (show n ≤ l * (n/l) + l by omega)
  have l0 : (0 : ℝ) < l := by positivity
  have err : a * ((n : ℝ)^2 - (l*q)^2) ≤ 2*n*(l : ℝ)^2 := by
    calc
      _ = a * ((n : ℝ) - l*q) * (n + l*q) := by ring
      _ ≤ (l : ℝ) * l * (2*n) := by
        have := sub_nonneg.mpr low
        gcongr <;> linarith
      _ = _ := by ring
  have down := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2) ha
  apply abs_le.mpr
  constructor <;> field_simp <;> unfold q at * <;>
    linarith only [err, down, mul_le_mul_of_nonneg_right q1 (sq_nonneg (l : ℝ)),
      mul_nonneg q0 (sq_nonneg (l : ℝ)), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (l : ℝ))]

lemma rate_small (hm : 2 ≤ m) (h : m ≤ 7) : rate m = 4 / (m : ℝ)^2 := by
  have lo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi : (m : ℝ) ≤ 7 := by exact_mod_cast h
  apply max_eq_left
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma rate_large (h : 8 ≤ m) : rate m = 1 / (2*(m : ℝ)-1) := by
  have lo : (8 : ℝ) ≤ m := by exact_mod_cast h
  apply max_eq_right
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem six : rate 6 = 1/9 ∧ (1 : ℝ)/11 < rate 6 := by
  rw [rate_small (by decide) (by decide)]
  norm_num

/-- The independent remainder construction, valid also for seven colors. -/
theorem remainder (hm : 2 ≤ m) (hn : 0 < n) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      ∀ i, |density (G i) - 1/(2*(m : ℝ)-1)| ≤ (3 : ℝ)/n := by
  obtain ⟨G,h,e⟩ := witnesses n m (m-1) Fin.val (fun i => i.isLt) (.inr Fin.val_injective)
  refine ⟨G,h,fun i => ?_⟩
  have eq : (↑(m + (m-1)) : ℝ) = 2*m-1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]; ring
  have eq' : 1 + 2*(↑(m-1) : ℝ) = (↑(m+(m-1)) : ℝ) := by
    rw [eq, Nat.cast_sub (by omega), Nat.cast_one]; ring
  have pos : 0 < m+(m-1) := by omega
  have aux := rounding hn pos (by positivity) (le_refl (↑(m+(m-1)) : ℝ))
  rw [e, eq', ← eq, show (1 : ℝ)/↑(m+(m-1)) = ↑(m+(m-1))/(↑(m+(m-1)) : ℝ)^2 by
    field_simp]
  exact aux

theorem paired (hm : 2 ≤ m) (hn : 0 < n) (ev : Even m) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      ∀ i, |density (G i) - 4/(m : ℝ)^2| ≤ (3 : ℝ)/n := by
  obtain ⟨b,rfl⟩ := ev
  have hb : 0 < b := by omega
  obtain ⟨G,h,e⟩ := witnesses (m := b+b) n b 0 (fun i => i.val/2) (by intro i; omega)
    (.inl ⟨rfl,by intro i j k ij jk ik u v; omega⟩)
  refine ⟨G,h,fun i => ?_⟩
  have aux := rounding hn hb zero_le_one (show (1 : ℝ) ≤ b by exact_mod_cast hb)
  rw [e, Nat.cast_add, show (4 : ℝ)/(↑b+↑b)^2 = 1/(b : ℝ)^2 by
    field_simp; ring]
  simpa using aux

/-- Uniform approximation for every color, using paired cliques or a shared independent set. -/
theorem attainable (hm : 2 ≤ m) (hn : 0 < n) (range : Even m ∨ 8 ≤ m) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      ∀ i, |density (G i) - rate m| ≤ (3 : ℝ)/n := by
  rcases le_or_gt 8 m with h|h
  · rw [rate_large h]
    exact remainder hm hn
  rw [rate_small hm (by omega)]
  exact paired hm hn (range.resolve_right (not_le.mpr h))

private lemma maximize (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (upper : ∀ G : Fin m → SimpleGraph (Fin n), Free G →
      ∏ i, density (G i) ≤ d ^ m + 4 * m / n)
    (lower : ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      ∀ i, |density (G i) - d| ≤ (3 : ℝ)/n) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin m → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - d ^ m| ≤ (4 : ℝ)*m/n := by
  obtain ⟨W,hw,he⟩ := lower
  let s := univ.filter (Free (m := m) (n := n))
  obtain ⟨G,hg,maximal⟩ := exists_max_image s (fun H => ∏ i, density (H i))
    ⟨W,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hf := (mem_filter.mp hg).2
  refine ⟨G,hf,fun H h => maximal H (mem_filter.mpr ⟨mem_univ _,h⟩), abs_le.mpr ⟨?_,?_⟩⟩
  · have low (i) : d ≤ density (W i) + (4 : ℝ)/n := by
      have := (abs_le.mp (he i)).1
      linarith [show (3 : ℝ)/n ≤ 4/n by gcongr; norm_num]
    have ht := telescope (fun _ => d) (fun i => density (W i))
      (by positivity : (0 : ℝ) ≤ 4/n) (fun _ => hd)
      (fun _ => (density_bounds _).1) low univ
    rw [prod_const, card_univ, Fintype.card_fin,
      show (m : ℝ)*(4/n) = 4*m/n by ring] at ht
    linarith only [ht, maximal W (mem_filter.mpr ⟨mem_univ _,hw⟩)]
  · linarith only [upper G hf]

/-- A maximizing system exists and its product is within 4m/n of the sharp limit. -/
theorem product_theorem (hm : 2 ≤ m) (hn : 0 < n) (range : Even m ∨ 8 ≤ m) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin m → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - rate m ^ m| ≤ (4 : ℝ)*m/n := by
  exact maximize hn (rate_bounds hm) (fun _ => product_upper hm hn) (attainable hm hn range)

/-! Seven colors. Write x for the singleton count, b for the two-color
count, and U for the largest pair count at this color. Put R = b - U.
In color i, each vertex with a pair palette containing i has at most x + U neighbors counted in the i-core.
Thus the square root f of the ordered edge bound after deletion satisfies

    f² ≤ (x+b)² + 2Ax - bR,
    f ≤ b - R/3 + 3x/2 + 4A/5.

Choose a most frequent partner r(i) for each color i. Since seven is odd,
some j = r(i) has r(j) ≠ i, so Rⱼ ≥ Uᵢ. The linear bounds then give
5fᵢ/4 + fⱼ ≤ 2zᵢ + 2zⱼ + 2A. This handles the case f ≤ 2z everywhere.

Otherwise let s count the colors with f > 2z. On these colors the chord
gives f² ≤ z² + 2Az. We choose a weight w and an allowance d so that
f/w ≤ 2z + dA, sd ≤ 2 and w^(2s) ≤ (49/52)^7. The other weights are one.
AM-GM applied to f/w now gives the required gain. -/

private def pairMass (G : Fin m → SimpleGraph (Fin n)) (i j : Fin m) :=
  ∑ u, ind (pal G u = {i,j})

private lemma second {p : Finset (Fin m)} {i : Fin m} (hi : i ∈ p)
    (hs : p.card ≤ 2) (hn : p.card ≠ 1) : ∃ j, j ≠ i ∧ p = {i,j} := by
  have hex : ∃ j ∈ p, j ≠ i := by
    by_contra! h
    have : p = {i} := Subset.antisymm (fun j hj => mem_singleton.mpr (h j hj))
      (singleton_subset_iff.mpr hi)
    simp [this] at hn
  obtain ⟨j,hj,ne⟩ := hex
  exact ⟨j, ne, (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by simpa [ne.symm] using hs)).symm⟩

private lemma pair_le (i j k : Fin m) (ij : j ≠ i) (ik : k ≠ i) (jk : j ≠ k) :
    pairMass G i j + pairMass G i k ≤
      (∑ u, small (pal G u) i) - ∑ u, single (pal G u) i := by
  unfold pairMass
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  by_cases a : pal G u = {i,j}
  · have ne : ({i,j} : Finset _) ≠ {i,k} := by
      intro e
      have : j ∈ ({i,k} : Finset _) := e ▸ (by simp : j ∈ ({i,j} : Finset _))
      simp [ij,jk] at this
    norm_num [a, small, single, ind, ij.symm, ne]
  by_cases b : pal G u = {i,k}
  · norm_num [small, single, ind, a, b, ik.symm, show ({i,k} : Finset _) ≠ {i,j} by
      intro e
      have : k ∈ ({i,j} : Finset _) := e ▸ (by simp : k ∈ ({i,k} : Finset _))
      simp [ik,jk.symm] at this]
  simp only [ind, ite_eq_right a, ite_eq_right b, zero_add]
  unfold small single ind
  split_ifs <;> first | norm_num; done | grind

private lemma refined (h : Free G) (i : Fin m) {U : ℝ}
    (hu : ∀ j, j ≠ i → pairMass G i j ≤ U) :
    coreCount G i ≤
      (∑ u, single (pal G u) i) * (∑ v, small (pal G v) i) +
      ((∑ u, small (pal G u) i) - ∑ u, single (pal G u) i) *
        ((∑ v, single (pal G v) i) + U) := by
  rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases a : i ∈ pal G u ∧ (pal G u).card ≤ 2
  · rw [show small (pal G u) i = 1 by simp [small, ind,a]]
    by_cases b : (pal G u).card = 1
    · rw [show single (pal G u) i = 1 by simp [single, ind,a.1,b]]
      simp only [one_mul, sub_self, zero_mul, add_zero]
      exact sum_le_sum fun v _ => mul_le_of_le_one_left (ind0 _) (by unfold ind; split <;> norm_num)
    rw [show single (pal G u) i = 0 by simp [single,ind,b]]
    simp only [one_mul, sub_zero, zero_mul, zero_add]
    obtain ⟨j,ji,ej⟩ := second a.1 a.2 b
    refine le_trans ?_ (add_le_add le_rfl (hu j ji))
    unfold pairMass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases e : (G i).Adj u v ∧ (i ∈ pal G v ∧ (pal G v).card ≤ 2)
    · rw [show ind ((G i).Adj u v) = 1 by simp [ind,e.1],
          show small (pal G v) i = 1 by simp [small,ind,e.2]]
      by_cases c : (pal G v).card = 1
      · rw [show single (pal G v) i = 1 by simp [single,ind,e.2.1,c]]
        linarith [ind0 (pal G v = {i,j})]
      obtain ⟨k,ki,ek⟩ := second e.2.1 e.2.2 c
      have eq := noWalk h e.1 (show j ∈ pal G u by simp [ej])
        (show k ∈ pal G v by simp [ek]) ji ki.symm
      subst k
      rw [show ind (pal G v = {i,j}) = 1 by simp [ind,ek]]
      have : 0 ≤ single (pal G v) i := ind0 _
      linarith
    · unfold small single ind
      split_ifs <;> first | norm_num; done | grind
  · have b : ¬(i ∈ pal G u ∧ (pal G u).card = 1) := by grind
    simp [small,single,ind,a,b]

private lemma unpaired (r : Fin 7 → Fin 7) (hr : ∀ i, r i ≠ i) :
    ∃ i, r (r i) ≠ i := by
  by_contra! inv
  have bij := Function.Involutive.bijective (show Function.Involutive r from inv)
  let f (i : Fin 7) : ℕ := if i < r i then 1 else 0
  have eq (i) : f i + f (r i) = 1 := by
    unfold f
    rw [inv]
    have := hr i
    split_ifs <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_add_distrib, Fintype.sum_bijective r bij (fun i => f (r i)) f (fun _ => rfl)] at h
  simp at h
  omega

private lemma linear {f x b a R : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hr : 0 ≤ R) (hrb : R ≤ b)
    (hf : f^2 ≤ (x+b)^2 + 2*a*x - b*R) :
    f ≤ b - R/3 + 3*x/2 + 4*a/5 := by
  have hp : 0 ≤ b - R/3 + 3*x/2 + 4*a/5 := by linarith
  have hs : f^2 ≤ (b - R/3 + 3*x/2 + 4*a/5)^2 := by
    nlinarith only [hf, mul_nonneg hb hr, sq_nonneg R, sq_nonneg x, sq_nonneg a,
      mul_nonneg hx (sub_nonneg.mpr hrb), mul_nonneg ha hx, mul_nonneg ha hb,
      mul_nonneg ha (sub_nonneg.mpr hrb)]
  nlinarith

private lemma alternatives {f x z a : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (hf : f^2 ≤ (2*z-x)^2 + 2*a*x) (h : 2*z < f) :
    f^2 ≤ z^2 + 2*a*z := by
  rcases le_total (2*a) (3*z) with h'|h'
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hz)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hz)]

private lemma weighted {f w : Fin 7 → ℝ} (hn : 0 < n) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, f i / w i ≤ 2*n)
    (hp : (∏ i, w i)^2 ≤ (49/52 : ℝ)^7) :
    ∏ i, (f i)^2 / (n : ℝ)^2 ≤ (1/13 : ℝ)^7 := by
  let g (i : Fin 7) := 7 / (2*(n : ℝ)) * (f i / w i)
  have hg (i) : 0 ≤ g i := mul_nonneg (by positivity) (div_nonneg (hf i) (hw i).le)
  have sumg : ∑ i, g i ≤ (↑7 : ℝ) := by
    unfold g
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    field_simp
    norm_num
  have agg := amgm g hg sumg
  have sq : (∏ i, g i)^2 ≤ 1 := by
    have := prod_nonneg (s := univ) fun i _ => hg i
    nlinarith
  have eq (i) : (f i)^2 / (n : ℝ)^2 = (4/49) * (w i)^2 * (g i)^2 := by
    unfold g
    have := hw i
    field_simp
    ring
  simp_rw [eq]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow, prod_pow]
  calc
    _ ≤ (4/49 : ℝ)^7 * (49/52)^7 * 1 := by gcongr
    _ = _ := by norm_num

private lemma someLarge {f z : Fin 7 → ℝ} {a w d : ℝ} {s : Finset (Fin 7)}
    (hn : 0 < n) (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a)
    (hs : ∑ i, 2*z i ≤ 2*n - 2*a) (hw : 0 < w)
    (cost : s.card * d ≤ 2) (gain : (w^s.card)^2 ≤ (49/52 : ℝ)^7)
    (inside : ∀ i ∈ s, f i ≤ w * (2*z i + d*a))
    (outside : ∀ i ∉ s, f i ≤ 2*z i) :
    ∏ i, (f i)^2 / (n : ℝ)^2 ≤ (1/13 : ℝ)^7 := by
  apply weighted (w := fun i => if i ∈ s then w else 1) hn hf
  · intro i; split <;> positivity
  · calc
      _ ≤ ∑ i, (2*z i + if i ∈ s then d*a else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · simp only [ite_eq_left hi, div_le_iff₀ hw]
          rw [mul_comm]; exact inside i hi
        · simpa [hi] using outside i hi
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        linarith only [hs, mul_le_mul_of_nonneg_right cost ha]
  · rw [← prod_filter]
    simpa using gain

private lemma sevenAnalytic {f z : Fin 7 → ℝ} {a : ℝ}
    (hn : 0 < n) (hf : ∀ i, 0 ≤ f i) (hz : ∀ i, 0 ≤ z i) (ha : 0 ≤ a)
    (hs : ∑ i, 2*z i ≤ 2*n - 2*a)
    (alt : ∀ i, 2*z i < f i → (f i)^2 ≤ (z i)^2 + 2*a*z i)
    (saving : ∃ i j, i ≠ j ∧ 5*f i/4 + f j ≤ 2*z i + 2*z j + 2*a) :
    ∏ i, (f i)^2 / (n : ℝ)^2 ≤ (1/13 : ℝ)^7 := by
  let s := univ.filter fun i => 2*z i < f i
  have inside (i) (hi : i ∈ s) := alt i (mem_filter.mp hi).2
  have outside (i) (hi : i ∉ s) : f i ≤ 2*z i := by simpa [s] using hi
  by_cases empty : s = ∅
  · obtain ⟨i,j,ne,save⟩ := saving
    have out (k) := outside k (by simp [empty])
    apply weighted (w := fun k => if k = i then 4/5 else 1) hn hf
    · intro k; split <;> norm_num
    · let D (k) := f k / (if k = i then 4/5 else 1) - 2*z k
      have neg : ∑ k ∈ (univ.erase i).erase j, D k ≤ 0 := by
        apply sum_nonpos
        intro k hk
        have ki := (mem_erase.mp (mem_erase.mp hk).2).1
        simpa [D,ki] using sub_nonpos.mpr (out k)
      have total : ∑ k, D k ≤ 2*a := by
        rw [← add_sum_erase _ D (mem_univ i),
          ← add_sum_erase _ D (mem_erase.mpr ⟨ne.symm, mem_univ j⟩)]
        have di : D i = 5*f i/4 - 2*z i := by simp [D]; ring
        have dj : D j = f j - 2*z j := by simp [D,ne.symm]
        linarith only [di,dj,neg,save]
      unfold D at total
      rw [sum_sub_distrib] at total
      linarith
    · norm_num
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  by_cases smallCase : s.card ≤ 2
  · apply someLarge (s := s) (w := 4/5) (d := 1) hn hf ha hs (by norm_num) _ _ _ outside
    · norm_num; exact_mod_cast smallCase
    · have : s.card = 1 ∨ s.card = 2 := by omega
      rcases this with e|e <;> rw [e] <;> norm_num
    · intro i hi
      nlinarith [inside i hi, hz i, hf i]
  by_cases mid : s.card ≤ 6
  · apply someLarge (s := s) (w := 11/12) (d := 1/3) hn hf ha hs (by norm_num) _ _ _ outside
    · have : (s.card : ℝ) ≤ 6 := by exact_mod_cast mid
      linarith
    · have p : (11/12 : ℝ)^s.card ≤ (11/12 : ℝ)^3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact le_trans (pow_le_pow_left₀ (by positivity) p 2) (by norm_num)
    · intro i hi
      -- The tangent (109z + 18a)/60 is bounded by (11/12)(2z + a/3).
      nlinarith [inside i hi, hz i, hf i, sq_nonneg (91*z i-18*a), mul_nonneg ha (hz i)]
  have all : s = univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
  have eq : s.card = 7 := by simp [all]
  have sq : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
  apply someLarge (s := s) (w := 7/(2*Real.sqrt 13)) (d := 2/7)
    hn hf ha hs (by positivity) _ _ _ outside
  · norm_num [eq]
  · rw [eq, ← pow_mul, Nat.mul_comm, pow_mul, div_pow, mul_pow, sq]
    norm_num
  · intro i hi
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hi' := inside i hi
    have hsq : (f i * (2*Real.sqrt 13))^2 ≤ (7*(2*z i+2/7*a))^2 := by
      rw [mul_pow, mul_pow, sq]
      nlinarith only [hi', sq_nonneg (6*z i-a)]
    have := hz i
    nlinarith

/-- Seven colors require the loss from incompatible two-color palettes. -/
theorem seven_upper (hn : 0 < n) {G : Fin 7 → SimpleGraph (Fin n)} (h : Free G) :
    ∏ i, density (G i) ≤ (1/13 : ℝ)^7 + 4 * 7 / n := by
  let S (i : Fin 7) := ∑ u, small (pal G u) i
  let X (i : Fin 7) := ∑ u, single (pal G u) i
  let B (i) := S i - X i
  let A := ∑ u, big (pal G u)
  let Z (i) := (S i + X i) / 2
  let F (i) := Real.sqrt (coreCount G i + 2*A*X i)
  have hA : 0 ≤ A := sum_nonneg fun _ _ => ind0 _
  have hX (i) : 0 ≤ X i := sum_nonneg fun _ _ => ind0 _
  have hF (i) : 0 ≤ F i := Real.sqrt_nonneg _
  have sq (i) : F i ^ 2 = coreCount G i + 2*A*X i := by
    apply Real.sq_sqrt
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (ind0 _) (mul_nonneg (ind0 _) (ind0 _)))
      (mul_nonneg (by positivity) (hX i))
  have best (i : Fin 7) : ∃ j, j ≠ i ∧ ∀ k, k ≠ i → pairMass G i k ≤ pairMass G i j := by
    obtain ⟨j,hj,hm⟩ := exists_max_image (univ.erase i) (pairMass G i)
      (card_pos.mp (by simp [card_erase_of_mem]))
    exact ⟨j, (mem_erase.mp hj).1, fun k hk => hm k (by simp [hk])⟩
  choose r hr top using best
  let U (i) := pairMass G i (r i)
  let R (i) := B i - U i
  have pm (i j) : 0 ≤ pairMass G i j := sum_nonneg fun _ _ => ind0 _
  have hu (i) : 0 ≤ U i := pm _ _
  have ub (i) : U i ≤ B i := by
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,r i} : Finset (Fin 7)).card < (univ : Finset (Fin 7)).card by
        simp [Ne.symm (hr i)])
    simp only [mem_insert, mem_singleton, not_or] at hk
    exact (le_add_of_nonneg_right (pm i k)).trans (pair_le i _ _ (hr i) hk.1 (Ne.symm hk.2))
  have hb (i) := (hu i).trans (ub i)
  have hR (i) : 0 ≤ R i := sub_nonneg.mpr (ub i)
  have hz (i) : X i ≤ Z i := by
    have := hb i
    unfold B at this
    unfold Z
    linarith
  have bound (i) : F i ^ 2 ≤ (X i + B i)^2 + 2*A*X i - B i*R i := by
    rw [sq]
    have hc : coreCount G i ≤ X i * S i + (S i-X i)*(X i+U i) := refined h i (top i)
    unfold R B
    linarith only [hc]
  have alt (i) (hi : 2*Z i < F i) : F i ^ 2 ≤ Z i ^ 2 + 2*A*Z i := by
    apply alternatives (hX i) (hz i) _ hi
    rw [show 2*Z i - X i = X i + B i by unfold Z B; ring]
    linarith only [bound i, mul_nonneg (hb i) (hR i)]
  have save : ∃ i j, i ≠ j ∧ 5*F i/4 + F j ≤ 2*Z i + 2*Z j + 2*A := by
    obtain ⟨i,ne⟩ := unpaired r hr
    refine ⟨i,r i,Ne.symm (hr i),?_⟩
    have cross : U i ≤ R (r i) := by
      have p : U (r i) + pairMass G (r i) i ≤ B (r i) :=
        pair_le _ _ _ (hr _) (Ne.symm (hr i)) ne
      have eq : pairMass G (r i) i = U i := by
        unfold U pairMass
        rw [show ({r i,i} : Finset _) = {i,r i} by ext; simp [or_comm]]
      unfold R
      linarith only [p,eq]
    have lin (j) := linear (hX j) (hb j) hA (hR j) (sub_le_self _ (hu j)) (bound j)
    have id (j) : 2*Z j = 2*X j + B j := by unfold Z B; ring
    have splitB : B i = R i + U i := by unfold R; ring
    linarith only [lin i, lin (r i), cross, splitB, id i, id (r i), hX i, hX (r i),
      hR i, hu i, hA]
  have hs : ∑ i, 2*Z i ≤ 2*n - 2*A := by
    have ht := sum_le_sum (s := univ) fun u _ => budget (pal G u)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at ht
    simp_rw [show ∀ i, 2*Z i = S i + X i by intro i; unfold Z; ring]
    unfold S X A
    rw [sum_add_distrib, sum_comm, sum_comm (f := fun i u => single (pal G u) i)]
    linarith only [ht]
  have prod := sevenAnalytic hn hF (fun i => (hX i).trans (hz i)) hA hs alt save
  have each (i) : density (G i) ≤ F i ^ 2 / (n : ℝ)^2 + 4 / n := by
    have he : 2 * ((G i).edgeFinset.card : ℝ) ≤ coreCount G i + 2*A*X i + 4*n := edgesCore h i
    unfold density
    rw [sq]
    field_simp
    linarith only [he]
  have ht := telescope (fun i => density (G i)) (fun i => F i ^ 2 / (n : ℝ)^2)
    (by positivity : (0 : ℝ) ≤ 4 / n) (fun i => density_bounds _) (fun i => by positivity)
    each univ
  rw [card_univ, Fintype.card_fin] at ht
  exact ht.trans (add_le_add prod (le_of_eq (by push_cast; ring)))

/-- The sharp seven-color product, with explicit finite error. -/
theorem seven (hn : 0 < n) :
    ∃ G : Fin 7 → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin 7 → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - (1/13 : ℝ)^7| ≤ (4 : ℝ)*7/n := by
  have lo := remainder (m := 7) (by decide) hn
  rw [show 2*(↑(7 : ℕ) : ℝ)-1 = 13 by norm_num] at lo
  simpa only [Nat.cast_ofNat] using maximize hn (d := 1/13) (by norm_num)
    (fun _ h => by simpa using seven_upper hn h) lo

end RainbowP4
