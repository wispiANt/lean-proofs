module

public import BollobasThomason.Greedy

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V]
open scoped Classical
variable {J : Type*}


/-- Uniform sampling without replacement, exposing the first point. -/
def avg (X : Finset V) (f : List V → ℝ) : ℝ :=
  if X = ∅ then f [] else
    (∑ x ∈ X.attach, avg (X.erase x.val) (fun l => f (x.val :: l))) / X.card
termination_by X.card
decreasing_by exact card_erase_lt_of_mem x.property

@[simp] lemma avg_nil (f : List V → ℝ) : avg ∅ f = f [] := by rw [avg,ite_eq_left rfl]

lemma avg_cons {X : Finset V} (h : X.Nonempty) (f : List V → ℝ) :
    avg X f = (∑ x ∈ X, avg (X.erase x) (fun l => f (x :: l))) / X.card := by
  rw [avg,ite_eq_right h.ne_empty,← sum_attach X (fun x => avg (X.erase x) (fun l => f (x :: l)))]

lemma avg_add (X : Finset V) (a : ℝ) (f : List V → ℝ) :
    avg X (fun l => a + f l) = a + avg X f := by
  induction X using Finset.strongInductionOn generalizing f with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|h
    · simp
    rw [avg_cons h,avg_cons h f, sum_congr rfl (fun x hx =>
      ih _ (erase_ssubset hx) (fun l => f (x :: l))), sum_add_distrib,sum_const,
      nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast h.card_pos.ne')]

lemma avg_const (X : Finset V) (a : ℝ) : avg X (fun _ => a) = a := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|h
    · simp
    rw [avg_cons h,sum_congr rfl (fun x hx => ih _ (erase_ssubset hx)),sum_const,
      nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast h.card_pos.ne')]

/-- Include the initial prefix and the full prefix. -/
def prefixes (b : Finset V → ℝ) (B : Finset V) : List V → ℝ
  | [] => b B
  | x :: l => b B + prefixes b (insert x B) l

lemma prefix_identity (b : Finset V → ℝ) (X B : Finset V) :
    avg X (prefixes b B) = (X.card + 1 : ℝ) * risk b X B := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|h
    · simp [prefixes]
    have p : (X.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    rw [avg_cons h, exposeFirst]
    have a (x : V) (hx : x ∈ X) :
        avg (X.erase x) (fun l => prefixes b B (x :: l)) =
        b B + X.card * risk b (X.erase x) (insert x B) := by
      simp only [prefixes,avg_add,ih _ (erase_ssubset hx),erase_size hx]
    rw [sum_congr rfl a,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_add,
      mul_div_cancel_left₀ _ p]

variable [DecidableEq J] (F : J → Finset V → Prop) (s : Finset J)
    (pick : (u : Finset J) → u.Nonempty → J)

def waiting (A : J → Finset V) := s.filter fun j => ¬F j (A j)

def give (A : J → Finset V) (j : J) (x : V) (i : J) := if i = j then insert x (A i) else A i

def failure (A : J → Finset V) : List V → ℝ
  | [] => if (waiting F s A).Nonempty then 1 else 0
  | x :: l => if h : (waiting F s A).Nonempty then
      failure (give A (pick _ h) x) l else 0

lemma failure_le (A : J → Finset V) (l : List V) : failure F s pick A l ≤ 1 := by
  induction l generalizing A with
  | nil => simp only [failure]; split <;> simp
  | cons x l ih => rw [failure]; split <;> first | exact ih _ | simp

lemma avg_le_one (X : Finset V) (f : List V → ℝ) (h : ∀ l, f l ≤ 1) : avg X f ≤ 1 := by
  induction X using Finset.strongInductionOn generalizing f with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|p
    · simpa using h []
    rw [avg_cons p,div_le_iff₀ (by exact_mod_cast p.card_pos : (0 : ℝ) < X.card)]
    simpa using sum_le_sum (fun x hx => ih _ (erase_ssubset hx) (fun l => f (x :: l))
      (fun l => h _))

/-- Any fixed priority rule may select the next unsatisfied test. -/
theorem random_allocation (hp : ∀ u h, pick u h ∈ u) (X : Finset V) (A : J → Finset V) :
    avg X (failure F s pick A) ≤ ∑ j ∈ s, risk (bad (F j)) X (A j) := by
  induction X using Finset.strongInductionOn generalizing A with
  | _ X ih =>
    by_cases hi : 1 ≤ ∑ j ∈ s, risk (bad (F j)) X (A j)
    · exact (avg_le_one _ _ (failure_le _ _ _ _)).trans hi
    by_cases h : (waiting F s A).Nonempty
    case neg =>
      have z : failure F s pick A = fun _ => 0 := by funext l; cases l <;> simp [failure,h]
      rw [z,avg_const]
      exact sum_nonneg fun _ _ => risk_nonneg _ _ _ (bad_nonneg _)
    let i := pick _ h
    obtain ⟨is,ng⟩ := mem_filter.mp (hp _ h)
    have n : X.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at hi
      apply hi
      have q := single_le_sum (s := s) (fun j _ => risk_nonneg (bad (F j)) ∅ (A j)
        (bad_nonneg _)) is
      simpa only [risk_empty,show bad (F (pick _ h)) (A (pick _ h)) = 1 by simp [bad,ng]] using q
    rw [avg_cons n,div_le_iff₀ (by exact_mod_cast n.card_pos : (0 : ℝ) < X.card)]
    apply le_trans (sum_le_sum (g := fun x => ∑ j ∈ s, risk (bad (F j)) (X.erase x)
      (give A i x j)) (fun x hx => ?_))
    · rw [sum_comm]
      have step (j : J) :
          (∑ x ∈ X, risk (bad (F j)) (X.erase x) (give A i x j)) ≤
          (X.card + 1 : ℝ) * risk (bad (F j)) X (A j) - (if j = i then 1 else 0) := by
        by_cases eq : j = i
        · subst j
          simp only [give,ite_true,exposeFirst,show bad (F i) (A i) = 1 by
            simp [bad,show ¬F i (A i) from ng]]
          linarith
        · simp only [give,ite_eq_right eq,exposeLast]
          exact sub_le_sub_left (bad_nonneg _ _) _
      apply le_trans (sum_le_sum (fun j _ => step j))
      rw [sum_sub_distrib,← mul_sum]
      have ii : i ∈ s := is
      simp only [sum_ite_eq',ite_eq_left ii]
      linarith [lt_of_not_ge hi]
    · simp only [failure,dite_eq_left h]
      exact ih _ (erase_ssubset hx) _

section Markers
variable [Fintype V] {G : Finset V → Prop} {e : Finset V}

/-- Read markers in the same order as the outside points. A marker is
tested against exactly the outside prefix, then discarded if it passes. -/
def passes (G : Finset V → Prop) (e B : Finset V) : List V → ℝ
  | [] => 1
  | x :: l => if x ∈ e then
      (if G (insert x B) then passes G e B l else 0)
    else passes G e (insert x B) l

/-- Previously exposed points either belong to the prefix or have passed. -/
lemma pass_bound (hg : Monotone G) (he : 1 ≤ e.card)
    (outside : ∀ A, Disjoint e A → ¬G A) (S B : Finset V) (d : Disjoint e B)
    (seen : ∀ x, x ∉ S → x ∈ B ∨ G (insert x B)) :
    avg S (passes G e B) ≤ 1 - potential G e B := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    have fixed (x : V) (hx : x ∉ S) : takePoint G B x = B := by
      rcases seen x hx with h|h
      · simp [takePoint,insert_eq_of_mem h]
      · simp [takePoint,h]
    rcases S.eq_empty_or_nonempty with rfl|n
    · have z : D G e B = 0 := by
        apply sum_eq_zero
        intro v hv
        exact risk_zero hg ((seen v (notMem_empty _)).resolve_left (disjoint_left.mp d hv)) _
      simp [passes,potential,d,z]
    have a : 0 ≤ ∑ x ∈ S, gain G e B x := by
      have q := gain_nonneg hg he B
      rw [← sum_sdiff (subset_univ S),sum_eq_zero (s := univ \ S) (fun x hx =>
        show gain G e B x = 0 by simp [gain,fixed x (mem_sdiff.mp hx).2]),zero_add] at q
      exact q
    have step (x : V) (hx : x ∈ S) :
        avg (S.erase x) (fun l => passes G e B (x :: l)) ≤ 1 - potential G e (takePoint G B x) := by
      by_cases m : x ∈ e
      · by_cases g : G (insert x B)
        · simp only [passes,ite_eq_left m,ite_eq_left g,takePoint]
          apply ih _ (erase_ssubset hx) B d
          intro y hy
          by_cases eq : y = x
          · exact Or.inr (eq.symm ▸ g)
          · exact seen y (fun h => hy (mem_erase.mpr ⟨eq,h⟩))
        · simp [passes,m,g,avg_const,takePoint,potential]
      · have dx : Disjoint e (insert x B) := by simp [m,d]
        simp only [passes,ite_eq_right m,takePoint,ite_eq_right (outside _ dx)]
        apply ih _ (erase_ssubset hx) _ dx
        intro y hy
        by_cases eq : y = x
        · exact Or.inl (mem_insert.mpr (Or.inl eq))
        rcases seen y (fun h => hy (mem_erase.mpr ⟨eq,h⟩)) with h|h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (hg (insert_subset_insert _ (subset_insert _ _)) h)
    rw [avg_cons n,div_le_iff₀ (by exact_mod_cast n.card_pos : (0 : ℝ) < S.card)]
    apply le_trans (sum_le_sum step)
    unfold gain at a
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at a ⊢
    linarith

/-- The marker v tests B by evaluating G on insert v B.
A completely arbitrary increasing family per marker can be encoded
by the upward closure of these tagged sets. -/
theorem random_markers (hg : Monotone G) (he : 1 ≤ e.card)
    (outside : ∀ A, Disjoint e A → ¬G A) :
    avg univ (passes G e ∅) ≤ 1 - D G e ∅ / den e.card (D G e ∅) := by
  simpa [potential] using pass_bound hg he outside univ ∅ (disjoint_empty_right _) (by simp)

def tagged (F : V → Finset V → Prop) (e A : Finset V) :=
  ∃ v ∈ e, v ∈ A ∧ F v (A \ e)

omit [Fintype V] in
lemma tagged_test (F : V → Finset V → Prop) {v : V} (hv : v ∈ e)
    {B : Finset V} (d : Disjoint e B) : tagged F e (insert v B) ↔ F v B := by
  have eq : insert v B \ e = B := by
    ext x
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl|h,n⟩
      · contradiction
      · exact h
    · exact fun h => ⟨Or.inr h,disjoint_left.mp d.symm h⟩
  unfold tagged
  rw [eq]
  constructor
  · rintro ⟨x,hx,hm,pass⟩
    rwa [← (mem_insert.mp hm).resolve_right (disjoint_left.mp d hx)]
  · exact fun h => ⟨v,hv,mem_insert_self _ _,h⟩

omit [Fintype V] in
lemma tagged_risk (F : V → Finset V → Prop) {v : V} (hv : v ∈ e)
    (X B : Finset V) (dx : Disjoint e X) (db : Disjoint e B) :
    risk (bad (tagged F e)) X (insert v B) = risk (bad (F v)) X B := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    rw [risk,risk]
    have b : bad (tagged F e) (insert v B) = bad (F v) B := by
      simp only [bad,tagged_test F hv db]
    rw [b]
    congr 2
    apply sum_congr rfl
    intro x _
    rw [insert_comm]
    exact ih _ (erase_ssubset x.property) _ (dx.mono_right (erase_subset _ _))
      (disjoint_insert_right.mpr ⟨disjoint_left.mp dx.symm x.property, db⟩)

theorem marker_families (F : V → Finset V → Prop) (hf : ∀ v ∈ e, Monotone (F v))
    (he : 1 ≤ e.card) :
    let d := ∑ v ∈ e, risk (bad (F v)) (univ \ e) ∅
    avg univ (passes (tagged F e) e ∅) ≤ 1 - d / den e.card d := by
  intro d
  have eq : D (tagged F e) e ∅ = d :=
    sum_congr rfl fun v hv => tagged_risk F hv _ _ disjoint_sdiff (disjoint_empty_right _)
  rw [← eq]
  apply random_markers _ he
  · rintro A dis ⟨v,hv,ha,_⟩
    exact disjoint_left.mp dis hv ha
  · rintro A B sub ⟨v,hv,ha,h⟩
    exact ⟨v,hv,sub ha,hf v hv (sdiff_subset_sdiff sub (Subset.refl _)) h⟩
end Markers

/-- Filtering out one label preserves the uniform order of all other points. -/
lemma delete_uniform (X : Finset V) (x : V) (f : List V → ℝ) :
    avg X (fun l => f (l.filter (· != x))) = avg (X.erase x) f := by
  induction X using Finset.strongInductionOn generalizing f with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|h
    · simp
    have a (y : V) (hy : y ∈ X) (ne : y ≠ x) :
        avg (X.erase y) (fun l => f ((y :: l).filter (· != x))) =
        avg ((X.erase x).erase y) (fun l => f (y :: l)) := by
      rw [erase_right_comm]
      simpa [ne] using ih _ (erase_ssubset hy) (fun l => f (y :: l))
    rw [avg_cons h]
    by_cases hx : x ∈ X
    · rw [← add_sum_erase _ _ hx, sum_congr rfl (fun y hy =>
        a y (mem_erase.mp hy).2 (mem_erase.mp hy).1)]
      have q := ih _ (erase_ssubset hx) f
      simp only [erase_idem] at q
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, q]
      have t : (∑ y ∈ X.erase x, avg ((X.erase x).erase y) (fun l => f (y :: l))) =
          ((X.erase x).card : ℝ) * avg (X.erase x) f := by
        rcases (X.erase x).eq_empty_or_nonempty with z|p
        · simp [z]
        rw [avg_cons p f,mul_div_cancel₀ _ (by exact_mod_cast p.card_pos.ne')]
      rw [t, div_eq_iff (by exact_mod_cast h.card_pos.ne' : (X.card : ℝ) ≠ 0)]
      linarith [congrArg (fun c : ℝ => c * avg (X.erase x) f) (erase_size hx)]
    · rw [sum_congr rfl (fun y hy => a y hy (fun eq => hx (eq ▸ hy))),
        erase_eq_of_notMem hx, ← avg_cons h]

/-- The actual scan, continuing after a refusal. -/
def scan (G : Finset V → Prop) (B : Finset V) : List V → Finset V
  | [] => B
  | x :: l => scan G (takePoint G B x) l

lemma scan_invariant {G : Finset V → Prop} {B : Finset V} (h : ¬G B) (l : List V) :
    B ⊆ scan G B l ∧ ¬G (scan G B l) := by
  induction l generalizing B with
  | nil => exact ⟨Subset.refl _,h⟩
  | cons x l ih =>
    rw [scan]
    unfold takePoint
    split
    · exact ih h
    · rename_i n
      exact ⟨(subset_insert x B).trans (ih n).1,(ih n).2⟩

lemma miss_passes {G : Finset V → Prop} (hg : Monotone G) (e : Finset V)
    (l : List V) (B P : Finset V) (h : ¬G B) (sub : B ⊆ P)
    (miss : Disjoint e (scan G B l)) : passes G e P l = 1 := by
  induction l generalizing B P with
  | nil => rfl
  | cons x l ih =>
    rw [scan] at miss
    rw [passes]
    by_cases a : G (insert x B)
    · simp only [takePoint,ite_eq_left a] at miss
      by_cases hx : x ∈ e
      · rw [ite_eq_left hx,ite_eq_left (show G (insert x P) from hg (insert_subset_insert x sub) a)]
        exact ih B P h sub miss
      · rw [ite_eq_right hx]
        exact ih B _ h (sub.trans (subset_insert _ _)) miss
    · simp only [takePoint,ite_eq_right a] at miss
      have nx : x ∉ e := fun hx => disjoint_left.mp miss hx
        ((scan_invariant a l).1 (mem_insert_self _ _))
      rw [ite_eq_right nx]
      exact ih _ _ a (insert_subset_insert _ sub) miss

end BollobasThomason
