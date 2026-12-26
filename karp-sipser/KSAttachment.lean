module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A finite Bernoulli attachment bound for the first exposure in the
Karp–Sipser Hall argument. Vertices represent potential attachments.
A present good vertex must have a second present vertex in its neighbourhood.
-/
open Finset
namespace KSAttachment
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def weight (p : ℝ) (s : Finset V) : ℝ :=
  (∏ _ ∈ s, p) * ∏ _ ∈ (univ \ s), (1-p)

open scoped Classical in
def mass (p : ℝ) (A : Finset V → Prop) : ℝ :=
  ∑ s ∈ (univ : Finset V).powerset, if A s then weight p s else 0

theorem cover {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {A B : Finset V → Prop} {I : Type*} (J : Finset I) (C : I → Finset V → Prop)
    (h : ∀ s, A s → B s ∨ ∃ i ∈ J, C i s) :
    mass p A ≤ mass p B + ∑ i ∈ J, mass p (C i) := by
  classical
  unfold mass
  rw [sum_comm (s := J), ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have hw : 0 ≤ weight p s := by
    unfold weight
    have := sub_nonneg.mpr hq
    positivity
  have hb : 0 ≤ if B s then weight p s else 0 := by split <;> simp [hw]
  have hc : ∀ i ∈ J, 0 ≤ if C i s then weight p s else 0 := by
    intro i _
    split <;> simp [hw]
  by_cases ha : A s
  · rw [ite_eq_left ha]
    rcases h s ha with b | ⟨i,hi,ci⟩
    · rw [ite_eq_left b]
      exact le_add_of_nonneg_right (sum_nonneg hc)
    · have hi' := single_le_sum hc hi
      rw [ite_eq_left ci] at hi'
      exact hi'.trans (le_add_of_nonneg_left hb)
  · rw [ite_eq_right ha]
    exact add_nonneg hb (sum_nonneg hc)

def cylinder (S T s : Finset V) : Prop := S ⊆ s ∧ Disjoint T s

theorem cyl {p : ℝ} (S T : Finset V) (h : Disjoint S T) :
    mass p (cylinder S T) = p^S.card * (1-p)^T.card := by
  classical
  let f : V → ℝ := fun i => if i ∈ T then 0 else p
  let g : V → ℝ := fun i => if i ∈ S then 0 else 1-p
  have prod (s : Finset V) :
      (∏ i ∈ s, f i) * (∏ i ∈ univ \ s, g i) =
      if cylinder S T s then weight p s else 0 := by
    by_cases hc : cylinder S T s
    · rw [ite_eq_left hc]
      unfold weight
      congr 1
      · exact prod_congr rfl fun i hi => ite_eq_right (disjoint_left.mp hc.2.symm hi)
      · exact prod_congr rfl fun i hi => ite_eq_right fun hs => (mem_sdiff.mp hi).2 (hc.1 hs)
    rw [ite_eq_right hc]
    by_cases hs : S ⊆ s
    · obtain ⟨i, ht, hi⟩ := not_disjoint_iff.mp (show ¬Disjoint T s from fun hd => hc ⟨hs,hd⟩)
      rw [prod_eq_zero hi (show f i = 0 from ite_eq_left ht), zero_mul]
    · obtain ⟨i, hi, hn⟩ := not_subset.mp hs
      rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hn⟩) (show g i = 0 from ite_eq_left hi), mul_zero]
  unfold mass
  rw [← sum_congr (s₁ := univ.powerset) rfl (fun s _ => prod s), ← prod_add]
  have eq (i : V) : f i + g i = (if i ∈ S then p else 1) * (if i ∈ T then 1-p else 1) := by
    by_cases hi : i ∈ S
    · simp [f, g, hi, disjoint_left.mp h hi]
    by_cases ht : i ∈ T <;> simp [f,g,hi,ht]
  simp_rw [eq, prod_mul_distrib, ← prod_filter]
  simp

variable (N : V → Finset V)

/-- S is forced present and T forced absent. Every present member of G
must have a distinct present witness. N includes the vertex itself. -/
def event (G S T s : Finset V) : Prop := cylinder S T s ∧
  ∀ x ∈ G, x ∈ s → ∃ y ∈ N x, y ≠ x ∧ y ∈ s

omit [Fintype V] in
private theorem cutPower {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hr : q ≤ r)
    (G B : Finset V) (d : ℕ) (hd : B.card ≤ d) :
    r^(G \ B).card ≤ r^G.card / q^d := by
  have eq := card_sdiff_add_card G B
  have lo := card_le_card (show G ⊆ G ∪ B from subset_union_left)
  have hi := card_le_card (sdiff_subset (s := G) (t := B))
  have k : G.card - (G \ B).card ≤ d := by omega
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ r^(G \ B).card * r^(G.card - (G \ B).card) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hq.le.trans hr) _)
      exact (pow_le_pow_of_le_one hq.le hq' k).trans (pow_le_pow_left₀ hq.le hr _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi]

theorem recursiveBound {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d)
    (G S T : Finset V) (hd : Disjoint S T)
    (free : ∀ x ∈ G, x ∉ T ∧ ∀ y ∈ N x, y ∉ S) :
    mass p (event N G S T) ≤ p^S.card * (1-p)^T.card *
      (1-p + d*p^2 / (1-p)^(d+d))^G.card := by
  classical
  let q := 1-p
  have hq : 0 < q := sub_pos.mpr hp'
  have hq' : q ≤ 1 := sub_le_self _ hp
  let r := q + d*p^2/q^(d+d)
  have hr : q ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 := hq.trans_le hr
  change _ ≤ p^S.card * q^T.card * r^G.card
  induction G using Finset.strongInductionOn generalizing S T with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst G
      have eq : event N ∅ S T = cylinder S T := by funext s; simp [event]
      simp [eq, cyl S T hd, q]
    let U := G.erase x
    let J := N x \ insert x T
    let W := fun y => U \ (N x ∪ N y)
    let C := fun y => event N (W y) (insert x (insert y S)) T
    have cover' : ∀ s, event N G S T s →
        event N U S (insert x T) s ∨ ∃ y ∈ J, C y s := by
      rintro s ⟨⟨hs,ht⟩,h⟩
      by_cases xs : x ∈ s
      · obtain ⟨y,hy,ne,ys⟩ := h x hx xs
        refine .inr ⟨y, mem_sdiff.mpr ⟨hy, ?_⟩, ⟨?_,ht⟩, ?_⟩
        · simp [ne, disjoint_right.mp ht ys]
        · exact insert_subset xs (insert_subset ys hs)
        · intro a ha
          exact h a (mem_of_mem_erase (mem_sdiff.mp ha).1)
      · exact .inl ⟨⟨hs, disjoint_insert_left.mpr ⟨xs,ht⟩⟩,
          fun a ha => h a (mem_of_mem_erase ha)⟩
    have xt := (free x hx).1
    have xs := (free x hx).2 x (refl x)
    have su : U ⊂ G := erase_ssubset hx
    have absent := ih U su S (insert x T) (disjoint_insert_right.mpr ⟨xs,hd⟩)
      (by
        intro a ha
        obtain ⟨ne,ag⟩ := mem_erase.mp ha
        exact ⟨by simp [ne,(free a ag).1], (free a ag).2⟩)
    rw [card_insert_of_notMem xt, pow_succ] at absent
    have present (y : V) (hy : y ∈ J) :
        mass p (C y) ≤ p^S.card * q^T.card * p^2 * (r^U.card / q^(d+d)) := by
      obtain ⟨yn,ynot⟩ := mem_sdiff.mp hy
      simp only [mem_insert, not_or] at ynot
      have ys := (free x hx).2 y yn
      have sw : W y ⊂ G := Finset.ssubset_of_subset_of_ssubset sdiff_subset su
      have bnd := ih (W y) sw (insert x (insert y S)) T
        (by simp [disjoint_insert_left,xt,ynot.2,hd])
        (by
          intro a ha
          obtain ⟨au,an⟩ := mem_sdiff.mp ha
          have fa := free a (mem_of_mem_erase au)
          refine ⟨fa.1, fun b hb => ?_⟩
          have bx : b ≠ x := by
            rintro rfl
            exact an (mem_union_left _ (sym _ _ hb))
          have by' : b ≠ y := by
            rintro rfl
            exact an (mem_union_right _ (sym _ _ hb))
          simp [bx,by',fa.2 b hb])
      rw [card_insert_of_notMem (by simp [xs, Ne.symm ynot.1] : x ∉ insert y S),
        card_insert_of_notMem ys, pow_succ, pow_succ] at bnd
      refine bnd.trans ?_
      have cut := cutPower hq hq' hr U (N x ∪ N y) (d+d)
        ((card_union_le _ _).trans (Nat.add_le_add (deg x) (deg y)))
      change p^S.card * p * p * q^T.card * r^(W y).card ≤ _
      exact (mul_le_mul_of_nonneg_left cut (show 0 ≤ p^S.card * p * p * q^T.card by
        positivity)).trans (by exact le_of_eq (by ring))
    refine (cover hp hp'.le J C cover').trans ?_
    have jle : J.card ≤ d := (card_le_card sdiff_subset).trans (deg x)
    have ss := sum_le_sum present
    rw [sum_const, nsmul_eq_mul] at ss
    have ss' := ss.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr jle : (J.card : ℝ) ≤ d) (by positivity))
    refine (add_le_add absent ss').trans ?_
    have card : G.card = U.card + 1 := (card_erase_add_one hx).symm
    rw [card, pow_succ]
    change p^S.card * (q^T.card * q) * r^U.card + _ ≤ _
    unfold r
    exact le_of_eq (by ring)

theorem mass_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {A B : Finset V → Prop} (h : ∀ s, A s → B s) : mass p A ≤ mass p B := by
  simpa using cover hp hp' (A := A) (B := B) (∅ : Finset ℕ)
    (fun _ _ => False) (fun s ha => Or.inl (h s ha))

/-- The collision correction is quadratic in the edge probability. -/
theorem attachment {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d) (small : 4 * d * p ≤ 1)
    (G : Finset V) (A : Finset V → Prop)
    (requires : ∀ s, A s → ∀ x ∈ G, x ∈ s → ∃ y ∈ N x, y ≠ x ∧ y ∈ s) :
    mass p A ≤ Real.exp (G.card * (-p + 2 * d * p^2)) := by
  have b := recursiveBound N hp hp' refl sym d deg G ∅ ∅ (by simp) (by simp)
  simp only [card_empty, pow_zero, one_mul] at b
  refine (mass_mono hp hp'.le (B := event N G ∅ ∅)
    (fun s hs => ⟨by simp [cylinder], requires s hs⟩)).trans (b.trans ?_)
  have pos : 0 < 1-p := sub_pos.mpr hp'
  have low : 1/2 ≤ (1-p)^(d+d) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (d+d)
    rw [Nat.cast_add, ← sub_eq_add_neg] at h
    linarith
  have err : d*p^2 / (1-p)^(d+d) ≤ 2 * d * p^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * (d : ℝ) * p^2 by positivity)
    linarith
  rw [Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact le_trans (by linarith : _ ≤ -p + 2 * (d : ℝ) * p^2 + 1) (Real.add_one_le_exp _)

#print axioms attachment
end
end KSAttachment
