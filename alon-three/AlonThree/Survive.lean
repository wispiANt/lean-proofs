module

public import AlonThree.Independent
public import AlonThree.Infinite
public import AlonThree.RiseRates

@[expose] public section

/-! # Propagation of the erasure bound through the filled sequence -/
namespace AlonThree
open Finset Filter

namespace Trial
variable {V : Type} [DecidableEq V] {p : ℝ}

noncomputable def fail (t : Trial V p) (bad : Finset V → Prop) : Finset t.Ω := by
  classical
  exact univ.filter fun i => bad (t.erased i)

@[simp] theorem mem_fail (t : Trial V p) (bad : Finset V → Prop) (i : t.Ω) :
    i ∈ t.fail bad ↔ bad (t.erased i) := by
  classical
  simp [fail]

theorem any [Fintype V] (t : Trial V p) (bad : Finset V → Prop) (empty : ¬bad ∅) :
    ∑ i ∈ t.fail bad, t.w i ≤ (Fintype.card V : ℝ) * p := by
  let E (x : V) := univ.filter fun i => ({x} : Finset V) ⊆ t.erased i
  have sub : t.fail bad ⊆ univ.biUnion E := by
    intro i hi
    have h := (t.mem_fail bad i).mp hi
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp (show t.erased i ≠ ∅ by
      intro he
      rw [he] at h
      contradiction)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mpr hx⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => t.nonneg i)).trans ?_
  have he (x : V) : ∑ i ∈ E x, t.w i = p := by simpa [E] using t.cover {x}
  simpa using menu_bound t.w t.nonneg univ E (ε := p) (fun x _ => (he x).le)

open Amplify
theorem threshold {C Ω : Type} [Fintype C] [DecidableEq C] [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (nonneg : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    (E : Finset Ω) {ε : ℝ} (small : ∑ i ∈ E, q i ≤ ε) (m : ℕ) :
    ∑ w ∈ many m (fun _ : C => E), weight (fun _ => q) w ≤
      ((Fintype.card C : ℝ)*ε)^m := by
  refine (many_mass (fun _ : C => q) (fun _ => nonneg) (fun _ => total)
    (fun _ => E) (fun _ => small) m).trans ?_
  rw [mul_pow]
  have pos : 0 ≤ ε := (sum_nonneg fun i _ => nonneg i).trans small
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (Fintype.card C) m)
    (by positivity)

end Trial

namespace Stage
open Amplify
variable {v b C : ℕ} {c p : ℝ}

def Survives (a : Stage c v) (b : ℕ) (p : ℝ) : Prop :=
  ∃ t : Trial a.V p, ∑ i ∈ t.fail a.A.bad, t.w i ≤ slotRate b v

theorem Step.margin {a : Stage c v} (r : Step b C a)
    (rate : RateBounds b C v) (h : Survives a b p) : ∃ t : Trial r.next.V p,
      ∑ i ∈ t.fail r.next.A.bad, t.w i ≤ slotRate b (C*v)/4 := by
  obtain ⟨t,ht⟩ := h
  let D := (Stage.units v)^b
  let M := omitCount v / 4
  let u := Trial.product (Fin D) t
  let z := Trial.product (Fin (Stage.units v)) u
  let E := many 1 (fun _ : Fin D => t.fail a.A.bad)
  have loc : ∑ i ∈ E, u.w i ≤ (D:ℝ)*slotRate b v := by
    simpa only [Fintype.card_fin,pow_one] using!
      Trial.threshold (C := Fin D) t.w t.nonneg t.total _ ht 1
  let F := many (M+1) (fun _ : Fin (Stage.units v) => E)
  have bad : z.fail r.block.bad ⊆ F := by
    intro i hi
    change Fin (Stage.units v) → Fin D → t.Ω at i
    have hbad := (r.faults _).mp ((z.mem_fail _ _).mp hi)
    refine mem_many.mpr (le_trans hbad (card_le_card ?_))
    intro m hm
    obtain ⟨d,hd⟩ := (Rise.mem_faults a.A).mp hm
    refine mem_filter.mpr ⟨mem_univ _, mem_many.mpr (card_pos.mpr ⟨d, ?_⟩)⟩
    refine mem_filter.mpr ⟨mem_univ _, (t.mem_fail _ _).mpr ?_⟩
    have eq : Rise.part (z.erased i) m d = t.erased (i m d) := by
      ext x
      exact Rise.mem_part.trans ((Trial.mem_product u i m (d,x)).trans (Trial.mem_product t (i m) d x))
    rwa [eq] at hd
  refine ⟨z, (sum_le_sum_of_subset_of_nonneg bad (fun i _ _ => z.nonneg i)).trans ?_⟩
  have sum := Trial.threshold (C := Fin (Stage.units v)) u.w u.nonneg u.total E loc (M+1)
  rw [Fintype.card_fin, ← mul_assoc] at sum
  exact sum.trans (rate.1.trans rate.2)

theorem Step.survives {a : Stage c v} (r : Step b C a)
    (rate : RateBounds b C v) (h : Survives a b p) : Survives r.next b p := by
  obtain ⟨t,ht⟩ := r.margin rate h
  exact ⟨t, ht.trans (by have := slotRate_pos b (C*v); linarith)⟩

theorem Tower.survives {a : Stage c v} (t : Tower b C a)
    (rates : ∀ i, RateBounds b C (scale C v i))
    (hp : 0 ≤ p) (lim : p ≤ siteCeiling b v) (i : ℕ) :
    Survives (t.level i) b p := by
  induction i with
  | zero =>
    rw [t.start]
    have bound : siteCeiling b v ≤ 1 := by
      unfold siteCeiling
      exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    let z := Trial.bernoulli a.V hp (lim.trans bound)
    exact ⟨z,(z.any _ a.A.good_empty).trans
      ((mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg _)).trans (base_rate a b))⟩
  | succ i ih =>
    obtain ⟨r,eq⟩ := t.link i
    rw [eq]
    exact r.survives (rates i) ih

/-- One tower works for every depth and every constant site probability
up to the ceiling chosen at its initial scale. -/
theorem surviving_tower (hc : c < 1/2) (hb : 500000 ≤ b) (hC : 20*(b+1) ≤ C) (N : ℕ) :
    ∃ v ≥ N, ∃ (a : Stage c v) (t : Tower b C a),
      ∀ p : ℝ, 0 ≤ p → p ≤ siteCeiling b v → ∀ i, Survives (t.level i) b p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (tower_rates b C hC)
  obtain ⟨v,hv,a,_,⟨t⟩⟩ := exists_tower hc hb hC (max N m)
  exact ⟨v,le_of_max_le_left hv,a,t,fun _ => t.survives (hm v (le_of_max_le_right hv))⟩

end Stage
end AlonThree
