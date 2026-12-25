module

public import Shen.Long.Correction.Exchange

@[expose] public section
namespace BrualdiShen.Correction
open Finset
variable {m n : ℕ} {A : Board m n}

abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}
abbrev Move (m n : ℕ) :=
  {e : Exchange m n // e.a ≠ e.b ∧ e.c ≠ e.d}

def network (m n : ℕ) : Graph (Move m n) (Pair m) where
  rev p := ⟨p.val.swap,p.property.symm⟩
  inv _ := rfl
  free p h := p.property (congrArg (fun q => q.val.2) h)
  left e := ⟨(e.val.a,e.val.b),e.property.1⟩
  right e := ⟨(e.val.c,e.val.d),e.property.2⟩

def Same (C : Fin m → Bool) (e : Exchange m n) : Prop :=
  C e.a = C e.b ∧ C e.c = C e.d ∧ C e.a ≠ C e.c

def old (e : Exchange m n) (i j : Fin m) : ℤ :=
  Graph.hit (e.a,e.b) (i,j) + Graph.hit (e.c,e.d) (i,j)

def newArc (e : Exchange m n) (i j : Fin m) : ℤ :=
  Graph.hit (e.a,e.d) (i,j) + Graph.hit (e.c,e.b) (i,j)

theorem load_old (s : Finset (Move m n)) (i j : Fin m) (h : i ≠ j) :
    (network m n).load s ⟨(i,j),h⟩ = ∑ e ∈ s, old e.val i j := by
  apply sum_congr rfl
  intro e _
  simp [network,old,Graph.hit,Subtype.ext_iff]

variable {C : Fin m → Bool} {e : Exchange m n} {i j : Fin m}

theorem new_zero (h : Same C e) (hij : C i = C j) : newArc e i j = 0 := by
  obtain ⟨ha,hc,hd⟩ := h
  have h₁ : ¬ (e.a = i ∧ e.d = j) := by rintro ⟨rfl,rfl⟩; exact hd (hij.trans hc.symm)
  have h₂ : ¬ (e.c = i ∧ e.b = j) := by rintro ⟨rfl,rfl⟩; exact hd (ha.trans hij.symm)
  simp [newArc,Graph.hit,h₁,h₂]

theorem old_zero (h : Same C e) (hij : C i ≠ C j) : old e i j = 0 := by
  have h₁ : ¬ (e.a = i ∧ e.b = j) := by rintro ⟨rfl,rfl⟩; exact hij h.1
  have h₂ : ¬ (e.c = i ∧ e.d = j) := by rintro ⟨rfl,rfl⟩; exact hij h.2.1
  simp [old,Graph.hit,h₁,h₂]

def partners (C : Fin m → Bool) (i : Fin m) :=
  univ.filter fun j => i ≠ j ∧ C i = C j

theorem single_bound (e : Move m n) (h : Same C e.val) (i j : Fin m) :
    newArc e.val i j ≤ ∑ k ∈ partners C i, old e.val i k := by
  unfold newArc old
  rw [sum_add_distrib]
  have aux (a b d : Fin m) (hne : a ≠ b) (hc : C a = C b) :
      Graph.hit (a,d) (i,j) ≤ ∑ k ∈ partners C i, Graph.hit (a,b) (i,k) := by
    by_cases hi : a = i
    · subst a
      have hb : b ∈ partners C i := by simp [partners,hne,hc]
      simp [Graph.hit,hb]
      split <;> omega
    · simp [Graph.hit,hi]
  exact add_le_add (aux _ _ _ e.property.1 h.1) (aux _ _ _ e.property.2 h.2.1)

theorem cross_bound (s : Finset (Move m n)) (hs : ∀ e ∈ s, Same C e.val)
    {Z : ℤ} (hl : ∀ v, (network m n).load s v ≤ Z) (i j : Fin m) (hij : C i ≠ C j) :
    0 ≤ ∑ e ∈ s, e.val.delta i j ∧
      ∑ e ∈ s, e.val.delta i j ≤ (partners C i).card * Z := by
  have he (e : Move m n) (h : e ∈ s) : e.val.delta i j = newArc e.val i j := by
    change newArc e.val i j - old e.val i j = _
    rw [old_zero (hs e h) hij, sub_zero]
  rw [sum_congr rfl he]
  constructor
  · apply sum_nonneg
    intro e _
    unfold newArc Graph.hit
    split_ifs <;> omega
  · refine (sum_le_sum fun e h => single_bound e (hs e h) i j).trans ?_
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro k hk
    rw [← load_old s i k (mem_filter.mp hk).2.1]
    exact hl _


/-- Both orientations are indexed; exactly the positive part is charged. -/
def internalSkew (C : Fin m → Bool) (P : Matching A) (v : Pair m) : ℤ :=
  if C v.val.1 = C v.val.2 then P.skew v.val.1 v.val.2 else 0

def internalNorm (C : Fin m → Bool) (P : Matching A) : ℤ :=
  ∑ v : Pair m, max (internalSkew C P v) 0

/-- Pair the two sides' internal arcs column by column, keeping occurrence
labels. The coverage identity counts each directed internal arc once. -/
structure Pairing (C : Fin m → Bool) (P : Matching A) (s : Finset (Move m n)) : Prop where
  valid : ∀ e ∈ s, e.val.Valid P
  same : ∀ e ∈ s, Same C e.val
  apart : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → e.val.Apart f.val
  cover : ∀ i j, i ≠ j → C i = C j → ∑ e ∈ s, old e.val i j = count P i j

variable {P : Matching A} {s : Finset (Move m n)}

theorem Pairing.skew (hs : Pairing C P s) (hA : Balanced A) (v : Pair m) :
    (network m n).skew s v = internalSkew C P v := by
  obtain ⟨⟨i,j⟩,h⟩ := v
  change i ≠ j at h
  change (network m n).load s ⟨(i,j),h⟩ - (network m n).load s ⟨(j,i),h.symm⟩ =
    if C i = C j then P.skew i j else 0
  rw [load_old,load_old]
  split
  · rename_i he
    rw [hs.cover _ _ h he,hs.cover _ _ h.symm he.symm,skew_count hA]
  · rename_i he
    rw [sum_eq_zero (fun e h => old_zero (hs.same e h) he),
      sum_eq_zero (fun e h => old_zero (hs.same e h) (Ne.symm he)), sub_zero]

theorem Pairing.apply_moves (hs : Pairing C P s) {t : Finset (Move m n)} (ht : t ⊆ s) :
    ∃ Q : Matching A,
      (∀ x i, A i x = 1 → C i ≠ C (P.mate x i) → Q.mate x i = P.mate x i) ∧
      (∀ i j, count Q i j = count P i j + ∑ e ∈ t, e.val.delta i j) := by
  let u := t.image Subtype.val
  have hv : ∀ e ∈ u, e.Valid P := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact hs.valid _ (ht hf)
  have hd : ∀ e ∈ u, ∀ f ∈ u, e ≠ f → e.Apart f := by
    intro e he f hf h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact hs.apart _ (ht ha) _ (ht hb) (fun eq => h (congrArg Subtype.val eq))
  obtain ⟨Q,hq,hc⟩ := Exchange.simultaneous P u hv hd
  refine ⟨Q,?_,fun i j => ?_⟩
  · intro x i hi hk
    apply hq x i hi
    intro e he hu
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have v := hs.valid f (ht hf)
    have a := hs.same f (ht hf)
    rcases hu with ⟨rfl,rfl|rfl⟩
    · rw [v.ab] at hk; exact hk a.1
    · rw [v.cd] at hk; exact hk a.2.1
  · rw [hc]
    unfold u
    rw [sum_image Subtype.val_injective.injOn]

theorem delta_internal (hs : ∀ e ∈ s, Same C e.val) (h : i ≠ j) (he : C i = C j) :
    ∑ e ∈ s, e.val.delta i j = -(network m n).load s ⟨(i,j),h⟩ := by
  rw [load_old,← sum_neg_distrib]
  apply sum_congr rfl
  intro e hy
  change newArc e.val i j - old e.val i j = _
  rw [new_zero (hs e hy) he,zero_sub]

/-- Zero internal skew without disturbing any previously crossing passage.
In either direction the crossing change costs at most (k−1) Z when each
side has k rows. -/
theorem Pairing.correct (hs : Pairing C P s) (hA : Balanced A) :
    ∃ Q : Matching A,
      (∀ x i, A i x = 1 → C i ≠ C (P.mate x i) → Q.mate x i = P.mate x i) ∧
      (∀ i j, C i = C j → Q.skew i j = 0) ∧
      (∀ i j, C i ≠ C j → Q.skew i j - P.skew i j ≤
        (partners C i).card * internalNorm C P) := by
  obtain ⟨t,ht,hsk,hl⟩ := (network m n).select s
  have hnorm : (network m n).norm s = internalNorm C P := by
    simp only [Graph.norm,internalNorm,hs.skew hA]
  rw [hnorm] at hl
  have hsame : ∀ e ∈ t, Same C e.val := fun e h => hs.same e (ht h)
  obtain ⟨Q,hq,hc⟩ := hs.apply_moves ht
  refine ⟨Q,hq,?_,?_⟩
  · intro i j he
    by_cases h : i = j
    · subst j
      have := Q.skew_antisymm i i
      omega
    have key := (hsk ⟨(i,j),h⟩).trans (hs.skew hA _)
    change (network m n).load t ⟨(i,j),h⟩ - (network m n).load t ⟨(j,i),Ne.symm h⟩ =
      if C i = C j then P.skew i j else 0 at key
    rw [ite_eq_left he,skew_count hA] at key
    rw [skew_count hA,hc,hc,delta_internal hsame h he,delta_internal hsame (Ne.symm h) he.symm]
    omega
  · intro i j he
    have h₁ := (cross_bound t hsame hl i j he).2
    have h₂ := (cross_bound t hsame hl j i (Ne.symm he)).1
    rw [skew_count hA,skew_count hA,hc,hc]
    omega

end BrualdiShen.Correction
