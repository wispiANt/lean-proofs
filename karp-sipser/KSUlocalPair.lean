module
public import KSUlocalWords
public import KSUlocal

@[expose] public section
/-! Encode a simple graph on C with m edges by a word of length 2m.
Each graph gives m! · 2^m words by ordering and orienting its edges. -/
namespace ULocal
open Finset
noncomputable section
variable {V : Type} [LinearOrder V] {m : ℕ} {C : Finset V}

def internal (C : Finset V) := (C ×ˢ C).filter fun e => e.1 < e.2

theorem internal_card (C : Finset V) : (internal C).card = C.card.choose 2 :=
  card_product_filter_lt

theorem mem_internal {e : V × V} : e ∈ internal C ↔ (e.1 ∈ C ∧ e.2 ∈ C) ∧ e.1 < e.2 := by
  simp [internal]

theorem key_internal {i j : V} (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j) :
    U.key i j ∈ internal C := by
  rcases lt_or_gt_of_ne ne with h | h
  · simpa [U.key,min_eq_left h.le,max_eq_right h.le,mem_internal,hi,hj] using h
  · simpa [U.key,min_eq_right h.le,max_eq_left h.le,mem_internal,hi,hj] using h

def minTwo (C : Finset V) (s : Finset (V × V)) :=
  ∀ i ∈ C, ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ U.net s i j ∧ U.net s i k

theorem graph_words (T : Finset (Finset (V × V))) (sub : ∀ s ∈ T, s ⊆ internal C)
    (size : ∀ s ∈ T, s.card = m) (deg : ∀ s ∈ T, minTwo C s) {z : ℝ} (hz : 0 ≤ z) :
    (T.card : ℝ) * (m.factorial * 2^m) * z^(2*m) ≤
      (2*m).factorial * (Real.exp z - 1 - z)^C.card := by
  classical
  let X := ↥T × Equiv.Perm (Fin m) × (Fin m → Bool)
  let lab (s : ↥T) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe s.val).trans (size _ s.property))).symm
  let e (x : X) := x.2.1.trans (lab x.1)
  let pair (x : X) (a : Fin m) := (e x a).val
  have inC (x : X) (a : Fin m) := mem_internal.mp (sub _ x.1.property (e x a).property)
  let w (x : X) (i : Fin m × Bool) : ↥C :=
    if i.2 = x.2.2 i.1 then ⟨(pair x i.1).1,(inC x i.1).1.1⟩
    else ⟨(pair x i.1).2,(inC x i.1).1.2⟩
  have rev (x : X) (a : Fin m) :
      U.key (w x (a,false)).val (w x (a,true)).val = pair x a := by
    have h : (pair x a).1 < (pair x a).2 := (inC x a).2
    cases b : x.2.2 a <;> simp [w,U.key,b,min_eq_left h.le,max_eq_right h.le,
      min_eq_right h.le,max_eq_left h.le]
  have surj (x : X) (v : V × V) : v ∈ x.1.val ↔ ∃ a, pair x a = v := by
    constructor
    · intro hv
      obtain ⟨a,ha⟩ := (e x).surjective ⟨v,hv⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact (e x a).property
  have inj : Function.Injective w := by
    rintro ⟨s,u,b⟩ ⟨t,v,d⟩ hw
    have hp (a : Fin m) : pair (s,u,b) a = pair (t,v,d) a := by rw [← rev,← rev,hw]
    have st : s = t := by
      apply Subtype.ext
      ext p
      change p ∈ (s,u,b).1.val ↔ p ∈ (t,v,d).1.val
      rw [surj (s,u,b),surj (t,v,d)]
      simp_rw [hp]
    subst t
    have uv : u = v := by
      apply Equiv.ext
      intro a
      exact (lab s).injective (Subtype.ext (hp a))
    subst v
    have bd : b = d := by
      funext a
      have h := congrArg Subtype.val (congrFun hw (a,b a))
      by_contra ne
      have hn : (pair (s,u,b) a).1 ≠ (pair (s,u,b) a).2 := (inC (s,u,b) a).2.ne
      apply hn
      simpa [w,ne] using h
    rw [bd]
  let W := univ.image w
  have hW : W.card = T.card * (m.factorial * 2^m) := by
    rw [card_image_of_injective _ inj,card_univ]
    simp [X,Fintype.card_prod,Fintype.card_perm]
  have twice : ∀ f ∈ W, ∀ i, 2 ≤ freq f i := by
    intro f hf i
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    have occ (j : V) (ej : U.net x.1.val i.val j) :
        ∃ a : Fin m × Bool, w x a = i ∧ pair x a.1 = U.key i.val j := by
      obtain ⟨a,ha⟩ := (surj x _).mp ej.2
      rcases key_cases i.val j with left | right
      · refine ⟨(a,x.2.2 a),Subtype.ext ?_,ha⟩
        simp [w,ha,left]
      · refine ⟨(a,!(x.2.2 a)),Subtype.ext ?_,ha⟩
        simp [w,ha,right]
    obtain ⟨j,_,k,_,ne,ej,ek⟩ := deg _ x.1.property _ i.property
    obtain ⟨a,ha,aj⟩ := occ _ ej
    obtain ⟨b,hb,bk⟩ := occ _ ek
    rw [freq,Fintype.card_subtype]
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,
      b,mem_filter.mpr ⟨mem_univ _,hb⟩,by rintro rfl; exact ne (key_inj _ (aj.symm.trans bk))⟩
  have bound := words_bound hz W twice
  rw [hW,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm m 2,
    Fintype.card_coe] at bound
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using bound

end
end ULocal
