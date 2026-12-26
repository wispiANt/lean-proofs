module
public import KSUlocalCrude
public import KSUlocalNearLimit
@[expose] public section

/-! Order and orient the edges, obtaining a word on the vertices.
The resulting bound accounts for both the factorial and the orientation
multiplicity. -/
namespace ULocal
open KS KSRandom Finset KSAttachment Filter Topology
noncomputable section
variable {V : Type} [LinearOrder V]

def highDeg (W : Finset V) (E : V → V → Prop) (v : V) :=
   ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ E v x ∧ E v y

open scoped Classical in
def reg (θ ρ : ℝ) (W : Finset V) (E : V → V → Prop) :=
   (1-ρ)*W.card ≤ ((inside W E).card:ℝ) ∧
   ((W.filter (fun v => ¬ highDeg W E v)).card:ℝ) ≤ θ*W.card

open scoped Classical in
def ordBoxes (W : Finset V) (θ : ℝ) (q : ℕ) :=
  ((W ×ˢ W).powersetCard q).filter fun s => (∀ e ∈ s, e.1 < e.2) ∧
    ((W.filter (fun v => ¬ highDeg W (U.net s) v)).card:ℝ) ≤ θ*W.card

variable {W : Finset V} {θ ρ D z : ℝ} {q : ℕ}

open scoped Classical in
theorem mem_ordBoxes {s : Finset (V × V)} : s ∈ ordBoxes W θ q ↔
    (s ⊆ W ×ˢ W ∧ s.card = q) ∧ (∀ e ∈ s, e.1 < e.2) ∧
    ((W.filter (fun v => ¬ highDeg W (U.net s) v)).card:ℝ) ≤ θ*W.card := by
  simp only [ordBoxes,mem_filter,mem_powersetCard]

open scoped Classical in
private theorem prod_ord {f : Fin q × Bool → ↥W} {s : Finset (V × V)}
    (hD : 0 ≤ D) (few : ((W.filter (fun v => ¬ highDeg W (U.net s) v)).card:ℝ) ≤ θ*W.card)
    (h : ∀ a : ↥W, highDeg W (U.net s) a → 2 ≤ freq f a) :
    Real.exp (-(D*(θ*W.card))) ≤ ∏ a, toll D (freq f a) := by
  let J := univ.filter fun a : ↥W => freq f a < 2
  have subJ : J.image Subtype.val ⊆ W.filter (fun v => ¬ highDeg W (U.net s) v) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨a.property,fun ha' => (mem_filter.mp ha).2.not_ge (h a ha')⟩
  have b := card_le_card subJ
  rw [card_image_of_injective _ Subtype.val_injective] at b
  have j : (J.card : ℝ) ≤ θ*W.card := (Nat.cast_le.mpr b).trans few
  have eq : (∏ a, toll D (freq f a)) = Real.exp ((J.card:ℝ)*(-D)) := by
    rw [Real.exp_natCast_mul,← prod_const]
    unfold J
    rw [Finset.prod_filter]
    apply prod_congr rfl
    intro a _
    unfold toll
    split <;> simp
  rw [eq, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left j hD]

theorem ord_word_bound (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D) :
    ((ordBoxes W θ q).card : ℝ) * (q.factorial * (2:ℝ)^q) * z^(2*q) ≤
      (2*q).factorial * (z^2/2 * Real.exp (3*z))^W.card *
        Real.exp (D*(θ*W.card)) := by
  classical
  let T := ordBoxes W θ q
  let X := ↥T × Equiv.Perm (Fin q) × (Fin q → Bool)
  let lab (s : ↥T) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe s.val).trans (mem_ordBoxes.mp s.property).1.2)).symm
  let e (x : X) := x.2.1.trans (lab x.1)
  have edge (x : X) (a : Fin q) :=
    mem_product.mp ((mem_ordBoxes.mp x.1.property).1.1 (e x a).property)
  let f (x : X) (p : Fin q × Bool) : ↥W :=
    if x.2.2 p.1 = p.2 then ⟨(e x p.1).val.1,(edge x p.1).1⟩
    else ⟨(e x p.1).val.2,(edge x p.1).2⟩
  have key (x : X) (i : Fin q) :
      U.key (f x (i,true)).val (f x (i,false)).val = (e x i).val ∧
      ((f x (i,true)).val < (f x (i,false)).val ↔ x.2.2 i = true) := by
    have lt := (mem_ordBoxes.mp x.1.property).2.1 _ (e x i).property
    cases h : x.2.2 i <;> simp [f,h,U.key,min_eq_left lt.le,max_eq_right lt.le,
      min_eq_right lt.le,max_eq_left lt.le,lt,not_lt.mpr lt.le]
  have read (x : X) (a b : V) (h : U.net x.1.val a b) :
      ∃ p : Fin q × Bool, (f x p).val = a ∧ (f x (p.1,!p.2)).val = b := by
    obtain ⟨i,hi⟩ := (e x).surjective ⟨_,h.2⟩
    have eq : (e x i).val = U.key a b := congrArg Subtype.val hi
    rcases lt_or_gt_of_ne h.1 with lt | lt
    · rw [U.key,min_eq_left lt.le,max_eq_right lt.le] at eq
      exact ⟨(i,x.2.2 i),by simp [f,eq]⟩
    rw [U.key,min_eq_right lt.le,max_eq_left lt.le] at eq
    exact ⟨(i,!(x.2.2 i)),by simp [f,eq]⟩
  have inj : Function.Injective f := by
    rintro ⟨s,u,m⟩ ⟨t,v,n⟩ he
    have hp (i : Fin q) : (e (s,u,m) i).val = (e (t,v,n) i).val := by
      rw [← (key _ i).1,← (key (t,v,n) i).1,he]
    have mn : m = n := by
      funext i
      have hu := (key (s,u,m) i).2
      rw [he] at hu
      exact Bool.eq_iff_iff.mpr (hu.symm.trans (key (t,v,n) i).2)
    have surj (x : X) (p : V × V) : p ∈ x.1.val ↔ ∃ i, (e x i).val = p := by
      constructor
      · intro hv
        obtain ⟨i,hi⟩ := (e x).surjective ⟨p,hv⟩
        exact ⟨i,congrArg Subtype.val hi⟩
      · rintro ⟨i,rfl⟩
        exact (e x i).property
    have st : s = t := by
      apply Subtype.ext
      ext p
      change p ∈ (s,u,m).1.val ↔ p ∈ (t,v,n).1.val
      rw [surj (s,u,m),surj (t,v,n)]
      simp_rw [hp]
    subst t
    have uv : u = v := by
      apply Equiv.ext
      intro i
      exact (lab s).injective (Subtype.ext (hp i))
    rw [uv,mn]
  let B := univ.image f
  have wt : ∀ w ∈ B, Real.exp (-(D*(θ*W.card))) ≤ ∏ a, toll D (freq w a) := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    refine prod_ord hd (mem_ordBoxes.mp x.1.property).2.2 ?_
    intro a ha
    obtain ⟨v,_,u,_,ne,hv,hu⟩ := ha
    obtain ⟨i,hi,iv⟩ := read x _ _ hv
    obtain ⟨j,hj,ju⟩ := read x _ _ hu
    rw [freq,Fintype.card_subtype]
    apply one_lt_card.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,Subtype.ext hi⟩,
      j,mem_filter.mpr ⟨mem_univ _,Subtype.ext hj⟩,?_⟩
    rintro rfl
    exact ne (iv.symm.trans ju)
  have h := weighted_words hz hD B wt
  unfold B X at h
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm q 2] at h
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

end
end ULocal
