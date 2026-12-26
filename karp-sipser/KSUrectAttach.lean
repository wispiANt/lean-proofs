module
public import KSUrectBase
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSScalar KSAttachment KSExposure KSRandom
noncomputable section
section
variable {I : Type} [DecidableEq I] [Fintype I]

/-- A required collision cannot use a forbidden attachment. Resampling
the forbidden edges independently can only create more collisions. -/
theorem joint {p : ℝ} (hp : 0 ≤ p) (hq : p < 1)
    (N : I → Finset I) (G F : Finset I) (dis : Disjoint G F)
    (refl : ∀ x, x ∈ N x) (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (d : ℕ) (deg : ∀ x, (N x).card ≤ d) (small : 4*d*p ≤ 1) :
    mass p (event N G ∅ F) ≤ Real.exp (G.card * (-p + 2*d*p^2) - p*F.card) := by
  let J := fun s => ind (event N G ∅ F s)
  have ident (s : Finset I) : ind (Disjoint F s) * J s = J s := by
    by_cases ds : Disjoint F s
    · rw [ind_yes ds,one_mul]
    have hn : ¬ event N G ∅ F s := fun h => ds h.1.2
    simp only [J,ind_no hn,mul_zero]
  rw [← avg_ind]
  change avg p J ≤ _
  have r : avg p J = (1-p)^F.card * avg p (fun s => J (s \ F)) := by
    simpa only [ident] using erase_bias p F J
  rw [r, sub_eq_add_neg _ (p*F.card), Real.exp_add,mul_comm]
  apply mul_le_mul _ _ (pow_nonneg (sub_nonneg.mpr hq.le) _) (Real.exp_pos _).le
  · unfold J
    rw [avg_ind]
    refine attachment N hp hq refl sym d deg small G _ ?_
    intro s es x hx xs
    obtain ⟨y,ny,ne,ys⟩ := es.2 x hx (mem_sdiff.mpr ⟨xs,disjoint_left.mp dis hx⟩)
    exact ⟨y,ny,ne,(mem_sdiff.mp ys).1⟩
  · rw [show -(p*F.card) = F.card*(-p) by ring,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hq.le) (by linarith [Real.add_one_le_exp (-p)]) _
end

variable {V : Type} [Fintype V] [DecidableEq V]
variable (W : Finset V)

def block (T S : Finset V) : Finset (Slots W W) :=
  univ.filter fun x => x.1.val ∈ T ∧ x.2.val ∈ S

theorem block_card (T S : Finset V) (d : Disjoint T W) (ss : S ⊆ W) :
    T.card * S.card ≤ (block W T S).card := by
  have k : T ×ˢ S ⊆ (block W T S).image (fun x => (x.1.val,x.2.val)) := by
    rintro ⟨i,j⟩ ij
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    exact mem_image.mpr ⟨(⟨i,disjoint_left.mp d hi⟩,⟨j,ss hj⟩),
      mem_filter.mpr ⟨mem_univ _,hi,hj⟩,rfl⟩
  rw [← card_product]
  exact (card_le_card k).trans card_image_le

def protect (A : Finset V) (E : V → V → Prop) (K t : ℕ) :=
  block W (good E K t \ spoiled E K (2*t+1) W) A

theorem protect_card (A : Finset V) (asub : A ⊆ W)
    (E : V → V → Prop) (K t : ℕ) :
    ((good E K t).card - W.card * volume K (2*t+1)) * A.card ≤
      (protect W A E K t).card := by
  have d : Disjoint (good E K t \ spoiled E K (2*t+1) W) W := by
    apply disjoint_left.mpr
    intro i hi
    exact avoid_spoiled (mem_sdiff.mp hi).2 i (near_refl _ _ _)
  refine le_trans (Nat.mul_le_mul_right _ ?_) (block_card W _ _ d asub)
  have a := spoiled_le E K (2*t+1) W
  have b := card_sdiff_add_card (good E K t) (spoiled E K (2*t+1) W)
  have l := card_le_card (show good E K t ⊆ good E K t ∪ spoiled E K (2*t+1) W from
    subset_union_left)
  omega

theorem protect_away (A : Finset V) (E : V → V → Prop) (K t : ℕ)
    (x : Slots W W) (hx : x ∈ protect W A E K t) :
    ∀ i, buffer E K (2*t+1) x.1.val i → i ∉ W :=
  avoid_spoiled (mem_sdiff.mp (mem_filter.mp hx).2.1).2

theorem protect_cert (A : Finset V) (E : V → V → Prop) (K t : ℕ)
    (x : Slots W W) (hx : x ∈ protect W A E K t) :
    ∃ d, certified (outside E W W) (buffer E K (2*t+1)) d x.1.val := by
  obtain ⟨f,h⟩ := mem_good.mp (mem_sdiff.mp (mem_filter.mp hx).2.1).1
  exact ⟨t,robust_cert _ _ h f (protect_away W A E K t x hx)⟩

theorem protect_dis {S A : Finset V} (d : Disjoint S A) (T : Finset V)
    (E : V → V → Prop) (K t : ℕ) :
    Disjoint (protect W A E K t) (block W T S) := by
  apply disjoint_left.mpr
  intro x hx fx
  exact disjoint_left.mp d (mem_filter.mp fx).2.2 (mem_filter.mp hx).2.2

variable {W} {S A T : Finset V} {E F H : V → V → Prop} {K t k : ℕ}

theorem collision_ok (p : Peels F H k) (h : Terminal H)
    (l : ∀ i ∈ W, ∃ j, H i j) (sym : rev H = H)
    (base : outside F W W = outside E W W)
    (s : Finset (Slots W W)) (links : ∀ i (hi : i ∉ W) j (hj : j ∈ W),
      F i j ↔ ((⟨i,hi⟩,⟨j,hj⟩) : Slots W W) ∈ s) (A : Finset V) (K t : ℕ)
    (x : Slots W W) (hx : x ∈ protect W A E K t) (xs : x ∈ s) :
    ∃ y ∈ proximity W W E K (2*t+1) x, y ≠ x ∧ y ∈ s := by
  obtain ⟨D,stable,cover⟩ := stable_witness p h
  have cert := protect_cert W A E K t
  rw [← base] at cert
  have sr : survives (outside F W W)
      (fun x : Slots W W => x.1.val) (fun x => x.2.val)
      (buffer E K (2*t+1)) (protect W A E K t) s := by
    refine ⟨F,D,stable,fun _ _ e => e.1,?_,?_⟩
    · intro y hy
      obtain ⟨j,e⟩ := l y.2.val y.2.property
      have e' : H j y.2.val := by rw [← sym]; exact e
      exact ⟨(links _ y.1.property _ y.2.property).mpr hy,cover _ _ e'⟩
    · intro a ha i near j e
      have iw := protect_away W A E K t a ha i near
      by_cases jw : j ∈ W
      · exact .inr ⟨(⟨i,iw⟩,⟨j,jw⟩),(links _ iw _ jw).mp e,rfl,rfl⟩
      exact .inl ⟨e,iw,jw⟩
  obtain ⟨y,hy,ne,b⟩ := collision (outside F W W)
    (fun x : Slots W W => x.1.val) (fun x => x.2.val)
    (buffer E K (2*t+1)) (protect W A E K t) (fun _ _ => near_refl _ _ _) cert s
    sr x hx xs
  exact ⟨y,mem_prox.mpr b,ne,hy⟩
end
end URect
