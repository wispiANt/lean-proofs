module

public import KSLocal

@[expose] public section
namespace KSLocal
open KS KSExposure KSWarning Finset
noncomputable section
variable {V : Type} {E : V → V → Prop} {i j k : V} {d t K : ℕ}
variable {P Q : V → Prop}

theorem below_and (a : below E P d i j) (b : below E Q d i j) :
    below E (fun x => P x ∧ Q x) d i j := by
  induction d generalizing i j with
  | zero => trivial
  | succ d ih =>
    intro k ne e
    obtain ⟨p,v⟩ := a k ne e
    obtain ⟨q,w⟩ := b k ne e
    exact ⟨⟨p,q⟩,ih v w⟩

theorem below_near (h : ∀ x, near E d i x → P x) :
    below E P d i j := by
  induction d generalizing i j with
  | zero => trivial
  | succ d ih =>
    intro k ne e
    exact ⟨h k ⟨k,.inr e,near_refl _ _ _⟩, ih (fun x n => h x ⟨k,.inr e,n⟩)⟩

theorem protectMsg (h : msg E (t+1) i j) (p : P i)
    (a : below E P (2*t) i j) : localMsg E P (t+1) i j := by
  induction t generalizing i j with
  | zero =>
    refine ⟨p,?_⟩
    intro w ne e
    obtain ⟨x,_,_,m⟩ := h w ne e
    exact False.elim m
  | succ t ih =>
    rw [Nat.mul_succ] at a
    refine ⟨p,?_⟩
    intro w ne e
    obtain ⟨x,xn,ex,m⟩ := h w ne e
    obtain ⟨px,b⟩ := (a w ne (.inl e)).2 x xn (.inr ex)
    exact ⟨x,xn,ex,ih m px b⟩

variable [Fintype V]

def buffer (E : V → V → Prop) (K d : ℕ) := near (cap E (K+d)) d

def volume (K d : ℕ) := (K+d+1)^d

theorem clean_cert (h : clean K (2*t+1) E i) (f : full E t i) :
    certified E (buffer E K (2*t+1)) t i := by
  intro w e
  obtain ⟨x,ne,ex,m⟩ := f w e
  have a : below E (buffer E K (2*t+1) i) (2*t) w i :=
    below_near (fun z n => near_cap (clean_bounded h) ⟨w,.inr (.inl e),n⟩)
  have b := below_and a (clean_safe h w (.inl e)).2
  refine ⟨x,ne,ex,?_⟩
  cases t with
  | zero => exact False.elim m
  | succ t =>
    rw [Nat.mul_succ] at b
    obtain ⟨px,bt⟩ := b x ne (.inr ex)
    apply protectMsg m px
    exact (show ∀ {r i j} {P : V → Prop}, below E P (r+1) i j → below E P r i j from by
      intro r
      induction r with
      | zero => intro i j P h; trivial
      | succ r ih =>
        intro i j P h k ne e
        exact ⟨(h k ne e).1, ih (h k ne e).2⟩) bt

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem protect_outside (S A : Finset V) (avoid : ∀ x, P x → x ∉ S)
    (h : localMsg E P t i j) :
    i ∉ S ∧ localMsg (outside E S A) P t i j := by
  induction t generalizing i j with
  | zero => exact False.elim h
  | succ t ih =>
    refine ⟨avoid i h.1,h.1,?_⟩
    intro w ne e
    obtain ⟨x,xn,ex,m⟩ := h.2 w ne e.1
    obtain ⟨xs,b⟩ := ih m
    exact ⟨x,xn,⟨ex,xs,e.2.2⟩,b⟩

omit [DecidableEq V] in
theorem robust_cert (S A : Finset V) (h : clean K (2*t+1) E i) (f : full E t i)
    (avoid : ∀ x, buffer E K (2*t+1) i x → x ∉ S) :
    certified (outside E S A) (buffer E K (2*t+1)) t i := by
  intro w e
  obtain ⟨x,xn,ex,m⟩ := clean_cert h f w e.1
  obtain ⟨xs,b⟩ := protect_outside S A (fun y (p : buffer E K (2*t+1) i y ∧ y ≠ i) =>
    avoid y p.1) m
  exact ⟨x,xn,⟨ex,xs,e.2.2⟩,b⟩

def spoiled (E : V → V → Prop) (K d : ℕ) (S : Finset V) :=
  S.biUnion (ball (cap E (K+d)) d)

theorem spoiled_le (E : V → V → Prop) (K d : ℕ) (S : Finset V) :
    (spoiled E K d S).card ≤ S.card * volume K d := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => cap_card E (K+d) d i)).trans ?_)
  simp [volume]

theorem avoid_spoiled {S : Finset V} (h : i ∉ spoiled E K d S) :
    ∀ x, buffer E K d i x → x ∉ S :=
  fun x a b => h (mem_biUnion.mpr ⟨x,b,mem_ball.mpr (near_symm a)⟩)

open scoped Classical in
def good (E : V → V → Prop) (K t : ℕ) : Finset V :=
  (senders E t).filter (clean K (2*t+1) E)

omit [DecidableEq V] in
@[simp] theorem mem_good :
    i ∈ good E K t ↔ full E t i ∧ clean K (2*t+1) E i := by
  classical simp [good,senders]

open scoped Classical in
def proximity (S A : Finset V) (E : V → V → Prop) (K d : ℕ) (x : Slots S A) :=
  univ.filter fun y : Slots S A => buffer E K d x.1.val y.1.val

@[simp] theorem mem_prox {S A : Finset V} {x y : Slots S A} :
    y ∈ proximity S A E K d x ↔ buffer E K d x.1.val y.1.val := by
  classical simp [proximity]

theorem proximity_le (S A : Finset V) (E : V → V → Prop) (K d : ℕ) (x : Slots S A) :
    (proximity S A E K d x).card ≤ volume K d * A.card := by
  let T := ball (cap E (K+d)) d x.1.val
  have sub : (proximity S A E K d x).card ≤ (T ×ˢ A).card := by
    apply card_le_card_of_injOn (fun y : Slots S A => (y.1.val,y.2.val))
    · exact fun y hy => mem_product.mpr ⟨mem_ball.mpr (mem_prox.mp hy),y.2.property⟩
    · intro y _ z _ e
      exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  rw [card_product] at sub
  exact sub.trans (Nat.mul_le_mul_right _ (cap_card _ _ _ _))

def safeSlots (S A : Finset V) (E : V → V → Prop) (K t : ℕ) : Finset (Slots S A) :=
  univ.filter fun x => x.1.val ∈ good E K t \ spoiled E K (2*t+1) S

theorem safeSlots_ge (S A : Finset V) (E : V → V → Prop) (K t : ℕ) :
    ((good E K t).card - S.card * volume K (2*t+1)) * A.card ≤
      (safeSlots S A E K t).card := by
  let U := good E K t \ spoiled E K (2*t+1) S
  have keep (x : V) (h : x ∈ U) : x ∉ S :=
    avoid_spoiled (mem_sdiff.mp h).2 x (near_refl _ _ _)
  have sub : (U ×ˢ A).card ≤ (safeSlots S A E K t).card := by
    have e : U ×ˢ A ⊆ (safeSlots S A E K t).image
        (fun x => (x.1.val,x.2.val)) := by
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      exact mem_image.mpr ⟨(⟨i,keep _ hi⟩,⟨j,hj⟩),mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (card_le_card e).trans card_image_le
  rw [card_product] at sub
  refine le_trans (Nat.mul_le_mul_right _ ?_) sub
  have a := spoiled_le E K (2*t+1) S
  have b := card_sdiff_add_card (good E K t) (spoiled E K (2*t+1) S)
  have l := card_le_card (show good E K t ⊆ good E K t ∪ spoiled E K (2*t+1) S from
    subset_union_left)
  unfold U
  omega

open KSAttachment
theorem robust_witness_bound (S A : Finset V) (E : V → V → Prop) (K t m : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (small : 4 * ↑(volume K (2*t+1) * A.card) * p ≤ (1:ℝ))
    {u : ℕ} (many : u ≤ (good E K t).card) :
    (∑ s ∈ (univ : Finset (Slots S A)).powerset, weight p s *
      mass p (completes S A (outside E S A) m s)) ≤
    Real.exp (↑((u - S.card * volume K (2*t+1)) * A.card) *
      (-p + 2*↑(volume K (2*t+1)*A.card)*p^2) - p * ↑(S.card * (m - A.card))) := by
  let G := safeSlots S A E K t
  let N := proximity S A E K (2*t+1)
  let B := buffer E K (2*t+1)
  have away : ∀ x ∈ G, ∀ i, B x.1.val i → i ∉ S :=
    fun x hx => avoid_spoiled (mem_sdiff.mp (mem_filter.mp hx).2).2
  have cert : ∀ x ∈ G, ∃ d, certified (outside E S A) B d x.1.val := by
    intro x hx
    obtain ⟨f,h⟩ := mem_good.mp (mem_sdiff.mp (mem_filter.mp hx).2).1
    exact ⟨t,robust_cert _ _ h f (away x hx)⟩
  refine (witness_probability S A (outside E S A) m B G away
    (fun x _ => near_refl _ _ _) cert N (fun x _ y h => mem_prox.mpr h)
    (fun x => mem_prox.mpr (near_refl _ _ _))
    (fun x y h => mem_prox.mpr (near_symm (mem_prox.mp h))) _
    (proximity_le _ _ _ _ _) hp hp' small).trans ?_
  apply Real.exp_le_exp.mpr
  exact sub_le_sub (by
    apply mul_le_mul_of_nonpos_right
    · exact Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right many _)).trans
        (safeSlots_ge _ _ _ _ _))
    · linarith [mul_le_mul_of_nonneg_right small hp]) le_rfl

#print axioms robust_witness_bound
end
end KSLocal
