module
public import ExtentGap.Phase

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m : ℕ}

theorem level_param {L : Bits n → Bits m} (h : AffineMap L) (v : Bits m)
    (hne : ∃ x, L x = v) (hmiss : ∃ x, L x ≠ v) :
    ∃ (r : ℕ) (g : Bits r → Bits n), r < n ∧ Affine add g ∧ ∀ x, x ∈ Set.range g ↔ L x = v := by
  obtain ⟨a,rfl⟩ := hne
  obtain ⟨r,d,hi,hd,he⟩ := kernel_param h
  let g := fun i => add a (d i)
  have hg : Function.Injective g := (shift a).injective.comp hi
  have hns : ¬ Function.Surjective g := by
    obtain ⟨x,hx⟩ := hmiss
    exact fun hs => hx ((he a x).mpr (hs x))
  refine ⟨r,g,?_,⟨fun _ _ => @hg _ _,shift_affine hd a⟩,fun x => (he a x).symm⟩
  have hh := Fintype.card_lt_of_injective_not_surjective g hg hns
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Bits] using hh

theorem paired_sum (f : Bits n → ℂ) (d : Bits n) (i : Fin n) (hd : d i = true) :
    ∑ x, f x = ∑ x, if x i then 0 else f x + f (add x d) := by
  let g x := if x i then f x else 0
  have h : ∑ x, g (add x d) = ∑ x, g x := by
    apply Eq.trans _ (Equiv.sum_comp (shift d) g)
    exact sum_congr rfl fun x _ => congrArg g (xor_comm _ _)
  calc
    _ = ∑ x, ((if x i then 0 else f x) + g x) := by
      apply sum_congr rfl
      intro x _
      unfold g
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib, ← h, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      unfold g
      cases hx : x i <;> simp [add,hd,hx]

theorem phase_pair {P : Bits n → ℂ} (hp : QPhase P) (d : Bits n) :
    ∃ (Q : Bits n → ℂ) (a : Bits n → Bool) (c : ℂ), QPhase Q ∧ AffineBit a ∧
    ∀ x, P x + P (add x d) = if a x then 0 else c * Q x := by
  obtain ⟨b,a,ha,h⟩ := hp.derivative d
  cases b
  · refine ⟨P,a,2,hp,ha,?_⟩
    intro x
    rw [h]
    cases a x <;> simp [iphase,phase,sign,two_mul]
  · have ht : QPhase (fun x => phase (a x) * iphase (a x)) :=
      ⟨a,a,ha,ha.quad,fun _ => rfl⟩
    refine ⟨_,fun _ => false,1+Complex.I,hp.mul ht,by intro _ _ _; rfl,?_⟩
    intro x
    rw [h]
    cases a x <;> simp [iphase,phase,sign] <;> ring_nf
    simp [Complex.I_sq, sub_eq_add_neg, add_comm]

def Push (L : Bits n → Bits m) (P : Bits n → ℂ) (y : Bits m) :=
  ∑ x, if L x = y then P x else 0

theorem reduce_push {L : Bits n → Bits m} (hl : AffineMap L) (hn : ¬ Function.Injective L)
    {P : Bits n → ℂ} (hp : QPhase P) :
    (∀ y, Push L P y = 0) ∨
      ∃ (r : ℕ) (g : Bits r → Bits n) (Q : Bits n → ℂ) (c : ℂ),
        r < n ∧ Affine add g ∧ QPhase Q ∧ ∀ y, Push L P y = c * Push (L ∘ g) (Q ∘ g) y := by
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  let d := add a b
  have hh : ∀ x, L (add x d) = L x := by
    intro x
    unfold d
    rw [← xor_assoc,hl,hab,xor_assoc,xor_comm,xor_assoc,add_cancel]
  obtain ⟨i,hi⟩ : ∃ i, d i = true := by
    by_contra! h
    apply hne
    funext i
    simpa [d,add] using h i
  obtain ⟨Q,t,c,hq,ht,he⟩ := phase_pair hp d
  let H : Bits n → Bits 2 := fun x j => if j = 0 then x i else t x
  have hH : AffineMap H := by
    intro x y z
    funext j
    by_cases hj : j = 0
    · simp [H,hj,add]
    · simp only [H,hj,ite_false,ht x y z]
      simp [add,hj]
  have h0 (x) : H x = origin ↔ x i = false ∧ t x = false := by
    constructor
    · intro h
      exact ⟨by simpa [H,origin] using congrFun h 0,
        by simpa [H,origin] using congrFun h 1⟩
    · rintro ⟨hx,hx'⟩
      funext j
      simp [H,hx,hx',origin]
  have hu (y) : Push L P y =
      c * ∑ x, if H x = origin then (if L x = y then Q x else 0) else 0 := by
    rw [Push, paired_sum _ d i hi, mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [hh x, h0 x]
    by_cases h : L x = y
    · simp only [h,ite_true,he]
      cases x i <;> cases t x <;> simp
    · simp [h]
  by_cases hx : ∃ x, H x = origin
  · right
    obtain ⟨r,g,hr,hg,hg'⟩ := level_param hH origin hx
      ⟨d, fun h => by have := ((h0 d).mp h).1; simp [hi] at this⟩
    refine ⟨r,g,Q,c,hr,hg,hq,?_⟩
    intro y
    rw [hu]
    congr 1
    symm
    apply Fintype.sum_of_injective g (fun _ _ => hg.1 _ _)
    · intro x h
      rw [ite_eq_right (mt (hg' x).mpr h)]
    · intro x
      rw [ite_eq_left ((hg' _).mp ⟨x,rfl⟩)]
      rfl
  · left
    push Not at hx
    intro y
    simp [hu,hx]

def Projective (v : Bits m → ℂ) := ∃ (c : ℂ) (s : Bits m → ℂ), Stabilizer add s ∧
  ∀ y, v y = c * s y

theorem projective_zero {v : Bits m → ℂ} (h : ∀ y, v y = 0) : Projective v :=
  ⟨0,_,basis_stabilizer bits_op origin,fun y => by rw [h,zero_mul]⟩

theorem Projective.scaleBy {v w : Bits m → ℂ} (h : Projective v) (b : ℂ)
    (he : ∀ y, w y = b * v y) : Projective w := by
  obtain ⟨c,s,hs,hv⟩ := h
  exact ⟨b*c,s,hs,fun y => by rw [he,hv,mul_assoc]⟩

theorem push_projective {L : Bits n → Bits m} (hl : AffineMap L)
    {P : Bits n → ℂ} (hp : QPhase P) : Projective (Push L P) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : Function.Injective L
    · obtain ⟨b,l,q,h1,h2,he⟩ := hp.canonical
      let c : ℂ := iphase b / scale n
      have hc : c ≠ 0 := div_ne_zero (by unfold iphase; split <;> simp)
        (Complex.ofReal_ne_zero.mpr (by unfold scale; positivity))
      refine ⟨c,fun x => Push L P x / c, ⟨n,L,l,q,⟨fun _ _ => @hi _ _,hl⟩,h1,h2,?_,?_⟩,
        fun x => (mul_div_cancel₀ _ hc).symm⟩
      · intro x
        have he' : Push L P (L x) = P x := by simp [Push, hi.eq_iff]
        dsimp only
        rw [he',he,div_eq_iff hc]
        change _ = (scale n : ℂ) * phase (q x) * iphase (l x) * c
        have hn : (scale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold scale; positivity)
        unfold c
        field_simp
      · intro y hy
        have hz (x) : L x ≠ y := fun h => hy ⟨x,h⟩
        simp [Push,hz]
    · rcases reduce_push hl hi hp with h|⟨r,g,Q,c,hr,hg,hq,hc⟩
      · exact projective_zero h
      · have hm : AffineMap (L ∘ g) := by
          intro x y z
          simp only [Function.comp_apply,hg.2,hl _ _ _]
        exact (ih r hr hm (hq.comp hg.2)).scaleBy c hc

end ExtentGap
