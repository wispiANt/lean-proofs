module
public import ExtentGap.Dictionary
public import ExtentGap.Fidelity

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m k : ℕ}

def additive (f : Bits k → Bits n) := ∀ x y, f (add x y) = add (f x) (f y)

theorem kernel_param {L : Bits k → Bits n} (h : AffineMap L) :
    ∃ (r : ℕ) (d : Bits r → Bits k), Function.Injective d ∧ additive d ∧
      ∀ a b, L b = L a ↔ ∃ x, add a (d x) = b := by
  let F := linearPart h
  let V := LinearMap.ker F
  let r := Module.finrank (ZMod 2) V
  let E : BinarySpace r ≃ₗ[ZMod 2] V := (Module.finBasis (ZMod 2) V).equivFun.symm
  let d (x : Bits r) := bits (E (vec x)).val
  have hd (x : Bits r) : vec (d x) = (E (vec x)).val := vec_bits _
  have hker (x) : F (vec (d x)) = 0 := by
    rw [hd]
    exact (E (vec x)).property
  refine ⟨r,d,?_,?_,?_⟩
  · intro x y he
    apply vec_inj
    apply E.injective
    apply Subtype.ext
    rw [← hd, ← hd, he]
  · intro x y
    apply vec_inj
    rw [hd,vec_add,map_add,vec_add,hd,hd]
    rfl
  · intro a b
    have hf (z : Bits k) : F (vec z) = vec (L z) + vec (L (bits 0)) := by
      simp [F,linearPart]
    constructor
    · intro he
      have hz : vec b + vec a ∈ V := by
        change F _ = 0
        rw [map_add,hf,hf,he,cancel_two]
      obtain ⟨u,hu⟩ := E.surjective ⟨_,hz⟩
      refine ⟨bits u,vec_inj ?_⟩
      rw [vec_add,hd,vec_bits,hu]
      change vec a + (vec b + vec a) = vec b
      rw [add_comm (vec b), ← add_assoc, cancel_two, zero_add]
    · rintro ⟨x,rfl⟩
      apply vec_inj
      apply add_right_cancel (b := vec (L (bits 0)))
      rw [← hf,← hf,vec_add,map_add,hker,add_zero]

theorem shift_affine {d : Bits k → Bits n} (hd : additive d) (a : Bits n) :
    AffineMap (fun x => add a (d x)) := by
  intro x y z
  unfold additive at hd
  simp only [hd]
  funext i
  simp [add,Bool.xor_comm,Bool.xor_left_comm]

theorem quadratic_on {q : Bits n → Bool} (hq : Quadratic q) {L : Bits k → Bits n}
    (hl : AffineMap L) : Quadratic (q ∘ L) := by
  intro a b c x
  rw [diff_comp_affine hl,diff_comp_affine hl,diff_comp_affine hl]
  exact hq _ _ _ _

theorem quadratic_xor {q t : Bits n → Bool} (hq : Quadratic q) (ht : Quadratic t) :
    Quadratic (xorF q t) := by
  intro a b c x
  rw [diff_xor,diff_xor,diff_xor]
  simp [xorF,hq a b c x,ht a b c x]

def LinearBit (l : Bits n → Bool) := ∀ x y, l (add x y) = (l x ^^ l y)

theorem linear_quadratic {l : Bits n → Bool} (h : LinearBit l) : Quadratic l := by
  intro a b c x
  unfold LinearBit at h
  have he : diff a l = fun _ => l a := by funext y; simp [diff,h]
  rw [he]
  simp [diff]

def iphase (b : Bool) : ℂ := if b then Complex.I else 1

theorem i_xor (x y : Bool) :
    iphase (x ^^ y) = iphase x * (phase (x && y) * iphase y) := by
  cases x <;> cases y <;> simp [iphase,phase,sign,Complex.I_mul_I]

theorem phase_slice {l q : Bits n → Bool} (hl : LinearBit l) (hq : Quadratic q)
    {d : Bits k → Bits n} (hd : additive d) (a : Bits n) :
    ∃ l' q', LinearBit l' ∧ Quadratic q' ∧ ∀ x,
      phase (q (add a (d x))) * iphase (l (add a (d x))) =
        iphase (l a) * (phase (q' x) * iphase (l' x)) := by
  unfold LinearBit at hl
  unfold additive at hd
  have h : LinearBit (l ∘ d) := by intro x y; simp only [Function.comp_apply,hd,hl]
  have h' : LinearBit (fun x => l a && l (d x)) := by
    cases l a
    · intro x y; rfl
    · simpa [Function.comp_def] using h
  refine ⟨l ∘ d, xorF (q ∘ fun x => add a (d x)) (fun x => l a && l (d x)),
    h, quadratic_xor (quadratic_on hq (shift_affine hd a)) (linear_quadratic h'), ?_⟩
  intro x
  rw [hl,i_xor]
  simp only [Function.comp_apply,xorF,phase_xor]
  ac_rfl

theorem slice_stabilizer {s : Bits m × Bits n → ℂ} (hs : Stabilizer pairAdd s)
    (a : Bits m) : ∃ (c : ℂ) (t : Bits n → ℂ), Stabilizer add t ∧ ∀ b, s (a,b) = c * t b := by
  obtain ⟨k,e,l,q,he,hl,hq,hv,hz⟩ := hs
  let L := fun x => (e x).1
  have hL : AffineMap L := fun x y z => congrArg Prod.fst (he.2 x y z)
  by_cases ha : a ∈ Set.range L
  swap
  · refine ⟨0,_, basis_stabilizer bits_op origin, ?_⟩
    intro b
    rw [zero_mul]
    apply hz
    rintro ⟨x,hx⟩
    exact ha ⟨x,congrArg Prod.fst hx⟩
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨r,d,hi,hd,hf⟩ := kernel_param hL
  let F := fun i => add p (d i)
  let g := fun i => (e (F i)).2
  have hfg (i) : e (F i) = (L p,g i) :=
    Prod.ext ((hf p _).mpr ⟨i,rfl⟩) rfl
  have hg : Affine add g := by
    constructor
    · intro x y h
      have heq : e (F x) = e (F y) := by rw [hfg,hfg,h]
      exact hi ((shift p).injective (he.1 _ _ heq))
    · intro x y z
      unfold g
      have hF : AffineMap F := shift_affine hd p
      rw [hF,he.2]
      rfl
  have hzero (b) (hb : b ∉ Set.range g) : s (L p,b) = 0 := by
    apply hz
    rintro ⟨x,hx⟩
    have hh := congrArg Prod.fst hx
    obtain ⟨i,rfl⟩ := (hf p x).mp hh
    have hsnd := congrArg Prod.snd hx
    exact hb ⟨i,hsnd⟩
  obtain ⟨l',q',hl',hq',hph⟩ := phase_slice hl hq hd p
  let c := (scale k : ℂ) * iphase (l p) / scale r
  have hc : c ≠ 0 := by
    have h1 : 0 < scale k := by unfold scale; positivity
    have h2 : 0 < scale r := by unfold scale; positivity
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne')
      (by unfold iphase; split <;> simp)) (Complex.ofReal_ne_zero.mpr h2.ne')
  refine ⟨c,fun b => s (L p,b) / c, ⟨r,g,l',q',hg,hl',hq',?_,?_⟩,fun b =>
    (mul_div_cancel₀ _ hc).symm⟩
  · intro i
    dsimp only
    rw [← hfg, hv, div_eq_iff hc]
    change (scale k : ℂ) * phase (q (F i)) * iphase (l (F i)) =
      (scale r : ℂ) * phase (q' i) * iphase (l' i) * c
    rw [mul_assoc,show phase (q (F i)) * iphase (l (F i)) = _ from hph i]
    unfold c
    have h2 : (scale r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold scale; positivity)
    field_simp
  · intro b hb
    simp [hzero b hb]

end ExtentGap
