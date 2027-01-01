module
public import ExtentGap.Eliminate

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m k r : ℕ}

@[simp] theorem origin_add (x : Bits n) : add origin x = x := by rw [xor_comm,ze]
@[simp] theorem add_origin (x : Bits n) : add x origin = x := ze x
@[simp] theorem add_same (x : Bits n) : add x x = origin := by funext i; simp [add,origin]
@[simp] theorem bits_zero : bits (0 : BinarySpace n) = origin := by funext i; simp [bits,origin]
@[simp] theorem vec_zero : vec (origin : Bits n) = 0 := by funext i; simp [vec,origin]

theorem exchange (a b c d : Bits n) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  funext i
  simp [add,Bool.xor_comm,Bool.xor_left_comm]

theorem additive.zero {u : Bits k → Bits n} (h : additive u) : u origin = origin := by
  simpa using h origin origin

theorem additive.affine {u : Bits k → Bits n} (h : additive u) : AffineMap u := by
  intro x y z
  rw [h,h]

def ClosedBits (p : Bits n → Prop) :=
  p origin ∧ ∀ x y, p x → p y → p (add x y)

def spaceOf {p : Bits n → Prop} (hp : ClosedBits p) :
    Submodule (ZMod 2) (BinarySpace n) where
  carrier := {x | p (bits x)}
  zero_mem' := by simpa using hp.1
  add_mem' := by
    intro x y hx hy
    change p (bits (x+y))
    rw [bits_add]
    exact hp.2 _ _ hx hy
  smul_mem' := by
    intro a x hx
    change p (bits (a • x))
    rcases two_values a with rfl|rfl
    · simpa using hp.1
    · simpa using (show p (bits x) from hx)

def parameter (V : Submodule (ZMod 2) (BinarySpace n)) :
    Bits (Module.finrank (ZMod 2) V) → Bits n :=
  fun x => bits ((Module.finBasis (ZMod 2) V).equivFun.symm (vec x)).val

theorem parameter_spec (V : Submodule (ZMod 2) (BinarySpace n)) :
    Function.Injective (parameter V) ∧ additive (parameter V) ∧
      ∀ x, (∃ i, parameter V i = x) ↔ vec x ∈ V := by
  let E := (Module.finBasis (ZMod 2) V).equivFun.symm
  have h (x) : vec (parameter V x) = (E (vec x)).val := vec_bits _
  refine ⟨?_,?_,fun x => ⟨?_,?_⟩⟩
  · intro x y he
    apply vec_inj
    apply E.injective
    apply Subtype.ext
    rw [← h,← h,he]
  · intro a b
    apply vec_inj
    rw [h,vec_add,map_add,vec_add,h,h]
    rfl
  · rintro ⟨i,rfl⟩
    rw [h]
    exact (E _).property
  · intro hx
    obtain ⟨y,hy⟩ := E.surjective ⟨_,hx⟩
    refine ⟨bits y,vec_inj ?_⟩
    rw [h,vec_bits,hy]

structure Param {n : ℕ} (p : Bits n → Prop) (u : Bits k → Bits n) : Prop where
  inj : Function.Injective u
  lin : additive u
  range : ∀ x, (∃ i, u i = x) ↔ p x

theorem Param.mem {p : Bits n → Prop} {u : Bits k → Bits n} (h : Param p u) (i) :
    p (u i) := (h.range _).mp ⟨_,rfl⟩

theorem param_exists {p : Bits n → Prop} (hp : ClosedBits p) :
    ∃ (k : ℕ) (u : Bits k → Bits n), Param p u := by
  obtain ⟨h1,h2,h3⟩ := parameter_spec (spaceOf hp)
  refine ⟨_,_,h1,h2,fun x => (h3 x).trans ?_⟩
  change p (bits (vec x)) ↔ _
  rw [bits_vec]

theorem complement_param {p : Bits n → Prop} (hp : ClosedBits p) :
    ∃ (r : ℕ) (w : Bits r → Bits n), additive w ∧
    (∀ i j, p (add (w i) (w j)) → i = j) ∧ ∀ x, ∃ i, p (add (w i) x) := by
  let V := spaceOf hp
  obtain ⟨W,hW⟩ := V.exists_isCompl
  obtain ⟨hi,hl,hr⟩ := parameter_spec W
  have hv (x : Bits n) : vec x ∈ V ↔ p x := by
    change p (bits (vec x)) ↔ _
    rw [bits_vec]
  refine ⟨_,_,hl,?_,?_⟩
  · intro i j h
    have hh := (hv _).mpr h
    have hw := (hr _).mp ⟨add i j,hl i j⟩
    have he := Submodule.disjoint_def.mp hW.disjoint _ hh hw
    have hx := vec_inj (he.trans vec_zero.symm)
    apply hi
    exact ((unique_shift _ _ _).mp hx |>.trans (ze _)).symm
  · intro x
    obtain ⟨⟨a,b⟩,h⟩ := (V.prodEquivOfIsCompl W hW).surjective (vec x)
    change a.val + b.val = vec x at h
    obtain ⟨i,he⟩ := (hr (bits b.val)).mpr (by rw [vec_bits]; exact b.property)
    refine ⟨i,(hv _).mp ?_⟩
    rw [he,vec_add,vec_bits,← h,add_comm a.val,← add_assoc,cancel_two,zero_add]
    exact a.property

end ExtentGap
