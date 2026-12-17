module
public import Biclique.Serial
@[expose] public section

namespace Biclique.Menu
open Finset
open scoped Classical

variable {A : Type} [Fintype A] {X Y : Family A}
  {R s u w D r k C L e m f : ℕ}

/-- The extra type-one slots are distributed over the serial copies of
one second word. Each serial index receives at most R slots. -/
theorem corrections (h : Loom X Y R s u w) {y : Finset A} (hy : Y y)
    (he : e ≤ D*R) :
    ∃ b : A × Fin D → ℕ, (∀ v, b v ≤ R) ∧
      ∀ x, substFamily X (whole D) x → x.card = D*R ∧ ∑ v ∈ x, b v = e := by
  obtain ⟨H,_,card⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin D × Fin R))) (show e ≤ _ by simpa using he)
  refine ⟨fun v => if v.1 ∈ y then (fiber H v.2).card else 0, ?_, ?_⟩
  · intro v
    dsimp only
    split
    · exact (fiber H v.2).card_le_univ.trans_eq (Fintype.card_fin R)
    · exact Nat.zero_le _
  rintro x ⟨a,ha,hfull,hempty⟩
  have eq : x = a ×ˢ univ := by
    ext ⟨i,j⟩
    rw [mem_product,← mem_fiber]
    by_cases hi : i ∈ a
    · have hfi : fiber x i = univ := hfull i hi
      simp [hfi,hi]
    · simp [hempty i hi,hi]
  rw [eq,card_product,card_univ,Fintype.card_fin,h.left.size a ha,mul_comm,sum_product]
  obtain ⟨i,⟨hi,hiy⟩,unique⟩ := h.cross a y ha hy
  refine ⟨rfl,?_⟩
  rw [sum_eq_single_of_mem i hi]
  · simp only [ite_eq_left hiy,fiber_card,card]
  · intro j hj hne
    have hjy : j ∉ y := fun h => hne (unique j ⟨hj,h⟩)
    simp [hjy]

/-- Euclidean division first by the rank, then by the number of slots,
and finally by four, realizes every possible color count. -/
theorem arithmetic (hR : 0 < R) (hr : 0 < r) (hC : C = 1000*R)
    (hk : r*C ≤ k) :
    ∃ L f m e : ℕ, k = r*(C*L + f + 4*m) + e ∧ e < r ∧
      250*R ≤ f ∧ f ≤ 250*R+3 ∧ 180*R ≤ m ∧ m ≤ 438*R ∧ C ≤ f+4*m ∧ f+4*m < 2*C := by
  have hC' : 0 < C := by omega
  let a := k/r
  have h : C ≤ a := (Nat.le_div_iff_mul_le hr).mpr ((mul_comm C r).trans_le hk)
  let L := a/C - 1
  have eq : L+1 = a/C := Nat.sub_add_cancel (Nat.div_pos h hC')
  have lo : C*(L+1) ≤ a := by rw [eq]; exact Nat.mul_div_le a C
  have hi : a < C*(L+1)+C := by
    rw [eq]
    have := Nat.mod_add_div a C
    have := Nat.mod_lt a hC'
    omega
  rw [mul_add,mul_one] at lo hi
  let t := a-C*L-250*R
  have ht : a = C*L+250*R+t := by unfold t; omega
  have low : 750*R ≤ t := by omega
  have high : t < 1750*R := by omega
  refine ⟨L,250*R+t%4,t/4,k%r,?_,Nat.mod_lt _ hr,by omega,by omega,by omega,by omega,by omega,by omega⟩
  rw [show C*L+(250*R+t%4)+4*(t/4) = a by omega]
  exact (Nat.div_add_mod k r).symm

/-- Counts for one type. The two inequalities comparing slots with the
population bound the chance of using any one group of this type. -/
structure Balanced {B : Type} (F : Family B) (C r n : ℕ) (c : B → ℕ) : Prop where
  total : ∀ x, F x → ∑ v ∈ x, c v = n
  bounds : ∀ v, C ≤ 8*c v ∧ c v ≤ C
  fraction : ∀ v, n ≤ 2*r*c v ∧ r*c v ≤ 2*n

/-- A three-type menu specification, with group lengths L, L+1 and L+4. -/
structure Quotas {B : Type} (F : Family B) (C r R k : ℕ) where
  L : ℕ
  n₀ : ℕ
  n₁ : ℕ
  n₄ : ℕ
  c₀ : B → ℕ
  c₁ : B → ℕ
  c₄ : B → ℕ
  groups : n₀+n₁+n₄ = C*r
  colors : n₀*L+n₁*(L+1)+n₄*(L+4) = k
  base : C*r*(L+1) ≤ k ∧ k < C*r*(L+2)
  slots : ∀ v, c₀ v+c₁ v+c₄ v = C
  zero : Balanced F C r n₀ c₀
  one : Balanced F C r n₁ c₁
  four : Balanced F C r n₄ c₄
  lengths : ∀ v, k ≤ r*(C*L+c₁ v+4*c₄ v + R) ∧
    r*(C*L+c₁ v+4*c₄ v) ≤ k+r*R

/-- Construct all quotas simultaneously from a correction function.
Only the sizes of the first words and their correction sums are used. -/
theorem assemble {B : Type} {F : Family B}
    (hR : 0 < R) (hC : C = 1000*R)
    (hk : k = r*(C*L+f+4*m)+e) (he : e < r)
    (hf : 250*R ≤ f) (hf' : f ≤ 250*R+3)
    (hm : 180*R ≤ m) (hm' : m ≤ 438*R)
    (base : C ≤ f+4*m) (top : f+4*m < 2*C)
    (b : B → ℕ) (hb : ∀ v, b v ≤ R)
    (sum : ∀ x, F x → x.card = r ∧ ∑ v ∈ x, b v = e) :
    Nonempty (Quotas F C r R k) := by
  let c₁ := fun v => f+b v
  let c₀ := fun v => C-c₁ v-m
  let n₁ := r*f+e
  let n₄ := r*m
  let n₀ := C*r-n₁-n₄
  have h1 (v) : f ≤ c₁ v ∧ c₁ v ≤ f+R := by
    unfold c₁
    have := hb v
    omega
  have h0 (v) : c₀ v+c₁ v+m = C ∧ 300*R ≤ c₀ v := by
    unfold c₀
    have := h1 v
    omega
  have nsum : n₀+n₁+n₄ = C*r := by
    have le := Nat.mul_le_mul_left r (show f+m+1 ≤ C by omega)
    rw [mul_add,mul_add,mul_one,mul_comm r C] at le
    unfold n₀ n₁ n₄
    omega
  have hR' := Nat.le_mul_of_pos_right r hR
  have s1 (x) (hx : F x) : ∑ v ∈ x, c₁ v = n₁ := by
    obtain ⟨ha,hs⟩ := sum x hx
    simp [c₁,sum_add_distrib,hs,ha,n₁]
  refine ⟨L,n₀,n₁,n₄,c₀,c₁,fun _ => m,nsum,?_,?_,fun v => (h0 v).1,
    ⟨?_,?_,?_⟩,⟨s1,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · unfold n₁ n₄ at *
    linarith only [hk,congrArg (· * L) nsum]
  · constructor
    · linarith only [hk,Nat.mul_le_mul_left r base,Nat.zero_le e]
    · linarith only [hk,Nat.mul_le_mul_left r (show f+4*m+1 ≤ 2*C from top),he]
  · intro x hx
    have eq := sum_congr (s₂ := x) rfl (fun v _ => (h0 v).1)
    simp only [sum_add_distrib,s1 x hx,sum_const,smul_eq_mul,(sum x hx).1] at eq
    rw [mul_comm r C] at eq
    unfold n₄ at nsum
    omega
  · intro v
    have := h0 v
    omega
  · intro v
    have h := h0 v
    have h' := h1 v
    have le := Nat.mul_le_mul_left r (show C ≤ 2*c₀ v+f+m by omega)
    have ge := Nat.mul_le_mul_left r (show c₀ v+2*f+2*m+2 ≤ 2*C by omega)
    unfold n₁ n₄ at nsum
    constructor <;> linarith only [nsum,le,ge,he]
  · intro v
    have := h1 v
    omega
  · intro v
    have := h1 v
    have le := Nat.mul_le_mul_left r (show f+1 ≤ 2*c₁ v by omega)
    have ge := Nat.mul_le_mul_left r (show c₁ v ≤ 2*f by omega)
    unfold n₁
    constructor <;> linarith only [le,ge,he,Nat.zero_le e]
  · intro x hx
    simp [(sum x hx).1,n₄]
  · intro v
    omega
  · intro v
    unfold n₄
    constructor <;> nlinarith
  · intro v
    have h := h1 v
    constructor <;> linarith only [hk,he,hR',Nat.mul_le_mul_left r h.1,
      Nat.mul_le_mul_left r h.2,Nat.zero_le e]

theorem quotas (h : Loom X Y R s u w) {y : Finset A} (hy : Y y)
    (hR : 0 < R) (hD : 0 < D) (hC : C = 1000*R) (hk : D*R*C ≤ k) :
    Nonempty (Quotas (substFamily X (whole D)) C (D*R) R k) := by
  obtain ⟨L,f,m,e,eq,he,hf,hf',hm,hm',base,top⟩ := arithmetic hR (Nat.mul_pos hD hR) hC hk
  obtain ⟨b,hb,hs⟩ := corrections h hy he.le
  exact assemble hR hC eq he hf hf' hm hm' base top b hb hs

/-- Board sizes for the opposite partition, including the full remainder
on every board of a fixed first word. -/
theorem row_counts (h : Loom X Y r s u w) {x : Finset A} (hx : X x)
    (hs : 0 < s) (k : ℕ) :
    ∃ b : A → ℕ, (∀ v, k/s ≤ b v ∧ b v < k/s+s) ∧
      ∀ y, Y y → ∑ v ∈ y, b v = k := by
  refine ⟨fun v => k/s + if v ∈ x then k%s else 0, ?_, ?_⟩
  · intro v
    have := Nat.mod_lt k hs
    dsimp only
    split <;> omega
  intro y hy
  obtain ⟨i,⟨hi,hiy⟩,unique⟩ := h.cross x y hx hy
  rw [sum_add_distrib,sum_const,smul_eq_mul,h.right.size y hy,
    sum_eq_single_of_mem i hiy]
  · simpa [hi] using Nat.div_add_mod k s
  · intro j hj hne
    have hjx : j ∉ x := fun h => hne (unique j ⟨h,hj⟩)
    simp [hjx]

namespace Quotas
variable {B : Type} {F : Family B} (Q : Quotas F C r R k)

def width (v : B) := Q.c₀ v*Q.L + Q.c₁ v*(Q.L+1) + Q.c₄ v*(Q.L+4)

theorem width_eq (v : B) : Q.width v = C*Q.L+Q.c₁ v+4*Q.c₄ v := by
  unfold width
  linarith only [congrArg (· * Q.L) (Q.slots v)]

theorem width_bound (v : B) (hk : 6*r*R ≤ k) : 5*k ≤ 6*r*Q.width v := by
  rw [Q.width_eq]
  linarith only [(Q.lengths v).1,hk]

theorem width_sum {x : Finset B} (hx : F x) : ∑ v ∈ x, Q.width v = k := by
  simp only [width,sum_add_distrib,← sum_mul,Q.zero.total x hx,
    Q.one.total x hx,Q.four.total x hx,Q.colors]

abbrev Group := Fin Q.n₀ ⊕ Fin Q.n₁ ⊕ Fin Q.n₄

def length : Q.Group → ℕ
  | .inl _ => Q.L
  | .inr (.inl _) => Q.L+1
  | .inr (.inr _) => Q.L+4

abbrev Color := Σ g : Q.Group, Fin (Q.length g)

theorem group_count : Fintype.card Q.Group = C*r := by
  simp [Group,← add_assoc,Q.groups]

theorem color_count : Fintype.card Q.Color = k := by
  unfold Color
  rw [Fintype.card_sigma]
  have size (g : Q.Group) : Fintype.card (Fin (Q.length g)) = Q.length g :=
    Fintype.card_fin _
  rw [show (∑ g : Q.Group, Fintype.card (Fin (Q.length g))) = ∑ g, Q.length g from
    sum_congr rfl fun g _ => size g]
  simp [Group,Fintype.sum_sum_type,length,← add_assoc,Q.colors]

theorem fiber_size (g : Q.Group) :
    (univ.filter fun c : Q.Color => c.1 = g).card = Q.length g := by
  let f : Fin (Q.length g) → Q.Color := fun i => ⟨g,i⟩
  have hf : Function.Injective f := by intro i j h; simpa [f] using h
  have eq : (univ.filter fun c : Q.Color => c.1 = g) = univ.image f := by
    ext ⟨j,i⟩
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl
      exact ⟨i,rfl⟩
    · rintro ⟨l,h⟩
      exact (congrArg Sigma.fst h).symm
  rw [eq,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem fiber_bound (g : Q.Group) :
    (univ.filter fun c : Q.Color => c.1 = g).card*(C*r) ≤ k+3*(C*r) := by
  rw [Q.fiber_size]
  have le : Q.length g ≤ Q.L+4 := by
    rcases g with i | i | i <;> simp [length]
  linarith only [Nat.mul_le_mul_right (C*r) le, Q.base.1]

end Quotas
end Biclique.Menu
