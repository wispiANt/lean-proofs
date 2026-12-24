module

public import EvenHulls.Common
public import EvenHulls.Cuts

@[expose] public section
noncomputable section
namespace EvenHulls.Crossing
open scoped Pointwise

/-- Count crossings of the line through v, signed by sense of rotation.
Points of the line belong to the nonpositive half-plane. -/
def jump (v x y : Point) : ℤ :=
  if (0 < det v x ↔ 0 < det v y) then 0
  else if 0 < det x y then 1 else if 0 < det y x then -1 else 0

theorem flip (x y : Point) : det x y = -det y x := by unfold det; ring

theorem reverse (v x y : Point) : jump v x y = -jump v y x := by
  unfold jump
  simp only [iff_comm (a := 0 < det v x) (b := 0 < det v y)]
  have := flip x y
  split_ifs <;> first | rfl | linarith

variable {s : Set Point} {x y z : Point}

theorem no_wrap (hs : Convex ℝ s) (ho : (0 : Point) ∉ s)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (ha : 0 ≤ det y z) (hb : 0 ≤ det z x) (hc : 0 ≤ det x y)
    (hab : 0 < det y z + det z x) : False := by
  let a := det y z
  let b := det z x
  let c := det x y
  have h : 0 < a + b + c := add_pos_of_pos_of_nonneg hab hc
  have hp := hs hx hy (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (by rw [← add_div, div_self hab.ne'])
  have hq := hs hp hz (div_nonneg hab.le h.le) (div_nonneg hc h.le)
    (by rw [← add_div, div_self h.ne'])
  apply ho
  convert hq using 1
  change (0 : Point) = ((a+b)/(a+b+c)) • ((a/(a+b)) • x + (b/(a+b)) • y) + (c/(a+b+c)) • z
  rw [smul_add, smul_smul, smul_smul, show (a+b)/(a+b+c)*(a/(a+b)) = a/(a+b+c) by
    have : 0 < a+b := hab
    field_simp, show (a+b)/(a+b+c)*(b/(a+b)) = b/(a+b+c) by
    have : 0 < a+b := hab
    field_simp]
  simp only [div_eq_inv_mul, mul_smul, ← smul_add]
  suffices a • x + b • y + c • z = 0 by rw [this, smul_zero]
  ext <;> simp [a,b,c,det] <;> ring

theorem obstruct (hs : Convex ℝ s) (ho : (0 : Point) ∉ s)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) {v : Point}
    (hxy : 0 < det v x ↔ 0 < det v y) (hxz : ¬ (0 < det v x ↔ 0 < det v z))
    (ha : 0 ≤ det y z) (hb : 0 ≤ det z x)
    (hab : 0 < det y z + det z x) : False := by
  apply no_wrap hs ho hx hy hz ha hb _ hab
  have he : det y z * det v x + det z x * det v y + det x y * det v z = 0 := by
    unfold det; ring
  by_contra! hneg
  by_cases hp : 0 < det v x
  · have hq := hxy.mp hp
    have hr : det v z ≤ 0 := le_of_not_gt (fun h => hxz (iff_of_true hp h))
    have hc := mul_nonneg_of_nonpos_of_nonpos hneg.le hr
    rcases ha.eq_or_lt with h|h
    · have := mul_pos (show 0 < det z x by linarith) hq
      rw [← h, zero_mul] at he
      linarith
    · linarith only [he, hc, mul_pos h hp, mul_nonneg hb hq.le]
  · have hq : det v y ≤ 0 := le_of_not_gt (mt hxy.mpr hp)
    have hr : 0 < det v z := by_contra fun h => hxz (iff_of_false hp h)
    linarith only [he, mul_neg_of_neg_of_pos hneg hr,
      mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hp),
      mul_nonpos_of_nonneg_of_nonpos hb hq]


theorem jump_eq (hs : Convex ℝ s) (ho : (0 : Point) ∉ s)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) {v : Point}
    (hxy : 0 < det v x ↔ 0 < det v y) :
    jump v x z = jump v y z := by
  unfold jump
  by_cases hxz : 0 < det v x ↔ 0 < det v z
  · rw [ite_eq_left hxz, ite_eq_left (hxy.symm.trans hxz)]
  have hyz : ¬ (0 < det v y ↔ 0 < det v z) := fun h => hxz (hxy.trans h)
  rw [ite_eq_right hxz, ite_eq_right hyz]
  have h₁ := obstruct hs ho hx hy hz hxy hxz
  have h₂ := obstruct hs ho hy hx hz hxy.symm hyz
  have h₃ := flip z x
  have h₄ := flip z y
  split_ifs <;> first | rfl | exfalso; first | apply h₁ <;> linarith | apply h₂ <;> linarith

theorem triangle (hs : Convex ℝ s) (ho : (0 : Point) ∉ s)
    (v : Point) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    jump v x y + jump v y z = jump v x z := by
  by_cases hxy : 0 < det v x ↔ 0 < det v y
  · rw [jump_eq hs ho hx hy hz hxy, show jump v x y = 0 from ite_eq_left hxy, zero_add]
  by_cases hyz : 0 < det v y ↔ 0 < det v z
  · rw [reverse v x y, jump_eq hs ho hy hz hx hyz, reverse v z x,
        show jump v y z = 0 from ite_eq_left hyz, add_zero, neg_neg]
  have hxz : 0 < det v x ↔ 0 < det v z := by tauto
  rw [jump_eq hs ho hx hz hy hxz, reverse v z y, show jump v x z = 0 from ite_eq_left hxz,
    neg_add_cancel]


open Relation

/-- In the grid of differences along two paths, each elementary rectangle
has zero total jump because the corresponding segments are disjoint. -/
theorem square {a b c d : Point} (v : Point)
    (h : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    jump v (a-c) (b-c) + jump v (b-c) (b-d) =
    jump v (a-c) (a-d) + jump v (a-d) (b-d) := by
  have hc := (convex_segment (𝕜 := ℝ) a b).sub (convex_segment (𝕜 := ℝ) c d)
  have ho : (0 : Point) ∉ segment ℝ a b - segment ℝ c d :=
    fun he => Set.zero_mem_sub_iff.mp he h
  have h₁ := Set.sub_mem_sub (left_mem_segment ℝ a b) (left_mem_segment ℝ c d)
  have h₂ := Set.sub_mem_sub (right_mem_segment ℝ a b) (left_mem_segment ℝ c d)
  have h₃ := Set.sub_mem_sub (right_mem_segment ℝ a b) (right_mem_segment ℝ c d)
  have h₄ := Set.sub_mem_sub (left_mem_segment ℝ a b) (right_mem_segment ℝ c d)
  rw [triangle hc ho v h₁ h₂ h₃, triangle hc ho v h₁ h₄ h₃]

theorem row (hs : Convex ℝ s) (v : Point) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    {p : Point} (hp : p ∉ s) :
    jump v (x-p) (y-p) + jump v (y-p) (z-p) = jump v (x-p) (z-p) := by
  have ho : (0 : Point) ∉ s - {p} := by rw [Set.zero_mem_sub_iff]; simpa using hp
  exact triangle (hs.sub (convex_singleton p)) ho v
    (Set.sub_mem_sub hx (Set.mem_singleton p)) (Set.sub_mem_sub hy (Set.mem_singleton p))
    (Set.sub_mem_sub hz (Set.mem_singleton p))

theorem col (hs : Convex ℝ s) (v : Point) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    {p : Point} (hp : p ∉ s) :
    jump v (p-x) (p-y) + jump v (p-y) (p-z) = jump v (p-x) (p-z) := by
  have ho : (0 : Point) ∉ {p} - s := by rw [Set.zero_mem_sub_iff]; simpa using hp
  exact triangle ((convex_singleton p).sub hs) ho v
    (Set.sub_mem_sub (Set.mem_singleton p) hx) (Set.sub_mem_sub (Set.mem_singleton p) hy)
    (Set.sub_mem_sub (Set.mem_singleton p) hz)

variable {a b c d : Point} {t : Set Point} {r q : Point → Point → Prop}

/-- F y is the accumulated jump along the first path relative to y. -/
theorem potential (v : Point) (hs : Convex ℝ s) (ha : a ∈ s)
    (hc : c ∉ s) (hd : d ∉ s)
    (hr : ∀ i j, r i j → i ∈ s ∧ j ∈ s)
    (hsep : ∀ i j k l, r i j → q k l → Disjoint (segment ℝ i j) (segment ℝ k l))
    (hab : ReflTransGen r a b) :
    ∃ F : Point → ℤ, F c = jump v (a-c) (b-c) ∧ F d = jump v (a-d) (b-d) ∧
    ∀ i j, q i j → F i + jump v (b-i) (b-j) = jump v (a-i) (a-j) + F j := by
  induction hab with
  | refl => exact ⟨fun _ => 0, by simp [jump], by simp [jump], by simp⟩
  | @tail x y _ hxy ih =>
    obtain ⟨F,h₁,h₂,h₃⟩ := ih
    obtain ⟨hx,hy⟩ := hr x y hxy
    refine ⟨fun i => F i + jump v (x-i) (y-i), ?_, ?_, ?_⟩
    · dsimp only
      rw [h₁, row hs v ha hx hy hc]
    · dsimp only
      rw [h₂, row hs v ha hx hy hd]
    · intro i j hij
      rw [add_assoc, square v (hsep x y i j hxy hij), ← add_assoc, h₃ i j hij, add_assoc]

theorem grid (v : Point) (hs : Convex ℝ s) (ht : Convex ℝ t)
    (ha : a ∈ s) (hc : c ∈ t)
    (ha' : a ∉ t) (hb' : b ∉ t) (hc' : c ∉ s) (hd' : d ∉ s)
    (hr : ∀ i j, r i j → i ∈ s ∧ j ∈ s)
    (hq : ∀ i j, q i j → i ∈ t ∧ j ∈ t)
    (hsep : ∀ i j k l, r i j → q k l → Disjoint (segment ℝ i j) (segment ℝ k l))
    (hab : ReflTransGen r a b) (hcd : ReflTransGen q c d) :
    jump v (a-c) (b-c) + jump v (b-c) (b-d) =
    jump v (a-c) (a-d) + jump v (a-d) (b-d) := by
  obtain ⟨F,h₁,h₂,h₃⟩ := potential v hs ha hc' hd' hr hsep hab
  rw [← h₁, ← h₂]
  clear hd' h₂
  induction hcd with
  | refl => simp [jump]
  | @tail x y _ hxy ih =>
    obtain ⟨hx,hy⟩ := hq x y hxy
    rw [← col ht v hc hx hy hb', ← col ht v hc hx hy ha', ← add_assoc,
      ih, add_assoc, h₃ x y hxy, add_assoc]


theorem jump_nonneg (v : Point) (h : 0 < det x y) : 0 ≤ jump v x y := by
  unfold jump
  rw [ite_eq_left h]
  split <;> decide

theorem outer (w : Point) (h₁ : 0 < det w x) (h₂ : 0 < det x y)
    (h₃ : 0 < det y z) (h₄ : 0 < det z w) :
    jump w w x + jump w x y ≠ jump w w z + jump w z y := by
  have h₀ : ¬ (0 < det w w ↔ 0 < det w x) := by
    intro h
    linarith only [h.mpr h₁, flip w w]
  have he : jump w w x = 1 := by unfold jump; rw [ite_eq_right h₀, ite_eq_left h₁]
  intro eq
  rw [reverse w w z, reverse w z y] at eq
  linarith only [he, eq, jump_nonneg w h₂, jump_nonneg w h₃, jump_nonneg w h₄]

/-- Two polygonal paths in convex sets may not have alternating endpoints
in counterclockwise position if the endpoints avoid the other set
and every pair of segments is disjoint. -/
theorem obstruction (hs : Convex ℝ s) (ht : Convex ℝ t)
    (ha : a ∈ s) (hc : c ∈ t)
    (ha' : a ∉ t) (hb' : b ∉ t) (hc' : c ∉ s) (hd' : d ∉ s)
    (hr : ∀ i j, r i j → i ∈ s ∧ j ∈ s)
    (hq : ∀ i j, q i j → i ∈ t ∧ j ∈ t)
    (hsep : ∀ i j k l, r i j → q k l → Disjoint (segment ℝ i j) (segment ℝ k l))
    (hab : ReflTransGen r a b) (hcd : ReflTransGen q c d)
    (hacb : 0 < det (c-a) (b-a)) (hcbd : 0 < det (b-c) (d-c))
    (habd : 0 < det (b-a) (d-a)) (hacd : 0 < det (c-a) (d-a)) : False := by
  refine outer (a-c) ?_ ?_ ?_ ?_ (grid (a-c) hs ht ha hc ha' hb' hc' hd' hr hq hsep hab hcd).symm
  all_goals
    simp only [det, Prod.fst_sub, Prod.snd_sub] at hacb hcbd habd hacd ⊢
    linarith only [hacb, hcbd, habd, hacd]

end EvenHulls.Crossing

namespace EvenHulls
open Relation

/-- A cut with connected sides in a plane straight-line graph gives a
nonalternating labeling of the counterclockwise hull vertices. -/
theorem planar_cut_nonalternating {ι : Type*} {n : ℕ} (p : ι → Point) (v : ℕ → ι)
    (adj : ι → ι → Prop) (f : ι → Prop)
    (hext : ∀ i < n, p (v i) ∉ convexHull ℝ (p '' {j | j ≠ v i}))
    (hccw : ∀ i j k, i < j → j < k → k < n →
      0 < det (p (v j) - p (v i)) (p (v k) - p (v i)))
    (hplane : ∀ a b c d, adj a b → adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)))
    (hconn : ∀ a b, (f a ↔ f b) →
      ReflTransGen (fun x y => adj x y ∧ (f x ↔ f a) ∧ (f y ↔ f a)) a b) :
    Nonalternating n (fun i => f (v i)) := by
  let H (a : ι) := convexHull ℝ (p '' {b | f b ↔ f a})
  let R (a : ι) (u w : Point) := ∃ x y, adj x y ∧ (f x ↔ f a) ∧ (f y ↔ f a) ∧ p x = u ∧ p y = w
  have mem (a x : ι) (hx : f x ↔ f a) : p x ∈ H a :=
    subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  have inside (a : ι) (u w : Point) (h : R a u w) : u ∈ H a ∧ w ∈ H a := by
    obtain ⟨x,y,_,hx,hy,rfl,rfl⟩ := h
    exact ⟨mem a x hx, mem a y hy⟩
  have outside (a : ι) (i : ℕ) (hi : i < n) (h : ¬(f (v i) ↔ f a)) : p (v i) ∉ H a := by
    intro hi'
    apply hext i hi
    refine convexHull_mono ?_ hi'
    apply Set.image_mono
    intro x hx he
    exact h (he ▸ (show f x ↔ f a from hx))
  have path (a b : ι) (h : f a ↔ f b) : ReflTransGen (R a) (p a) (p b) := by
    induction hconn a b h with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      exact (ih hxy.2.1.symm).tail ⟨x,y,hxy.1,hxy.2.1,hxy.2.2,rfl,rfl⟩
  intro i j k l hij hjk hkl hln hne hik hjl
  change ¬(f (v i) ↔ f (v j)) at hne
  refine Crossing.obstruction (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (mem (v i) (v i) Iff.rfl) (mem (v j) (v j) Iff.rfl)
    (outside (v j) i (by omega) hne)
    (outside (v j) k (by omega) (fun h => hne (hik.trans h)))
    (outside (v i) j (by omega) (fun h => hne h.symm))
    (outside (v i) l hln (fun h => hne (hjl.trans h).symm))
    (inside (v i)) (inside (v j)) ?_ (path _ _ hik) (path _ _ hjl)
    (hccw i j k hij hjk (by omega)) (hccw j k l hjk hkl hln)
    (hccw i k l (by omega) hkl hln) (hccw i j l hij (by omega) hln)
  rintro _ _ _ _ ⟨a,b,hab,ha,hb,rfl,rfl⟩ ⟨c,d,hcd,hc,hd,rfl,rfl⟩
  have diff (x y : ι) (hx : f x ↔ f (v i)) (hy : f y ↔ f (v j)) : x ≠ y := by
    rintro rfl
    exact hne (hx.symm.trans hy)
  exact hplane a b c d hab hcd (diff a c ha hc) (diff a d ha hd)
    (diff b c hb hc) (diff b d hb hd)

end EvenHulls

namespace EvenHulls.Crossing

/-- Squared distance to a segment is no smaller than the squared distance
to the nearer endpoint minus one fourth the squared segment length. -/
theorem dist_lower {a b z p : Point} {u L : ℝ} (hz : z ∈ segment ℝ a b)
    (hL : 0 ≤ L) (hab : dot (a-b) (a-b) ≤ L)
    (ha : u ≤ dot (a-p) (a-p)) (hb : u ≤ dot (b-p) (b-p)) :
    u - L/4 ≤ dot (z-p) (z-p) := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hz
  have h : dot (x • a + y • b - p) (x • a + y • b - p) =
      x * dot (a-p) (a-p) + y * dot (b-p) (b-p) - x * y * dot (a-b) (a-b) := by
    rw [show y = 1-x by linarith]
    simp [dot]
    ring
  have hm : x*y ≤ 1/4 := by nlinarith [sq_nonneg (x-y)]
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb hy,
    mul_le_mul_of_nonneg_left hab (mul_nonneg hx hy), mul_le_mul_of_nonneg_right hm hL,
    congrArg (fun t => t*u) hxy]

theorem swap_sq (x y : Point) : dot (x-y) (x-y) = dot (y-x) (y-x) := by
  simp [dot]
  ring

/-- An embedding by shortest-distance edges has no crossings. -/
theorem shortest_plane {ι : Type*} {p : ι → Point} {adj : ι → ι → Prop}
    {L : ℝ} (hL : 0 < L)
    (hmin : ∀ a b, a ≠ b → L ≤ dot (p a - p b) (p a - p b))
    (hedge : ∀ a b, adj a b → dot (p a - p b) (p a - p b) ≤ L)
    (a b c d : ι) (hab : adj a b) (hcd : adj c d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have hc := dist_lower hz hL.le (hedge _ _ hab) (hmin _ _ hac) (hmin _ _ hbc)
  have hd := dist_lower hz hL.le (hedge _ _ hab) (hmin _ _ had) (hmin _ _ hbd)
  rw [swap_sq] at hc hd
  have h := dist_lower hz' hL.le (hedge _ _ hcd) hc hd
  rw [sub_self] at h
  norm_num [dot] at h
  linarith

theorem extreme_of_support {ι : Type*} {p : ι → Point} {i : ι} {v : Point}
    (hv : ∀ j, j ≠ i → dot v (p j) < dot v (p i)) :
    p i ∉ convexHull ℝ (p '' {j | j ≠ i}) := by
  have hlin : IsLinearMap ℝ (dot v) := by
    constructor <;> intros <;> simp [dot] <;> ring
  have hc := convex_halfSpace_lt hlin (dot v (p i))
  have hs : p '' {j | j ≠ i} ⊆ {x | dot v x < dot v (p i)} := by
    rintro _ ⟨j,hj,rfl⟩
    exact hv j hj
  exact fun hi => (lt_irrefl (dot v (p i))) (convexHull_min hs hc hi)


/-- A strict support persists on taking the convex hull. -/
theorem support_hull (v e : Point) :
    Convex ℝ {x | x = e ∨ dot v x < dot v e} := by
  intro x hx y hy a b ha hb hab
  change x = e ∨ dot v x < dot v e at hx
  change y = e ∨ dot v y < dot v e at hy
  change a • x + b • y = e ∨ dot v (a • x + b • y) < dot v e
  rcases ha.eq_or_lt with h | ha'
  · simpa [← h, show b = 1 by linarith] using hy
  rcases hb.eq_or_lt with h | hb'
  · simpa [← h, show a = 1 by linarith] using hx
  rw [show dot v (a • x + b • y) = a * dot v x + b * dot v y by simp [dot]; ring]
  have he : a * dot v e + b * dot v e = dot v e := by rw [← add_mul,hab,one_mul]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact .inl (Convex.combo_self hab _)
  · exact .inr (by linarith only [he, mul_lt_mul_of_pos_left hy hb'])
  · exact .inr (by linarith only [he, mul_lt_mul_of_pos_left hx ha'])
  · exact .inr (by linarith only [he, mul_lt_mul_of_pos_left hx ha', mul_lt_mul_of_pos_left hy hb'])

theorem cycle (a b c : Point) : det (b-a) (c-a) = det (c-b) (a-b) := by
  simp [det]
  ring

/-- A normal to the chord joining the two neighbors of a hull vertex
gives a linear functional uniquely maximized at that vertex. -/
theorem support_ccw {n : ℕ} (x : ℕ → Point) (hn : 3 ≤ n)
    (hccw : ∀ i j k, i < j → j < k → k < n → 0 < det (x j - x i) (x k - x i))
    (i : ℕ) (hi : i < n) : ∃ v, ∀ j < n, j ≠ i → dot v (x j) < dot v (x i) := by
  let a := if i = 0 then n-1 else i-1
  let b := if i+1 < n then i+1 else 0
  have ha : a < n := by unfold a; split <;> omega
  have hb : b < n := by unfold b; split <;> omega
  have cyc (u v w : ℕ) (hu : u < n) (hv : v < n) (hw : w < n)
      (h : u < v ∧ v < w ∨ v < w ∧ w < u ∨ w < u ∧ u < v) :
      0 < det (x v - x u) (x w - x u) := by
    rcases h with h|h|h
    · exact hccw u v w h.1 h.2 hw
    · rw [cycle]
      exact hccw v w u h.1 h.2 hu
    · rw [← cycle (x w) (x u) (x v)]
      exact hccw w u v h.1 h.2 hv
  have hpos := cyc a i b ha hi hb (by unfold a b; split_ifs <;> omega)
  refine ⟨((x b - x a).2, -(x b - x a).1), ?_⟩
  intro j hj hji
  have hj' : 0 ≤ det (x b - x a) (x j - x a) := by
    by_cases hja : j = a
    · simp [hja,det]
    by_cases hjb : j = b
    · simp [hjb,det,mul_comm]
    refine (cyc a b j ha hb hj ?_).le
    unfold a b at *
    split_ifs at * <;> omega
  simp only [dot, det, Prod.fst_sub, Prod.snd_sub] at hj' hpos ⊢
  linarith only [hj',hpos]

theorem extreme_ccw {ι : Type*} {n : ℕ} (p : ι → Point) (v : ℕ → ι)
    (hinj : Function.Injective p) (hn : 3 ≤ n)
    (hccw : ∀ i j k, i < j → j < k → k < n →
      0 < det (p (v j) - p (v i)) (p (v k) - p (v i)))
    (hcover : Set.range p ⊆ convexHull ℝ ((p ∘ v) '' Set.Iio n))
    (i : ℕ) (hi : i < n) : p (v i) ∉ convexHull ℝ (p '' {j | j ≠ v i}) := by
  obtain ⟨w,hw⟩ := support_ccw (p ∘ v) hn hccw i hi
  have hs : (p ∘ v) '' Set.Iio n ⊆ {x | x = p (v i) ∨ dot w x < dot w (p (v i))} := by
    rintro _ ⟨j,hj,rfl⟩
    rcases eq_or_ne j i with h|h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (hw j hj h)
  apply extreme_of_support (v := w)
  intro j hj
  exact Or.resolve_left (convexHull_min hs (support_hull w (p (v i))) (hcover ⟨j,rfl⟩))
    (fun h => hj (hinj h))

end EvenHulls.Crossing

namespace EvenHulls

/-- Connected cuts of an embedded shortest-edge graph in hull order.
The cyclic list only needs to contain the configuration in its convex hull.
For lists of length at most three the conclusion is vacuous. -/
theorem shortest_cut_nonalternating {ι : Type*} {n : ℕ} (p : ι → Point) (v : ℕ → ι)
    (adj : ι → ι → Prop) (f : ι → Prop)
    {L : ℝ} (hL : 0 < L)
    (hmin : ∀ a b, a ≠ b → L ≤ dot (p a - p b) (p a - p b))
    (hedge : ∀ a b, adj a b → dot (p a - p b) (p a - p b) ≤ L)
    (hccw : ∀ i j k, i < j → j < k → k < n →
      0 < det (p (v j) - p (v i)) (p (v k) - p (v i)))
    (hcover : Set.range p ⊆ convexHull ℝ ((p ∘ v) '' Set.Iio n))
    (hconn : ∀ a b, (f a ↔ f b) →
      Relation.ReflTransGen (fun x y => adj x y ∧ (f x ↔ f a) ∧ (f y ↔ f a)) a b) :
    Nonalternating n (fun i => f (v i)) := by
  by_cases hn : 3 < n
  · have hinj : Function.Injective p := by
      intro a b he
      by_contra hab
      have h := hmin a b hab
      rw [he, sub_self] at h
      norm_num [dot] at h
      exact hL.not_ge h
    exact planar_cut_nonalternating p v adj f
      (Crossing.extreme_ccw p v hinj hn.le hccw hcover) hccw
      (Crossing.shortest_plane hL hmin hedge) hconn
  · intro i j k l hij hjk hkl hln
    omega

end EvenHulls
