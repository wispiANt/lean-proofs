module

public import EH26.Half86.GraphMass

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH25.Opt.Log

/-! ### Asymptotic comparison -/
section Seq
variable {f g h k : Seq}

theorem Below.refl' (f : Seq) : Below f f := below fun _ _ => Rat.le_refl

theorem Below.sub (a : Below f g) (b : Below k h) : Below (fun n => f n - h n) (fun n => g n - k n) := by
  obtain ⟨C,u⟩ := a
  obtain ⟨D,v⟩ := b
  refine ⟨C+D,fun n hn => ?_⟩
  specialize u n hn
  specialize v n hn
  grind

theorem below_total {ι : Type} (l : List ι) (f g : ι → Seq) (h : ∀ x ∈ l, Below (f x) (g x)) :
    Below (fun n => total l fun x => f x n) (fun n => total l fun x => g x n) := by
  induction l with
  | nil => exact Below.refl' _
  | cons x xs ih =>
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

theorem same_total {ι : Type} (l : List ι) (f g : ι → Seq) (h : ∀ x ∈ l, Same (f x) (g x)) :
    Same (fun n => total l fun x => f x n) (fun n => total l fun x => g x n) :=
  ⟨below_total l f g fun x hx => (h x hx).1, below_total l g f fun x hx => (h x hx).2⟩

theorem below_norm (h : Below (fun n => f n * norm n) (fun n => g n * norm n)) : Below f g := by
  obtain ⟨C, u⟩ := h
  refine ⟨2*(if 0 ≤ C then C else 0), fun n hn => ?_⟩
  specialize u n hn
  have a := norm_lower n hn
  have z := Rat.natCast_nonneg (a:=n)
  by_cases d : f n - g n ≤ 0
  · have := Rat.mul_nonneg z (show 0 ≤ g n - f n by grind)
    split <;> grind
  · have t := Rat.mul_nonneg z (show 0 ≤ f n - g n by grind)
    have w := Rat.mul_le_mul_of_nonneg_left a t
    rw [show (n:Rat)*(f n*norm n - g n*norm n) = (n:Rat)*(f n - g n)*norm n by grind] at u
    have x := Rat.le_trans w u
    generalize (n:Rat)*(f n - g n) = y at *
    have : y*(1/2)*2 = y := by grind
    split <;> grind

/-- −xy log xy = −x·y log y − y·x log x. -/
theorem atom_product {x y : Rat} (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y) (hv : y ≤ 1) :
    Same (fun n => atom n (x*y)) (fun n => x*atom n y + y*atom n x) := by
  have p := (product_same hx hu hy hv).scale (x*y) (Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hy))
  have e : ∀ n : Nat, 0 < n → (x*y)*(series x n + series y n) = (x*atom n y + y*atom n x)*norm n := by
    intro n hn
    have a := atom_mul n hn x
    have b := atom_mul n hn y
    grind
  constructor
  · apply below_norm
    refine (below fun n hn => ?_).trans (p.1.trans (below fun n hn => ?_))
    · rw [atom_mul n hn]; exact Rat.le_refl
    · rw [e n hn]; exact Rat.le_refl
  · apply below_norm
    refine (below fun n hn => ?_).trans (p.2.trans (below fun n hn => ?_))
    · rw [← e n hn]; exact Rat.le_refl
    · rw [atom_mul n hn]; exact Rat.le_refl

theorem unit_mul {x y : Rat} (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y) (hv : y ≤ 1) : 0 < x*y ∧ x*y ≤ 1 :=
  ⟨Rat.mul_pos hx hy, by have := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt hx); grind⟩

theorem atom_triple {q x y : Rat} (hq : 0 < q) (hw : q ≤ 1) (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y)
    (hv : y ≤ 1) : Same (fun n => atom n (q*(x*y)))
      (fun n => q*(x*atom n y + y*atom n x) + (x*y)*atom n q) :=
  have p := unit_mul hx hu hy hv
  (atom_product hq hw p.1 p.2).trans
    (((atom_product hx hu hy hv).scale q (Rat.le_of_lt hq)).add (Same.refl _))
end Seq

namespace Tr

/-- Entropy of the blocks before stage j, at truncation n. -/
def E (j : Nat) (T : Tr Lf) : Seq := fun n => total (T.blocks j) (atom n)

theorem blocks_mass (j : Nat) : ∀ T : Tr Lf, total (T.blocks j) id = T.mass
  | leaf a => total_single _ _
  | node s t l r => by
    rw [blocks]
    split
    · exact total_single _ _
    · rw [total_append, blocks_mass j l, blocks_mass j r, mass]

theorem mass_pos : ∀ T : Tr Lf, (∀ x ∈ T.leaves, 0 < x.p) → 0 < T.mass
  | leaf a, h => h a (List.mem_singleton.mpr rfl)
  | node _ _ l r, h => by
    have a := mass_pos l fun x hx => h x (by rw [leaves, List.mem_append]; exact .inl hx)
    have b := mass_pos r fun x hx => h x (by rw [leaves, List.mem_append]; exact .inr hx)
    rw [mass]; grind

theorem blocks_pos (j : Nat) : ∀ T : Tr Lf, (∀ x ∈ T.leaves, 0 < x.p) → ∀ b ∈ T.blocks j, 0 < b
  | leaf a, h, b, hb => by
    rw [blocks, List.mem_singleton] at hb; subst hb; exact h a (List.mem_singleton.mpr rfl)
  | node s t l r, h, b, hb => by
    have hl : ∀ x ∈ l.leaves, 0 < x.p := fun x hx => h x (by rw [leaves, List.mem_append]; exact .inl hx)
    have hr : ∀ x ∈ r.leaves, 0 < x.p := fun x hx => h x (by rw [leaves, List.mem_append]; exact .inr hx)
    rw [blocks] at hb
    split at hb
    · rw [List.mem_singleton] at hb; subst hb
      have := mass_pos l hl; have := mass_pos r hr; grind
    · rcases List.mem_append.mp hb with hb|hb
      · exact blocks_pos j l hl b hb
      · exact blocks_pos j r hr b hb

theorem le_total_of_pos (l : List Rat) (h : ∀ b ∈ l, 0 < b) : ∀ b ∈ l, b ≤ total l id := by
  induction l with
  | nil => intro b hb; cases hb
  | cons a l ih =>
    intro b hb
    have r := total_nonneg l id fun x hx => Rat.le_of_lt (h x (by simp [hx]))
    rw [total]
    rcases List.mem_cons.mp hb with rfl|hb
    · show b ≤ b + _; grind
    · have := ih (fun x hx => h x (by simp [hx])) b hb
      have := h a (by simp)
      show b ≤ a + _; grind

theorem Good.block {L a b : Nat} {T : Tr Lf} (g : Good L a b T) (j : Nat) :
    ∀ x ∈ T.blocks j, 0 < x ∧ x ≤ 1 := by
  intro x hx
  refine ⟨blocks_pos j T g.pos x hx, ?_⟩
  have := le_total_of_pos _ (blocks_pos j T g.pos) x hx
  rwa [blocks_mass, g.unit] at this

theorem Good.closed {L a b : Nat} {T : Tr Lf} (g : Good L a b T) {j : Nat} (h : b ≤ j) (n : Nat) :
    E j T n = 0 := by
  rw [E, blocks_all g.wf h, g.unit, total_single, atom_one]

theorem total_right {ι : Type} (l : List ι) (f : ι → Rat) (a : Rat) :
    (total l fun x => f x * a) = total l f * a := by
  rw [Rat.mul_comm, ← total_mul]
  exact total_congr' _ _ _ fun _ _ => Rat.mul_comm _ _

theorem spread (X Y : List Rat) (q e : Rat) (f : Rat → Rat) :
    (total X fun x => total Y fun y => q*(x*f y + y*f x) + (x*y)*e) =
      q*(total X id*total Y f + total Y id*total X f) + total X id*total Y id*e := by
  have a : ∀ x, (total Y fun y => q*(x*f y + y*f x) + (x*y)*e) =
      x*(q*total Y f + total Y id*e) + f x*(q*total Y id) := by
    intro x
    rw [total_add, total_mul, total_add, total_mul, total_right, total_right, total_mul]
    show q*(x*total Y f + total Y id*f x) + x*total Y id*e = _
    grind
  rw [total_congr' _ _ _ fun x _ => a x, total_add, total_right, total_right]
  show total X id*_ + _ = _
  grind

section Comb
variable {s d e a : Nat}

/-- Members of a list of options are good on both sides. -/
theorem fits_mem : ∀ {os : List Opt} {lo : Nat}, Fits s d e a lo os → ∀ o ∈ os,
    0 < o.1 ∧ ∃ x y, Good d x s o.2.1 ∧ Good e y s o.2.2
  | [], _, _, o, ho => by cases ho
  | u :: os, _, ⟨q,x,y,_,_,gA,gB,rest⟩, o, ho => by
    rcases List.mem_cons.mp ho with rfl|ho
    · exact ⟨q,x,y,gA,gB⟩
    · exact fits_mem rest o ho

theorem fits_le {os : List Opt} {lo : Nat} (h : Fits s d e a lo os) (one : (total os fun o => o.1) = 1) :
    ∀ o ∈ os, o.1 ≤ 1 := by
  intro o ho
  have := le_total_of_pos (os.map (·.1)) (fun b hb => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact (fits_mem h u hu).1) o.1 (List.mem_map.mpr ⟨o, ho, rfl⟩)
  rwa [total_map, show (total os fun x => id x.1) = 1 from one] at this

theorem comb_entropy {os : List Opt} {lo : Nat} (ne : os ≠ []) (h : Fits s d e a lo os)
    (one : (total os fun o => o.1) = 1) {j : Nat} (hj : j < s) :
    Same (E j (comb s d os)) (fun n => total os fun o => o.1*(E j o.2.1 n + E j o.2.2 n) + atom n o.1) := by
  have start : E j (comb s d os) = fun n => total os fun o =>
      total (o.2.1.blocks j) fun x => total (o.2.2.blocks j) fun y => atom n (o.1*(x*y)) :=
    funext fun n => comb_blocks hj (atom n) os ne
  rw [start]
  apply same_total os (fun o n => _) (fun o n => _)
  intro o ho
  obtain ⟨q0,x0,y0,gA,gB⟩ := fits_mem h o ho
  have q1 := fits_le h one o ho
  have mid : Same (fun n => total (o.2.1.blocks j) fun x => total (o.2.2.blocks j) fun y => atom n (o.1*(x*y)))
      (fun n => total (o.2.1.blocks j) fun x => total (o.2.2.blocks j) fun y =>
        o.1*(x*atom n y + y*atom n x) + (x*y)*atom n o.1) := by
    apply same_total _ (fun x n => _) (fun x n => _)
    intro x hx
    apply same_total _ (fun y n => _) (fun y n => _)
    intro y hy
    have a := gA.block j x hx
    have b := gB.block j y hy
    exact atom_triple q0 q1 a.1 a.2 b.1 b.2
  have fin : (fun n => total (o.2.1.blocks j) fun x => total (o.2.2.blocks j) fun y =>
        o.1*(x*atom n y + y*atom n x) + (x*y)*atom n o.1) =
      fun n => o.1*(E j o.2.1 n + E j o.2.2 n) + atom n o.1 := by
    funext n
    rw [spread, blocks_mass, blocks_mass, gA.unit, gB.unit]
    unfold E
    grind
  rw [fin] at mid
  exact mid

/-- Entropy of the decisions at stages at most j. -/
def Up (j : Nat) (T : Tr Lf) (v : Rat) : Prop := Below (fun n => E 0 T n - E j T n) (fun _ => v)
def Lo (T : Tr Lf) (v : Rat) : Prop := Below (fun _ => v) (E 0 T)

/-- The options may be listed by any index type. -/
theorem comb_up {ι : Type} {is : List ι} (O : ι → Opt) {lo : Nat} (ne : is ≠ []) (s1 : 1 ≤ s)
    (h : Fits s d e a lo (is.map O)) (one : (total is fun i => (O i).1) = 1) (j : Nat) (v w c : ι → Rat)
    (hv : ∀ i ∈ is, Up j (O i).2.1 (v i)) (hw : ∀ i ∈ is, Up j (O i).2.2 (w i))
    (hc : ∀ i ∈ is, Below (fun n => atom n (O i).1) (fun _ => c i)) :
    Up j (comb s d (is.map O)) (total is fun i => (O i).1*(v i + w i) + if s ≤ j then c i else 0) := by
  have ne' : is.map O ≠ [] := by simpa using ne
  have one' : (total (is.map O) fun o => o.1) = 1 := by rw [total_map]; exact one
  have mem := fun i hi => fits_mem h (O i) (List.mem_map_of_mem hi)
  have e0 := (comb_entropy ne' h one' (show 0 < s by omega)).1
  simp only [total_map] at e0
  unfold Up
  by_cases hj : s ≤ j
  · have z : ∀ n, E j (comb s d (is.map O)) n = 0 := by
      have g := comb_good _ lo ne' s1 h
      intro n
      rw [E, blocks_all g.1 hj, comb_mass _ lo h, one', total_single, atom_one]
    refine Below.trans ?_ (e0.trans (below_total is (fun i n => _) (fun i _ => _) ?_))
    · exact below fun n _ => by rw [z]; grind
    · intro i hi
      obtain ⟨q0,x,y,gA,gB⟩ := mem i hi
      simp only [if_pos hj]
      refine Below.add ?_ (hc i hi)
      refine Below.scale ?_ (Rat.le_of_lt q0)
      refine Below.add ?_ ?_
      · refine Below.trans (below fun n _ => ?_) (hv i hi)
        rw [gA.closed hj]; grind
      · refine Below.trans (below fun n _ => ?_) (hw i hi)
        rw [gB.closed hj]; grind
  · have ej := (comb_entropy ne' h one' (show j < s by omega)).2
    simp only [total_map] at ej
    refine (Below.sub e0 ej).trans ?_
    refine Below.trans (below fun n _ => ?_) (below_total is
      (fun i n => (O i).1*((E 0 (O i).2.1 n - E j (O i).2.1 n) + (E 0 (O i).2.2 n - E j (O i).2.2 n)) + 0)
      (fun i _ => _) ?_)
    · rw [← total_sub]
      exact total_le _ _ _ fun o _ => by grind
    · intro i hi
      simp only [if_neg hj]
      exact Below.add (Below.scale (Below.add (hv i hi) (hw i hi)) (Rat.le_of_lt (mem i hi).1)) (Below.refl' _)

theorem comb_lo {ι : Type} {is : List ι} (O : ι → Opt) {lo : Nat} (ne : is ≠ []) (s1 : 1 ≤ s)
    (h : Fits s d e a lo (is.map O)) (one : (total is fun i => (O i).1) = 1) (v w c : ι → Rat)
    (hv : ∀ i ∈ is, Lo (O i).2.1 (v i)) (hw : ∀ i ∈ is, Lo (O i).2.2 (w i))
    (hc : ∀ i ∈ is, Below (fun _ => c i) (fun n => atom n (O i).1)) :
    Lo (comb s d (is.map O)) (total is fun i => (O i).1*(v i + w i) + c i) := by
  have one' : (total (is.map O) fun o => o.1) = 1 := by rw [total_map]; exact one
  have e0 := (comb_entropy (by simpa using ne) h one' (show 0 < s by omega)).2
  simp only [total_map] at e0
  refine Below.trans ?_ e0
  refine below_total is (fun i _ => _) (fun i n => _) ?_
  intro i hi
  have q0 := (fits_mem h (O i) (List.mem_map_of_mem hi)).1
  exact Below.add (Below.scale (Below.add (hv i hi) (hw i hi)) (Rat.le_of_lt q0)) (hc i hi)
end Comb

theorem leaf_up (j : Nat) (x : Lf) {v : Rat} (hv : 0 ≤ v) : Up j (leaf x) v :=
  below fun n _ => by simp only [E, blocks]; grind

theorem leaf_lo (x : Lf) (h : x.p = 1) : Lo (leaf x) 0 :=
  below fun n _ => by simp only [E, blocks, total_single, h, atom_one]; exact Rat.le_refl

end Tr
end Half
