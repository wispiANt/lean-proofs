module

public import EH25.GeoInfo
public import EH25.OptBits

/-!
Turn Geo's exact empirical likelihoods into the same binary series used
by the evaluator. The population may have repetitions. Output alphabets
may contain unused symbols.
-/

@[expose] public section
namespace EH25.Opt.Log
open Erdos838.Core EH25.Geo

variable {X A B : Type} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem prod_range (xs : List X) (g : X → Rat) (h : ∀ x ∈ xs, 0 < g x ∧ g x ≤ 1) :
    0 < prod xs g ∧ prod xs g ≤ 1 := by
  refine ⟨prod_pos _ _ (fun x hx => (h x hx).1),?_⟩
  have e := prod_le xs g (fun _ => 1)
    (fun x hx => ⟨Rat.le_of_lt (h x hx).1, (h x hx).2⟩)
  rwa [prod_const,one_pow] at e

omit [DecidableEq A] [DecidableEq B] in
theorem prod_same (xs : List X) (g : X → Rat) (h : ∀ x ∈ xs, 0 < g x ∧ g x ≤ 1) :
    Same (series (prod xs g)) (fun n => total xs (fun x => series (g x) n)) := by
  induction xs with
  | nil =>
    simp only [prod,total,series_one]
    exact Same.refl _
  | cons x xs ih =>
    have ht := fun y hy => h y (List.mem_cons_of_mem x hy)
    obtain ⟨a,b⟩ := h x (by simp)
    obtain ⟨c,d⟩ := prod_range xs g ht
    exact (product_same a b c d).trans ((Same.refl (series (g x))).add (ih ht))

def law (xs : List X) (a : X → A) (i : A) := freq xs a i / xs.length

def mass (xs : List X) (a : X → A) := prod xs (fun x => law xs a (a x))

def H (xs : List X) (as : List A) (a : X → A) (n : Nat) := entropy as (atom n) (law xs a)

theorem law_range (xs : List X) (a : X → A) (hne : 0 < xs.length) (i : A) :
    0 ≤ law xs a i ∧ law xs a i ≤ 1 := by
  have hp := Rat.natCast_pos.mpr hne
  refine ⟨div_nn (freq_nn _ _ _) hp,?_⟩
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [law,Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.one_mul]
  apply Rat.le_trans (b:=total xs (fun _ => 1))
  · apply total_le
    intro x _
    split <;> grind
  · rw [total_const,Rat.mul_one]
    exact Rat.le_refl

theorem law_observed (xs : List X) (a : X → A) (hne : 0 < xs.length) :
    ∀ x ∈ xs, 0 < law xs a (a x) ∧ law xs a (a x) ≤ 1 :=
  fun x hx => ⟨div_p (freq_p xs a x hx) (Rat.natCast_pos.mpr hne),(law_range xs a hne _).2⟩

theorem mass_range (xs : List X) (a : X → A) (hne : 0 < xs.length) :
    0 < mass xs a ∧ mass xs a ≤ 1 :=
  prod_range xs _ (law_observed xs a hne)

theorem mass_chain (xs : List X) (a : X → A) (b : X → B) :
    like xs a b * mass xs a = mass xs (pair a b) := by
  unfold like mass
  rw [← prod_mul]
  apply prod_eq
  intro x hx
  unfold law
  rw [Rat.div_def (freq xs a _),← Rat.mul_assoc]
  have e : prob xs a b x (b x) * freq xs a (a x) = freq xs (pair a b) (pair a b x) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (freq_p xs a x hx))
  rw [e]
  rfl

omit [DecidableEq B] in
theorem group (xs : List X) (as : List A) (a : X → A) (u : as.Nodup)
    (c : ∀ x ∈ xs, a x ∈ as) (g : A → Rat) :
    total xs (fun x => g (a x)) = total as (fun i => freq xs a i * g i) := by
  rw [← merge_total xs as a _ u c]
  apply total_eq
  intro i _
  unfold freq merge
  rw [← total_right]
  apply total_eq
  intro x _
  split
  · subst i; rw [Rat.one_mul]
  · rw [Rat.zero_mul]

theorem reads_mass (xs : List X) (as : List A) (a : X → A) (hne : 0 < xs.length)
    (u : as.Nodup) (c : ∀ x ∈ xs, a x ∈ as) :
    Reads (mass xs a) 1 (fun n => (xs.length : Rat)*H xs as a n) := by
  obtain ⟨h1,h2⟩ := mass_range xs a hne
  refine ⟨h1,h2,by decide,?_⟩
  simp only [Rat.one_mul]
  apply (prod_same xs _ (law_observed xs a hne)).trans
  have e : ∀ n, 0 < n → total xs (fun x => series (law xs a (a x)) n) =
      (xs.length : Rat)*H xs as a n*norm n := by
    intro n hn
    rw [group xs as a u c (fun i => series (law xs a i) n),Rat.mul_assoc]
    unfold H entropy
    rw [← total_right,← total_mul]
    apply total_eq
    intro i _
    rw [atom_mul n hn,← Rat.mul_assoc]
    have t : (xs.length:Rat)*law xs a i = freq xs a i := by
      rw [Rat.mul_comm]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hne))
    rw [t]
  exact ⟨below (fun n hn => by rw [e n hn]; exact Rat.le_refl),
    below (fun n hn => by rw [e n hn]; exact Rat.le_refl)⟩

private theorem reads_sub {x y z : Rat} {f g : Seq} (hx : 0 < x) (hu : x ≤ 1)
    (hy : Reads y 1 f) (hz : Reads z 1 g) (e : x*y = z) :
    Reads x 1 (fun n => g n - f n) := by
  have i := product_same hx hu hy.lo hy.hi
  rw [e] at i
  have j := hy.relation
  have k := hz.relation
  simp only [Rat.one_mul] at j k
  have p := i.2.trans k.1
  have q := k.2.trans i.1
  refine ⟨hx,hu,by decide,?_,?_⟩
  · obtain ⟨C,u⟩ := p
    obtain ⟨D,v⟩ := j.2
    refine ⟨C+D,fun n hn => ?_⟩
    specialize u n hn
    specialize v n hn
    grind
  · obtain ⟨C,u⟩ := q
    obtain ⟨D,v⟩ := j.1
    refine ⟨C+D,fun n hn => ?_⟩
    specialize u n hn
    specialize v n hn
    grind

theorem reads_refinement (xs : List X) (as : List A) (bs : List B) (a : X → A) (b : X → B)
    (hne : 0 < xs.length) (u : as.Nodup) (v : bs.Nodup)
    (c : ∀ x ∈ xs, a x ∈ as) (d : ∀ x ∈ xs, b x ∈ bs)
    (r : ∀ x ∈ xs, ∀ y ∈ xs, b x = b y → a x = a y) :
    Reads (like xs a b) 1 (fun n => (xs.length:Rat)*H xs bs b n - xs.length*H xs as a n) := by
  apply reads_sub (like_p xs a b) (like_le xs a b)
    (reads_mass xs as a hne u c) (reads_mass xs bs b hne v d)
  rw [mass_chain]
  apply prod_eq
  intro x hx
  unfold law
  apply congrArg (· / (xs.length:Rat))
  apply total_eq
  intro y hy
  simp only [pair,Prod.mk.injEq]
  have := r y hy x hx
  split <;> split <;> grind

def censusError (N b n : Nat) := (N:Rat)*((b:Rat)*radius n)

theorem H_cauchy (xs : List X) (as : List A) (a : X → A) (hne : 0 < xs.length)
    {n m : Nat} (hn : 0 < n) (hm : n ≤ m) :
    let v := fun j => (xs.length : Rat)*H xs as a j
    let e := censusError xs.length as.length n
    v m ≤ v n + e ∧ v n ≤ v m + e := by
  have t := fun i => atom_cauchy hn hm _ (law_range xs a hne i).1 (law_range xs a hne i).2
  have z := Rat.natCast_nonneg (a:=xs.length)
  have e : ∀ i j, (∀ x, atom i (law xs a x) ≤ atom j (law xs a x) + radius n) →
      (xs.length:Rat)*H xs as a i ≤ xs.length*H xs as a j + censusError xs.length as.length n := by
    intro i j h
    have l := total_le as (fun x => atom i (law xs a x))
      (fun x => atom j (law xs a x)+radius n) (fun x _ => h x)
    rw [total_add,total_const] at l
    have b := Rat.mul_le_mul_of_nonneg_left l z
    rw [Rat.mul_add] at b
    exact b
  exact ⟨e m n (fun x => (t x).1),e n m (fun x => (t x).2)⟩

/-- Direct bridge from a rational likelihood comparison to the two
normalized entropy evaluations. Works for any prior and refinement. -/
theorem conditional_test (xs : List X) (as : List A) (bs : List B) (a : X → A) (b : X → B)
    (hne : 0 < xs.length) (u : as.Nodup) (v : bs.Nodup)
    (c : ∀ x ∈ xs, a x ∈ as) (d : ∀ x ∈ xs, b x ∈ bs)
    (r : ∀ x ∈ xs, ∀ y ∈ xs, b x = b y → a x = a y)
    (p q n : Nat) (hn : 0 < n) :
    let T := (xs.length:Rat)*(H xs bs b n-H xs as a n)
    let e := censusError xs.length as.length n + censusError xs.length bs.length n
    ((like xs a b)^p ≤ (1/2 : Rat)^q → (q:Rat) ≤ p*(T+e)) ∧
    ((1/2 : Rat)^q ≤ (like xs a b)^p → (p:Rat)*(T-e) ≤ q) := by
  intro T e
  have h := (reads_refinement xs as bs a b hne u v c d r).test p q n (T-e) (T+e) (by
    intro m hm
    have i := H_cauchy xs as a hne hn hm
    have j := H_cauchy xs bs b hne hn hm
    unfold T e
    grind)
  simpa only [Rat.mul_one] using h

theorem law_merge (xs : List X) (as : List A) (a : X → A) (g : A → B)
    (u : as.Nodup) (c : ∀ x ∈ xs, a x ∈ as) :
    merge as g (law xs a) = law xs (g ∘ a) := by
  funext j
  unfold law freq merge
  rw [Rat.div_def _ (xs.length:Rat), ← total_right]
  have e : (fun x => (if g (a x) = j then (1:Rat) else 0) * (xs.length:Rat)⁻¹) =
      (fun x => (fun i => if g i = j then (xs.length:Rat)⁻¹ else 0) (a x)) := by
    funext x
    by_cases h : g (a x) = j <;> simp [h]
  simp only [Function.comp_apply]
  rw [e,group xs as a u c (fun i => if g i = j then (xs.length:Rat)⁻¹ else 0)]
  apply total_eq
  intro i _
  unfold freq merge
  split
  · rfl
  · rw [Rat.mul_zero]

end EH25.Opt.Log
