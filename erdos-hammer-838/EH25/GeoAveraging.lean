module

public import EH25.GeoInfo

@[expose] public section
namespace EH25.Geo
open Erdos838.Core

variable {X Y : Type}

theorem prod_append (xs ys : List X) (f : X → Rat) :
    prod (xs++ys) f = prod xs f * prod ys f := by
  induction xs <;> simp only [prod, List.nil_append, List.cons_append] <;> grind

theorem prod_perm {xs ys : List X} (f : X → Rat) (p : xs.Perm ys) :
    prod xs f = prod ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [prod,prod,ih]
  | swap => simp only [prod]; grind
  | trans _ _ ih ij => exact ih.trans ij

theorem prod_map (xs : List X) (g : X → Y) (f : Y → Rat) :
    prod (xs.map g) f = prod xs (fun x => f (g x)) := by
  induction xs <;> simp_all [prod]

theorem prod_flatten (xss : List (List X)) (f : X → Rat) :
    prod xss.flatten f = prod xss (fun xs => prod xs f) := by
  induction xss <;> simp_all [prod, prod_append]

theorem prod_repeat (xs : List X) (n : Nat) (f : X → Rat) :
    prod (List.replicate n xs).flatten f = (prod xs f)^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons,prod_append,ih,Rat.pow_succ,Rat.mul_comm]

variable {A B V T R : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
  [DecidableEq T] [DecidableEq R]

/-- Apply the information budget to all selections. 'single' lists the
loss factors of each single-band test. Each occurs k times in the family,
including multiplicity. For q bands and H selected this is k q = H |family|.
After taking logs and dividing by |family| the left side is H times
the uniform-band loss. -/
theorem selected (xs : List X) (t : X → T) (ts : List T)
    (distinct : ts.Nodup) (covers : ∀ x ∈ xs, t x ∈ ts) (nonempty : 0 < ts.length)
    (family : List (List (Exposure X A B V R)))
    (ordered : ∀ es ∈ family, es.Pairwise (Follows xs))
    (read : ∀ es ∈ family, ∀ e ∈ es, ∀ x ∈ xs, ∀ y ∈ xs, t x = t y → e.register x = e.register y)
    (k : Nat) (single : List Rat)
    (balanced : (family.flatten.map (fun e => e.loss xs)).Perm (List.replicate k single).flatten) :
    (prod single id)^k ≤ prod family.flatten (fun e => e.noise xs) *
      ((ts.length:Rat)^xs.length)^family.length := by
  rw [← prod_repeat, ← prod_perm id balanced,prod_map,prod_flatten,prod_flatten,
    ← prod_const family ((ts.length:Rat)^xs.length), ← prod_mul]
  apply prod_le
  intro es hes
  refine ⟨Rat.le_of_lt (prod_pos _ _ ?_), transcript xs t ts distinct covers nonempty es
    (ordered es hes) (read es hes)⟩
  intro e _
  change 0 < gain xs e.base e.cell e.register
  have := gain_ge xs e.base e.cell e.register
  grind

/-- Restrict to one first-register class. The restricted list need not
itself see every outcome at every history. The old prediction is taken on
the full list and remains row-stochastic there. -/
theorem class_loss (xs ys : List X) (a : X → A) (b : X → B) (r : X → R)
    (sub : ∀ y ∈ ys, y ∈ xs) :
    prod ys (fun y => prob xs a b y (b y)) ≤ like ys (pair a r) b := by
  obtain ⟨bs,u,c⟩ := alphabet xs b
  apply predict ys bs (pair a r) b u (fun y hy => c y (sub y hy)) (prob xs a b)
  · intro y hy j _
    exact prob_nn xs a b y (sub y hy) j
  · intro y hy
    rw [prob_normal xs bs a b u c y (sub y hy)]
    exact Rat.le_refl
  · intro y _ z _ he
    have eq : a y = a z := congrArg Prod.fst he
    unfold prob
    rw [eq]

/-- The finely conditioned prediction does not change when a class is
selected by earlier registers. -/
theorem class_prob (xs : List X) (a : X → A) (b : X → B) (take : X → Bool)
    (fixed : ∀ y ∈ xs, ∀ x ∈ xs, a y = a x → take y = take x)
    (x : X) (hx : x ∈ xs) (keep : take x = true) :
    prob (xs.filter take) a b x = prob xs a b x := by
  have same (l : List X) (hl : ∀ y ∈ l, y ∈ xs) (f : X → Rat)
      (zero : ∀ y ∈ l, a y ≠ a x → f y = 0) : total (l.filter take) f = total l f := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      specialize ih (fun z hz => hl z (by simp [hz])) (fun z hz => zero z (by simp [hz]))
      rw [List.filter_cons,total]
      split
      · rw [total,ih]
      · rename_i h
        have ne : a y ≠ a x := fun e => h ((fixed y (hl y (by simp)) x hx e).trans keep)
        rw [zero y (by simp) ne, Rat.zero_add,ih]
  funext j
  unfold prob freq merge
  congr 1
  · apply same _ (fun _ h => h)
    intro y _ e
    simp [pair,e]
  · apply same _ (fun _ h => h)
    intro y _ e
    simp [e]

theorem class_nonnegative (xs : List X) (a : X → A) (b : X → B) (r : X → R)
    (take : X → Bool) (fixed : ∀ y ∈ xs, ∀ x ∈ xs, r y = r x → take y = take x) :
    prod (xs.filter take) (fun x => prob xs a b x (b x)) ≤
    prod (xs.filter take) (fun x => prob xs (pair a r) b x (b x)) := by
  apply Rat.le_trans (class_loss xs (xs.filter take) a b r
    (fun _ hy => (List.mem_filter.mp hy).1))
  have e : like (xs.filter take) (pair a r) b =
      prod (xs.filter take) (fun x => prob xs (pair a r) b x (b x)) := by
    apply prod_eq
    intro x hx
    obtain ⟨u,v⟩ := List.mem_filter.mp hx
    rw [class_prob xs (pair a r) b take
      (fun y hy z hz eq => fixed y hy z hz (congrArg Prod.snd eq)) x u v]
  rw [e]
  exact Rat.le_refl

end EH25.Geo
