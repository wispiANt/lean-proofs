module

public import AlonThree.FrameRisk

@[expose] public section

/-!
# Terminal frames

Take disjoint copies of an arbitrary frame. Independent copies of its
mixed trial retain the exact joint cover law. A union bound suffices to
make all copies attain their caps simultaneously.
-/

namespace AlonThree.Terminal
open Finset Amplify

variable {X P V : Type} {q s L k : ℕ}

def copies (F : Frame X P V) (q : ℕ) : Frame (Fin q × X) (Fin q × P) V where
  exterior := {
    Adj u v := u.1 = v.1 ∧ F.exterior.Adj u.2 v.2
    symm := by constructor; exact fun _ _ h => ⟨h.1.symm,h.2.symm⟩
    loopless := by constructor; exact fun _ h => h.2.ne rfl }
  contact z p v := z.1 = p.1 ∧ F.contact z.2 p.2 v

theorem proper (F : Frame X P V) (q : ℕ) (c : X → Fin 3) (b : V → Fin 3)
    (h : ∀ ⦃x y⦄, F.exterior.Adj x y → c x ≠ c y)
    (g : ∀ x p v, F.contact x p v → c x ≠ b v) :
    (∀ ⦃x y⦄, (copies F q).exterior.Adj x y → c x.2 ≠ c y.2) ∧
    ∀ x p v, (copies F q).contact x p v → c x.2 ≠ b v :=
  ⟨fun _ _ e => h e.2, fun _ _ _ e => g _ _ _ e.2⟩

variable [Fintype X] [Fintype P]

theorem size (X P V : Type) [Fintype X] [Fintype P] [Fintype V] (q : ℕ) :
    Fintype.card (Fin q × X) = q * Fintype.card X ∧
    Fintype.card (Fin q × P) = q * Fintype.card P ∧
    Fintype.card (Frame.Site (Fin q × X) (Fin q × P) V) =
      q * Fintype.card (Frame.Site X P V) := by
  simp [Frame.Site, Fintype.card_sigma, mul_add, mul_assoc]

variable [DecidableEq X] [DecidableEq P]

def slice (E : Finset (Fin q × X)) (i : Fin q) : Finset X :=
  univ.filter fun x => (i,x) ∈ E

def assemble (A : Fin q → Finset X) : Finset (Fin q × X) :=
  univ.filter fun u => u.2 ∈ A u.1

@[simp] theorem mem_slice (E : Finset (Fin q × X)) (i : Fin q) (x : X) :
    x ∈ slice E i ↔ (i,x) ∈ E := by simp [slice]

@[simp] theorem mem_assemble (A : Fin q → Finset X) (i : Fin q) (x : X) :
    (i,x) ∈ assemble A ↔ x ∈ A i := by simp [assemble]

theorem slices_card (E : Finset (Fin q × X)) :
    ∑ i, (slice E i).card = E.card := by
  rw [card_eq_sum_card_fiberwise (show (E : Set (Fin q × X)).MapsTo Prod.fst
    (univ : Finset (Fin q)) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  apply card_bij (fun x _ => (i,x))
  · exact fun _ hx => mem_filter.mpr ⟨(mem_slice _ _ _).mp hx,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨a,v⟩ h
    obtain ⟨hv,rfl⟩ := mem_filter.mp h
    exact ⟨v,(mem_slice _ _ _).mpr hv,rfl⟩

theorem assemble_card (A : Fin q → Finset X) :
    (assemble A).card = ∑ i, (A i).card := by
  rw [← slices_card]
  exact sum_congr rfl fun i _ => congrArg Finset.card (by ext x; simp)

omit [DecidableEq X] in
theorem balanced (q : ℕ) (c : X → Fin 3)
    (h : ∀ a b, (univ.filter fun x => c x = a).card =
      (univ.filter fun x => c x = b).card) (a b : Fin 3) :
    (univ.filter fun x : Fin q × X => c x.2 = a).card =
    (univ.filter fun x : Fin q × X => c x.2 = b).card := by
  classical
  rw [← slices_card,← slices_card (univ.filter fun x : Fin q × X => c x.2 = b)]
  refine sum_congr rfl fun i _ => ?_
  simpa [slice] using h a b

omit [DecidableEq P] in
theorem cap (F : Frame X P V) (q : ℕ) (h : F.Cap s k) : (copies F q).Cap s (q*k) := by
  intro I U hi hu hc
  have each (i : Fin q) : (slice I i).card + ∑ p, (U (i,p)).card ≤ k := by
    apply h (slice I i) (fun p => U (i,p)) _ (fun p => hu (i,p)) _
    · intro x hx y hy ne adj
      exact hi ((mem_slice _ _ _).mp hx) ((mem_slice _ _ _).mp hy)
        (fun e => ne (congrArg Prod.snd e)) ⟨rfl,adj⟩
    · intro x hx p v hv adj
      exact hc (i,x) ((mem_slice _ _ _).mp hx) _ v hv ⟨rfl,adj⟩
  have total := sum_le_sum (s := univ) (fun i _ => each i)
  simpa [sum_add_distrib,slices_card,Fintype.sum_prod_type] using total

theorem success (F : Frame X P V) (E : Finset (Fin q × X)) (D : Finset (Fin q × P))
    (h : ∀ i : Fin q, F.Success s L k (slice E i) (slice D i)) :
    (copies F q).Success s L (q*k) E D := by
  choose I R A hi he hd count cover using h
  refine ⟨assemble I,assemble R,fun p => A p.1 p.2,?_,disjoint_left.mpr ?_,
    disjoint_left.mpr ?_,?_,?_⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy _ adj
    change i = j ∧ F.exterior.Adj x y at adj
    obtain ⟨rfl,edge⟩ := adj
    exact hi i ((mem_assemble _ _ _).mp hx) ((mem_assemble _ _ _).mp hy) edge.ne edge
  · rintro ⟨i,x⟩ hx hm
    exact disjoint_left.mp (he i) ((mem_assemble _ _ _).mp hx) ((mem_slice _ _ _).mpr hm)
  · rintro ⟨i,p⟩ hp hm
    exact disjoint_left.mp (hd i) ((mem_assemble _ _ _).mp hp) ((mem_slice _ _ _).mpr hm)
  · rw [assemble_card,assemble_card,mul_sum,← sum_add_distrib]
    simp [count]
  · rintro ⟨i,p⟩ hp
    obtain ⟨small,hc⟩ := cover i p ((mem_assemble _ _ _).mp hp)
    refine ⟨small,?_⟩
    rintro ⟨j,x⟩ hx v adj
    change j = i ∧ F.contact x p v at adj
    obtain ⟨rfl,edge⟩ := adj
    exact hc x ((mem_assemble _ _ _).mp hx) v edge

theorem subset_assemble (E : Finset (Fin q × X)) (A : Fin q → Finset X) :
    E ⊆ assemble A ↔ ∀ i, slice E i ⊆ A i := by
  constructor
  · exact fun h i x hx => (mem_assemble _ _ _).mp (h ((mem_slice _ _ _).mp hx))
  · rintro h ⟨i,x⟩ hx
    exact (mem_assemble _ _ _).mpr (h i ((mem_slice _ _ _).mpr hx))

@[simp] theorem slice_assemble (A : Fin q → Finset X) (i : Fin q) :
    slice (assemble A) i = A i := by ext x; simp

variable {p t δ : ℝ}

/-- The same site and slot cover probabilities hold for the product over
all copies, including for requests spanning several copies. -/
noncomputable def product (q : ℕ) (r : MixedTrial X P p t) :
    MixedTrial (Fin q × X) (Fin q × P) p t where
  Ω := Fin q → r.Ω
  w := weight fun _ => r.w
  nonneg := weight_nonneg fun _ => r.nonneg
  total := weight_total fun _ => r.total
  sites w := assemble fun i => r.sites (w i)
  slots w := assemble fun i => r.slots (w i)
  cover := by
    intro E D
    let K := fun i => univ.filter fun a =>
      slice E i ⊆ r.sites a ∧ slice D i ⊆ r.slots a
    have eq : (univ.filter fun w : Fin q → r.Ω =>
        E ⊆ assemble (fun i => r.sites (w i)) ∧ D ⊆ assemble (fun i => r.slots (w i))) =
        rect K := by
      ext w
      simp only [K,mem_rect,mem_filter,mem_univ,true_and,subset_assemble,forall_and]
    rw [eq,rect_mass]
    simp only [K,r.cover,prod_mul_distrib,prod_pow_eq_pow_sum,slices_card]

/-- For the terminal frame it suffices to pay for one failure in any
copy. The recorded exceptional set can overestimate the actual failures. -/
theorem risk (F : Frame X P V) (q : ℕ) (r : MixedTrial X P p t)
    (K : Finset r.Ω) (bound : ∑ i ∈ K, r.w i ≤ δ)
    (ok : ∀ i ∉ K, F.Success s L k (r.sites i) (r.slots i)) :
    let joint := product q r
    ∃ bad : Finset joint.Ω, (∑ w ∈ bad, joint.w w) ≤ q * δ ∧
      ∀ w ∉ bad, (copies F q).Success s L (q*k) (joint.sites w) (joint.slots w) := by
  intro joint
  refine ⟨many 1 (fun _ : Fin q => K),?_,?_⟩
  · have h := many_mass (fun _ : Fin q => r.w) (fun _ => r.nonneg)
      (fun _ => r.total) (fun _ => K) (fun _ => bound) 1
    simpa only [Fintype.card_fin,Nat.choose_one_right,pow_one] using! h
  · intro w hw
    change Fin q → r.Ω at w
    apply success
    intro i
    have hi : w i ∉ K := fun e => hw (mem_many.mpr
      (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩))
    simpa only [joint, product, slice_assemble] using ok (w i) hi


open Stage Rise ShortClauses

/-- Apply the product construction to the actual rise at the terminal
level. No disjointness assumption on the chosen records is needed. -/
theorem rise_risk {v b : ℕ} {c : ℝ} {a : Stage c v}
    (h : Stage.Survives a b p) (q : ℕ)
    (S : Finset (Fin (units v))) (mark : Fin (units v) → Fin (units v) → a.V → Prop)
    (T : Tester (Fin (units v)) (Record (data a.V S mark (omitCount v)))
      Record.active ((units v)^b) a.loss 0)
    (hl : ∀ X : Finset (Fin (units v)), X.card = omitCount v →
      ∃ r : Record (data a.V S mark (omitCount v)), r.kept = univ \ X ∧
        ∀ m ∈ r.kept, ∃ Z : Finset a.V, Z.card ≤ a.L ∧
          ∀ u, r.active u → ∀ z, mark u m z → z ∈ Z) :
    let D := (units v)^b
    let M := omitCount v / 4
    ∃ r : MixedTrial (Fin q × Outer S D a.V) (Fin q × Slot S D) p (slotRate b v),
      ∃ K : Finset r.Ω, (∑ w ∈ K, r.w w) ≤ q * (1 / 2^(v*M)) ∧
        ∀ w ∉ K, (copies (frame a.A T) q).Success a.s a.L
          (q * ((units v - omitCount v) * (D*a.s))) (r.sites w) (r.slots w) := by
  intro D M
  obtain ⟨r,K,hk,good⟩ := h.frame_risk S
  have fit : omitCount v ≤ Fintype.card (Fin (units v)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*v ≤ 16*v)
  have reserve : 3 * M ≤ omitCount v := by unfold M; omega
  have H := risk (frame a.A T) q r K hk fun w hw =>
    frame_success a.A T hl reserve fit _ _ (good w hw)
  rw [Fintype.card_fin] at H
  exact ⟨product q r,H⟩

end AlonThree.Terminal
