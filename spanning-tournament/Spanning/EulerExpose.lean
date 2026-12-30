module

public import Spanning.EulerCharge

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β : Type} [DecidableEq β] {loc : α → β} {h : β → Nat}
  {E I F : List (α × α)} {V W X : List β} {a b M : Nat}

theorem pairSum_perm {f : List α → Nat} (sf : Symmetric f) (pm : E.Perm I) :
    pairSum E f = pairSum I f := by
  induction pm generalizing f with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,pairSum,ih (sf.cons x),ih (sf.cons y)]
  | swap e e' l =>
    obtain ⟨x,y⟩ := e
    obtain ⟨u,v⟩ := e'
    have swap (i j : α) : (fun s => f (i::j::s)) = fun s => f (j::i::s) :=
      funext fun s => sf _ _ (.swap _ _ _)
    simp only [pairSum]
    rw [swap u x,swap u y,swap v x,swap v y]
    omega
  | trans _ _ ih jh => exact (ih sf).trans (jh sf)

theorem ends_perm (pm : E.Perm I) : (ends E).Perm (ends I) := by
  induction pm with
  | nil => exact .nil
  | cons e _ ih => exact (ih.cons e.2).cons e.1
  | swap e e' l =>
    exact (List.perm_append_comm (l₁ := [e'.1,e'.2]) (l₂ := [e.1,e.2])).append_right (ends l)
  | trans _ _ ih jh => exact ih.trans jh

theorem Symmetric.off {f : List α → Nat} (sf : Symmetric f) :
    Symmetric (fun s => f (Euler.off loc W s)) :=
  fun _ _ pm => sf _ _ (pm.filter _)

theorem scaled {x y z c d p q : Nat}
    (upper : a*x ≤ b*z) (lower : c*z ≤ d*y) (budget : p*(b*d) ≤ q*(a*c))
    (ha : 0 < a) (hc : 0 < c) : p*x ≤ q*y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha hc)
  calc
    _ = p*(a*x)*c := by ac_rfl
    _ ≤ p*(b*z)*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
    _ = p*b*(c*z) := by ac_rfl
    _ ≤ p*b*(d*y) := Nat.mul_le_mul_left _ lower
    _ = p*(b*d)*y := by ac_rfl
    _ ≤ q*(a*c)*y := Nat.mul_le_mul_right _ budget
    _ = _ := by ac_rfl

/-- Pass a bound uniform over exterior pairings to the original balanced
experiment. The pairs internal to X remain unchanged throughout. -/
theorem expose {f : List α → Nat} {p q : Nat}
    (sf : Symmetric f) (pm : F.Perm (E ++ I))
    (split : ∀ i, i ∈ V ↔ i ∈ W ∨ i ∈ X)
    (dis : ∀ i ∈ X, i ∉ W) (inside : ∀ x ∈ ends I, loc x ∈ X)
    (nw : W.Nodup) (nx : X.Nodup)
    (ev : EvenAt loc h V F) (all : ∀ x ∈ ends F, loc x ∈ V)
    (lim : ∀ i ∈ X, h i ≤ M) (ha : 0 < a)
    (budget : p*(b*(4^M)^(X.length-1)) ≤ q*(a*central M^(X.length-1)))
    (upper : ∀ R : List (α × α), (ends R).Perm (off loc W (ends E)) →
      a*pairSum (R ++ I) (charge loc h X f) ≤ b*2^(R ++ I).length) :
    p*pairSum F (charge loc h V (fun s => f (off loc W s))) ≤
      q*pairSum F (charge loc h V (fun _ => 1)) := by
  have ep := ends_perm pm
  rw [ends_append] at ep
  have skip : off loc W (ends I) = ends I := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (dis _ (inside x hx))
  have we : EvenAt loc h W E := by
    intro i hi
    have eq : (ends I).filter (atSite loc i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [atSite]
      intro e
      exact dis _ (inside x hx) (e.symm ▸ hi)
    have m := ev i ((split i).mpr (.inl hi))
    simpa only [(ep.filter _).length_eq,List.filter_append,eq,List.append_nil] using m
  have one : Symmetric (fun _ : List α => 1) := fun _ _ _ => rfl
  rw [pairSum_perm (sf.off.charge) pm,pairSum_perm one.charge pm,
    charge_split split dis inside f,charge_split split dis inside (fun _ => 1)]
  apply impose_compare nw we (sf.charge.remain I) (one.charge.remain I)
  intro R pr
  have perm : (ends (R ++ I)).Perm (off loc W (ends F)) := by
    rw [ends_append]
    apply List.Perm.trans _ (ep.filter _).symm
    unfold off at skip
    rw [List.filter_append,skip]
    exact pr.append_right _
  have xe : EvenAt loc h X (R ++ I) := by
    intro i hi
    rw [(perm.filter _).length_eq,off_away (dis i hi)]
    exact ev _ ((split i).mpr (.inr hi))
  have xl : ∀ x ∈ ends (R ++ I), loc x ∈ X := by
    intro x hx
    obtain ⟨mem,out⟩ := List.mem_filter.mp (perm.mem_iff.mp hx)
    exact ((split _).mp (all x mem)).resolve_left (of_decide_eq_true out)
  rw [← pairSum_append,← pairSum_append,charge_one]
  exact scaled (upper R pr) (balance_lower nx xe lim xl) budget ha (Nat.pow_pos (central_pos _))

end Spanning.Euler
