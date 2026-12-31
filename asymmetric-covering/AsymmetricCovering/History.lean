module
public import AsymmetricCovering.Coverage
public import AsymmetricCovering.Mean

/-! The process whose population is estimated is the same process for
which the backward query theorem recovers the selected edge. -/
@[expose] public section
namespace AsymmetricCovering.Offers
open Finset
noncomputable section

variable {E V B A : Type} [DecidableEq E] [DecidableEq V] [DecidableEq B]
variable (o : Offers E V B A) (P : Finset E) (S : Finset V) (t : B → A)
private theorem sum_divide {I : Type} (S : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ i ∈ S, f i) / a = ∑ i ∈ S, f i / a := by simp only [div_eq_mul_inv,sum_mul]

def board : Board E V := by
  classical
  exact ⟨o.vertices,P,P.filter (fun e => o.eligible e t),S⟩

omit [DecidableEq B] in
theorem history (es : List E) (valid : ∀ e ∈ es, e ∈ P) :
    (∀ v, v ∈ ((o.board P S t).after es).live ↔ v ∈ S ∧ o.run t es v = none) ∧
    (∀ f, f ∈ ((o.board P S t).after es).active ↔
      f ∈ P ∧ o.eligible f t ∧ ∀ v ∈ o.vertices f, o.run t es v = none) ∧
    ((o.board P S t).after es).tile = o.vertices := by
  classical
  induction es with
  | nil => simp [Board.after,board,run]
  | cons e es ih =>
    obtain ⟨hl,ha,ht⟩ := ih fun f hf => valid f (List.mem_cons_of_mem _ hf)
    let G := (o.board P S t).after es
    have hp : e ∈ P := valid e (by simp)
    have he (v : V) :
        o.run t (e::es) v = none ↔ o.run t es v = none ∧ v ∉ G.removed e := by
      have hact : e ∈ G.active ↔ o.eligible e t ∧ ∀ w ∈ o.vertices e, o.run t es w = none := by
        simpa [hp,G] using ha e
      rw [run,step,Board.removed]
      change (if _ then some e else _) = none ↔ _ ∧ v ∉ (if _ then G.tile e else ∅)
      have ht' : G.tile = o.vertices := ht
      rw [ht']
      by_cases hm : e ∈ G.active
      · obtain ⟨hx,hy⟩ := hact.mp hm
        by_cases hv : v ∈ o.vertices e <;> simp [hv,hm,hx,hy] ; exact hy
      · have hn := mt hact.mpr hm
        simp [hm,hn]
    refine ⟨?_,?_,ht⟩
    · intro v
      rw [he,Board.after,Board.nextBoard]
      dsimp only
      rw [mem_sdiff,hl,and_assoc]
    · intro f
      change f ∈ G.active.filter (fun f => Disjoint (G.tile f) (G.removed e)) ↔ _
      rw [mem_filter,disjoint_left]
      have ht' : G.tile = o.vertices := ht
      have ha' : f ∈ G.active ↔ _ := ha f
      rw [ht',ha']
      constructor
      · rintro ⟨⟨hf,hft,hu⟩,hd⟩
        exact ⟨hf,hft,fun v hv => (he v).mpr ⟨hu v hv,hd hv⟩⟩
      · rintro ⟨hf,hft,hu⟩
        exact ⟨⟨hf,hft,fun v hv => ((he v).mp (hu v hv)).1⟩,
          fun {v} hv => ((he v).mp (hu v hv)).2⟩

omit [DecidableEq E] [DecidableEq B] in
theorem accepted (es : List E) (v : V) (e : E) (he : o.run t es v = some e) :
    e ∈ es ∧ o.eligible e t ∧ v ∈ o.vertices e ∧
      ∀ w ∈ o.vertices e, o.run t es w = some e := by
  classical
  induction es with
  | nil => simp [run] at he
  | cons f es ih =>
    rw [run,step] at he
    split at he
    next h =>
      cases he
      exact ⟨by simp,h.2.1,h.1,fun w hw => by simp [run,step,hw,h.2.1,h.2.2]; exact h.2.2⟩
    next h =>
      obtain ⟨hm,hg,hv,hu⟩ := ih he
      refine ⟨List.mem_cons_of_mem _ hm,hg,hv,?_⟩
      intro w hw
      rw [run,step]
      split
      next hf => have := hf.2.2 w hf.1; rw [hu w hw] at this; contradiction
      next => exact hu w hw

omit [DecidableEq E] [DecidableEq V] [DecidableEq B] in
theorem mean_div (j : ℕ) (f : List E → ℝ) (a : ℝ) :
    Board.mean P j (fun es => f es / a) = Board.mean P j f / a := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Board.mean,Board.mean,← ih]
    congr 1
    funext es
    rw [← sum_divide,div_right_comm]

omit [DecidableEq E] [DecidableEq V] [DecidableEq B] in
theorem mean_sum {I : Type} (S : Finset I) (j : ℕ) (f : List E → I → ℝ) :
    Board.mean P j (fun es => ∑ i ∈ S, f es i) =
      ∑ i ∈ S, Board.mean P j (fun es => f es i) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    simp only [Board.mean]
    rw [← ih (fun es i => (∑ e ∈ P, f (e::es) i) / P.card)]
    congr 1
    funext es
    rw [sum_comm, sum_divide]

omit [DecidableEq E] [DecidableEq V] [DecidableEq B] in
theorem mean_eq_mass (j : ℕ) (f : List E → ℕ) :
    Board.mean P j (fun es => (f es : ℝ)) = (mass P j f : ℝ) / (P.card : ℝ)^j := by
  induction j generalizing f with
  | zero => simp [Board.mean,mass]
  | succ j ih =>
    rw [Board.mean,mass,mean_div, mean_sum]
    simp_rw [ih]
    rw [← sum_divide,← div_mul_eq_div_div,pow_succ,Nat.cast_sum]

end
end AsymmetricCovering.Offers
