module

public import Brace.Definitions
public import EF.Shift
public import EF.Bias
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Diagonal shifts. EF shifts complements to the right and preserves
downward closure, so the final upward closure acts as the identity. -/
open Finset EF
namespace Brace
variable {n r k t : ℕ} {A : Family n} {p : ℝ}

def Up (A : Family n) := ∀ X ∈ A, ∀ Y : PointSet n, X ⊆ Y → Y ∈ A
def Leftward (A : Family n) :=
  ∀ X ∈ A, ∀ i j : Fin n, i < j → i ∉ X → j ∈ X → insert i (X.erase j) ∈ A

private theorem mono_mass (hp : 0 < p) (hu : p ≤ 1/2) {B : Family n} (h : A ⊆ B) :
    μ p A ≤ μ p B := by
  have hq : 0 ≤ 1-p := by linarith
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private theorem upward (h : Feasible r A) (hp : 0 < p) (hu : p ≤ 1/2) :
    ∃ B : Family n, Feasible r B ∧ Up B ∧ μ p A ≤ μ p B := by
  classical
  let B : Family n := univ.filter fun Y => ∃ X ∈ A, X ⊆ Y
  have sub : A ⊆ B := fun X hx => mem_filter.mpr ⟨mem_univ _,X,hx,Subset.refl _⟩
  refine ⟨B,⟨?_,?_⟩,?_,mono_mass hp hu sub⟩
  · intro Y hy
    have ex (i) : ∃ X ∈ A, X ⊆ Y i := (mem_filter.mp (hy i)).2
    choose X hx hs using ex
    refine (h.1 X hx).trans (card_le_card ?_)
    intro x hxx
    exact mem_filter.mpr ⟨mem_univ _,fun i => hs i ((mem_filter.mp hxx).2 i)⟩
  · intro i
    obtain ⟨X,hx,hi⟩ := h.2 i
    exact ⟨X,sub hx,hi⟩
  · intro X hx Y hy
    obtain ⟨Z,hz,hs⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,Z,hz,hs.trans hy⟩

private theorem same_singletons (B : Family n) (hs : ∀ x : Fin n, {x} ∈ B)
    {G : Fin r → Family n} (hg : Reachable (fun _ => B) G) :
    (∀ i j, G i = G j) ∧ ∀ i, ∀ x : Fin n, {x} ∈ G i := by
  induction hg with
  | refl => exact ⟨fun _ _ => rfl,fun _ => hs⟩
  | @next H x y _ hxy ih =>
    constructor
    · intro i j
      change shift x y (H i) = shift x y (H j)
      rw [ih.1 i j]
    · intro i z
      apply step_stays (ih.2 i z)
      intro h
      have e := mem_singleton.mp h.1
      apply h.2.2
      simp [move,e,ih.2 i y]

theorem reduction (hr : 0 < r) (hn : 1 ≤ n) (h : Feasible r A)
    (hp : 0 < p) (hu : p ≤ 1/2) :
    ∃ B : Family n, Feasible r B ∧ Up B ∧ Leftward B ∧ μ p A ≤ μ p B := by
  obtain ⟨D,hd,hup,hμ⟩ := upward h hp hu
  have down : Downward (dual D) := by
    intro X hx Y hy
    exact mem_dual.mpr (hup _ (mem_dual.mp hx) _ (fun _ ha => mem_compl.mpr fun hb => mem_compl.mp ha (hy hb)))
  have sing (i : Fin n) : {i} ∈ dual D := by
    obtain ⟨X,hx,hi⟩ := hd.2 i
    apply mem_dual.mpr
    apply hup X hx
    intro j hj
    simp
    exact fun e => hi (e ▸ hj)
  obtain ⟨G,hg,right⟩ := shift_exists (fun _ : Fin r => dual D)
  obtain ⟨eq,single⟩ := same_singletons _ sing hg
  obtain ⟨cover,closed,weight_eq⟩ := hg.invariants
    ((cross_iff hn _).mp hd.1) (fun _ => down) (odds p)
  let z : Fin r := ⟨0,hr⟩
  refine ⟨dual (G z),⟨?_,?_⟩,?_,?_,?_⟩
  · apply (cross_iff hn _).mpr
    have e : (fun _ : Fin r => dual (dual (G z))) = G := by
      funext i
      rw [dual_dual,eq z i]
    rwa [e]
  · intro i
    exact ⟨({i} : PointSet n)ᶜ,mem_dual.mpr (by rw [compl_compl]; exact single z i),by simp⟩
  · intro X hx Y hy
    exact mem_dual.mpr (closed z _ (mem_dual.mp hx) _ (fun _ ha => mem_compl.mpr fun hb => mem_compl.mp ha (hy hb)))
  · intro X hx i j hij hi hj
    have e : (insert i (X.erase j))ᶜ = insert j (Xᶜ.erase i) := by
      ext a
      simp only [mem_compl,mem_insert,mem_erase]
      grind
    apply mem_dual.mpr
    rw [e]
    exact right z _ (mem_dual.mp hx) i (by simpa) j hij (by simpa)
  · apply hμ.trans
    rw [measure_dual hp,measure_dual hp,dual_dual,weight_eq]

private theorem remove_row (ht : 1 ≤ t) (hn : 0 < n)
    (miss : ∀ i : Fin n, ∃ X ∈ A, i ∉ X)
    (h : Cross t (fun _ : Fin (k+1) => A)) :
    Cross (t+1) (fun _ : Fin k => A) := by
  intro X hx
  let C : PointSet n := univ.filter fun a => ∀ j, a ∈ X j
  have step (Y) (hy : Y ∈ A) : t ≤ (C ∩ Y).card := by
    let Z : Fin (k+1) → PointSet n := Fin.cons Y X
    have hz (i) : Z i ∈ A := by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => simpa [Z] using hx i
    apply (h Z hz).trans
    apply card_le_card
    intro a ha
    have hz' := (mem_filter.mp ha).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => by
      simpa [Z] using hz' i.succ⟩, hz' 0⟩
  obtain ⟨Y,hy,_⟩ := miss ⟨0,hn⟩
  obtain ⟨i,hi⟩ := card_pos.mp (ht.trans ((step Y hy).trans (card_le_card inter_subset_left)))
  obtain ⟨W,hw,hwi⟩ := miss i
  have sub : C ∩ W ⊂ C := ⟨inter_subset_left,fun s => hwi (mem_inter.mp (s hi)).2⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (step W hw) (card_lt_card sub))

theorem fewer (hn : 0 < n) (h : Feasible r A) (hk : k ≤ r) :
    Cross (r-k+1) (fun _ : Fin k => A) := by
  induction hk using Nat.decreasingInduction with
  | self => simpa using h.1
  | of_succ k hk ih =>
    rw [show r-k+1 = (r-(k+1)+1)+1 by omega]
    exact remove_row (by omega) hn h.2 ih

theorem pair (hr : 2 ≤ r) (hn : 0 < n) (h : Feasible r A)
    (X) (hx : X ∈ A) (Y) (hy : Y ∈ A) : r - 1 ≤ (X ∩ Y).card := by
  let f : Fin 2 → PointSet n := fun i => if i = 0 then X else Y
  have hf (i) : f i ∈ A := by
    unfold f
    split <;> assumption
  rw [show r - 1 = r-2+1 by omega]
  apply (fewer hn h hr f hf).trans
  apply card_le_card
  intro a ha
  have m := (mem_filter.mp ha).2
  exact mem_inter.mpr ⟨by simpa [f] using m 0,by simpa [f] using m 1⟩

end Brace
