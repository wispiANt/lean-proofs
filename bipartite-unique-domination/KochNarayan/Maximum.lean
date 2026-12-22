module

public import KochNarayan.Construction
public import KochNarayan.Upper

@[expose] public section

namespace KN
open Finset
open scoped Classical
noncomputable section

def Realized (n g m : ℤ) (perfect : Bool) :=
  ∃ (V : Type) (_ : Fintype V) (M : Net V),
    (Fintype.card V : ℤ) = n ∧ (M.D.card : ℤ) = g ∧ M.edges = m ∧
    Perfect.Connected M.G ∧ (perfect = true → M.isPerfect)

open Build in
theorem construct {a b r s : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (share : Bool) :
    Realized (3*(a+b)+(r+s)) (a+b)
      (2*(a+b)+(r+s) + if share then F a b r s else H a b r s - a*s) (!share) := by
  let A := Fin a.toNat
  let B := Fin b.toNat
  let E := Fin r.toNat
  let Q := B ⊕ B ⊕ Fin s.toNat
  let i : A := ⟨0,by omega⟩
  let j : B := ⟨0,by omega⟩
  letI : Nonempty B := ⟨j⟩
  let p : Q → B := Sum.elim id (Sum.elim id (fun _ => j))
  have many : ∀ k, ∃ q u, p q = k ∧ p u = k ∧ q ≠ u :=
    fun k => ⟨.inl k,.inr (.inl k),rfl,rfl,by simp⟩
  refine ⟨V A B E Q,inferInstance,net p i share E many,?_,?_,?_,connected p i share many,?_⟩
  · simp [V,A,B,E,Q]; omega
  · change ((D : Finset (V A B E Q)).card : ℤ) = _
    rw [sizeD]; simp [A,B]; omega
  · rw [count]
    have ca : (Fintype.card A : ℤ) = a := by simp [A]; omega
    have ce : (Fintype.card E : ℤ) = r := by simp [E]; omega
    have cq : (Fintype.card Q : ℤ) = 2*b+s := by simp [Q,B]; omega
    rw [ca,ce,cq]
    cases share <;> simp [F,H] <;> ring
  intro e
  exact perfect p i share many (by simpa using e)

variable {n g t a b r s : ℤ}

/-- Sharp unrestricted Koch–Narayan maximum. The upper bound quantifies over
every bipartite graph without isolates with a unique minimum dominating set.
The matching graph can also be required to be connected. -/
theorem unrestricted (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.edges ≤ Net.total n g) ∧
    Realized n g (Net.total n g) false := by
  constructor
  · intro V inst M e h
    rw [← e,← h]; exact M.upper (by omega)
  obtain ⟨a,b,r,s,ha,hb,hs,hr,eg,et,f,_⟩ := attain hg (show 0 ≤ n-3*g by omega)
  have h := construct ha hb (hs.trans hr) hs true
  simp only [Bool.not_true,if_true,eg,et,f] at h
  rwa [show 3*g+(n-3*g)=n by omega,show 2*g+(n-3*g)=n-g by omega] at h

lemma perfect_le (ha : 1 ≤ a) (_hb : 1 ≤ b) (hs : 0 ≤ s) (hr : s ≤ r) :
    H a b r s - s ≤ perf (a+b) (r+s) := by
  let u := min (a-1) s
  have edge : ∀ i j x y : ℤ, 1 ≤ i → 0 ≤ y → i = 1 ∨ y = 0 →
      H i j x y - y ≤ perf (i+j) (x+y) := by
    intro i j x y hi hy e
    rcases e with rfl|rfl
    · have := gain_le (2*(1+j-2-(x+y))) 0 le_rfl
      have := tail_le (x+y-2*(1+j)+3) y hy
      unfold H perf base; linarith
    have := gain_le (2*(i+j-2-(x+0))) (i-1) (by omega)
    have := tail_le (x+0-2*(i+j)+3) 0 le_rfl
    unfold H perf base; linarith
  have e := edge (a-u) (b+u) (r+u) (s-u) (by unfold u; omega)
    (by unfold u; omega) (by unfold u; omega)
  rw [show a-u+(b+u)=a+b by ring,show r+u+(s-u)=r+s by ring] at e
  apply le_trans _ e
  unfold H
  have h := mul_nonneg (show 0 ≤ u by unfold u; omega)
    (show 0 ≤ r-s+u+1 by unfold u; omega)
  linarith

lemma Net.noShared {V : Type} [Fintype V] {M : Net V} (p : M.isPerfect) (c : Bool) :
    M.X c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,_,h⟩ := p.2 x (Net.mu.mp (Net.mx.mp hx).1).1
  have b : (M.I x).card ≤ 1 := card_le_one_iff.mpr fun {u v} hu hv =>
    (h u (Net.mi.mp hu)).trans (h v (Net.mi.mp hv)).symm
  have := (Net.mx.mp hx).2
  omega

lemma perfectUpper {V : Type} [Fintype V] (M : Net V) (hp : M.isPerfect)
    (hg : 2 ≤ (M.D.card : ℤ)) :
    M.edges ≤ M.N + perf M.D.card (Fintype.card V-3*(M.D.card : ℤ)) := by
  obtain ⟨c,hc⟩ : ∃ c, M.r (!c) ≤ M.r c := by
    rcases le_total (M.r true) (M.r false) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have e := M.accounting c
  have h := M.L_min c
  have z : ∀ b, M.K b = 0 := by intro b; simp [Net.K,Net.noShared hp]
  have f : ∀ b, M.alpha b = M.r b := by intro b; simp [Net.r,Net.noShared hp]
  rw [f,f,min_eq_right hc] at h
  rw [z,z] at e
  rw [← M.params c,← M.sizeA c]
  have u := M.r_nn (!c)
  by_cases b : 1 ≤ M.a c ∧ 1 ≤ M.a (!c)
  · linarith [perfect_le b.1 b.2 u hc]
  have empty : ∀ b, M.a b = 0 → M.r b = 0 := by
    intro b hb
    have t : M.A b = ∅ := by unfold Net.a at hb; simpa using hb
    rw [← f]; simp [Net.alpha,t]
  have ne : M.a c = 0 ∨ M.a (!c) = 0 := by unfold Net.a at *; omega
  have H0 : H (M.a c) (M.a (!c)) (M.r c) (M.r (!c)) = 0 := by
    rcases ne with n|n <;> simp [H,n,empty _ n]
  rw [H0] at e
  have sz := M.sizeA c
  have nn := mul_nonneg (show 0 ≤ M.a c+M.a (!c)-1 by omega)
    (show 0 ≤ M.r c+M.r (!c)+1 by omega)
  have := gain_le (2*(M.a c+M.a (!c)-2-(M.r c+M.r (!c)))) 0 le_rfl
  have := tail_le (M.r c+M.r (!c)-2*(M.a c+M.a (!c))+3) 0 le_rfl
  unfold perf base; linarith

lemma perfAttain (hg : 2 ≤ g) (ht : 0 ≤ t) :
    ∃ a b r s : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ 0 ≤ r ∧ 0 ≤ s ∧ a+b=g ∧ r+s=t ∧
      H a b r s - a*s = perf g t := by
  by_cases h : t ≤ 2*g-3
  · let x := (max (2*(g-2-t)) 0+2)/4
    refine ⟨x+1,g-1-x,t,0,by unfold x; omega,by unfold x; omega,ht,by omega,
      by omega,by omega,?_⟩
    rw [perf,tail0 (by omega),← gain_eq]
    unfold x H base; ring
  let y := max (t-2*g+3) 0/2
  refine ⟨1,g-1,t-y,y,by omega,by omega,by unfold y; omega,by unfold y; omega,
    by omega,by omega,?_⟩
  rw [perf,gain0 (by omega),← tail_eq]
  unfold y H base; ring

def perfectTotal (n g : ℤ) := n-g + perf g (n-3*g)

theorem perfectMaximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.isPerfect → M.edges ≤ perfectTotal n g) ∧
    Realized n g (perfectTotal n g) true := by
  constructor
  · intro V inst M e h p
    rw [← e,← h]; exact perfectUpper M p (by omega)
  obtain ⟨a,b,r,s,ha,hb,hr,hs,eg,et,f⟩ := perfAttain hg (show 0 ≤ n-3*g by omega)
  have h := construct ha hb hr hs false
  simp only [Bool.not_false,Bool.false_eq_true,if_false,eg,et,f] at h
  rwa [show 3*g+(n-3*g)=n by omega,show 2*g+(n-3*g)=n-g by omega] at h

lemma threshold (ht : 0 ≤ t) : best g t = perf g t ↔ t = 0 ∨ 2*g-6 ≤ t := by
  have small : ∀ c : ℤ, c ≤ 2 → gain c = 0 := by
    intro c hc
    have e := sq_nonneg (max c 0)
    have p : (max c 0)^2 ≤ 4 := by nlinarith [le_max_right c 0, show max c 0 ≤ 2 by omega]
    unfold gain; omega
  by_cases h : t = 0
  · subst t; simp [best,perf,show 2*(g-2) = 2*g-4 by ring]
  by_cases u : 2*g-6 ≤ t
  · rw [best,perf,small _ (by omega),small _ (by omega)]
    simp [u]
  let x := (max (2*(g-2-t)) 0+2)/4
  have p : gain (2*(g-2-t)) < gain (2*g-4-t) := by
    by_cases e : x = 0
    · have b := gain_le (2*g-4-t) 1 (by decide)
      rw [← gain_eq]
      change x*_ < _
      rw [e]; linarith
    have b := gain_le (2*g-4-t) x (by unfold x; omega)
    have := mul_pos (show 0 < x by unfold x at *; omega) (show 0 < t by omega)
    rw [← gain_eq]
    change x*_ < _
    linarith
  unfold best perf; omega

theorem perfectThreshold (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    Realized n g (Net.total n g) true ↔ n = 3*g ∨ 5*g-6 ≤ n := by
  have e := threshold (g:=g) (show 0 ≤ n-3*g by omega)
  have b : Net.total n g = perfectTotal n g ↔ n = 3*g ∨ 5*g-6 ≤ n := by
    unfold Net.total perfectTotal; omega
  rw [← b]
  constructor
  · rintro ⟨V,inst,M,v,d,m,_,p⟩
    obtain ⟨W,inst',T,w,f,h,_⟩ := (perfectMaximum hg hn).2
    have := (perfectMaximum hg hn).1 M v d (p rfl)
    have := (unrestricted hg hn).1 T w f
    omega
  intro h; rw [h]; exact (perfectMaximum hg hn).2

end
end KN
