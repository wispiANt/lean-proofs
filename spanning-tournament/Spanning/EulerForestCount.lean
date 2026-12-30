module

public import Spanning.EulerForest

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β : Type} {loc : α → β} {X : List β} {E : List (α × α)}

/-- Simplicity concerns locations, not the labels of the two ends. -/
structure SimpleInternal (loc : α → β) (X : List β) (E : List (α × α)) : Prop where
  inside : ∀ e ∈ E, loc e.1 ∈ X ∧ loc e.2 ∈ X ∧ loc e.1 ≠ loc e.2
  distinct : E.Pairwise (fun e r => ¬ Joins loc (loc e.1) (loc e.2) r)

namespace SimpleInternal

private theorem leaves (si : SimpleInternal loc X E) (w : β) :
    ∃ L : List β, L.Nodup ∧ w ∉ L ∧ L ⊆ X ∧ L.length = countAt loc (ends E) w ∧
      ∀ v ∈ L, ∃ e ∈ E, Joins loc w v e := by
  induction E with
  | nil => exact ⟨[],by simp [countAt,ends]⟩
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨xx,yy,ne⟩ := si.inside (x,y) (by simp)
    obtain ⟨away,tail⟩ := List.pairwise_cons.mp si.distinct
    obtain ⟨L,nd,out,sub,len,all⟩ := ih ⟨fun e he => si.inside e (List.mem_cons_of_mem _ he),tail⟩
    change loc x ∈ X at xx
    change loc y ∈ X at yy
    change loc x ≠ loc y at ne
    have lift (v) (hv : v ∈ L) : ∃ e ∈ (x,y) :: E, Joins loc w v e := by
      obtain ⟨e,he,p⟩ := all v hv
      exact ⟨e,List.mem_cons_of_mem _ he,p⟩
    by_cases wx : loc x = w
    · have fresh : loc y ∉ L := by
        intro a
        obtain ⟨e,he,join⟩ := all _ a
        exact away e he (wx.symm ▸ join)
      have yw : loc y ≠ w := fun e => ne (wx.trans e.symm)
      refine ⟨loc y :: L,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [Ne.symm yw,out],
        fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ yy) (fun e => sub e),?_,?_⟩
      · simp [len,ends,countAt,wx,yw]
      intro v hv
      rcases List.mem_cons.mp hv with rfl|a
      · exact ⟨(x,y),by simp,.inl ⟨wx,rfl⟩⟩
      exact lift v a
    by_cases wy : loc y = w
    · have fresh : loc x ∉ L := by
        intro a
        obtain ⟨e,he,join⟩ := all _ a
        have rev : Joins loc (loc x) w e := join.symm
        exact away e he (wy.symm ▸ rev)
      refine ⟨loc x :: L,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [Ne.symm wx,out],
        fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ xx) (fun e => sub e),?_,?_⟩
      · simp [len,ends,countAt,wx,wy]
      intro v hv
      rcases List.mem_cons.mp hv with rfl|a
      · exact ⟨(x,y),by simp,.inr ⟨rfl,wy⟩⟩
      exact lift v a
    exact ⟨L,nd,out,sub,by simp [len,ends,countAt,wx,wy],lift⟩

private theorem incidence (si : SimpleInternal loc X E) (nd : X.Nodup) :
    (X.map (countAt loc (ends E))).sum = 2*E.length := by
  have one (L : List β) (nl : L.Nodup) (i : α) (s : List α) :
      (L.map (countAt loc (i :: s))).sum = (L.map (countAt loc s)).sum +
        (if loc i ∈ L then 1 else 0) := by
    induction L with
    | nil => simp
    | cons v L ih =>
      obtain ⟨fresh,nl⟩ := List.nodup_cons.mp nl
      specialize ih nl
      by_cases eq : loc i = v
      · simp [List.map_cons,ih,eq,fresh]
        simp [countAt,eq]
        omega
      simp [List.map_cons,ih,eq]
      simp [countAt,eq]
      omega
  induction E with
  | nil =>
    have zero (L : List β) : (L.map (countAt loc [])).sum = 0 := by
      induction L with
      | nil => rfl
      | cons i L ih => simp [countAt] at ih ⊢; exact ih
    exact zero X
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨xx,yy,_⟩ := si.inside (x,y) (by simp)
    change loc x ∈ X at xx
    change loc y ∈ X at yy
    specialize ih ⟨fun i hi => si.inside i (List.mem_cons_of_mem _ hi),
      (List.pairwise_cons.mp si.distinct).2⟩
    rw [ends,one X nd,one X nd,ite_eq_left xx,ite_eq_left yy,ih,List.length_cons]
    omega

/-- Any integer at most the ceiling of the average degree is paid for
by the star at a suitable location. This also works for the empty graph. -/
theorem average_bound {r : Nat} {f : List α → Nat}
    (si : SimpleInternal loc X E) (nd : X.Nodup)
    (small : ∀ s, f s ≤ 1) (fixed : FixedCounts loc X f)
    (avg : r = 0 ∨ (r-1)*X.length < 2*E.length) :
    pairSum E f * 2^r ≤ 2^E.length := by
  by_cases zero : r = 0
  · subst r
    cases X with
    | nil =>
      cases E with
      | nil => simpa [pairSum] using small []
      | cons e E => exact False.elim (List.not_mem_nil (si.inside e (by simp)).1)
    | cons v X =>
      exact star_count (loc := loc) (w := v) (L := []) (by simp) (by simp) (by simp)
        small (by intro s t hs ht i hi; simp at hi)
  obtain ⟨w,_,deg⟩ : ∃ w ∈ X, r ≤ countAt loc (ends E) w := by
    apply Classical.byContradiction
    intro none
    have sum (L : List β) (sub : L ⊆ X) :
        (L.map (countAt loc (ends E))).sum ≤ (r-1)*L.length := by
      induction L with
      | nil => simp
      | cons w L ih =>
        have low : ¬ r ≤ countAt loc (ends E) w := fun h => none ⟨w,sub (by simp),h⟩
        have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
    have := sum X (fun _ e => e)
    have := incidence si nd
    omega
  obtain ⟨L,nl,out,sub,len,star⟩ := leaves si w
  have c : FixedCounts loc L f := fun s t hs ht v hv => fixed s t hs ht v (sub hv)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show r ≤ L.length by rwa [len]))) (star_count nl out star small c)

/-- At most h unordered pairs are missing in X. -/
theorem forest_bound {h : Nat} {f : List α → Nat}
    (si : SimpleInternal loc X E) (nd : X.Nodup)
    (missing : X.length*(X.length-1) ≤ 2*(E.length+h))
    (small : ∀ s, f s ≤ 1) (fixed : FixedCounts loc X f) :
    pairSum E f * 2^(X.length-1-min h (X.length-1)) ≤ 2^E.length := by
  apply si.average_bound nd small fixed
  by_cases many : X.length-1 ≤ h
  · exact .inl (by omega)
  right
  have le := Nat.mul_le_mul_right h (show 2 ≤ X.length by omega)
  have pos := Nat.mul_le_mul (show 2 ≤ X.length by omega) (show h+1 ≤ X.length-1 by omega)
  rw [Nat.mul_comm _ X.length,Nat.mul_sub,Nat.mul_sub,Nat.min_eq_left (by omega),Nat.mul_one]
  omega

/-- With three vertices any two available edges form a tree, so
one missing pair still saves both bits. -/
theorem triple_bound {h : Nat} {f : List α → Nat}
    (si : SimpleInternal loc X E) (nd : X.Nodup) (three : X.length = 3)
    (missing : 3 ≤ E.length+h)
    (small : ∀ s, f s ≤ 1) (fixed : FixedCounts loc X f) :
    pairSum E f * 2^(min 2 (3-h)) ≤ 2^E.length := by
  apply si.average_bound nd small fixed
  rw [three]
  omega

end SimpleInternal
end Spanning.Euler
