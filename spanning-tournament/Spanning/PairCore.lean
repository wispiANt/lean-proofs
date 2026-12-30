module

public import Spanning.Four

@[expose] public section
namespace Spanning
variable {n m k : Nat} {D : Digraph n} {x y : Fin n}

/-- Enumerate the remaining vertices, assigning an arbitrary label to the two removed ones. -/
theorem core_labels (hn : 11 ≤ n) (ne : x ≠ y) :
    ∃ (m : Nat) (f : Fin m → Fin n) (g : Fin n → Fin m),
      m + 2 = n ∧ (∀ i, f i ≠ x ∧ f i ≠ y) ∧ (∀ i, g (f i) = i) ∧
      ∀ a, a ≠ x → a ≠ y → f (g a) = a := by
  let V := ((List.finRange n).erase x).erase y
  have nd := List.nodup_finRange n
  have ny := nd.erase x
  have nv : V.Nodup := ny.erase y
  have mem (a) : a ∈ V ↔ a ≠ x ∧ a ≠ y := by
    simp [V,ny.mem_erase_iff,nd.mem_erase_iff,List.mem_finRange, and_comm]
  have large : V.length + 2 = n := by
    have hy := nd.mem_erase_iff.mpr ⟨Ne.symm ne,List.mem_finRange y⟩
    unfold V
    rw [List.length_erase_of_mem hy,List.length_erase_of_mem (List.mem_finRange x),
      List.length_finRange]
    omega
  let f := V.get
  have avoids (i) : f i ≠ x ∧ f i ≠ y := (mem _).mp (V.get_mem i)
  have chooseLabel (a : Fin n) : ∃ i : Fin V.length, a ≠ x → a ≠ y → f i = a := by
    by_cases ma : a ∈ V
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp ma
      exact ⟨i,fun _ _ => hi⟩
    · exact ⟨⟨0,by omega⟩,fun ax ay => False.elim (ma ((mem a).mpr ⟨ax,ay⟩))⟩
  let g (a) := Classical.choose (chooseLabel a)
  have fg (a) : a ≠ x → a ≠ y → f (g a) = a := Classical.choose_spec (chooseLabel a)
  refine ⟨V.length,f,g,large,avoids,?_,fg⟩
  intro i
  exact Fin.ext (nv.eq_of_getElem_eq (g (f i)).isLt i.isLt
    (fg (f i) (avoids i).1 (avoids i).2))

/-- Removing the pair leaves an induced digraph losing at most two units of connectivity. -/
theorem core_strong (hk : 4 ≤ k) (h : Strong D (2*k+1)) (f : Fin m → Fin n) (g : Fin n → Fin m)
    (large : 2*k+1 ≤ m) (avoids : ∀ i, f i ≠ x ∧ f i ≠ y) (gf : ∀ i, g (f i) = i)
    (fg : ∀ a, a ≠ x → a ≠ y → f (g a) = a) :
    Strong (fun i j => D (f i) (f j)) (2*k-1) := by
  refine strong_iff_cuts.mpr ⟨by omega,?_⟩
  intro r _ len A a b ha hb aa ab
  let s := (List.finRange n).filter fun v => decide (v ∈ x :: y :: r.map f)
  have mem (v) : v ∈ s ↔ v ∈ x :: y :: r.map f := by
    simp [s,List.mem_finRange]
  have ns : s.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have sz : s.length < 2*k+1 := by
    have le := ns.length_le_of_subset (l₂ := x :: y :: r.map f) (fun v => (mem v).mp)
    simp only [List.length_cons,List.length_map] at le
    omega
  have live (i) (hi : i ∉ r) : f i ∉ s := by
    intro e
    have inc := (mem _).mp e
    simp only [List.mem_cons,(avoids i).1,(avoids i).2,false_or] at inc
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp inc
    have ji : j = i := by rw [← gf j,eq,gf]
    exact hi (ji ▸ hj)
  have back (v) (hv : v ∉ s) : g v ∉ r ∧ f (g v) = v := by
    simp only [mem,List.mem_cons,not_or] at hv
    have eq := fg v hv.1 hv.2.1
    exact ⟨fun e => hv.2.2 (List.mem_map.mpr ⟨g v,e,eq⟩),eq⟩
  obtain ⟨u,v,hu,hv,au,av,e⟩ := (strong_iff_cuts.mp h).2 s ns sz (fun i => A (g i))
    (f a) (f b) (live a ha) (live b hb) (by rwa [gf]) (by rwa [gf])
  exact ⟨g u,g v,(back u hu).1,(back v hv).1,au,av,by simp only [(back u hu).2,(back v hv).2]; exact e⟩

/-- Transport the tournament to the surviving vertices, with no arcs
incident to the removed pair. -/
theorem lift_core (f : Fin m → Fin n) (g : Fin n → Fin m)
    (avoids : ∀ i, f i ≠ x ∧ f i ≠ y) (gf : ∀ i, g (f i) = i)
    (fg : ∀ a, a ≠ x → a ≠ y → f (g a) = a)
    {M : Digraph m} (t : Tournament M) (sub : Subgraph M (fun i j => D (f i) (f j)))
    (str : Strong M k) :
    let U : Digraph n := fun a b => f (g a) = a ∧ f (g b) = b ∧ M (g a) (g b)
    Subgraph U D ∧
      (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b → U a b ∨ U b a) ∧
      (∀ a b, U a b → ¬ U b a) ∧
      ∀ r : List (Fin n), r.Nodup → r.length < k → Crosses U (x :: y :: r) := by
  intro U
  refine ⟨?_,?_,fun a b e e' => t.2 _ _ e.2.2 e'.2.2,?_⟩
  · intro a b e
    have edge : D (f (g a)) (f (g b)) := sub _ _ e.2.2
    rwa [e.1,e.2.1] at edge
  · intro a b ax ay bx by' ab
    have ea := fg a ax ay
    have eb := fg b bx by'
    have diff : g a ≠ g b := fun eq => ab (by rw [← ea,eq,eb])
    rcases t.1.2 _ _ diff with e|e
    · exact .inl ⟨ea,eb,e⟩
    · exact .inr ⟨eb,ea,e⟩
  · intro r _ len A a b ha hb aa ab
    let s := (List.finRange m).filter fun i => decide (f i ∈ r)
    have mem (i) : i ∈ s ↔ f i ∈ r := by simp [s,List.mem_finRange]
    have ns : s.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange m)
    have sz : s.length < k := by
      have incl : s ⊆ r.map g := fun i hi => List.mem_map.mpr ⟨f i,(mem i).mp hi,gf i⟩
      have le := ns.length_le_of_subset incl
      rw [List.length_map] at le
      omega
    have live (i) (hi : i ∉ s) : f i ∉ x :: y :: r := by
      simp only [List.mem_cons,(avoids i).1,(avoids i).2,false_or]
      exact fun e => hi ((mem i).mpr e)
    simp only [List.mem_cons,not_or] at ha hb
    have ea := fg a ha.1 ha.2.1
    have eb := fg b hb.1 hb.2.1
    obtain ⟨i,j,hi,hj,ai,aj,e⟩ := (strong_iff_cuts.mp str).2 s ns sz (fun i => A (f i))
      (g a) (g b) (by rw [mem,ea]; exact ha.2.2) (by rw [mem,eb]; exact hb.2.2)
      (by rwa [ea]) (by rwa [eb])
    exact ⟨f i,f j,live i hi,live j hj,ai,aj,by simp [U,gf,e]⟩

/-- Apply the induction hypothesis after removing x,y, then transport
the chosen tournament back. The core has no arcs incident to the removed pair. -/
theorem pair_core (hk : 4 ≤ k) (hn : 2*k+3 ≤ n)
    (ih : ∀ {m : Nat} {H : Digraph m}, m+2 = n → Semicomplete H → Strong H (2*k-1) →
      ∃ M, Tournament M ∧ Subgraph M H ∧ Strong M k) (d : Semicomplete D) (h : Strong D (2*k+1)) (ne : x ≠ y) :
    ∃ U : Digraph n, Subgraph U D ∧
      (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b → U a b ∨ U b a) ∧
      (∀ a b, U a b → ¬ U b a) ∧
      ∀ r : List (Fin n), r.Nodup → r.length < k → Crosses U (x :: y :: r) := by
  obtain ⟨m,f,g,large,avoids,gf,fg⟩ := core_labels (by omega) ne
  let H : Digraph m := fun i j => D (f i) (f j)
  have hd : Semicomplete H := by
    refine ⟨fun i => d.1 _,?_⟩
    intro i j ij
    exact d.2 _ _ (fun eq => ij (by rw [← gf i, eq,gf]))
  obtain ⟨M,t,sub,str⟩ := ih large hd (core_strong hk h f g (by omega) avoids gf fg)
  exact ⟨_,lift_core (D := D) f g avoids gf fg t sub str⟩

end Spanning
