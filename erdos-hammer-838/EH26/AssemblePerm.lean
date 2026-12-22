module

public import EH26.AssembleOrder
public import EH26.RenderOrders

/-! Repeated code lists and finite strict slope orders describe exactly
the same arrangements. The rank outside the live repetitions is free. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes
variable {u : Family} {n c : Nat} {A : Nat → EH25.Opt.Code}

def slots (u : Family) (n : Nat) : List (Event (Slot u)) :=
  EH25.SweepCodes.product (List.range n) (List.finRange u.types.length)

theorem slots_mem (x : Event (Slot u)) : x ∈ slots u n ↔ x.1 < n := by
  constructor
  · intro m
    obtain ⟨i,b,t⟩ := List.mem_flatMap.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
    exact List.mem_range.mp b
  · intro p
    refine prod_mem (List.mem_range.mpr p) (List.mem_iff_getElem.mpr ⟨x.2.val,?_,?_⟩)
    · simp
    · rw [List.getElem_finRange]
      rfl

private theorem product_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (EH25.SweepCodes.product xs ys).Nodup := by
  unfold EH25.SweepCodes.product
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,ih nd,?_⟩
    · exact List.Pairwise.imp (fun ne e => ne (congrArg Prod.snd e)) hy
    · intro a ha b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,m,q⟩ := List.mem_flatMap.mp hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp q
      intro e
      have eq : x = z := congrArg Prod.fst e
      exact fresh (eq.symm ▸ m)

theorem slots_nodup (u : Family) (n : Nat) : (slots u n).Nodup := by
  refine product_nodup List.nodup_range (List.pairwise_iff_getElem.mpr ?_)
  intro i j hi hj lt e
  rw [List.getElem_finRange,List.getElem_finRange] at e
  exact Nat.ne_of_lt lt (congrArg Fin.val e)

def slotCode (u : Family) (x : Event (Slot u)) := u.types.get x.2

theorem slots_map (u : Family) (n : Nat) :
    (slots u n).map (slotCode u) = (List.replicate n u.types).flatten := by
  have row (i : Nat) :
      ((List.finRange u.types.length).map (Prod.mk i)).map (slotCode u) = u.types := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      rw [List.getElem_map,List.getElem_map,List.getElem_finRange]
      rfl
  rw [slots,EH25.SweepCodes.product,List.map_flatMap]
  simp only [row,List.flatMap_def,List.map_const',List.length_range]

/-- Lift a permutation through an arbitrary label map. Erase a single
occurrence at a time, as in Render.orders_iff. -/
private theorem lift_perm {α β : Type} [DecidableEq α] (f : α → β)
    {xs : List α} {ys : List β} (h : ys.Perm (xs.map f)) :
    ∃ zs : List α, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have e : xs = [] := by simpa using h.length_eq.symm
    exact ⟨xs,.rfl,by rw [e]; rfl⟩
  | cons y ys ih =>
    obtain ⟨i,m,e⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    have p := h.trans ((List.perm_cons_erase m).map f)
    rw [List.map_cons,e] at p
    obtain ⟨l,w,v⟩ := ih p.cons_inv
    exact ⟨i::l,(w.cons i).trans (List.perm_cons_erase m).symm,by rw [List.map_cons,e,v]⟩

private theorem index_unique {α : Type} {xs : List α} (nd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (e : xs[i] = xs[j]) : i = j := by
  have t := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (t i j hi hj lt e)
  · exact eq
  · exact False.elim (t j i hj hi gt e.symm)

private theorem rank_list {xs : List (Event (Slot u))} (p : xs.Perm (slots u n))
    (e : xs.map (slotCode u) = (List.range c).map A) :
    ∃ d : Ranking u n c A, ∀ x, x.1 < n → ∃ h : d.rank x < xs.length, xs[d.rank x] = x := by
  have nd := p.symm.nodup (slots_nodup u n)
  have len : xs.length = c := by simpa using congrArg List.length e
  have ex (x : Event (Slot u)) : ∃ r : Nat, x.1 < n → ∃ h : r < xs.length, xs[r] = x := by
    by_cases hx : x.1 < n
    · obtain ⟨r,hr,w⟩ := List.mem_iff_getElem.mp (p.symm.subset ((slots_mem _).mpr hx))
      exact ⟨r,fun _ => ⟨hr,w⟩⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  let r := fun x => (ex x).choose
  have good (x) (hx : x.1 < n) : ∃ h : r x < xs.length, xs[r x] = x := (ex x).choose_spec hx
  refine ⟨⟨r,?_,?_,?_,?_⟩,good⟩
  · intro x hx
    rw [← len]
    exact (good x hx).choose
  · intro x y hx hy eq
    obtain ⟨hi,ei⟩ := good x hx
    obtain ⟨hj,ej⟩ := good y hy
    exact ei.symm.trans ((congrArg xs.get (Fin.ext eq : (⟨r x,hi⟩ : Fin xs.length) = ⟨r y,hj⟩)).trans ej)
  · intro i hi
    have bound : i < xs.length := len.symm ▸ hi
    have mem := (slots_mem _).mp (p.subset (List.getElem_mem bound))
    obtain ⟨h,t⟩ := good _ mem
    exact ⟨_,mem,index_unique nd h bound t⟩
  · intro x hx
    obtain ⟨h,t⟩ := good x hx
    have eq := congrArg (fun l => l[r x]?) e
    simp only [List.getElem?_eq_getElem (show r x < (xs.map (slotCode u)).length by simpa using h),
      List.getElem?_eq_getElem (show r x < ((List.range c).map A).length by simp; omega),
      Option.some.injEq] at eq
    rw [List.getElem_map,List.getElem_map,List.getElem_range,t] at eq
    exact eq.symm

theorem ranking_of_perm (p : ((List.range c).map A).Perm (List.replicate n u.types).flatten) :
    Nonempty (Ranking u n c A) := by
  rw [← slots_map] at p
  obtain ⟨xs,q,e⟩ := lift_perm _ p
  obtain ⟨d,_⟩ := rank_list q e
  exact ⟨d⟩

theorem perm_of_order {sl : Event (Slot u) → Event (Slot u) → Bool} (h : Linear sl n) :
    ∃ c A, ((List.range c).map A).Perm (List.replicate n u.types).flatten ∧
      ∃ d : Ranking u n c A, ∀ x y, x.1 < n → y.1 < n →
        (rawRel sl x y ↔ d.rank x < d.rank y) := by
  obtain ⟨xs,p,t⟩ := sort_events h _ (slots_nodup u n) (fun x m => (slots_mem x).mp m)
  let ys := xs.map (slotCode u)
  have e := Render.read_order ys
  obtain ⟨d,g⟩ := rank_list p e.symm
  refine ⟨ys.length,Render.readCode ys,?_,d,?_⟩
  · rw [e,← slots_map]
    exact p.map _
  · intro x y hx hy
    obtain ⟨hi,ei⟩ := g x hx
    obtain ⟨hj,ej⟩ := g y hy
    have ord := List.pairwise_iff_getElem.mp t
    constructor
    · intro lt
      rcases Nat.lt_trichotomy (d.rank x) (d.rank y) with a|a|a
      · exact a
      · exact False.elim (h.irrefl x hx (by rwa [← d.inj x y hx hy a] at lt))
      · have gt := ord _ _ hj hi a
        rw [ei,ej] at gt
        exact False.elim (h.irrefl x hx (h.trans _ _ _ hx hy hx lt gt))
    · intro a
      have lt := ord _ _ hi hj a
      rwa [ei,ej] at lt

end EH26.Geo.Words.Game.Translate
