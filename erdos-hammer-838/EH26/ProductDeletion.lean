module

public import EH26.ProductStrategy

/-! Restrict a strategy by fixing letter zero throughout all omitted
copies. The increasing injection preserves the slope order. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt

structure Keep (c d : Nat) (A B : Nat → Code) where
  to : Nat → Nat
  bound : ∀ r < d, to r < c
  inc : ∀ r s, r < s → s < d → to r < to s
  code : ∀ r < d, A (to r) = B r

variable {c d : Nat} {A B : Nat → Code}
namespace Keep
variable (e : Keep c d A B)

noncomputable def lift (w : Word) (j : Nat) : Letter := by
  classical
  exact if h : ∃ r, r < d ∧ e.to r = j then w h.choose else none

theorem agrees (w : Word) (r : Nat) (hr : r < d) : e.lift w (e.to r) = w r := by
  have h : ∃ s, s < d ∧ e.to s = e.to r := ⟨r,hr,rfl⟩
  unfold lift
  rw [dif_pos h]
  obtain ⟨u,v⟩ := h.choose_spec
  have q : h.choose = r := by
    rcases Nat.lt_trichotomy h.choose r with l|l|l
    · have := e.inc _ _ l hr
      omega
    · exact l
    · have := e.inc _ _ l u
      omega
  rw [q]

theorem reads (w : Word) (r : Nat) (hr : r < d) : key (e.lift w) (e.to r) = key w r :=
  congrArg Code.rank (e.agrees w r hr)

theorem spells {w : Word} (h : Spells d B w) : Spells c A (e.lift w) := by
  intro j _
  by_cases p : ∃ r, r < d ∧ e.to r = j
  · obtain ⟨r,hr,rfl⟩ := p
    rw [e.reads _ _ hr,e.code _ hr]
    exact h r hr
  · rw [key,lift,dif_neg p]
    exact Nat.zero_le _

def restrictTime (T : Time) : Time := fun r => T (e.to r)

theorem past {w v : Word} {t : Nat} {T : Time}
    (h : Past d (e.restrictTime T) w v t) :
    Past c T (e.lift w) (e.lift v) t := by
  intro j _ ne
  by_cases p : ∃ r, r < d ∧ e.to r = j
  · obtain ⟨r,hr,rfl⟩ := p
    rw [e.reads _ _ hr,e.reads _ _ hr] at ne ⊢
    exact h r hr ne
  · simp only [key,lift,dif_neg p] at ne; exact False.elim (ne rfl)

noncomputable def restrict (g : Strategy c A) : Strategy d B where
  time := e.restrictTime g.time
  move w r := g.move (e.lift w) (e.to r)
  point w := g.point (e.lift w)
  bands w r := g.bands (e.lift w) (e.to r)
  symm r := g.symm (e.to r)
  stages r hr s hs x y z t xy hy zt ht p := by
    have a := g.stages _ (e.bound r hr) _ (e.bound s hs) x y z t xy
      (by rw [e.code _ hr]; exact hy) zt (by rw [e.code _ hs]; exact ht) p
    rwa [e.code _ hr,e.code _ hs] at a
  shared w v hw hv t h r hr := g.shared _ _ (e.spells hw) (e.spells hv) _ (e.past h) _ (e.bound r hr)
  own w hw r hr x hx ne := by
    have a := g.own _ (e.spells hw) _ (e.bound r hr) x
      (by rw [e.code _ hr]; exact hx) (by rw [e.reads _ _ hr]; exact ne)
    rw [e.reads _ _ hr] at a
    exact a
  horizontal w hw r hr x y xy hy h := g.horizontal _ (e.spells hw) _ (e.bound r hr) x y xy
    (by rw [e.code _ hr]; exact hy) ((e.reads w r hr).trans h)
  incoming w hw r hr x hx := by
    have a := g.incoming _ (e.spells hw) _ (e.bound r hr) x (by rw [e.reads _ _ hr]; exact hx)
    rw [e.reads _ _ hr] at a
    exact a
  outgoing w hw r hr y xy hy := by
    have a := g.outgoing _ (e.spells hw) _ (e.bound r hr) y (by rw [e.reads _ _ hr]; exact xy)
      (by rw [e.code _ hr]; exact hy)
    rw [e.reads _ _ hr] at a
    exact a
  disjoint w hw r s lt hs := g.disjoint _ (e.spells hw) _ _ (e.inc _ _ lt hs) (e.bound s hs)
  triple w hw r hr x y z xy yz hz h := by
    have a := g.triple _ (e.spells hw) _ (e.bound r hr) x y z xy yz
      (by rw [e.code _ hr]; exact hz) ((e.reads w r hr).trans h)
    rw [e.code _ hr] at a
    exact a

end Keep

private theorem enough {α : Type} {ls xs : List α} (h : xs ⊆ ls) :
    xs.Sublist (List.replicate (xs.length+1) ls).flatten := by
  induction xs with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.flatten_cons]
    exact (List.singleton_sublist.mpr (h List.mem_cons_self)).append
      (ih (fun _ m => h (List.mem_cons_of_mem _ m)))

private theorem match_labels {rs is : List Nat} {a b : Nat → Code}
    (p : (rs.map a).Perm (is.map b)) :
    ∃ js : List Nat, js.Perm is ∧ rs.map a = js.map b := by
  induction rs generalizing is with
  | nil =>
    have : is = [] := by simpa using p.length_eq.symm
    subst is
    exact ⟨[],.rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨i,hi,e⟩ := List.mem_map.mp (p.subset (List.mem_cons_self ..))
    obtain ⟨l,t,rfl⟩ := List.append_of_mem hi
    have a' := p.trans (List.perm_middle.map b)
    rw [List.map_cons,List.map_cons,e] at a'
    obtain ⟨js,s,w⟩ := ih (List.perm_cons _ |>.mp a')
    exact ⟨i::js,(s.cons i).trans List.perm_middle.symm,by rw [List.map_cons,List.map_cons,e,w]⟩

def atRank (xs : List Nat) (r : Nat) := xs.getD r 0

theorem atRank_eq {xs : List Nat} {r : Nat} (h : r < xs.length) : atRank xs r = xs[r] := by
  rw [atRank,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

theorem list_at (xs : List Nat) : (List.range xs.length).map (atRank xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro r _ hr
    rw [List.getElem_map,List.getElem_range,atRank_eq hr]

theorem supply {u : Family} (m : Markers u) {is : List Nat} (s : is ⊆ u.menu.d.entries) :
    ∃ c : Nat, ∃ i : Nat → Nat, ((List.range c).map i).Perm is ∧
      Nonempty (Strategy c (u.entry ∘ i)) := by
  have a : is.map u.entry ⊆ u.types := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact u.entry_mem _ (List.mem_range.mp (s hr))
  obtain ⟨c,A,p,⟨g⟩⟩ := m _ (Nat.succ_pos (is.map u.entry).length)
  obtain ⟨xs,t,sub⟩ := List.exists_perm_sublist (enough a) p.symm
  obtain ⟨rs,b,rfl⟩ := List.sublist_map_iff.mp sub
  obtain ⟨js,h,e⟩ := match_labels t
  have sz : rs.length = js.length := by simpa using congrArg List.length e
  have k : Keep c rs.length A (u.entry ∘ atRank js) := by
    refine ⟨atRank rs,?_,?_,?_⟩
    · intro r hr
      rw [atRank_eq hr]
      exact List.mem_range.mp (b.subset (List.getElem_mem hr))
    · intro r t rt ht
      have hr : r < rs.length := by omega
      rw [atRank_eq hr,atRank_eq ht]
      exact List.pairwise_iff_getElem.mp (List.Pairwise.sublist b List.pairwise_lt_range) r t hr ht rt
    · intro r hr
      have a := congrArg (fun l => l[r]?) e
      simp only [List.getElem?_map,List.getElem?_eq_getElem hr,
        List.getElem?_eq_getElem (show r < js.length by omega),Option.map_some,Option.some.injEq] at a
      rw [Function.comp_apply,atRank_eq hr,atRank_eq (show r < js.length by omega)]
      exact a
  refine ⟨rs.length,atRank js,?_,⟨k.restrict g⟩⟩
  rwa [sz,list_at]

end EH26.Geo.Words
