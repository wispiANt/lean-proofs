module

public import OrdinaryDiversity.FKExist
public import OrdinaryDiversity.FKLong

@[expose] public section

open Finset UV
namespace FranklWang
namespace FK

variable {n t : ℕ} {F : Family n} {a b c d : Fin n} {U V : Finset (Fin n)}

private theorem other_side :
    #(avoiding F d) ≤ #(exclusive F c d) + #(avoiding (compression {c} {d} F) c) := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro X h
  obtain ⟨m,hd⟩ := mem_filter.mp h
  by_cases g : c ∈ X
  · exact mem_union_left _ (mem_filter.mpr ⟨m,g,hd⟩)
  have he : compress {c} {d} X = X := by
    rw [compress]
    apply ite_eq_right
    intro q
    exact hd (q.2 (mem_singleton_self _))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_compression.mpr (Or.inl ⟨m,by rwa [he]⟩),g⟩)

def cutoff (n t : ℕ) := (n-5).choose (t-3)+(n-6).choose (t-3)

private theorem enough (hk : 4 ≤ t) (hn : 2*t < n) :
    (n-5).choose (t-3) + (n-6).choose (t-4) ≤ cutoff n t := by
  unfold cutoff
  apply Nat.add_le_add_left
  have h := Nat.choose_le_succ_of_lt_half_left (show t-4 < (n-6)/2 by omega)
  rw [show t-4+1=t-3 by omega] at h
  exact h

structure Bad (F : Family n) (a b : Fin n) (t : ℕ) : Prop where
  hu : uniform F t
  hf : intersecting F
  h₁ : bound n t + (n-6).choose (t-4) < #(exclusive F b a) + (n-6).choose (t-2)
  h₂ : bound n t + (n-6).choose (t-4) < #(exclusive F a b) + (n-6).choose (t-2)
  no : ∀ c, a ≠ c → b ≠ c →
    ¬ (#(avoiding (exclusive F b a) c) < (n-6).choose (t-4) ∧
      #(avoiding (exclusive F a b) c) < (n-6).choose (t-4))

theorem Bad.gap (f : Bad F a b t) (hk : 4 ≤ t) (hn : 2*t < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    cutoff n t < #(avoiding (exclusive F b a) c) ∧ cutoff n t < #(avoiding (exclusive F a b) c) := by
  have h := avoidance_jump f.hu f.hf hk hn hab hac hbc f.h₁
  have g := avoidance_jump f.hu f.hf hk hn hab.symm hbc hac f.h₂
  have ge := enough hk hn
  have ne := f.no c hac hbc
  unfold cutoff at *
  omega

theorem Bad.stable (f : Bad F a b t) (hk : 4 ≤ t) (hn : 2*t < n) (hab : a ≠ b)
    (g : Good a b U V) (h : Minimal F a b U) : Bad (compression U V F) a b t := by
  refine ⟨Set.Sized.uvCompression g.eq f.hu,preserves g h f.hf,?_,?_,?_⟩
  · rw [exclusive_shift g.swap,card_compression]
    exact f.h₁
  · rw [exclusive_shift g,card_compression]
    exact f.h₂
  intro c hac hbc
  rw [exclusive_shift g.swap,exclusive_shift g]
  rintro ⟨l,r⟩
  have e := enough hk hn
  obtain ⟨x,y⟩ := f.gap hk hn hab hac hbc
  have hc : c ∈ U := by
    by_contra he
    have := avoidance_mono (F := exclusive F a b) (V := V) he
    omega
  by_cases s : 2 ≤ #U
  · have m := long_bound f.hu hk hn hab g.au g.bu g.av g.bv g.dis g.eq s
    have := avoidance_le (U:=U) (V:=V) (F:=exclusive F a b) (c:=c)
    unfold cutoff at *
    have hle : (n-6).choose (t-4) ≤ (n-5).choose (t-3) := by
      rw [show n-5=(n-6)+1 by omega,show t-3=t-4+1 by omega,Nat.choose_succ_succ]
      omega
    omega
  have hu := g.pos
  have eU : U = {c} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
    (by rw [card_singleton]; omega) |>.symm
  obtain ⟨d,rfl⟩ := card_eq_one.mp (show #V = 1 by rw [← g.eq]; omega)
  subst U
  have hd : d ∈ ({d} : Finset _) := mem_singleton_self _
  have had : a ≠ d := fun h => g.av (h.symm ▸ hd)
  have hbd : b ≠ d := fun h => g.bv (h.symm ▸ hd)
  have hcd : c ≠ d := fun h => disjoint_left.mp g.dis hc (h.symm ▸ hd)
  have w := single_obstruction f.hu f.hf hk hn hab hac had hbc hbd hcd
  have z := (f.gap hk hn hab had hbd).2
  have m := other_side (F := exclusive F a b) (c:=c) (d:=d)
  have m' := avoidance_le (F := exclusive F b a) (c:=c) (U:={c}) (V:={d})
  have eq : (exclusive F b a).filter (fun X => Disjoint ({c} : Finset _) X ∧ {d} ⊆ X) =
      exclusive (exclusive F b a) d c := by
    ext; simp [exclusive]; tauto
  rw [eq] at m'
  omega

end FK
open FK

/-- Equal ranks and parameters three of Frankl–Kupavskii Theorem 3 in
the point-section setting. The two-block colex bound eliminates the need
for real binomial interpolation and the analysis of unsuccessful shifts. -/
theorem commonPoint (n t : ℕ) : CommonPoint n t := by
  classical
  intro F a b hu hf hk hn hab h₁ h₂
  by_contra h
  have bad : Bad F a b t := ⟨hu,hf,h₁,h₂,fun c x y z => h ⟨c,x,y,z⟩⟩
  let candidates := univ.filter (fun G : Family n => Bad G a b t)
  obtain ⟨G,hG,maximal⟩ := exists_max_image candidates weight
    ⟨F,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have g := (mem_filter.mp hG).2
  have ne : ∀ c, a ≠ c → b ≠ c → (avoiding (exclusive G a b) c).Nonempty ∧
      (avoiding (exclusive G b a) c).Nonempty := by
    intro c hac hbc
    have := g.gap hk hn hab hac hbc
    rw [← card_pos,← card_pos]
    omega
  obtain ⟨U,V,m,hv⟩ := exists_shift g.hu g.hf hk hn hab ne
  let moves := univ.filter (fun z : Finset (Fin n) × Finset (Fin n) =>
      Good a b z.1 z.2 ∧ compression z.1 z.2 G ≠ G)
  obtain ⟨⟨K,H⟩,hh,least⟩ := exists_min_image moves (fun z => #z.1)
    ⟨(U,V),mem_filter.mpr ⟨mem_univ _,m,hv⟩⟩
  obtain ⟨good,chg⟩ := (mem_filter.mp hh).2
  have mi : Minimal G a b K := by
    intro X Y xy hlt
    by_contra e
    exact (not_le_of_gt hlt) (least (X,Y) (mem_filter.mpr ⟨mem_univ _,xy,e⟩))
  have b' := g.stable hk hn hab good mi
  exact (not_le_of_gt (improves good chg)) (maximal _ (mem_filter.mpr ⟨mem_univ _,b'⟩))

end FranklWang
