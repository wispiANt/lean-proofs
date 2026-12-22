module

public import EH26.Half86.GraphEnt

/-! One tree with eventual entropy bounds gives `Bound FlatFamily y`. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH25.Opt.Log
namespace Tr

variable {L a b k : Nat} {T : Tr Lf}

/-- The family with the single type T. -/
def fam (k : Nat) (T : Tr Lf) : Family := ⟨k, [T.code]⟩

/-- All weight on the first copy. -/
def pt (T : Tr Lf) : Point := ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 0 then T.law else fun _ => 0⟩

theorem slots_fam : (fam k T).slots = List.replicate k T.code := by
  simp [fam, Family.slots]

theorem entry_fam {i : Nat} (hi : i < k) : (fam k T).entry i = T.code := by
  unfold Family.entry
  rw [slots_fam, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]
  rfl

theorem weighted_pt (hk : 0 < k) (f : Nat → Rat) : weighted (List.range k) (pt T).w f = f 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  unfold weighted
  rw [List.range_succ_eq_map, total, total_map, total_zero]
  · simp only [pt, if_true]; grind
  · intro x _
    simp only [pt]
    rw [if_neg (by omega), Rat.zero_mul]

theorem law_nonneg (g : Good L a b T) (i : Nat) : 0 ≤ T.law i := by
  unfold law
  split
  · exact Rat.le_of_lt (g.pos _ (T.get_mem _))
  · exact Rat.le_refl

theorem law_le_one (g : Good L a b T) : total (List.range (T.size-1)) T.law ≤ 1 := by
  have := law_total T g.unit
  have := g.pos _ (T.get_mem 0)
  grind

theorem member (g : Good L a b T) (hb : b < k) (hs : T.size - 1 < cap k) : fam k T ∈ Family.all k :=
  (Family.all_iff _ _).mpr ⟨rfl, List.singleton_sublist.mpr
    ((Code.codes_iff _ _ _).mpr ⟨legal g.wf hb hs, canonical T⟩), by simp [fam]⟩

theorem flat_fam (g : Good L a b T) (hb : b < k) (hs : T.size - 1 < cap k) :
    EH26.Flat82.FlatFamily (fam k T) := by
  refine ⟨T.ht+1, Nat.succ_pos _, fun c hc => ?_⟩
  simp only [fam, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact flat g.wf hb hs (T.ht+1) (Nat.lt_succ_self _)

theorem domain (g : Good L a b T) (hk : 0 < k) (hs : T.size - 1 < cap k) :
    (fam k T).menu.Domain (pt T) := by
  have len : (fam k T).slots.length = k := by rw [slots_fam, List.length_replicate]
  refine domain_of (fam k T) (L:=T.size-1) hs (pt T) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [len]
    refine ⟨fun i _ => ?_, ?_, fun i hi => ?_⟩
    · simp only [pt]; split <;> decide +kernel
    · have := weighted_pt (T:=T) hk fun _ => 1
      unfold weighted at this
      rw [total_congr' _ _ (pt T).w fun x _ => Rat.mul_one _] at this
      rw [this]; exact Rat.le_refl
    · rw [List.mem_range] at hi
      simp only [pt]; rw [if_neg (by omega)]
  · intro i x
    simp only [pt]; split
    · exact law_nonneg g x
    · exact Rat.le_refl
  · intro i _
    simp only [pt]; split
    · exact law_le_one g
    · rw [total_zero _ _ fun _ _ => rfl]; decide +kernel
  · intro i hi x hx
    rw [len] at hi
    rw [entry_fam hi] at hx
    simp only [pt]; split
    · unfold law; rw [if_neg (by have : T.size - 1 ≤ x := hx; omega)]
    · rfl
  · intro t ht
    simp only [fam, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; exact Nat.le_refl _
  · intro i hi
    rw [len] at hi
    simp only [pt]; rw [if_neg (by omega)]

theorem charge_small (g : Good L a b T) (hk : 0 < k) (n j : Nat) :
    ((fam k T).menuAt (T.size-1+1)).d.charge (atom n) (pt T) j =
      E 0 T n - if j = 0 then 0 else E j T n := by
  have ent : ((fam k T).menuAt (T.size-1+1)).d.entries = List.range k := by
    show List.range (fam k T).slots.length = _
    rw [slots_fam, List.length_replicate]
  have pr : ((fam k T).menuAt (T.size-1+1)).d.prior 0 = T.code.prior := by
    show ((fam k T).entry 0).prior = _
    rw [entry_fam hk]
  have lw : (pt T).law 0 = T.law := by simp only [pt, if_true]
  unfold Design.charge
  rw [ent, weighted_pt hk]
  unfold Design.suffixH Design.finalH Design.priorH
  rw [letters_small, pr, lw, final_blocks g.wf g.unit _ (atom_zero n)]
  split
  · rfl
  · rw [prior_blocks g.wf g.unit _ (atom_zero n)]; rfl

/-- The price of one tree: eventual bounds W j ≤ ρ j and S ≥ s' > s with ρL < ys². -/
theorem bound_of_tree (hk : 8 ≤ k) (g : Good L a b T) (hb : b < k) (hs : T.size - 1 < cap k)
    {ρ s s' y : Rat} (hρ : 0 ≤ ρ) (s0 : 0 < s) (ss : s < s') (hy : 0 < y)
    (up : ∃ N, ∀ n ≥ N, ∀ j < k, 1 ≤ j → E 0 T n - E j T n ≤ ρ*j)
    (lo : ∃ N, ∀ n ≥ N, s' ≤ E 0 T n) (fin : ρ*L < y*s^2) :
    EH26.Cofinal.Bound EH26.Flat82.FlatFamily y := by
  have k0 : 0 < k := by omega
  have mem := member g hb hs
  have dom := domain g k0 hs
  have supp : ∀ i x, T.size - 1 ≤ x → (pt T).law i x = 0 := by
    intro i x hx
    simp only [pt]; split
    · unfold law; rw [if_neg (by omega)]
    · rfl
  have same : ∀ n, (fam k T).menu.d.sample (atom n) (pt T) =
      ((fam k T).menuAt (T.size-1+1)).d.sample (atom n) (pt T) :=
    fun n => sample_small _ hs (atom n) (atom_zero n) _ supp
  obtain ⟨mS, mN⟩ := Menu.exact_match ((fam k T).regular mem) dom
  obtain ⟨N1, h1⟩ := lo
  obtain ⟨N2, h2⟩ := up
  have low : ((fam k T).menu.exactS (pt T)).Lower s := (mS.lower_iff s).mpr ⟨s', ss, N1, fun n hn => by
    rw [same n]
    show s' ≤ Design.charge _ _ _ 0
    rw [charge_small g k0, if_pos rfl]
    have := h1 n hn
    grind⟩
  have high : ((fam k T).menu.exactN (pt T)).Upper (y*s^2) :=
    (mN.upper_iff _).mpr ⟨ρ*L, fin, N2, fun n hn => by
      rw [same n]
      show numerator _ _ _ _ ≤ _
      have ent : ((fam k T).menuAt (T.size-1+1)).d.entries = List.range k := by
        show List.range (fam k T).slots.length = _
        rw [slots_fam, List.length_replicate]
      unfold numerator
      rw [ent, weighted_pt k0]
      show ((fam k T).entry 0).chains.cost _ ≤ _
      rw [entry_fam k0]
      refine cost g.wf g.path hb hs _ ρ hρ fun j hj j1 => ?_
      rw [charge_small g k0, if_neg (by omega)]
      exact h2 n hn j hj j1⟩
  exact ⟨hy, k, hk, fam k T, mem, flat_fam g hb hs, pt T, dom, s, s0, low, high⟩

end Tr
end Half
