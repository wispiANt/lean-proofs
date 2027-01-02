module

public import Green24.Mixture

@[expose] public section

namespace Green24.Cone

def Symmetric (Q : Ray → Ray → Int) := ∀ p q, Q p q = Q q p

theorem sym_pol (x y z : Ray → Int) : Symmetric (polarized x y z) := by
  intro p q
  simp only [polarized,clipped,Int.mul_comm]

theorem sym_facet (x b : Ray → Int) (n : Int) : Symmetric (facet x b n) := by
  intro p q
  simp only [facet,clipped]
  congr 1
  · congr 1
    · grind
    · congr 1 <;> grind
  · congr 1; congr 1 <;> grind

theorem sym_quote (x a b : Ray → Int) (n : Int) (s : Source) :
    Symmetric (quoteSlot x a b n s) := by
  intro p q
  cases s <;> simp only [quoteSlot,sym_pol _ _ _ p q,sym_facet _ _ _ p q]

theorem sym_val (both : Bool) (s : Strategy) : Symmetric (value both s) := by
  intro p q
  cases s <;> simp only [value,sumW,sumG,sym_quote _ _ _ _ _ p q,sym_pol _ _ _ p q,
    cost,base,sym,Int.add_comm,Int.mul_comm]

theorem sym_mix (both : Bool) (m : Mix) : Symmetric (mixValue both m) := by
  intro p q
  induction m <;> simp_all only [mixValue,sym_val _ _ p q]

theorem sym_gram (vs : List Ray) : Symmetric (gram vs) := by
  intro p q
  induction vs <;> simp_all only [gram,Int.mul_comm]

def triangle (Q : Ray → Ray → Int) : List Ray → Bool
  | [] => true
  | p::ps => (p::ps).all (fun q => decide (Q p q ≤ 0)) && triangle Q ps

theorem square {Q : Ray → Ray → Int} (symm : Symmetric Q) {R : List Ray}
    (h : triangle Q R = true) : ∀ p ∈ R, ∀ q ∈ R, Q p q ≤ 0 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [triangle,Bool.and_eq_true,List.all_eq_true] at h
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl|hp1
    · exact of_decide_eq_true (h.1 q hq)
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [symm]; exact of_decide_eq_true (h.1 _ (List.mem_cons_of_mem _ hp1))
    exact ih h.2 _ hp1 _ hq

theorem triangle_leaf {both : Bool} {s : Strategy} {R : List Ray}
    (ok : triangle (value both s) R = true) : Certified both R :=
  fun _ h => ⟨s,(upper_value both s).hull (square (sym_val _ _) ok) h⟩

theorem triangle_mix {both : Bool} {m : Mix} {vs R : List Ray}
    (ok : triangle (fun p q => mixValue both m p q + gram vs p q) R = true) :
    Certified both R := by
  apply mixture_sound (m:=m) (vs:=vs)
  simp only [mixtureOK,List.all_eq_true,decide_eq_true_eq]
  exact square (by intro p q; dsimp only; rw [sym_mix _ _ p q,sym_gram _ p q]) ok

end Green24.Cone
