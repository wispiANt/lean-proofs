module
public import Path
@[expose] public section
namespace Stiebitz
variable {n r : ℕ}
abbrev I (n : ℕ) := Fin (n+1)
abbrev Node (n r : ℕ) := I n ⊕ I r ⊕ Bool × I n × (Unit ⊕ Bool ⊕ Bool ⊕ Fin r)

def term (i : I n) : Node n r := .inl i
def refV (c : I r) : Node n r := .inr (.inl c)
def Y (s : Bool) (i : I n) : Node n r := .inr (.inr (s,i,.inl ()))
def U (s : Bool) (i : I n) (t : Bool) : Node n r := .inr (.inr (s,i,.inr (.inl t)))
def P (s : Bool) (i : I n) (t : Bool) : Node n r := .inr (.inr (s,i,.inr (.inr (.inl t))))
def B (s : Bool) (i : I n) (d : Fin r) : Node n r := .inr (.inr (s,i,.inr (.inr (.inr d))))
def tone (a b : I r) (t : Bool) := if t then b else a
def other (a d : I r) : Bool := decide (d = a)

inductive Wire (F : SimpleGraph (I n)) (a b : I r) : Node n r → Node n r → Prop
| clique (c d) : Wire F a b (refV c) (refV d)
| pathList (s i c) : ¬ domain 0 a b i c → Wire F a b (Y s i) (refV c)
| pathEdge (s i j) : i.val + 1 = j.val → Wire F a b (Y s i) (Y s j)
| uList (s i t c) : c ≠ 0 → c ≠ tone a b t → Wire F a b (U s i t) (refV c)
| pList (s i t c) : c ≠ 0 → c ≠ tone a b t → Wire F a b (P s i t) (refV c)
| bList (s i d c) : c ≠ 0 → c ≠ d.succ → Wire F a b (B s i d) (refV c)
| yu (s i t) : Wire F a b (Y s i) (U s i t)
| up (s i t) : Wire F a b (U s i t) (P s i t)
| hb (s i d) : Wire F a b (term i) (B s i d)
| pb (s i d) : Wire F a b (P s i (other a d.succ)) (B s i d)
| cross (i j) : ¬ F.Adj i j → Wire F a b (P false i false) (P true j true)

variable (F : SimpleGraph (I n)) (a b : I r)
def D := SimpleGraph.fromRel (Wire F a b)
def J := D F a b ⊔ SimpleGraph.fromRel (fun x y => ∃ i j, F.Adj i j ∧ x = term i ∧ y = term j)

theorem terminals (i j : I n) : (J F a b).Adj (term i) (term j) ↔ F.Adj i j := by
  simp only [J,D,SimpleGraph.sup_adj,SimpleGraph.fromRel_adj,term,Sum.inl.injEq]
  constructor
  · rintro (⟨_,h|h⟩|⟨_,⟨x,y,h,rfl,rfl⟩|⟨x,y,h,rfl,rfl⟩⟩)
    · cases h
    · cases h
    · exact h
    · exact h.symm
  · intro h
    exact Or.inr ⟨fun eq => h.ne (Sum.inl.inj eq), Or.inl ⟨i,j,h,rfl,rfl⟩⟩

theorem detect (c : Node n r → I r) (hc : ∀ ⦃x y⦄, (D F a b).Adj x y → c x ≠ c y) :
    ∃ i j, F.Adj i j ∧ c (term i) = c (term j) := by
  have sep {x y} (w : Wire F a b x y) (h : x ≠ y) : c x ≠ c y :=
    hc ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨h,.inl w⟩)
  let g : I r → I r := fun d => c (refV d)
  have inj : Function.Injective g := by
    intro i j eq
    by_contra h
    exact sep (.clique i j) (by simp [refV,h]) eq
  let e := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  let w := e.symm ∘ c
  have fix (d : I r) : w (refV d) = d := e.symm_apply_apply d
  have diff {x y} (hw : Wire F a b x y) (h : x ≠ y) : w x ≠ w y :=
    fun he => sep hw h (e.symm.injective he)
  have sel (s : Bool) : ∃ i, w (Y s i) = 0 := by
    apply hit 0 a b (fun i => w (Y s i))
    · intro i
      by_contra hn
      exact diff (.pathList s i _ hn) (by simp [Y,refV]) (fix _).symm
    · intro i j h
      exact diff (.pathEdge s i j h) (by have ne : i ≠ j := by omega
                                         simp [Y,ne])
  have force (s : Bool) (i : I n) (hz : w (Y s i) = 0) (t : Bool) :
      w (P s i t) = 0 := by
    have hu : w (U s i t) ≠ 0 := fun he => diff (.yu s i t) (by simp [Y,U]) (hz.trans he.symm)
    have eq : w (U s i t) = tone a b t := by
      by_contra hn
      exact diff (.uList s i t _ hu hn) (by simp [U,refV]) (fix _).symm
    by_contra hn
    have ne : w (P s i t) ≠ tone a b t := fun he =>
      diff (.up s i t) (by simp [U,P]) (eq.trans he.symm)
    exact diff (.pList s i t _ hn ne) (by simp [P,refV]) (fix _).symm
  have zero (s : Bool) (i : I n) (hz : w (Y s i) = 0) : w (term i) = 0 := by
    generalize he : w (term i) = d
    induction d using Fin.cases with
    | zero => rfl
    | succ d =>
      have hn : w (B s i d) ≠ 0 := fun h =>
        diff (.pb s i d) (by simp [P,B]) ((force s i hz _).trans h.symm)
      have ne : w (B s i d) ≠ d.succ := fun h =>
        diff (.hb s i d) (by simp [term,B]) (he.trans h.symm)
      exact (diff (.bList s i d _ hn ne) (by simp [B,refV]) (fix _).symm).elim
  obtain ⟨i,hi⟩ := sel false
  obtain ⟨j,hj⟩ := sel true
  refine ⟨i,j,?_,e.symm.injective ((zero _ _ hi).trans (zero _ _ hj).symm)⟩
  by_contra hn
  exact diff (.cross i j hn) (by simp [P]) ((force _ _ hi _).trans (force _ _ hj _).symm)
end Stiebitz
