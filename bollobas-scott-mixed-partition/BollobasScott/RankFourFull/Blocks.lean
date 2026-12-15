module

public import BollobasScott.RankFourFull.Transfer
public import BollobasScott.RankFourFull.Crossing

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

def solid (i : Fin 2) (e : Finset V) (s : State V) : ℝ :=
  if ∀ v ∈ e, s v = i then 1 else 0

def Realizes (A : Finset V) (P : Law V) :=
  ∀ c : Bool → Fin 2, Function.Injective c →
    ∃ R : List (Block V 2), IndependentSupports R ∧
      (∀ B ∈ R, B.S.card ≤ 2 ∧ B.S ⊆ A) ∧
      ∀ s i e, avg R s (solid (c i) e) =
        mass P i (e ∩ A) * solid (c i) (e \ A) s

lemma hit_update (B : Block V 2) (o : B.Ω) (s : State V) (i : Fin 2) (e : Finset V) :
    solid i e (update B o s) =
      solid i (e ∩ B.S) (B.paint o) * solid i (e \ B.S) s := by
  have eq : (∀ v ∈ e, update B o s v = i) ↔
      (∀ v ∈ e ∩ B.S, B.paint o v = i) ∧ (∀ v ∈ e \ B.S, s v = i) := by
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨a,b⟩ := mem_inter.mp hv
        simpa [update,b] using h v a
      · intro v hv
        obtain ⟨a,b⟩ := mem_sdiff.mp hv
        simpa [update,b] using h v a
    · rintro ⟨f,g⟩ v hv
      by_cases h : v ∈ B.S
      · simpa [update,h] using f v (mem_inter.mpr ⟨hv,h⟩)
      · simpa [update,h] using g v (mem_sdiff.mpr ⟨hv,h⟩)
  simp only [solid,eq]
  split_ifs <;> simp_all

def chance (B : Block V 2) (i : Fin 2) (e : Finset V) :=
  ∑ o, B.w o * solid i (e ∩ B.S) (B.paint o)

variable {A T : Finset V} {P Q : Law V} {p : ℝ} {x y : V}

theorem realizes_insert (r : Realizes A P) (dis : Disjoint T A) (size : T.card ≤ 2)
    (next : ∀ c : Bool → Fin 2, Function.Injective c →
      ∃ B : Block V 2, B.S = T ∧ ∀ i e, mass Q i (e ∩ (T ∪ A)) =
        mass P i (e ∩ A) * chance B (c i) e) : Realizes (T ∪ A) Q := by
  intro c hc
  obtain ⟨R,hi,hs,eq⟩ := r c hc
  obtain ⟨B,rfl,step⟩ := next c hc
  refine ⟨B :: R,List.pairwise_cons.mpr ⟨fun C hC => dis.mono_right (hs C hC).2,hi⟩,?_,?_⟩
  · intro C hC
    rcases List.mem_cons.mp hC with rfl|m
    · exact ⟨size,subset_union_left⟩
    exact ⟨(hs C m).1,(hs C m).2.trans subset_union_right⟩
  intro s i e
  have first : (e \ A) ∩ B.S = e ∩ B.S := by
    ext v
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,disjoint_left.mp dis h.2⟩,h.2⟩⟩
  have last : (e \ A) \ B.S = e \ (B.S ∪ A) := by ext; simp; tauto
  rw [avg,step,chance,mul_sum,sum_mul]
  exact sum_congr rfl fun o _ => by rw [eq,hit_update,first,last]; ring

theorem realizes_independent [Fintype V] (z : V → ℝ) (hz : ∀ v, z v ∈ Set.Icc (0:ℝ) 1)
    (A : Finset V) : Realizes A (independent z hz) := by
  induction A using Finset.induction_on with
  | empty =>
    intro c _
    refine ⟨[],by simp [IndependentSupports],by simp,?_⟩
    simp [avg]
  | @insert x A hx ih =>
    rw [← singleton_union]
    apply realizes_insert ih (disjoint_singleton_left.mpr hx) (by simp)
    intro c hc
    let B : Block V 2 := {
      S := {x}
      Ω := Bool
      fin := inferInstance
      w := prob (z x)
      nn := fun i => by
        have := hz x
        cases i <;> simp [prob] <;> linarith [this.1,this.2]
      total := by simp [prob]
      paint := fun i _ => c i }
    refine ⟨B,rfl,fun i e => ?_⟩
    rw [independent_mass,independent_mass,inter_union_distrib_left,prod_union
      ((disjoint_singleton_left.mpr hx).mono inter_subset_right inter_subset_right),mul_comm]
    congr 1
    by_cases he : x ∈ e
    · have eq : e ∩ ({x} : Finset V) = {x} :=
        inter_eq_right.mpr (singleton_subset_iff.mpr he)
      simp [chance,B,eq,solid,hc.eq_iff]
    · have eq : e ∩ ({x} : Finset V) = ∅ := by ext; simp; grind
      simp [chance,B,eq,solid,prob]

theorem realizes_pair (r : Realizes A P) (dis : Disjoint ({x,y} : Finset V) A)
    (xy : x ≠ y) (hp : 0 ≤ p) (hp' : 2*p ≤ 1)
    (eq : ∀ i e, mass Q i e = mass P i (e \ {x,y}) * factor x y p i e) :
    Realizes ({x,y} ∪ A) Q := by
  apply realizes_insert r dis (by simp [xy])
  intro c hc
  let w (j : Fin 3) : ℝ := if j = 0 then p else if j = 1 then p else 1-2*p
  have enum : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  have triple (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + (f 1 + f 2) := by
    rw [enum,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  let act (j : Fin 3) (v : V) := c (if v = x then decide (j = 0) else decide (j = 1))
  let B : Block V 2 := {
    S := {x,y}
    Ω := Fin 3
    fin := inferInstance
    w := w
    nn := fun j => by unfold w; split_ifs <;> linarith
    total := by norm_num [triple,w]; ring
    paint := act }
  refine ⟨B,rfl,fun i e => ?_⟩
  have cut : (e ∩ ({x,y} ∪ A)) \ {x,y} = e ∩ A := by
    ext v
    have : v ∈ ({x,y} : Finset V) → v ∉ A := fun h => disjoint_left.mp dis h
    simp only [mem_sdiff,mem_inter,mem_union]
    tauto
  rw [eq,cut]
  congr 1
  have hit (j : Fin 3) : solid (c i) (e ∩ {x,y}) (act j) =
      if (x ∈ e → decide (j=0) = i) ∧ (y ∈ e → decide (j=1) = i) then 1 else 0 := by
    unfold solid
    congr 1
    apply propext
    simp only [act,hc.eq_iff,mem_inter,mem_insert,mem_singleton]
    constructor
    · exact fun h => ⟨fun hx => by simpa using h x ⟨hx,Or.inl rfl⟩,
        fun hy => by simpa [xy.symm] using h y ⟨hy,Or.inr rfl⟩⟩
    · rintro ⟨a,b⟩ v ⟨hv,rfl|rfl⟩
      · simpa using a hv
      · simpa [xy.symm] using b hv
  change _ = ∑ j, w j * solid (c i) (e ∩ {x,y}) (act j)
  rw [triple,hit,hit,hit]
  by_cases hx : x ∈ e <;> by_cases hy : y ∈ e <;> cases i <;>
    norm_num [w,hx,hy,factor,prob,xy,xy.symm] <;> ring

end
end BollobasScott.RankFour.Full
