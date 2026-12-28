module

public import Condition

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Greedy
variable {V : Type}

def place (t : V → ℝ) (a : V) : List V → List V
  | [] => [a]
  | b :: L => if t a ≤ t b then a :: b :: L else b :: place t a L

def schedule (t : V → ℝ) : List V → List V
  | [] => []
  | a :: L => place t a (schedule t L)

lemma place_mem (t : V → ℝ) (a b : V) (L : List V) :
    b ∈ place t a L ↔ b = a ∨ b ∈ L := by
  induction L with
  | nil => simp [place]
  | cons c L ih =>
    rw [place]
    split <;> simp [ih,or_left_comm]

lemma schedule_mem (t : V → ℝ) (a : V) (L : List V) : a ∈ schedule t L ↔ a ∈ L := by
  induction L with
  | nil => simp [schedule]
  | cons b L ih => simp [schedule,place_mem,ih]

lemma place_ordered {t : V → ℝ} (a : V) {L : List V} (h : Ordered t L) :
    Ordered t (place t a L) := by
  induction L with
  | nil => simp [Ordered,place]
  | cons b L ih =>
    obtain ⟨hb,hl⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · rename_i he
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact he
      · exact he.trans (hb c hm)
    · rename_i he
      refine List.pairwise_cons.mpr ⟨?_,ih hl⟩
      intro c hc
      rcases (place_mem _ _ _ _).mp hc with rfl | hm
      · exact le_of_not_ge he
      · exact hb c hm

lemma schedule_ordered (t : V → ℝ) (L : List V) : Ordered t (schedule t L) := by
  induction L with
  | nil => simp [schedule,Ordered]
  | cons a L ih => exact place_ordered a ih

variable [DecidableEq V]

lemma filter_place (t : V → ℝ) (a : V) (U : Finset V) (L : List V)
    (ho : Ordered t L) :
    (place t a L).filter (fun i => decide (i ∉ U)) =
      if a ∈ U then L.filter (fun i => decide (i ∉ U)) else
        place t a (L.filter (fun i => decide (i ∉ U))) := by
  induction L with
  | nil => by_cases h : a ∈ U <;> simp [place,h]
  | cons b L ih =>
    obtain ⟨hb,hl⟩ := List.pairwise_cons.mp ho
    by_cases he : t a ≤ t b
    · rw [place,ite_eq_left he]
      have h : ∀ l : List V, (∀ i ∈ l, t a ≤ t i) → place t a l = a :: l := by
        rintro (_ | ⟨c,l⟩) hc
        · rfl
        · exact ite_eq_left (hc c (by simp))
      rw [h _ (fun i hi => by
        rcases List.mem_cons.mp (List.mem_of_mem_filter hi) with rfl | hm
        · exact he
        · exact he.trans (hb i hm))]
      by_cases ha : a ∈ U <;> simp [ha]
    · rw [place,ite_eq_right he,List.filter_cons,ih hl,List.filter_cons]
      by_cases ha : a ∈ U <;> by_cases h : b ∈ U <;> simp [ha,h,place,he]

lemma schedule_filter (t : V → ℝ) (U : Finset V) (L : List V) :
    (schedule t L).filter (fun i => decide (i ∉ U)) =
      schedule t (L.filter (fun i => decide (i ∉ U))) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [schedule,filter_place _ _ _ _ (schedule_ordered _ _),ih]
    by_cases h : a ∈ U <;> simp [h,schedule]

omit [DecidableEq V] in
lemma schedule_congr {t s : V → ℝ} (L : List V) (h : ∀ i ∈ L, t i = s i) :
    schedule t L = schedule s L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [schedule,schedule,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    have ha := h a (by simp)
    suffices ∀ l : List V, (∀ i ∈ l, t i = s i) → place t a l = place s a l from
      this _ (fun i hi => h i (List.mem_cons_of_mem _ ((schedule_mem _ _ _).mp hi)))
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons b l ih =>
      intro hb
      rw [place,place,ha,hb b (by simp),ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))]

variable [Fintype V]

def resample (U : Finset V) (σ t : V → ℝ) (i : V) := if i ∈ U then t i else σ i

def outcome (π : Finset V → ℝ) (L : List V) (t : V → ℝ) :=
  run π t ∅ (schedule t L)

theorem conditional_run {r : ℕ} {C : Clock r} {T : Family V} {w : Finset V → ℝ}
    {π : Finset V → ℝ} (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (U J : Finset V) (σ : V → ℝ) (L : List V) (cover : ∀ i ∈ U, i ∈ L) :
    let l := schedule σ (L.filter (fun i => decide (i ∉ U)))
    (iid C.distribution.measure {t | outcome π L (resample U σ t) ∩ U = J}).toReal ≤
      C.h (π (run π σ J l)) ^ J.card * ∏ i ∈ U \ J, (1-C.h (threshold π σ i J l)) := by
  intro l
  apply hπ.condition hw U J σ l (schedule_ordered _ _)
  intro t ht
  let τ := resample U σ t
  have h (a : V) (ha : a ∈ L.filter (fun i => decide (i ∉ U))) : τ a = σ a :=
    ite_eq_right (of_decide_eq_true (List.mem_filter.mp ha).2)
  refine ⟨τ,schedule τ L,fun a ha => ite_eq_left ha,
    fun a ha => h a ((schedule_mem _ _ _).mp ha),schedule_ordered _ _,
    fun i hi => (schedule_mem _ _ _).mpr (cover i hi),?_,ht⟩
  rw [schedule_filter]
  exact schedule_congr _ h

end TwoColours.Greedy
