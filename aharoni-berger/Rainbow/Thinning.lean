module
public import Rainbow.Compression
public import Rainbow.Transfer

@[expose] public section
namespace Rainbow
open Classical Finset

/-- Finite sampling statement. The sets need not be components.
For oversized rows the condition concerns survivors, not absolute losses. -/
def ExteriorSample : Prop :=
  ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I)
    (P : Finset X) (Q : Finset Y) (d : ℕ),
    R.card = P.card + 1 → Q.card = P.card → Rows E R (P.card+d) →
    65 ≤ d → d ≤ P.card → 64 * P.card < d*d →
    (∀ y ∈ Q, 32 * (R.filter (Hit E P {y})).card < d) →
    ∃ D : Finset Y, Disjoint D Q ∧ Rows (trim E D) R (P.card + (d+1)/2) ∧
      3 * R.card ≤ 4 * (R.filter (Hit E P D)).card

def Witness (d t : ℕ) : Prop :=
  ∃ (I X Y : Type) (_ : Fintype X) (_ : Fintype Y) (E : Board I X Y)
    (R : Finset I) (P : Finset X), P.card = t ∧ R.card = P.card + 1 ∧
    Rows E R (P.card+d) ∧ Closed E R P

theorem minimal {d : ℕ} (hd : 0 < d) (h : ∃ t, Witness d t) :
    Lower d (Nat.find h) := by
  refine ⟨fun he => False.elim (hd.ne' he),?_⟩
  intro I X Y fx fy E R P hc hr hp
  exact Nat.find_min' h ⟨I,X,Y,fx,fy,E,R,P,rfl,hc,hr,hp⟩

theorem quadratic_of_sample (sample : ExteriorSample) : Quadratic := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases small : d ≤ 64
    · exact ⟨d,linear d,Nat.mul_le_mul_right d small⟩
    by_cases ex : ∃ t, Witness d t
    · have hk := minimal (by omega) ex
      refine ⟨_,hk,?_⟩
      obtain ⟨I,X,Y,fx,fy,E,R,P,cp,hc,hr,hp⟩ := Nat.find_spec ex
      rw [← cp] at hk ⊢
      by_contra! bad
      have le := (linear d).2 E R P hc hr hp
      obtain ⟨k,hk',ck⟩ := ih (d-1) (by omega)
      have light : ∀ y : Y, 32 * (R.filter (Hit E P {y})).card < d := by
        intro y
        have bound := singleton_bound (by omega) hk hk' hc hr hp y
        have sq : (d-1)*(d-1) + 2*d = d*d+1 := by
          have e : d = (d-1)+1 := by omega
          conv => rhs; rw [e]
          rw [show 2*d = 2*((d-1)+1) by omega]
          ring
        omega
      obtain ⟨A,⟨T,ht⟩,ha⟩ := hp
      let Q := T.image (fun e => e.2.2)
      have cq : Q.card = P.card := by
        obtain ⟨hv,eq,_⟩ := ha T ht
        exact (card_image_iff.mpr hv.2.2.2).trans
          ((card_image_iff.mpr hv.2.2.1).symm.trans (congrArg Finset.card eq))
      obtain ⟨D,hD,hrows,hh⟩ := sample E R P Q d hc cq hr (by omega) le bad (fun y _ => light y)
      have avoid : Avoid D T := fun a hat hd =>
        disjoint_left.mp hD hd (mem_image_of_mem _ hat)
      obtain ⟨l,hl,cl⟩ := ih ((d+1)/2) (by omega)
      have pres : Present (R.filter (Hit E P D)) {U | U ∈ A ∧ Avoid D U} :=
        fun _ hu _ hi => forced ha hu.1 hu.2 (mem_filter.mp hi).1 (mem_filter.mp hi).2
      have count := compress hl hc hrows (stable_trim ha) ⟨T,ht,avoid⟩ pres
      have sq : d*d ≤ 4 * (((d+1)/2)*((d+1)/2)) := by
        have h : d ≤ 2*((d+1)/2) := by omega
        exact (Nat.mul_le_mul h h).trans (by apply le_of_eq; ring)
      omega
    · refine ⟨d*d,⟨fun h => by simp [h],?_⟩,by omega⟩
      intro I X Y fx fy E R P hc hr hp
      exact False.elim (ex ⟨_,I,X,Y,fx,fy,E,R,P,rfl,hc,hr,hp⟩)

theorem square_of_sample (sample : ExteriorSample) {I X Y : Type} [Fintype X] [Fintype Y]
    (E : Board I X Y) (R : Finset I) (m : ℕ) (hn : 1 ≤ R.card)
    (hr : Rows E R m) (hm : (m : ℝ) > (R.card : ℝ) - 1 + 8 * Real.sqrt ((R.card : ℝ) - 1)) :
    Full E R := square_of_quadratic (quadratic_of_sample sample) m hn hr hm

end Rainbow
