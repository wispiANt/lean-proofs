module

public import Rainbow.Metric

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Balanced (i : ℕ) (x : V) := ∀ w,
    (near G i w ∩ G.neighborFinset x).card ≤ K i ^ 9 ∨
    (near G i w \ G.neighborFinset x).card ≤ K i ^ 9

/-- Predict each positive row using one nearby negative centre. The two
exceptional sets account for forest disagreements and prediction errors. -/
lemma mixed (ho : Ore G 1024) (i : ℕ) :
    ∃ B : Finset V, B.card * K i ^ 9 ≤ 18 * Fintype.card V * K i ^ 2 ∧
      ∀ x ∉ B, Balanced G i x := by
  classical
  obtain ⟨C,hc,cover⟩ := packed G ho i (K i ^ 9)
  let R := fun c b : V => d G (c,true) (b,true) ≤ 12*K i ^ 2
  obtain ⟨F,hF,hr,agree⟩ := forest C R
  let U := F.biUnion fun z => diff G (z.1,true) (z.2,true)
  have hu : U.card ≤ C.card * (12*K i ^ 2) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun (z : V × V) (hz : z ∈ F) => show (diff G (z.1,true) (z.2,true)).card ≤
      12*K i ^ 2 from hr z hz)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hF
  let P := fun z (b : X V) => d G (z,false) b ≤ 6*K i ^ 2
  have pick (z : V) : ∃ b, P z b ∧
      ((∃ c ∈ C, P z (c,true)) → ∃ c ∈ C, b = (c,true)) := by
    by_cases h : ∃ c ∈ C, P z (c,true)
    · obtain ⟨c,hc',hp⟩ := h
      exact ⟨_,hp,fun _ => ⟨c,hc',rfl⟩⟩
    · exact ⟨(z,false),by simp [P],fun a => (h a).elim⟩
  choose b hb hb' using pick
  let E := fun x => univ.filter fun z => row G (z,false) x ≠ row G (b z) x
  let T := univ.filter fun x => K i ^ 9 < (E x).card
  have ht : T.card * K i ^ 9 ≤ Fintype.card V * (6*K i ^ 2) := by
    calc
      _ = ∑ _x ∈ T, K i ^ 9 := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ T, (E x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x, (E x).card := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ z, d G (z,false) (b z) := by
        simp only [E,d,diff,card_filter]
        rw [sum_comm]
      _ ≤ ∑ _z : V, 6*K i ^ 2 := sum_le_sum fun z _ => hb z
      _ = _ := by rw [sum_const,smul_eq_mul,card_univ]
  refine ⟨U ∪ T,?_,?_⟩
  · have aux := Nat.mul_le_mul_right (12*K i ^ 2) hc
    apply (Nat.mul_le_mul_right _ (card_union_le U T)).trans
    rw [add_mul]
    have hu' := Nat.mul_le_mul_right (K i ^ 9) hu
    linarith only [aux,ht,hu']
  intro x hx w
  have hn := not_or.mp (mt mem_union.mpr hx)
  have he : (E x).card ≤ K i ^ 9 := le_of_not_gt fun h => hn.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases h : K i ^ 9 < (near G i w).card
  · obtain ⟨c,hc',hclose⟩ := cover w h
    have val (z) (hz : z ∈ near G i w) (hnz : z ∉ E x) :
        decide (G.Adj x z) = row G (c,true) x := by
      have hd : P z (c,true) := by
        have a := close G ho (near_symm G hz)
        have e : d G (w,true) (c,true) = d G (w,false) (c,false) :=
          d_neg G (w,false) (c,false)
        unfold P
        have ht' := tri G (z,false) (w,true) (c,true)
        omega
      obtain ⟨v,hv,eq⟩ := hb' z ⟨c,hc',hd⟩
      have hvc : R v c := by
        have hv' := hb z
        unfold P at hv' hd
        rw [eq] at hv'
        have a := tri G (v,true) (z,false) (c,true)
        rw [d_comm G (v,true) (z,false)] at a
        unfold R
        omega
      have ha := agree (fun v => row G (v,true) x) (by
        intro z hz
        by_contra bad
        exact hn.1 (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)) v hv c hc' hvc
      have hz' : row G (z,false) x = row G (b z) x :=
        by_contra fun hh => hnz (mem_filter.mpr ⟨mem_univ _,hh⟩)
      change row G (v,true) x = row G (c,true) x at ha
      rw [eq,ha] at hz'
      simpa [row,G.adj_comm (u:=z) (v:=x)] using hz'
    cases hv : row G (c,true) x
    · left
      apply le_trans (card_le_card _) he
      intro z hz
      obtain ⟨a,b'⟩ := mem_inter.mp hz
      by_contra bad
      have hh := val z a bad
      simp [hv,(G.mem_neighborFinset _ _).mp b'] at hh
    · right
      apply le_trans (card_le_card _) he
      intro z hz
      obtain ⟨a,b'⟩ := mem_sdiff.mp hz
      by_contra bad
      have hh := val z a bad
      simp [hv,show ¬G.Adj x z from mt (G.mem_neighborFinset _ _).mpr b'] at hh
  · exact .inl ((card_le_card inter_subset_left).trans (le_of_not_gt h))
