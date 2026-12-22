module

public import Many.Walk

@[expose] public section

open Finset
namespace EF.Tail
variable {n r t i j m d : ℕ} {G : Family n} {X Y : PointSet n}

def hits (r t : ℕ) (X : PointSet n) (m : ℕ) : Prop :=
  t + r*(X ∩ front n m).card ≤ m
def First (r t i : ℕ) (X : PointSet n) : Prop :=
  (X ∩ front n (t+r*i)).card = i ∧ ∀ z < t+r*i, ¬hits r t X z

theorem mixed_prefix (hs : Right G) (hu : UnionBound (n-t) (fun _ : Fin r => G))
    (hn : t ≤ n) (hx : X ∈ G) (hy : Y ∈ G) (hd : d ≤ r) :
    ∃ z ≤ n, t + d*(X ∩ front n z).card + (r-d)*(Y ∩ front n z).card ≤ z := by
  obtain ⟨I,_,e⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin r)).card by simpa)
  let A := fun i => if i ∈ I then X else Y
  obtain ⟨h,hh,he⟩ := prefix_of_right (fun _ => hs) hu A
    (fun i => by unfold A; split <;> assumption)
  refine ⟨n-h,by omega,?_⟩
  rw [front_eq (by omega),Nat.sub_sub_self hh,← sdiff_eq_inter_compl,← sdiff_eq_inter_compl]
  unfold A at he
  simp_rw [apply_ite (fun W : PointSet n => (W \ suffix n h).card)] at he
  rw [sum_ite,show univ.filter (fun i => i ∉ I) = univ \ I by ext; simp,
    sum_const,sum_const,card_sdiff_of_subset (subset_univ I)] at he
  simp [e] at he
  omega

theorem first_exists (hs : Right G) (hu : UnionBound (n-t) (fun _ : Fin r => G))
    (hn : t ≤ n) (hx : X ∈ G) : ∃ i, t+r*i ≤ n ∧ First r t i X := by
  classical
  obtain ⟨z,hz,h⟩ := mixed_prefix hs hu hn hx hx (le_refl r)
  have h0 : ∃ m, hits r t X m := ⟨z,by simpa [hits] using h⟩
  let m := Nat.find h0
  have he : hits r t X m := Nat.find_spec h0
  have le : m ≤ z := Nat.find_min' h0 (by simpa [hits] using h)
  let i := (X ∩ front n m).card
  have b : t+r*i ≤ m := he
  have eq : t+r*i = m := by
    apply b.antisymm
    apply Nat.find_min' h0
    exact Nat.add_le_add_left (Nat.mul_le_mul_left r
      (card_le_card (inter_subset_inter (Subset.refl X) (front_mono b)))) _
  refine ⟨i,by omega,?_⟩
  unfold First
  rw [eq]
  exact ⟨rfl,fun _ hl => Nat.find_min h0 hl⟩

theorem First.before (h : First r t j Y) (hr : 0 < r) (lt : i < j) :
    i < (Y ∩ front n (t+r*i)).card := by
  by_contra! le
  exact h.2 _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt hr) _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left r le) _)

theorem First.unique (h : First r t i X) (g : First r t j X) (hr : 0 < r) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim ((g.before hr e).ne h.1.symm)
  · exact e
  · exact False.elim ((h.before hr e).ne g.1.symm)

theorem First.restrict (h : First r t i X) (e : X ∩ front n (t+r*i) = Y ∩ front n (t+r*i)) :
    First r t i Y := by
  refine ⟨by rw [← e,h.1],fun z hz => ?_⟩
  have f := congrArg (· ∩ front n z) e
  simp only [inter_assoc,inter_eq_right.mpr (front_mono hz.le)] at f
  unfold hits
  rw [← f]
  exact h.2 _ hz

theorem tail_card (hz : m ≤ z) (hn : z ≤ n) :
    ((front n m)ᶜ ∩ front n z).card + m = z := by
  rw [inter_comm,← sdiff_eq_inter_compl,card_sdiff_of_subset (front_mono hz),
    front_card hn,front_card (hz.trans hn)]
  omega

theorem first_walk (hs : Right G) (hu : UnionBound (n-t) (fun _ : Fin r => G))
    (hn : t ≤ n) (hx : X ∈ G) (hy : Y ∈ G) (hd : d ≤ r)
    (fx : First r t i X) (fy : First r t j Y) (hr : 0 < r) (lt : i < j) :
    X \ front n (t+r*i) ∈ walk (front n (t+r*i))ᶜ d
      ((r-d)*((Y ∩ front n (t+r*i)).card-i)) := by
  obtain ⟨z,hz,h⟩ := mixed_prefix hs hu hn hx hy hd
  have ij := Nat.mul_lt_mul_of_pos_left lt hr
  have zm : t+r*i ≤ z := by
    by_contra! e
    have u := not_le.mp (fx.2 z e)
    have v := not_le.mp (fy.2 z (by omega))
    rcases le_total (X ∩ front n z).card (Y ∩ front n z).card with l|l
    · have b := Nat.mul_le_mul_left (r-d) l
      have dy := Nat.mul_le_mul_right (Y ∩ front n z).card hd
      have dx := Nat.mul_le_mul_right (X ∩ front n z).card hd
      rw [Nat.sub_mul,Nat.sub_mul] at b
      rw [Nat.sub_mul] at h
      omega
    · have b := Nat.mul_le_mul_left d l
      rw [Nat.sub_mul] at h
      omega
  refine mem_walk.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,z,hz,?_⟩
  rw [seg zm X,fx.1,seg zm Y,Nat.mul_add,Nat.mul_add] at h
  have b := fy.before hr lt
  have tot : r*i = d*i+(r-d)*i := by rw [← Nat.add_mul,Nat.add_sub_of_le hd]
  have yb := Nat.mul_le_mul_left (r-d) b.le
  have tc := tail_card zm hz
  rw [Nat.mul_sub]
  omega
end EF.Tail
