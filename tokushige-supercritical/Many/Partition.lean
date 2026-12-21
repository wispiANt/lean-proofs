module

public import Many.Rank
public import Mathlib.Data.Fintype.Perm

@[expose] public section


open Finset
namespace EF
variable {n r d k : ℕ} {A B : Family n}

def covers (B : Family n) := ∀ x : Fin n, ∃ Y ∈ B, x ∈ Y
def safeO (r : ℕ) (A : Family n) := ∀ B ⊆ A, B.card ≤ r → ¬ covers B

lemma safe_dual (h : admissible r 1 A) (hn : 0 < n) : safeO r (dual A) := by
  intro B hb hc cov
  obtain ⟨Y,hY,_⟩ := cov ⟨0,hn⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card B = B.card by simp)
  let f : Fin r → PointSet n := fun i =>
    if hi : i.val < B.card then (e.symm ⟨i.val,hi⟩).val else Y
  have hf (i) : f i ∈ dual A := by
    unfold f
    split
    · exact hb (Subtype.property _)
    · exact hb hY
  have b := (cross_iff hn _).mp h f hf
  have eq : univ.biUnion f = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨Z,hZ,hx⟩ := cov x
    let j := e ⟨Z,hZ⟩
    refine mem_biUnion.mpr ⟨⟨j.val,j.isLt.trans_le hc⟩,mem_univ _,?_⟩
    simpa [f,j.isLt,j] using hx
  rw [eq,card_univ,Fintype.card_fin] at b
  omega

lemma tile (d k : ℕ) (S : PointSet n) (hs : S.card = k*d) :
    ∃ B : Family n, B.card ≤ k ∧ (∀ Y ∈ B, Y.card = d ∧ Y ⊆ S) ∧
      ∀ x ∈ S, ∃ Y ∈ B, x ∈ Y := by
  induction k generalizing S with
  | zero =>
    have := card_eq_zero.mp (by simpa using hs : S.card = 0)
    exact ⟨∅,by simp [this]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨Y,hy,he⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
    obtain ⟨B,hb,hd,hx⟩ := ih (S \ Y) (by rw [card_sdiff_of_subset hy];omega)
    refine ⟨insert Y B,(card_insert_le _ _).trans (Nat.succ_le_succ hb),?_,?_⟩
    · intro Z hz
      rcases mem_insert.mp hz with rfl|h
      · exact ⟨he,hy⟩
      exact ⟨(hd Z h).1,(hd Z h).2.trans sdiff_subset⟩
    · intro x h
      by_cases hi : x ∈ Y
      · exact ⟨Y,mem_insert_self _ _,hi⟩
      obtain ⟨Z,hZ,hx⟩ := hx x (mem_sdiff.mpr ⟨h,hi⟩)
      exact ⟨Z,mem_insert_of_mem hZ,hx⟩

structure Partition (r d : ℕ) (B : Family n) : Prop where
  size : B.card ≤ r
  blocks : ∀ Y ∈ B, Y.card = d
  cover : covers B

lemma Partition.card (h : Partition r d B) (hn : n = r*d) (hd : 0 < d) :
    B.card = r := by
  have eq : B.biUnion id = univ := eq_univ_of_forall fun x => mem_biUnion.mpr (h.cover x)
  have le := (card_biUnion_le (s := B) (t := id)).trans
    (sum_le_sum (fun X hx => (h.blocks X hx).le))
  rw [eq,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at le
  exact le_antisymm h.size (Nat.le_of_mul_le_mul_right (hn.ge.trans le) hd)

lemma Partition.perm (h : Partition r d B) (e : Equiv.Perm (Fin n)) :
    Partition r d (relabel B e) := by
  refine ⟨card_image_le.trans h.size,?_,?_⟩
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    simpa using h.blocks X hx
  intro x
  obtain ⟨Y,hy,hx⟩ := h.cover (e.symm x)
  exact ⟨_,mem_image_of_mem (fun Z => Z.map e.toEmbedding) hy,
    mem_map.mpr ⟨_,hx,e.apply_symm_apply _⟩⟩

def visits (B : Family n) (X : PointSet n) :=
  ∑ e : Equiv.Perm (Fin n), if X ∈ relabel B e then 1 else 0

lemma visits_eq (B : Family n) {X Y : PointSet n} (h : X.card = Y.card) :
    visits B X = visits B Y := by
  obtain ⟨g,rfl⟩ := transport h
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro e
  have eq : X.map g.toEmbedding ∈ relabel B (g*e) ↔ X ∈ relabel B e := by
    simp only [relabel,mem_image]
    apply exists_congr
    intro Z
    have he : Z.map (g*e).toEmbedding = (Z.map e.toEmbedding).map g.toEmbedding := by
      rw [map_map]; rfl
    rw [he,(map_injective _).eq_iff]
  change _ = if X.map g.toEmbedding ∈ relabel B (g*e) then 1 else 0
  simp only [eq]

lemma average {X : PointSet n} (h : ∀ Y ∈ A, Y.card = X.card) (B : Family n) :
    ∑ e : Equiv.Perm (Fin n), (A ∩ relabel B e).card = A.card * visits B X := by
  calc
    _ = ∑ e : Equiv.Perm (Fin n), ∑ Y ∈ A, if Y ∈ relabel B e then 1 else 0 := by
      refine sum_congr rfl fun e _ => ?_
      simp
    _ = ∑ _Y ∈ A, visits B X := by
      rw [sum_comm]
      exact sum_congr rfl fun Y hy => visits_eq _ (h Y hy)
    _ = _ := by simp


lemma scaled (hr : 1 ≤ r) (hd : 0 < d) (hn : n = r*d) :
    r * (n-1).choose d = (r-1) * n.choose d := by
  have hd' : d ≤ n := hn.symm ▸ Nat.le_mul_of_pos_left d hr
  have e := Nat.choose_mul_succ_eq (n-1) d
  rw [Nat.sub_add_cancel (by omega),hn,show r*d-d = (r-1)*d by rw [Nat.sub_mul,one_mul]] at e
  subst n
  apply Nat.eq_of_mul_eq_mul_right hd
  simpa only [mul_left_comm,mul_comm,mul_assoc] using e

lemma hits (h : safeO r A) (b : Partition r d B) (hn : n = r*d)
    (hd : 0 < d) (hr : 0 < r) (ha : (n-1).choose d ≤ (rank A d).card) :
    (rank A d).card = (n-1).choose d ∧ (A ∩ B).card ≥ r-1 := by
  let U := (univ : PointSet n).powersetCard d
  let X := initial n d
  let M := Fintype.card (Equiv.Perm (Fin n))
  have hd' : d ≤ n := le_trans (Nat.le_mul_of_pos_left d hr) hn.ge
  have hx : X.card = d := initial_card hd'
  have full : n.choose d * visits B X = M * r := by
    have eq := average (A := U) (X := X)
      (fun Y hy => (mem_powersetCard.mp hy).2.trans hx.symm) B
    have eu : U.card = n.choose d := by simp [U]
    rw [← eu,← eq]
    calc
      _ = ∑ _ : Equiv.Perm (Fin n), r := by
        apply sum_congr rfl
        intro e _
        have sub : relabel B e ⊆ U := fun Y hy =>
          mem_powersetCard.mpr ⟨subset_univ _,(b.perm e).blocks Y hy⟩
        rw [inter_eq_right.mpr sub,(b.perm e).card hn hd]
      _ = _ := by simp [M]
  have pos : 0 < visits B X := Nat.pos_of_mul_pos_left (full.symm ▸
    (Nat.mul_pos (show 0 < M from Fintype.card_pos) hr) : 0 < n.choose d * visits B X)
  have goal : (n-1).choose d * visits B X = M*(r-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [← mul_assoc, scaled hr hd hn, mul_assoc, full]
    ac_rfl
  let g := fun e : Equiv.Perm (Fin n) => (rank A d ∩ relabel B e).card
  have le (e) : g e ≤ r-1 := by
    have ne : ¬ relabel B e ⊆ rank A d := fun sub =>
      h _ (sub.trans (filter_subset _ _)) (b.perm e).size (b.perm e).cover
    have lt := card_lt_card (show rank A d ∩ relabel B e ⊂ relabel B e from
      ⟨inter_subset_right,fun s => ne (s.trans inter_subset_left)⟩)
    rw [(b.perm e).card hn hd] at lt
    exact Nat.le_sub_one_of_lt lt
  have avg : ∑ e, g e = (rank A d).card * visits B X :=
    average (fun Y hy => (mem_filter.mp hy).2.trans hx.symm) B
  have tot : (∑ _ : Equiv.Perm (Fin n), (r-1)) = (n-1).choose d * visits B X := by simp [goal,M]
  have bound := sum_le_sum (s := univ) (fun e _ => le e)
  rw [avg,tot] at bound
  have exactCard := le_antisymm (Nat.le_of_mul_le_mul_right bound pos) ha
  refine ⟨exactCard,?_⟩
  have he : g 1 ≥ r-1 := by
    by_contra! hlt
    have hs := sum_lt_sum (s := univ) (fun e _ => le e) ⟨1,mem_univ _,hlt⟩
    rw [avg,tot,exactCard] at hs
    exact lt_irrefl _ hs
  have e1 : relabel B 1 = B := by
    have hh (Y : PointSet n) : Y.map (1 : Equiv.Perm (Fin n)).toEmbedding = Y := by
      ext x; simp; rfl
    ext Y; simp [relabel,hh]
  unfold g at he
  rw [e1] at he
  exact he.trans (card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl))

end EF
