module

public import BryantHorsley.Repack

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset BryantHorsley.Graph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : Finset V} {B : PSTS V}

omit [DecidableEq V] in
/-- Insert exactly `T` after a repacking with old vertex set `U`. -/
def RepackInsert (U : Finset V) (B : PSTS V) (T : Finset V) : Prop := by
  classical
  exact ∃ C D : PSTS V, Repacking U B C ∧ T ∈ D.blocks ∧ D.blocks.erase T = C.blocks

/-- Insert a block with one old vertex, and require that vertex to lie in `Q`. -/
def RepackInsertOne (U Q : Finset V) (B : PSTS V) : Prop :=
  ∃ T : Finset V, RepackInsert U B T ∧ PSTS.blockType U T = 1 ∧ (T ∩ Q).Nonempty

private theorem triangle_insert {C : PSTS V} (h : Repacking U B C) {a x y : V}
    (hax : C.leave.Adj a x) (hay : C.leave.Adj a y) (hxy : C.leave.Adj x y) :
    RepackInsert U B {a,x,y} := by
  let T : Finset V := {a,x,y}
  have hc : T.card = 3 := by simp [T, hax.ne, hay.ne, hxy.ne]
  have hfree : ∀ ⦃p q⦄, p ∈ T → q ∈ T → p ≠ q → C.leave.Adj p q := by
    intro p q hp hq hpq
    simp only [T, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | assumption | exact hax.symm | exact hay.symm | exact hxy.symm
  have hfresh : T ∉ C.blocks := fun ht => hax.2 ⟨T, ht, by simp [T], by simp [T]⟩
  have hblocks : (C.insertBlock T hc hfree).blocks = insert T C.blocks := by
    ext t
    simp [PSTS.insertBlock]
  refine ⟨C, C.insertBlock T hc hfree, h, hblocks ▸ mem_insert_self T C.blocks, ?_⟩
  ext t
  simp only [hblocks, mem_erase, mem_insert]
  by_cases ht : t = T
  · subst t; simp [hfresh, T]
  · simp [show t ≠ ({a,x,y} : Finset V) from ht, ht]

private theorem insert_one_of_triple {Q : Finset V} {a x y : V}
    (ha : a ∈ U) (hq : a ∈ Q) (hx : x ∉ U) (hy : y ∉ U)
    (hi : RepackInsert U B {a,x,y}) : RepackInsertOne U Q B := by
  refine ⟨_, hi, ?_, ⟨a, by simp [hq]⟩⟩
  let T : Finset V := {a,x,y}
  change PSTS.blockType U T = 1
  have he (d : DecidableEq V) : (letI := d; T ∩ U) = {a} := by
    ext t
    simp only [T, mem_inter, mem_insert, mem_singleton]
    aesop
  unfold PSTS.blockType
  rw [he, card_singleton]

private theorem insert_after_repacking {Q : Finset V} {C : PSTS V}
    (h : Repacking U B C) : RepackInsertOne U Q C → RepackInsertOne U Q B := by
  rintro ⟨T, ⟨E, D, hCE, hT, he⟩, ht, hq⟩
  exact ⟨T, ⟨E, D, h.trans hCE, hT, he⟩, ht, hq⟩

omit [Fintype V] [DecidableEq V] in
private theorem old_ne_new {a x : V} (ha : a ∈ U) (hx : x ∉ U) : a ≠ x :=
  fun e => hx (e ▸ ha)

/-- Lemma 6.1: switch at `z` to complete one of the two triangles. -/
theorem lemma6_1 {a b y z z' : V} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (hy : y ∉ U) (hz' : z' ∉ U)
    (haz : B.leave.Adj a z) (hbz : B.leave.Adj b z)
    (haz' : B.leave.Adj a z') (hbz' : B.leave.Adj b z')
    (hzy : B.leave.Adj z y) (hzz' : z ≠ z') :
    RepackInsert U B {a,z,z'} ∨ RepackInsert U B {b,z,z'} := by
  classical
  by_cases h : B.leave.Adj z z'
  · exact Or.inl (triangle_insert (Repacking.refl U B) haz haz' h)
  have hyy' : y ≠ z' := fun e => h (e ▸ hzy)
  let C := B.switchFrom y z' z
  have hr : Repacking U B C := B.switchFrom_repacking hy hz' z
  obtain ⟨t, _, _, _, _, _, rule⟩ := B.switchFrom_endpoint_rule hyy' hzy.ne hzz' hzy h
  have hzz : C.leave.Adj z z' := by
    exact (rule z z' hzy.ne hzz').mpr (by simpa [PSTS.switchPerm_right] using hzy)
  have keep (p : V) (hp : p ∈ U) (hpz : B.leave.Adj p z) (hpz' : B.leave.Adj p z')
      (hpt : p ≠ t) : C.leave.Adj p z ∧ C.leave.Adj p z' := by
    have hpy := old_ne_new hp hy
    have hpz'' := old_ne_new hp hz'
    exact ⟨(B.switchFrom_leave_outside hpy hpz'' hzy.ne hzz').mpr hpz,
      (rule p z' hpy hpz'').mpr (by simpa [hpz.ne, hpt] using hpz')⟩
  by_cases hat : a = t
  · have h := keep b hb hbz hbz' (fun e => hab (hat.trans e.symm))
    exact Or.inr (triangle_insert hr h.1 h.2 hzz)
  · have h := keep a ha haz haz' hat
    exact Or.inl (triangle_insert hr h.1 h.2 hzz)

/-- The three subgraphs in Lemma 6.2. `z` sees all three old vertices in
all patterns, as assumed in `lemma6_2` along with the edge `xy`.
In II and III every pair has a second common neighbor:
one shared vertex in II, three separate witnesses in III. -/
def MovePattern (G : SimpleGraph V) (U : Finset V) (a b c x y z : V) : Prop :=
  (∃ v, v ∉ U ∧ v ≠ x ∧ v ≠ z ∧ G.Adj a v ∧ G.Adj b v ∧ G.Adj c y) ∨
  (∃ v, v ∉ U ∧ v ≠ x ∧ v ≠ z ∧ G.Adj a v ∧ G.Adj b v ∧ G.Adj c v) ∨
  (∃ p q r, p ∉ U ∧ q ∉ U ∧ r ∉ U ∧
    p ≠ x ∧ q ≠ x ∧ r ≠ x ∧ p ≠ z ∧ q ≠ z ∧ r ≠ z ∧
    G.Adj a p ∧ G.Adj b p ∧ G.Adj a q ∧ G.Adj c q ∧ G.Adj b r ∧ G.Adj c r)

/-- Lemma 6.2: any of the three displayed subgraphs gives an insertion.
The hypotheses allow witnesses to coincide where the proof needs no distinction. -/
theorem lemma6_2 {Q : Finset V} (hQU : Q ⊆ U) {a b c x y z : V}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∉ U) (hy : y ∉ U) (hz : z ∉ U)
    (hzx : z ≠ x) (hzy : z ≠ y) (hyx : B.leave.Adj y x)
    (haz : B.leave.Adj a z) (hbz : B.leave.Adj b z) (hcz : B.leave.Adj c z)
    (hpat : MovePattern B.leave U a b c x y z) : RepackInsertOne U Q B := by
  classical
  have finish {C : PSTS V} (hr : Repacking U B C) {i j v : V}
      (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hv : v ∉ U) (hvz : v ≠ z)
      (hiz : C.leave.Adj i z) (hjz : C.leave.Adj j z)
      (hiv : C.leave.Adj i v) (hjv : C.leave.Adj j v) (hzy' : C.leave.Adj z y) :
      RepackInsertOne U Q B := by
    apply insert_after_repacking hr
    rcases lemma6_1 (hQU hi) (hQU hj) hij hy hv hiz hjz hiv hjv hzy' hvz.symm with h | h
    · exact insert_one_of_triple (hQU hi) hi hz hv h
    · exact insert_one_of_triple (hQU hj) hj hz hv h
  obtain ⟨C, hr, t, hgain, keepZ, keep⟩ :
      ∃ (C : PSTS V), Repacking U B C ∧ ∃ t : V, C.leave.Adj z y ∧
        (∀ p ∈ Q, p ≠ t → B.leave.Adj p z → C.leave.Adj p z) ∧
        (∀ p ∈ Q, ∀ v, v ≠ x → v ≠ z → B.leave.Adj p v → C.leave.Adj p v) := by
    by_cases h : B.leave.Adj y z
    · exact ⟨B, Repacking.refl U B, y, h.symm, fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    obtain ⟨t, _, _, _, _, _, rule⟩ := B.switchFrom_endpoint_rule hzx.symm hyx.ne hzy.symm hyx h
    refine ⟨B.switchFrom x z y, B.switchFrom_repacking hx hz y, t, ?_, ?_, ?_⟩
    · exact ((rule y z hyx.ne hzy.symm).mpr (by simpa [PSTS.switchPerm_right] using hyx)).symm
    · intro p hp hpt hpz
      exact (rule p z (old_ne_new (hQU hp) hx) (old_ne_new (hQU hp) hz)).mpr
        (by simpa [old_ne_new (hQU hp) hy, hpt] using hpz)
    · intro p hp v hvx hvz hpv
      exact (B.switchFrom_leave_outside (old_ne_new (hQU hp) hx)
        (old_ne_new (hQU hp) hz) hvx hvz).mpr hpv
  have pairs (common : ∀ i j, (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c) →
      ∃ v, v ∉ U ∧ v ≠ x ∧ v ≠ z ∧ B.leave.Adj i v ∧ B.leave.Adj j v) :
      RepackInsertOne U Q B := by
    have usePair {i j : V} (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j)
        (hit : i ≠ t) (hjt : j ≠ t) (hiz : B.leave.Adj i z) (hjz : B.leave.Adj j z)
        (hpair : (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) :
        RepackInsertOne U Q B := by
      obtain ⟨v, hv, hvx, hvz, hiv, hjv⟩ := common i j hpair
      exact finish hr hi hj hij hv hvz (keepZ i hi hit hiz) (keepZ j hj hjt hjz)
        (keep i hi v hvx hvz hiv) (keep j hj v hvx hvz hjv) hgain
    by_cases hat : a = t
    · exact usePair hb hc hbc (fun e => hab (hat.trans e.symm))
        (fun e => hac (hat.trans e.symm)) hbz hcz (Or.inr (Or.inr ⟨rfl,rfl⟩))
    by_cases hbt : b = t
    · exact usePair ha hc hac hat (fun e => hbc (hbt.trans e.symm)) haz hcz (Or.inr (Or.inl ⟨rfl,rfl⟩))
    exact usePair ha hb hab hat hbt haz hbz (Or.inl ⟨rfl,rfl⟩)
  rcases hpat with ⟨v, hv, hvx, hvz, hav, hbv, hcy⟩ | ⟨v, hv, hvx, hvz, hav, hbv, hcv⟩ |
    ⟨p,q,r,hp,hq,hrs,hpx,hqx,hrx,hpz,hqz,hrz,hap,hbp,haq,hcq,hbr,hcr⟩
  · by_cases hct : c = t
    · exact finish hr ha hb hab hv hvz
        (keepZ a ha (fun e => hac (e.trans hct.symm)) haz)
        (keepZ b hb (fun e => hbc (e.trans hct.symm)) hbz)
        (keep a ha v hvx hvz hav) (keep b hb v hvx hvz hbv) hgain
    · exact insert_one_of_triple (hQU hc) hc hz hy
        (triangle_insert hr (keepZ c hc hct hcz) (keep c hc y hyx.ne hzy.symm hcy) hgain)
  · apply pairs
    rintro i j (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    all_goals exact ⟨v, hv, hvx, hvz, by assumption, by assumption⟩
  · apply pairs
    rintro i j (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨p,hp,hpx,hpz,hap,hbp⟩
    · exact ⟨q,hq,hqx,hqz,haq,hcq⟩
    · exact ⟨r,hrs,hrx,hrz,hbr,hcr⟩

#print axioms lemma6_1
#print axioms lemma6_2

-- The two small configuration checks take place on the four labels of `Q`,
-- not on a finite approximation of the ambient partial triple system.
private theorem twoThreeCheck : ∀ Y Z : Finset (Fin 4), Y.card = 2 → 3 ≤ Z.card →
    (Y ∩ Z).card ≤ 1 → (univ \ Y) ⊆ Z ∧ (Y ∩ Z).Nonempty ∧ (univ \ Y).card = 2 := by
  decide +kernel

private theorem fourThreeCheck : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ({j,k,l} : Finset (Fin 4)) ⊆ univ.erase i ∧
    ({j,k} : Finset (Fin 4)) ⊆ univ.erase l ∧
    ({j,l} : Finset (Fin 4)) ⊆ univ.erase k ∧
    ({k,l} : Finset (Fin 4)) ⊆ univ.erase j := by
  decide +kernel

private theorem takeDistinct {α : Type*} (S : Finset α) {n : ℕ} (h : n ≤ S.card) :
    ∃ f : Fin n ↪ α, ∀ i, f i ∈ S := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
  let e : {a // a ∈ T} ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hT)
  exact ⟨e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => hTS (e.symm i).2⟩

private theorem pair_of_card {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  obtain ⟨f, hf⟩ := takeDistinct S h
  exact ⟨f 0, hf 0, f 1, hf 1, fun he => by simpa using f.injective he⟩

private theorem triple_of_card {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨f, hf⟩ := takeDistinct S h
  refine ⟨f 0, hf 0, f 1, hf 1, f 2, hf 2, ?_, ?_, ?_⟩ <;>
    intro he <;> simpa using f.injective he

/-- Lemma 6.3: a new-new leave edge and enough cross incidences at four old
vertices permit an insertion through one of the four. -/
theorem lemma6_3 {Q : Finset V} (hQU : Q ⊆ U) (hQ : Q.card = 4) {x y : V}
    (hx : x ∉ U) (hy : y ∉ U) (hxy : B.leave.Adj x y)
    (hcount : 2 * (Uᶜ : Finset V).card + 2 ≤
      ∑ a ∈ Q, (neighborsWithin B.leave Uᶜ a).card) : RepackInsertOne U Q B := by
  classical
  let W := (Uᶜ : Finset V)
  let e : {a // a ∈ Q} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hQ)
  let a (i : Fin 4) : V := (e.symm i).1
  have ha (i : Fin 4) : a i ∈ Q := (e.symm i).2
  have ainj : Function.Injective a := fun _ _ h => e.symm.injective (Subtype.ext h)
  let N (v : V) : Finset (Fin 4) := univ.filter fun i => B.leave.Adj (a i) v
  have mn {i v} : i ∈ N v ↔ B.leave.Adj (a i) v := by simp [N]
  let d (v : V) := (N v).card
  have d4 (v : V) : d v ≤ 4 := by simpa using Finset.card_le_univ (N v)
  have cross : ∑ v ∈ W, d v = ∑ b ∈ Q, (neighborsWithin B.leave W b).card := by
    have row (v : V) : d v = ∑ b ∈ Q, if B.leave.Adj b v then 1 else 0 := by
      have he : (N v).map ⟨a, ainj⟩ = Q.filter (fun b => B.leave.Adj b v) := by
        ext b
        simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨ha i, mn.mp hi⟩
        · intro ⟨hb, hbv⟩
          exact ⟨e ⟨b,hb⟩, mn.mpr (by simpa [a] using hbv), by simp [a]⟩
      change (N v).card = _
      rw [← Finset.card_map (f := ⟨a, ainj⟩) (s := N v), he, Finset.sum_boole]
      simp
    simp only [row]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_boole]
    rfl
  have total : 2 * W.card + 2 ≤ ∑ v ∈ W, d v := by rwa [cross]
  -- Orient the edge so that `y` has the larger cross-degree.
  suffices oriented : ∀ {x y : V}, x ∉ U → y ∉ U → B.leave.Adj x y → d x ≤ d y →
      RepackInsertOne U Q B by
    rcases le_total (d x) (d y) with h | h
    · exact oriented hx hy hxy h
    · exact oriented hy hx hxy.symm h
  intro x y hx hy hxy horder
  by_contra no
  have xy0 : (N x ∩ N y).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hix,hiy⟩ := mem_inter.mp hi
    exact no (insert_one_of_triple (hQU (ha i)) (ha i) hx hy
      (triangle_insert (Repacking.refl U B) (mn.mp hix) (mn.mp hiy) hxy))
  have xy4 : d x + d y ≤ 4 := by
    have hh := Finset.card_union_add_card_inter (N x) (N y)
    have hu := Finset.card_le_univ (N x ∪ N y)
    simp only [Fintype.card_fin] at hu
    dsimp [d]
    omega
  let S := (W.erase x).erase y
  have hxW : x ∈ W := by simpa [W] using hx
  have hyW : y ∈ W.erase x := mem_erase.mpr ⟨hxy.ne.symm, by simpa [W] using hy⟩
  have hScard : S.card + 2 = W.card := by
    have h₁ := Finset.card_erase_add_one hxW
    have h₂ := Finset.card_erase_add_one hyW
    dsimp [S]
    omega
  have split : (∑ v ∈ S, d v) + d y + d x = ∑ v ∈ W, d v := by
    rw [← Finset.sum_erase_add W d hxW, ← Finset.sum_erase_add (W.erase x) d hyW]
  have outside {v : V} (hv : v ∈ S) : v ∉ U ∧ v ≠ x ∧ v ≠ y := by
    obtain ⟨hvy, hv⟩ := mem_erase.mp hv
    obtain ⟨hvx, hv⟩ := mem_erase.mp hv
    exact ⟨by simpa [W] using hv, hvx, hvy⟩
  have overlap {v : V} (hv : v ∈ S) : (N y ∩ N v).card ≤ 1 := by
    by_contra h
    obtain ⟨i, hi, j, hj, hij⟩ := pair_of_card (show 2 ≤ (N y ∩ N v).card by omega)
    obtain ⟨hiy,hiv⟩ := mem_inter.mp hi
    obtain ⟨hjy,hjv⟩ := mem_inter.mp hj
    obtain ⟨hvU, _, hvy⟩ := outside hv
    rcases lemma6_1 (hQU (ha i)) (hQU (ha j)) (fun h => hij (ainj h)) hx hvU
      (mn.mp hiy) (mn.mp hjy) (mn.mp hiv) (mn.mp hjv) hxy.symm hvy.symm with h | h
    · exact no (insert_one_of_triple (hQU (ha i)) (ha i) hy hvU h)
    · exact no (insert_one_of_triple (hQU (ha j)) (ha j) hy hvU h)
  by_cases hhigh : 3 ≤ d y
  · have small : ∀ v ∈ S, d v ≤ 2 := by
      intro v hv
      have hh := Finset.card_union_add_card_inter (N y) (N v)
      have hu := Finset.card_le_univ (N y ∪ N v)
      have hi := overlap hv
      simp only [Fintype.card_fin] at hu
      dsimp [d] at *
      omega
    have bnd : ∑ v ∈ S, d v ≤ S.card * 2 := by
      simpa using Finset.sum_le_sum (g := fun _ => 2) small
    omega
  -- A bound of two per column, plus one for each degree ≥ 3 and another
  -- for each degree 4, is valid even for columns of degree zero or one.
  let H := S.filter fun v => 3 ≤ d v
  let F := S.filter fun v => 4 ≤ d v
  have bnd : ∑ v ∈ S, d v ≤ S.card * 2 + H.card + F.card := by
    calc
      _ ≤ ∑ v ∈ S, (2 + (if 3 ≤ d v then 1 else 0) + (if 4 ≤ d v then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro v _
        have h := d4 v
        split <;> split <;> omega
      _ = _ := by simp [H, F, Finset.sum_add_distrib, Finset.sum_boole]
  have high_mem {v} (hv : v ∈ H) : v ∈ S ∧ 3 ≤ d v := mem_filter.mp hv
  have full_mem {v} (hv : v ∈ F) : v ∈ S ∧ 4 ≤ d v := mem_filter.mp hv
  have finish {i j k : Fin 4} {z : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hz : z ∈ S) (hi : i ∈ N z) (hj : j ∈ N z) (hk : k ∈ N z)
      (hp : MovePattern B.leave U (a i) (a j) (a k) x y z) : False := by
    obtain ⟨hzU,hzx,hzy⟩ := outside hz
    exact no (lemma6_2 hQU (ha i) (ha j) (ha k) (fun h => hij (ainj h))
      (fun h => hik (ainj h)) (fun h => hjk (ainj h)) hx hy hzU hzx hzy hxy.symm
      (mn.mp hi) (mn.mp hj) (mn.mp hk) hp)
  by_cases hy2 : d y = 2
  · have f0 : F.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv, hfour⟩ := full_mem hv
      have hi := overlap hv
      have hh := Finset.card_union_add_card_inter (N y) (N v)
      have hu := Finset.card_le_univ (N y ∪ N v)
      simp only [Fintype.card_fin] at hu
      change 4 ≤ (N v).card at hfour
      change (N y).card = 2 at hy2
      omega
    obtain ⟨z,hz,v,hv,hzv⟩ := pair_of_card (show 2 ≤ H.card by omega)
    obtain ⟨hzS,hzd⟩ := high_mem hz
    obtain ⟨hvS,hvd⟩ := high_mem hv
    obtain ⟨hsz,⟨k,hk⟩,hs2⟩ := twoThreeCheck (N y) (N z) hy2 hzd (overlap hzS)
    obtain ⟨hsv,_,_⟩ := twoThreeCheck (N y) (N v) hy2 hvd (overlap hvS)
    obtain ⟨i,hi,j,hj,hij⟩ := pair_of_card (show 2 ≤ (univ \ N y).card by omega)
    obtain ⟨hky,hkz⟩ := mem_inter.mp hk
    have hik : i ≠ k := fun e => (mem_sdiff.mp hi).2 (e ▸ hky)
    have hjk : j ≠ k := fun e => (mem_sdiff.mp hj).2 (e ▸ hky)
    exact finish hij hik hjk hzS (hsz hi) (hsz hj) hkz (Or.inl
      ⟨v,(outside hvS).1,(outside hvS).2.1,hzv.symm,mn.mp (hsv hi),mn.mp (hsv hj),mn.mp hky⟩)
  have excess : 4 ≤ H.card + F.card := by omega
  have typeII {z v : V} (hz : z ∈ S) (hv : v ∈ S) (hvz : v ≠ z)
      (hzd : 3 ≤ d z) (hsub : N z ⊆ N v) : False := by
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := triple_of_card hzd
    exact finish hij hik hjk hz hi hj hk (Or.inr (Or.inl
      ⟨v,(outside hv).1,(outside hv).2.1,hvz,mn.mp (hsub hi),mn.mp (hsub hj),mn.mp (hsub hk)⟩))
  by_cases hF : F.Nonempty
  · obtain ⟨v,hv⟩ := hF
    have hvH : v ∈ H := mem_filter.mpr ⟨(full_mem hv).1, by have := (full_mem hv).2; omega⟩
    have hFH : F ⊆ H := by
      intro q hq
      obtain ⟨hs,hd⟩ := full_mem hq
      exact mem_filter.mpr ⟨hs, by omega⟩
    have hf := card_le_card hFH
    have hH2 : 2 ≤ H.card := by omega
    have he : 0 < (H.erase v).card := by rw [Finset.card_erase_of_mem hvH]; omega
    obtain ⟨z,hz⟩ := card_pos.mp he
    obtain ⟨hzv,hzH⟩ := mem_erase.mp hz
    have hvN : N v = univ := Finset.eq_univ_of_card (N v) (by simpa [d] using
      (show d v = 4 from le_antisymm (d4 v) (full_mem hv).2))
    exact typeII (high_mem hzH).1 (full_mem hv).1 hzv.symm (high_mem hzH).2
      (by rw [hvN]; exact subset_univ _)
  have f0 : F.card = 0 := by simpa [Finset.card_pos] using hF
  obtain ⟨p,hp⟩ := takeDistinct H (n := 4) (by omega)
  have hs (i : Fin 4) : p i ∈ S := (high_mem (hp i)).1
  have hd (i : Fin 4) : 3 ≤ d (p i) := (high_mem (hp i)).2
  have shape (i : Fin 4) : ∃ m : Fin 4, N (p i) = univ.erase m := by
    have hlt : d (p i) < 4 := by
      by_contra hh
      exact hF ⟨p i, mem_filter.mpr ⟨hs i, by omega⟩⟩
    have hcard : (N (p i)).card = 3 := by have := hd i; change d (p i) = 3; omega
    have hcs : (univ \ N (p i)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard]
    obtain ⟨m,hm⟩ := card_eq_one.mp hcs
    refine ⟨m, ?_⟩
    ext j
    have hj : j ∈ univ \ N (p i) ↔ j = m := by rw [hm, mem_singleton]
    simp only [mem_sdiff, mem_univ, true_and] at hj
    simp only [mem_erase, mem_univ, and_true]
    tauto
  choose m hm using shape
  have mi : Function.Injective m := by
    intro i j he
    by_contra hne
    have hn : N (p i) = N (p j) := by rw [hm i, hm j, he]
    exact typeII (hs i) (hs j) (fun h => hne (p.injective h.symm)) (hd i) hn.le
  have ne {i j : Fin 4} (h : i ≠ j) : m i ≠ m j := fun e => h (mi e)
  have np {i j : Fin 4} (h : i ≠ j) : p i ≠ p j := fun e => h (p.injective e)
  obtain ⟨h0,h3,h2,h1⟩ := fourThreeCheck (m 0) (m 1) (m 2) (m 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
  have h0' : ({m 1,m 2,m 3} : Finset (Fin 4)) ⊆ N (p 0) := by rw [hm 0]; exact h0
  have h3' : ({m 1,m 2} : Finset (Fin 4)) ⊆ N (p 3) := by rw [hm 3]; exact h3
  have h2' : ({m 1,m 3} : Finset (Fin 4)) ⊆ N (p 2) := by rw [hm 2]; exact h2
  have h1' : ({m 2,m 3} : Finset (Fin 4)) ⊆ N (p 1) := by rw [hm 1]; exact h1
  exact finish (i := m 1) (j := m 2) (k := m 3)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (hs 0)
    (h0' (by simp)) (h0' (by simp)) (h0' (by simp)) (Or.inr (Or.inr
    ⟨p 3,p 2,p 1,(outside (hs 3)).1,(outside (hs 2)).1,(outside (hs 1)).1,
      (outside (hs 3)).2.1,(outside (hs 2)).2.1,(outside (hs 1)).2.1,
      np (by decide),np (by decide),np (by decide),mn.mp (h3' (by simp)),mn.mp (h3' (by simp)),
      mn.mp (h2' (by simp)),mn.mp (h2' (by simp)),mn.mp (h1' (by simp)),mn.mp (h1' (by simp))⟩))

#print axioms lemma6_3

end BryantHorsley
