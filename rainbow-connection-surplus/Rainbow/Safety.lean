module

public import Rainbow.Marks

@[expose] public section

namespace Rainbow
noncomputable section
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def near (i : ℕ) (x : V) := univ.filter fun y =>
  x ≠ y ∧ ¬ G.Adj x y ∧ (witnesses G x y).card ≤ K i ^ 2

lemma near_symm {i x y} (hy : y ∈ near G i x) : x ∈ near G i y := by
  obtain ⟨_,hne,hn,hk⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ _,hne.symm,fun h => hn h.symm,by
    simpa [witnesses,inter_comm] using hk⟩

/-- The cut properties used by the independent repair argument. -/
structure Good (f : V → Bool) : Prop where
  few : ∀ i, (defects G f i).card ≤ K i ^ 9
  light : ∀ i, ∀ x y, y ∈ near G i x → f x = f y →
    (near G i x).card ≤ K i ^ 6 ∧ ∀ w,
    (near G i w ∩ G.neighborFinset x).card ≤ K i ^ 9 ∨
    (near G i w \ G.neighborFinset x).card ≤ K i ^ 9

def both (x : V) (S : Finset V) :=
  S.image (fun v => (x,v)) ∪ S.image (fun v => (v,x))

omit [Fintype V] in
lemma both_size (x : V) (S : Finset V) : (both x S).card ≤ 2*S.card := by
  unfold both
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] in
lemma both_mem {x y : V} {S : Finset V} (hy : y ∈ S) :
    (x,y) ∈ both x S ∧ (y,x) ∈ both x S :=
  ⟨mem_union_left _ (mem_image_of_mem (fun v => (x,v)) hy),
    mem_union_right _ (mem_image_of_mem (fun v => (v,x)) hy)⟩

lemma risk_bound (i : ℕ) (x w : V) (hl : (near G (i+3) x).card ≤ K (i+3)^6)
    (hs : (near G (i+3) w ∩ G.neighborFinset x).card ≤ 3*K (i+3)^9) :
    (risk G i s(x,w)).card ≤ 8*K i ^ 72 := by
  classical
  let A := near G (i+3) x
  let B := near G (i+3) w ∩ G.neighborFinset x
  have sub : risk G i s(x,w) ⊆ both x A ∪ both w B := by
    rintro ⟨a,b⟩ hz
    obtain ⟨hm,hk,v,hv,he⟩ := mem_filter.mp hz
    obtain ⟨_,hne,hn⟩ := mem_filter.mp hm
    have hab : b ∈ near G (i+3) a := mem_filter.mpr ⟨mem_univ _,hne,hn,by
      rw [K_three,← pow_mul]; exact hk⟩
    have hba := near_symm G hab
    obtain ⟨ha,hb⟩ := (mem_witnesses G).mp hv
    change s(a,v) = s(x,w) ∨ s(b,v) = s(x,w) at he
    rcases he with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (both_mem hab).1
      · exact mem_union_right _ (both_mem (mem_inter.mpr
          ⟨hab,(G.mem_neighborFinset _ _).mpr hb.symm⟩)).1
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (both_mem hba).2
      · exact mem_union_right _ (both_mem (mem_inter.mpr
          ⟨hba,(G.mem_neighborFinset _ _).mpr ha.symm⟩)).2
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (both_size _ _) (both_size _ _)).trans
  have hk : K (i+3)^6 ≤ K (i+3)^9 := Nat.pow_le_pow_right (K_pos _) (by decide)
  have eq : K (i+3)^9 = K i ^ 72 := by rw [K_three,← pow_mul]
  unfold A B
  omega

lemma safe_choice {f : V → Bool} (good : Good G f) (i : ℕ) (z : V × V)
    (hz : z ∈ defects G f i) (w : V) :
    (risk G i s(z.1,w)).card ≤ 8*K i ^ 72 ∨ (risk G i s(z.2,w)).card ≤ 8*K i ^ 72 := by
  obtain ⟨hm,hd,hk⟩ := mem_filter.mp hz
  obtain ⟨_,hne,hn⟩ := mem_filter.mp hm
  have hxy : z.2 ∈ near G (i+3) z.1 := mem_filter.mpr
    ⟨mem_univ _,hne,hn,hk.trans (Nat.pow_le_pow_left (K_mono (by omega)) _)⟩
  obtain ⟨hx,h1⟩ := good.light _ _ _ hxy hd
  obtain ⟨hy,h2⟩ := good.light _ _ _ (near_symm G hxy) hd.symm
  let T := near G (i+3) w
  have hsmall : (witnesses G z.1 z.2).card ≤ K (i+3)^9 :=
    hk.trans ((Nat.pow_le_pow_left (K_mono (by omega : i ≤ i+3)) _).trans
      (Nat.pow_le_pow_right (K_pos _) (by decide)))
  rcases h1 w with h|h
  · left; apply risk_bound G _ _ _ hx; omega
  rcases h2 w with h'|h'
  · right; apply risk_bound G _ _ _ hy; omega
  left
  apply risk_bound G _ _ _ hx
  have sub : T ∩ G.neighborFinset z.1 ⊆
      (T \ G.neighborFinset z.2) ∪ witnesses G z.1 z.2 := by
    intro v hv
    obtain ⟨ht,ha⟩ := mem_inter.mp hv
    by_cases hb : v ∈ G.neighborFinset z.2
    · exact mem_union_right _ (mem_inter.mpr ⟨ha,hb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hb⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add h' hsmall).trans (by omega)))

theorem from_good (ho : Ore G 1024) {f : V → Bool} (good : Good G f) : TwoRainbow G := by
  let pick := fun (i : ℕ) (z : V × V) (w : V) =>
    if (risk G i s(z.1,w)).card ≤ 8*K i ^ 72 then s(z.1,w) else s(z.2,w)
  let M := fun i => (defects G f i).biUnion fun z =>
    (witnesses G z.1 z.2).image (pick i z)
  apply from_marks G M ho f good.few
  · intro i
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ defects G f i, K i ^ 2 :=
        sum_le_sum fun z hz => card_image_le.trans (mem_filter.mp hz).2.2
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        apply (Nat.mul_le_mul_right _ (good.few i)).trans
        rw [← pow_add]
  · intro i e he
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp he
    obtain ⟨w,_,rfl⟩ := mem_image.mp hw
    unfold pick
    split
    · assumption
    · rename_i hn
      exact (safe_choice G good i z hz w).resolve_left hn
  · intro i z hz w hw
    have hh : pick i z w ∈ M i := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hw⟩
    unfold pick at hh
    split at hh
    · exact .inl hh
    · exact .inr hh
