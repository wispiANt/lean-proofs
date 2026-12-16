module

public import OrdinaryDiversity.MachineInput
public import OrdinaryDiversity.MachineGrowth

@[expose] public section

open Finset
namespace FranklWang.Slice
open Replay
variable {α : Type} [Fintype α] [DecidableEq α] {n t : ℕ} {F : Family n}

def indicator (e : α ↪ Fin n) (F : Family n) (t : ℕ) : Vec α t :=
  fun A => if A.val.map e ∈ F then 1 else 0

omit [DecidableEq α] in
theorem indicator_count (e : α ↪ Fin n) (hu : uniform F t) :
    ∑ A, indicator e F t A = (#(F.filter fun X => X ⊆ univ.map e) : ℝ) := by
  unfold indicator
  rw [sum_boole]
  congr 1
  apply card_bij (fun A _ => A.val.map e)
  · intro A h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,map_subset_map.mpr (subset_univ _)⟩
  · intro A _ B _ h
    exact Subtype.ext (map_injective e h)
  intro X h
  obtain ⟨hm,hs⟩ := mem_filter.mp h
  obtain ⟨Y,_,rfl⟩ := subset_map_iff.mp hs
  have he : #Y = t := by simpa using hu _ hm
  exact ⟨⟨Y,he⟩,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

theorem indicator_point (e : α ↪ Fin n) (hu : uniform F t) (i : α) :
    ∑ A, indicator e F t A * ({i} : Finset α).containsVec t A =
      (#((through F (e i)).filter fun X => X ⊆ univ.map e) : ℝ) := by
  rw [← indicator_count e (show uniform (through F (e i)) t from
    fun X h => hu X (mem_through.mp h).1)]
  apply sum_congr rfl
  intro A _
  simp only [indicator,containsVec_apply,singleton_subset_iff,mem_through,mem_map']
  split_ifs <;> simp_all

omit [Fintype α] [DecidableEq α] in
theorem indicator_disjoint (e : α ↪ Fin n) (hf : intersecting F)
    (A B : Rank α t) (hd : Disjoint A.val B.val) :
    indicator e F t A * indicator e F t B = 0 := by
  unfold indicator
  split_ifs with ha hb
  · obtain ⟨i,hi,hj⟩ := hf _ ha _ hb
    exact False.elim (disjoint_left.mp ((disjoint_map e).mpr hd) hi hj)
  all_goals simp

omit [Fintype α] [DecidableEq α] in
theorem indicator_mono (e : α ↪ Fin n) (F : Family n)
    (A : Rank α t) (B : Rank α (t+1)) (hs : A.val ⊆ B.val) :
    indicator e (up F t) t A ≤ indicator e (up F (t+1)) (t+1) B := by
  unfold indicator
  split_ifs with ha hb
  · exact le_rfl
  · obtain ⟨_,_,X,hx,h⟩ := mem_filter.mp ha
    exact False.elim (hb (mem_filter.mpr ⟨mem_univ _,by rw [card_map,Set.powersetCard.card_eq],
      X,hx,h.trans (map_subset_map.mpr hs)⟩))
  all_goals simp

theorem restricted_ekr (hf : intersecting F) (U : Finset (Fin n)) (hk : 0 < t)
    (hn : 2*t ≤ #U) : (#(layer F t U) : ℝ)/(#U).choose t ≤ 1/2 := by
  let m := #U
  let e := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have eq : univ.map e = U := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (U.equivFin.symm i).property
    intro hx
    exact ⟨U.equivFin ⟨x,hx⟩,mem_univ _,by simp [e]⟩
  let B : Family m := univ.filter fun X => X.map e ∈ up F t
  have hb : #B = #(layer F t U) := by
    apply card_bij (fun X _ => X.map e)
    · intro X h
      exact mem_filter.mpr ⟨(mem_filter.mp h).2,(map_subset_map.mpr (subset_univ _)).trans eq.subset⟩
    · exact fun X _ Y _ g => map_injective e g
    intro Y h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    rw [← eq] at hs
    obtain ⟨X,_,rfl⟩ := subset_map_iff.mp hs
    exact ⟨X,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩
  have hi : (B : Set (Finset (Fin m))).Intersecting := by
    intro X hx Y hy hd
    obtain ⟨i,ha,hb⟩ := up_intersecting hf _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    exact disjoint_left.mp ((disjoint_map e).mpr hd) ha hb
  have hu : uniform B t := by
    intro X h
    simpa using up_uniform _ (mem_filter.mp h).2
  have g := erdos_ko_rado hi hu (show t ≤ m/2 by unfold m; omega)
  have hm : 0 < m := by unfold m; omega
  have p := Nat.add_one_mul_choose_eq (m-1) (t-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel hk] at p
  have q : #B*2 ≤ m.choose t := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ ≤ m*((m-1).choose (t-1)*2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g)
      _ = m.choose t * (2*t) := by rw [← Nat.mul_assoc,p]; ac_rfl
      _ ≤ _ := by rw [Nat.mul_comm m]; exact Nat.mul_le_mul_left _ hn
  rw [← hb,div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : t ≤ #U))
      (by norm_num),one_mul]
  exact_mod_cast q

omit [DecidableEq α] in
theorem layer_eq (F : Family n) (e : α ↪ Fin n) (k : ℕ) :
    (∑ A, indicator e (up F k) k A) = (#(layer F k (univ.map e)) : ℝ) := by
  exact indicator_count e up_uniform

theorem layer_estimate {m : ℕ} (e : α ↪ Fin n) (he : Fintype.card α = m)
    (hf : intersecting F) (hk : 4 ≤ t) (hm : 2*t ≤ m)
    (spec : LayerEstimate α t) {b c : ℝ} (h : α → ℝ) (hb : 0 < b)
    (h₁ : b = (#(layer F t (univ.map e)) : ℝ)/m.choose t)
    (h₂ : c = (#(layer F (t+1) (univ.map e)) : ℝ)/m.choose (t+1))
    (hp : ∀ i : α, (#((through (up F t) (e i)).filter fun X => X ⊆ univ.map e) : ℝ)
      = (b + (1-prob m t)*h i) * (m-1).choose (t-1)) :
    ∃ (a : α → ℝ) (R T : ℝ), LayerInput univ h a m t b (c-b) R T := by
  subst m
  have hu : #(univ.map e) = Fintype.card α := by simp
  apply spec (indicator e (up F t) t) (indicator e (up F (t+1)) (t+1)) b c h hk hm hb
  · rw [h₁,← hu]
    exact restricted_ekr hf _ (by omega) (by omega)
  · rw [h₁,h₂,← hu]
    exact layer_density_mono _ _ (by omega)
  · intro A; unfold indicator; split <;> simp
  · intro A; unfold indicator; split <;> simp
  · exact indicator_disjoint e (up_intersecting hf)
  · exact indicator_mono e F
  · rw [layer_eq,h₁,div_mul_cancel₀ _]
    exact ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : t ≤ Fintype.card α))
  · rw [layer_eq,h₂,div_mul_cancel₀ _]
    exact ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ Fintype.card α))
  intro i
  rw [indicator_point e up_uniform]
  exact hp i

theorem whole_point (F : Family n) (hk : 4 ≤ t) (hn : 2*t ≤ n) (i : Fin n) :
    (#(through F i) : ℝ) =
      (wholeDen F t + (1-prob n t)*wholeVector F t i) * (n-1).choose (t-1) := by
  have count : #(through F i) + #(avoiding F i) = #F :=
    card_filter_add_card_filter_not (fun X => i ∈ X)
  have pp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pt : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have pd : 0 < ((n-1).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (show t ≤ n-1 by omega)
  have pf : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n)
  have p : 0 < prob n t := div_pos pt pp
  have ep : prob n t * n.choose t = ((n-1).choose (t-1) : ℝ) := by
    have e := Nat.add_one_mul_choose_eq (n-1) (t-1)
    rw [show n-1+1=n by omega,show t-1+1=t by omega] at e
    rw [prob,div_mul_eq_mul_div,div_eq_iff pp.ne',mul_comm,mul_comm _ (n:ℝ)]
    exact_mod_cast e.symm
  have eq : (1-prob n t) * n.choose t = ((n-1).choose t : ℝ) := by
    have g := Nat.choose_succ_left (n-1) t (show 0 < t by omega)
    rw [show n-1+1=n by omega] at g
    rw [sub_mul,one_mul,ep,sub_eq_iff_eq_add,add_comm]
    exact_mod_cast g
  rw [← ep,wholeVector]
  have W : wholeDen F t * n.choose t = (#F : ℝ) := div_mul_cancel₀ _ pf.ne'
  have D : delDen F t i * ((1-prob n t)*n.choose t) = (#(avoiding F i) : ℝ) := by
    rw [eq]; exact div_mul_cancel₀ _ pd.ne'
  have C : (#(through F i) : ℝ) + #(avoiding F i) = #F := by exact_mod_cast count
  rw [← mul_assoc,add_mul,mul_assoc (1 - _),div_mul_cancel₀ _ p.ne']
  linarith only [W,D,C]

theorem whole_estimate (hf : intersecting F) (hk : 4 ≤ t) (hn : 2*t < n)
    (spec : LayerEstimate (Fin n) t) (hb : 0 < wholeDen (up F t) t) :
    ∃ (a : Fin n → ℝ) (R T : ℝ), LayerInput univ (wholeVector (up F t) t) a n t
      (wholeDen (up F t) t) (wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t) R T := by
  apply layer_estimate (Function.Embedding.refl _) (Fintype.card_fin n) hf hk hn.le spec _ hb
  · simp [layer,wholeDen]
  · simp [layer,wholeDen]
  intro i
  simpa using whole_point (up F t) hk hn.le i

abbrev Deleted (i : Fin n) := {j : Fin n // j ≠ i}

theorem card_deleted (i : Fin n) : Fintype.card (Deleted i) = n-1 := by
  unfold Deleted; rw [Fintype.card_subtype_compl (· = i),Fintype.card_subtype_eq,Fintype.card_fin]

theorem deleted_ground (i : Fin n) :
    univ.map (Function.Embedding.subtype (· ≠ i)) = univ.erase i := by
  ext x
  simp [mem_map]

theorem delete_point (i j : Fin n) (hk : 4 ≤ t) (hn : 2*t < n) :
    (#(exclusive F j i) : ℝ) =
      (delDen F t i + (1-prob (n-1) t)*delVector F t i j)*((n-1)-1).choose (t-1) := by
  have hp : (t:ℝ) < ((n-1 : ℕ):ℝ) := by exact_mod_cast (show t < n-1 by omega)
  have hq := (Nat.cast_nonneg _).trans_lt hp
  have p : 0 < 1-prob (n-1) t := sub_pos.mpr ((div_lt_one hq).mpr hp)
  rw [delVector,mul_div_cancel₀ _ p.ne',add_sub_cancel,excDen,show n-1-1=n-2 by omega]
  exact (div_mul_cancel₀ _ (excDen_pos_den hk hn).ne').symm

theorem erase_transfer {i : Fin n} {h : Fin n → ℝ} {a : Deleted i → ℝ}
    {m : ℕ} {b δ R T : ℝ}
    (g : LayerInput univ (fun j : Deleted i => h j) a m t b δ R T) :
    ∃ ā : Fin n → ℝ, LayerInput (univ.erase i) h ā m t b δ R T := by
  let a' := fun x : Fin n => if p : x ≠ i then a ⟨x,p⟩ else 0
  have eq (x : Deleted i) : a' x = a x := dite_eq_left x.property
  have hs (f : Fin n → ℝ) : ∑ x ∈ univ.erase i, f x = ∑ x : Deleted i, f x :=
    sum_subtype _ (fun x => by simp) _
  refine ⟨a',?_,g.hb,g.hd,?_,?_,?_,?_,g.orth,?_⟩
  · rw [← g.hs,card_univ,card_deleted,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  · intro j hj
    have p := (mem_erase.mp hj).1
    rw [show a' j = a ⟨j,p⟩ from eq ⟨j,p⟩]; exact g.ha ⟨j,p⟩ (mem_univ _)
  · rw [hs]
    simp_rw [eq]
    exact g.ha0
  · rw [hs]
    exact g.hh0
  · rw [hs]
    exact g.spec
  · rw [hs]
    simp_rw [eq]
    exact g.proj

theorem deletion_estimate (hf : intersecting F) (hk : 4 ≤ t) (hn : 2*t < n) (i : Fin n)
    (spec : LayerEstimate (Deleted i) t) (hb : 0 < delDen (up F t) t i) :
    ∃ (a : Fin n → ℝ) (R T : ℝ), LayerInput (univ.erase i) (delVector (up F t) t i)
      a (n-1) t (delDen (up F t) t i)
      (delDen (up F (t+1)) (t+1) i - delDen (up F t) t i) R T := by
  let e := Function.Embedding.subtype (· ≠ i)
  have count (k : ℕ) :
      delDen (up F k) k i = (#(layer F k (univ.map e)) : ℝ)/(n-1).choose k := by
    rw [show univ.map e = univ.erase i from deleted_ground i,layer_delete,delDen]
  have pts (j : Deleted i) : ((through (up F t) (e j)).filter fun X => X ⊆ univ.map e) =
      exclusive (up F t) j i := by
    rw [show univ.map e = univ.erase i from deleted_ground i]
    ext A
    have eq : A ⊆ univ.erase i ↔ i ∉ A :=
      ⟨fun h g => notMem_erase i univ (h g),fun x y h => mem_erase.mpr
        ⟨by rintro rfl; contradiction,mem_univ _⟩⟩
    simp [eq,exclusive,e,and_assoc]
  obtain ⟨a,R,T,g⟩ := layer_estimate e (card_deleted i) hf hk (by omega : 2*t ≤ n-1)
    spec (fun j => delVector (up F t) t i j) hb (count t) (count (t+1))
      (fun j => by rw [pts j]; exact delete_point i j hk hn)
  obtain ⟨a',g'⟩ := erase_transfer (h := delVector (up F t) t i) g
  exact ⟨a',R,T,g'⟩

theorem projection_of_layer (hf : intersecting F) (hk : 4 ≤ t) (hn : 2*t < n)
    (main : LayerEstimate (Fin n) t) (deleted : ∀ i : Fin n, LayerEstimate (Deleted i) t) :
    ProjectionData F t :=
  ⟨whole_estimate hf hk hn main,fun i => deletion_estimate hf hk hn i (deleted i)⟩

end FranklWang.Slice
