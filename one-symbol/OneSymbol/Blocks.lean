module
public import OneSymbol.Lift
public import OneSymbol.Grading
public import OneSymbol.Annihilation
public import OneSymbol.Records

@[expose] public noncomputable section
namespace OneSymbol
open Finset Module
variable {n k l : ℕ} [NeZero l] {F : Finset (Fin n → Fin k)}

abbrev Pack (n l : ℕ) := Σ U : Finset (Fin n), (Uᶜ : Finset (Fin n)) → Fin l
abbrev Block (n l : ℕ) := Pack n l × Fin (n+1)

def labels (p : Pack n l) (i : Fin n) : Fin l :=
  if h : i ∈ p.1ᶜ then p.2 ⟨i,h⟩ else 0

def priority (b : Block n l) : ℕ := b.2.val * (n+1) + b.1.1ᶜ.card

def blockMap (F : Finset (Fin n → Fin k)) (e : Letters k l) (b : Block n l) :
    (F → RF n l) →ₗ[RF n l] Coeff (RF n l) n where
  toFun w S := if degree S = b.2 then moment w Sᶜ (test e b.1.1ᶜ (labels b.1)) else 0
  map_add' := by
    intro x y
    ext S
    by_cases h : degree S = b.2 <;> simp [h,moment,mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    ext S
    by_cases h : degree S = b.2 <;> simp [h,moment,mul_sum,mul_left_comm]

theorem block_read (e : Letters k l) (V A : Finset (Fin n)) (u : Fin n → Fin l)
    (w : F → RF n l) :
    ∃ b : Block n l, priority b = V.card * (n+1) + A.card ∧
      blockMap F e b w Vᶜ = moment w V (test e A u) := by
  let p : Pack n l := ⟨Aᶜ,fun j => u j.val⟩
  refine ⟨(p,degree Vᶜ),by simp [priority,degree,p],?_⟩
  simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, ite_true, compl_compl]
  apply moment_ext
  intro j _
  by_cases h : j ∈ A <;> simp [p,test,marked,labels,h]

theorem blocks_separate (e : Letters k l) (w : F → RF n l)
    (h : ∀ b, blockMap F e b w = 0) : w = 0 := by
  apply low_separates
  intro V _ v
  apply complete_tests e (generic_anchored e)
  intro U _ A _ u
  obtain ⟨b,_,hb⟩ := block_read e U A u w
  erw [← hb, h]
  rfl

theorem blocks_before (e : Letters k l) (b : Block n l) (w : F → RF n l)
    (hw : ∀ a, priority a < priority b → blockMap F e a w = 0) :
    Before e b.2.val b.1.1ᶜ.card w := by
  intro V A u ho
  obtain ⟨a,ha,he⟩ := block_read e V A u w
  have lt : priority a < priority b := by
    rw [ha]
    unfold priority
    rcases ho with h | ⟨h,t⟩
    · have hA : A.card ≤ n := by simpa using A.card_le_univ
      have hmul := Nat.mul_le_mul_right (n+1) (show V.card + 1 ≤ b.2.val by omega)
      rw [Nat.add_mul,one_mul] at hmul
      omega
    · rw [h]
      omega
  rw [← he,hw a lt]
  rfl

theorem blocks_local (e : Letters k l) (b : Block n l) (w : F → RF n l)
    (hw : ∀ a, priority a < priority b → blockMap F e a w = 0) :
    blockMap F e b w ∈ part (restricted (layers F (generic e)) b.1.1) b.2 := by
  have h := blocks_before e b w hw
  obtain ⟨y,hy,ey⟩ := labelled_lift e _ _ (labels b.1) w h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d
    by_cases he : d = b.2.val
    · subst d
      refine ⟨y,hy,fun V hv => ?_⟩
      have hd : degree Vᶜ = b.2 := Fin.ext (by simpa [degree] using hv)
      simp [blockMap,hd,ey V hv]
    · refine ⟨0,fun _ _ _ => by simp [moment],fun V hv => ?_⟩
      have hd : degree Vᶜ ≠ b.2 := fun eq => he (by
        simpa [degree,hv] using congrArg Fin.val eq)
      simp [blockMap,hd,moment]
  · intro S hs
    by_cases hd : degree S = b.2
    · have he : Sᶜ.card = b.2.val := congrArg Fin.val hd
      have hn : ¬ b.1.1ᶜ ⊆ Sᶜ := fun hc => hs (compl_le_compl_iff_le.mp hc)
      simpa only [blockMap,LinearMap.coe_mk,AddHom.coe_mk,hd,ite_true] using
        outside_zero e _ _ _ (labels b.1) w h he hn
    · simp [blockMap,hd]
  · intro S hs
    simp [blockMap,hs]

theorem concrete_dimension (e : Letters k l) (F : Finset (Fin n → Fin k)) :
    F.card ≤ ∑ U : Finset (Fin n), l ^ (n - U.card) *
      finrank (RF n l) (restricted (layers F (generic e)) U) := by
  have h := filtered_dimension (blockMap F e) priority
    (fun b => part (restricted (layers F (generic e)) b.1.1) b.2)
    (blocks_separate e) (blocks_local e)
  rw [finrank_pi, Fintype.card_coe, Fintype.sum_prod_type] at h
  refine h.trans ((sum_le_sum (fun p _ =>
    sum_part (restricted (layers F (generic e)) p.1))).trans_eq ?_)
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro U _
  change (∑ _ : (Uᶜ : Finset (Fin n)) → Fin l,
    finrank (RF n l) (restricted (layers F (generic e)) U)) = _
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,card_compl,
    Fintype.card_fin,Fintype.card_fin,smul_eq_mul]

end OneSymbol
