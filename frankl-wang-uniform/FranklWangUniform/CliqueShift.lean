module

public import FranklWangUniform.Deletion

@[expose] public section

namespace FranklWangUniform
open Finset
variable {n : ℕ} {A Q : Finset (Fin n)} {F : Family n} {x y : Fin n}

/-- Traces winning before and after every single deletion. -/
def robust (F : Family n) := F.filter fun A => ∀ v ∈ A, A.erase v ∈ F

namespace Shifts

theorem sw_erase (x y z : Fin n) (A : Finset (Fin n)) :
    sw x y (A.erase z) = (sw x y A).erase (Equiv.swap x y z) := by
  ext i
  simp only [mem_sw,mem_erase]
  rw [ne_eq,← Equiv.eq_symm_apply,Equiv.symm_swap]

theorem compress_robust (x y : Fin n) (F : Family n) :
    compress x y (robust F) ⊆ robust (compress x y F) := by
  intro A ha
  obtain ⟨h,hx,hy⟩ := compress_mem.mp ha
  have hm {A} (ha : A ∈ robust F) : A ∈ F := (mem_filter.mp ha).1
  have del {A} (ha : A ∈ robust F) {z} (hz : z ∈ A) :=
    (mem_filter.mp ha).2 z hz
  have sd (h : sw x y A ∈ robust F) {z} (hz : z ∈ A) : sw x y (A.erase z) ∈ F := by
    rw [sw_erase]
    exact del h (by simpa)
  refine mem_filter.mpr ⟨compress_mem.mpr ⟨h.imp hm hm,
    fun h => ⟨hm (hx h).1,hm (hx h).2⟩,fun h => hm (hy h)⟩,?_⟩
  intro z hz
  refine compress_mem.mpr ⟨h.imp (fun h => del h hz) (fun h => sd h hz),?_,?_⟩
  · intro he
    obtain ⟨a,b⟩ := hx (mem_of_mem_erase he)
    exact ⟨del a hz,sd b hz⟩
  intro hne
  by_cases he : y ∈ A
  · by_cases he' : x ∈ A
    · exact del (hx he').1 hz
    have e : sw x y (A.erase z) = A.erase z := sw_fixed
      (iff_of_false (fun h => he' (mem_of_mem_erase h)) hne)
    exact h.elim (fun h => del h hz) (fun h => e ▸ sd h hz)
  exact del (hy he) hz

theorem weighted_compress {F : Family n} (w : ℕ → ℕ) (x y : Fin n) :
    (∑ A ∈ robust F, w A.card) ≤ ∑ A ∈ robust (compress x y F), w A.card := by
  rw [← sum_rank_compress x y (robust F) w]
  exact sum_le_sum_of_subset (compress_robust x y F)

def fixedRank (Q : Finset (Fin n)) (F : Family n) (a : ℕ) :=
  ∀ A ∈ F, A.card = a → ∀ i ∈ Q, ∀ j ∈ A, i < j → i ∉ A → insert i (A.erase j) ∈ F

theorem fixed_compress {a : ℕ} (h : fixedRank Q F a) (hy : y ∈ Q) (hyx : y < x)
    (ha : A.card = a) : A ∈ compress x y F ↔ A ∈ F := by
  rw [compress_coord,mem_coordShift]
  constructor
  · rintro (⟨h,_⟩|⟨_,hyA,hxA,hB⟩)
    · exact h
    have e : (insert x (A.erase y)).card = a := by
      rw [card_insert_of_notMem (fun h => hxA (mem_of_mem_erase h)),card_erase_of_mem hyA]
      have := card_pos.mpr (show A.Nonempty from ⟨y,hyA⟩)
      omega
    have hm := h _ hB e _ hy x (mem_insert_self _ _) hyx (by simp [hyx.ne])
    rwa [erase_insert (fun h => hxA (mem_of_mem_erase h)),insert_erase hyA] at hm
  · exact fun hm => Or.inl ⟨hm,fun hn hx => h A hm ha y hy x hx hyx hn⟩

theorem reshift_cliques {F : Family n} (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) :
    ∃ G : Family n, G ⊆ Q.powerset ∧ PairwiseIntersecting 1 G ∧ IncreasingOn Q G ∧
      ShiftedIn Q G ∧ (∀ w : ℕ → ℕ, (∑ A ∈ G, w A.card) = ∑ A ∈ F, w A.card) ∧
      (∀ w : ℕ → ℕ, (∑ A ∈ robust F, w A.card) ≤ ∑ A ∈ robust G, w A.card) ∧
      (∀ a, fixedRank Q F a → ∀ A : Finset (Fin n), A.card = a → (A ∈ G ↔ A ∈ F)) := by
  by_cases h : ShiftedIn Q F
  · exact ⟨F,hf,hi,hm,h,fun _ => rfl,fun _ => le_rfl,fun _ _ _ _ => Iff.rfl⟩
  unfold ShiftedIn at h
  push Not at h
  obtain ⟨A,ha,y,hy,x,hx,lt,hn,he⟩ := h
  have hxq := mem_powerset.mp (hf ha) hx
  have ne : compress x y F ≠ F := by
    intro e
    have hsw := (compress_mem.mp (e.symm ▸ ha : A ∈ compress x y F)).2.1 hx
    rw [sw_eq hx hn] at hsw
    exact he hsw.2
  obtain ⟨G,hg,hg',hg'',hs,hw,hc,hfix⟩ := reshift_cliques (compress_sub hxq hy hf)
    (compress_pair hi lt.ne) (compress_increasing hxq hy hm)
  refine ⟨G,hg,hg',hg'',hs,fun w => (hw w).trans (sum_rank_compress _ _ _ _),
    fun w => (weighted_compress w x y).trans (hc w),?_⟩
  intro a h B hb
  have h' : fixedRank Q (compress x y F) a := by
    intro C hC e i hi j hj hl hn
    have hd : (insert i (C.erase j)).card = a := by
      rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_of_mem hj]
      have := card_pos.mpr (show C.Nonempty from ⟨j,hj⟩)
      omega
    exact (fixed_compress h hy lt hd).mpr
      (h C ((fixed_compress h hy lt e).mp hC) e i hi j hj hl hn)
  exact (hfix a h' B hb).trans (fixed_compress h hy lt hb)
termination_by leftWeight F
decreasing_by exact leftWeight_lt lt ne

end Shifts
end FranklWangUniform
