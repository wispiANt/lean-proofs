module

public import Grid
public import Weighted

@[expose] public section

/-! The weighted input to the separation step, with one copy of each label on
each ordered pair of distinct vertices. -/
namespace YK3
open Finset Averaging
noncomputable section
namespace Initial

variable {N m k : ℕ}

abbrev Arc (N m : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2} × Fin (m+1)

def src (e : Arc N m) := e.1.val.1
def dst (e : Arc N m) := e.1.val.2
def idx (e : Arc N m) := e.2.val

def code (e : Arc N m) := (src e,dst e,idx e)

lemma code_inj : Function.Injective (code (N := N) (m := m)) := by
  intro a b h
  obtain ⟨h₁,h⟩ := Prod.mk.inj h
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext (Prod.ext h₁ h₂)) (Fin.ext h₃)

def fee (k N m j : ℕ) : ℝ :=
  if j = 0 then (N:ℝ) * (N-1 : ℝ) + 1 else weight k m (j-1)

lemma fee_pos (hk : 0 < k) (hN : 1 < N) (hm : 0 < m) (j : ℕ) :
    0 < fee k N m j := by
  unfold fee
  split
  · have h : (1 : ℝ) < N := by exact_mod_cast hN
    exact add_pos (mul_pos (by linarith) (by linarith)) zero_lt_one
  exact weight_pos hk hm _

lemma label_nonneg (k : ℕ) (hm : 0 < m) (j : ℕ) : 0 ≤ label k m j := by
  have h := (grid_strict hm).monotone (Nat.zero_le j)
  rw [grid_zero] at h
  exact div_nonneg (by linarith) (by positivity)

/-- The grid system marks all high simple cycles. -/
def system (hk : 0 < k) (hN : 1 < N) (hm : 0 < m) : Net k where
  V := Fin N
  E := Arc N m
  vertices := inferInstance
  arcs := inferInstance
  pos := ⟨⟨0,by omega⟩⟩
  src := src
  dst := dst
  loopless := fun e => e.1.property
  w := fun e => fee k N m (idx e)
  x := fun e => label k m (idx e)
  hw := fun e => fee_pos hk hN hm _
  hx := fun e => label_nonneg k hm _
  mark := fun z => Function.Injective (src ∘ z) ∧
    (∀ i, dst (z i) = src (z (finRotate k i))) ∧ 1 ≤ ∑ i, label k m (idx (z i))
  simple := fun _ hz => hz.1
  follows := fun _ hz => hz.2.1
  high := fun _ hz => hz.2.2

lemma arc_sum (f : Fin N → Fin N → ℕ → ℝ) :
    (∑ e : Arc N m, f (src e) (dst e) (idx e)) =
      ∑ u, ∑ v ∈ univ.erase u, ∑ j ∈ range (m+1), f u v j := by
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun e _ => ⟨⟨src e, dst e⟩, idx e⟩)
  · intro e _
    exact mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_erase.mpr
      ⟨Ne.symm e.1.property,mem_univ _⟩⟩, mem_range.mpr e.2.isLt⟩
  · intro a _ b _ h
    apply code_inj
    exact congrArg (fun p : (Σ _ : (Σ _ : Fin N, Fin N), ℕ) => (p.1.1,p.1.2,p.2)) h
  · rintro ⟨⟨u,v⟩,j⟩ h
    obtain ⟨hp,hj⟩ := mem_sigma.mp h
    have he : v ≠ u := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact ⟨(⟨(u,v),Ne.symm he⟩,⟨j,mem_range.mp hj⟩),mem_univ _,rfl⟩
  · intro e _
    rfl

lemma pair_sum (hN : 1 < N) (x : ℝ) :
    (∑ u : Fin N, ∑ _v ∈ univ.erase u, x) = (N:ℝ) * (N-1 : ℝ) * x := by
  simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ N by omega),mul_assoc]

lemma charge (k : ℕ) (hN : 1 < N) (m : ℕ) :
    (∑ e : Arc N m, fee k N m (idx e) * label k m (idx e)) =
      (N:ℝ) * (N-1 : ℝ) * ∑ i ∈ range m, weight k m i * label k m (i+1) := by
  rw [arc_sum (fun _ _ j => fee k N m j * label k m j), pair_sum hN,
    sum_range_succ']
  have h : label k m 0 = 0 := by simp [label,grid_zero]
  simp [h,fee]

/-- List positive deletions using the shifted indices of the grid lemmas. -/
def deleted (U : Finset (Arc N m)) (u v : Fin N) :=
  (range m).filter fun j => (u,v,j+1) ∈ U.image code

lemma deleted_le (hk : 0 < k) (hN : 1 < N) (hm : 0 < m) (U : Finset (Arc N m)) :
    (∑ u, ∑ v ∈ univ.erase u, ∑ j ∈ deleted U u v, weight k m j) ≤
      ∑ e ∈ U, fee k N m (idx e) := by
  let f (u v : Fin N) (j : ℕ) := if (u,v,j) ∈ U.image code then fee k N m j else 0
  have hf : (∑ e : Arc N m, f (src e) (dst e) (idx e)) = ∑ e ∈ U, fee k N m (idx e) := by
    have h (e : Arc N m) : f (src e) (dst e) (idx e) =
        if e ∈ U then fee k N m (idx e) else 0 := by
      change (if code e ∈ U.image code then _ else _) = _
      have hc : code e ∈ U.image code ↔ e ∈ U := by
        constructor
        · intro he
          obtain ⟨a,ha,h⟩ := mem_image.mp he
          rwa [← code_inj h]
        exact mem_image_of_mem _
      simp only [hc]
    simp_rw [h]
    rw [← sum_filter]
    simp
  rw [← hf,arc_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  rw [deleted,sum_filter,sum_range_succ']
  have ht (j : ℕ) : f u v (j+1) =
      if (u,v,j+1) ∈ U.image code then weight k m j else 0 := by simp [f,fee]
  simp_rw [ht]
  apply le_add_of_nonneg_right
  unfold f
  split
  · exact (fee_pos hk hN hm _).le
  · exact le_rfl

/-- Losing even one zero copy costs more than deleting every positive copy. -/
lemma zero_cost (hk : 0 < k) (hN : 1 < N) (hm : 0 < m)
    (U : Finset (Arc N m)) (hz : ∃ e ∈ U, idx e = 0) :
    (∑ u : Fin N, ∑ _v ∈ univ.erase u, ∑ j ∈ range m, weight k m j) <
      ∑ e ∈ U, fee k N m (idx e) := by
  obtain ⟨e,he,he0⟩ := hz
  apply lt_of_lt_of_le _ (single_le_sum (f := fun a => fee k N m (idx a))
    (fun _ _ => (fee_pos hk hN hm _).le) he)
  rw [pair_sum hN,weight_sum k hm,he0,mul_one]
  simp [fee]

lemma only_zero (k : ℕ) (a : Fin k → ℕ)
    (ha : ∀ i, a i ≤ m ∧ (a i = 0 ∨ a i - 1 ∉ range m)) :
    ∑ i, label k m (a i) < 1 := by
  have hz (i) : a i = 0 := by
    have hi := ha i
    rw [mem_range] at hi
    omega
  simp [hz,label,grid_zero]

/-- A high choice among the surviving indices would lift to an unhit mark. -/
lemma low_surviving (hk : 3 ≤ k) (hN : 1 < N) (hm : 0 < m)
    (U : Finset (Arc N m))
    (cover : ∀ z : Fin k → Arc N m, (system (by omega : 0 < k) hN hm).mark z → ∃ i, z i ∈ U)
    (hz : ¬ ∃ e ∈ U, idx e = 0)
    (z : Fin k → Fin N) (hz' : Function.Injective z) (a : Fin k → ℕ)
    (ha : ∀ i, a i ≤ m ∧ (a i = 0 ∨ a i - 1 ∉ deleted U (z i) (z (finRotate k i)))) :
    ∑ i, label k m (a i) < 1 := by
  let y (i : Fin k) : Arc N m :=
    (⟨(z i,z (finRotate k i)),hz'.ne (rotate_ne hk i)⟩,⟨a i,Nat.lt_succ_of_le (ha i).1⟩)
  by_contra! high
  obtain ⟨i,hi⟩ := cover y ⟨hz',fun _ => rfl,high⟩
  have hn : a i ≠ 0 := fun h => hz ⟨y i,hi,h⟩
  apply (ha i).2.resolve_left hn
  refine mem_filter.mpr ⟨mem_range.mpr (by have := (ha i).1; omega),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a i)]
  exact mem_image_of_mem code hi

lemma expensive (hk : 3 ≤ k) (hn : k ≤ N) (hm : 0 < m) (hd : 6 ∣ m) (hmn : m < N)
    (C : ℝ) (large : C * (1/(k:ℝ)) + (12 * eps k * k * k.choose 2 + eps k) <
      m * margin k C) :
    (system (by omega : 0 < k) (by omega : 1 < N) hm).Expensive C := by
  have hN : 1 < N := by omega
  have hp : 0 < k := by omega
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  intro U cover
  change C * (∑ e : Arc N m, fee k N m (idx e) * label k m (idx e)) <
    ∑ e ∈ U, fee k N m (idx e)
  rw [charge k hN, mul_left_comm, mul_comm ((N:ℝ) * (N-1:ℝ))]
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have hden : 0 < (N:ℝ) * (N-1:ℝ) := mul_pos (by linarith) (by linarith)
  have H := surviving_gap (V := Fin N) hk (by simpa using hn) hm hd
    (by simpa using hmn) C large
  simp only [Fintype.card_fin] at H
  by_cases hz : ∃ e ∈ U, idx e = 0
  · apply lt_trans _ (zero_cost hp hN hm U hz)
    exact (lt_div_iff₀ hden).mp (H (fun _ _ => range m) (fun _ _ => only_zero k))
  apply lt_of_lt_of_le _ (deleted_le hp hN hm U)
  exact (lt_div_iff₀ hden).mp (H (deleted U) (low_surviving hk hN hm U cover hz))

end Initial

/-- A finite weighted system with strict slack for every coefficient below
the averaging threshold. -/
theorem initial_net {k : ℕ} (hk : 3 ≤ k) {C : ℝ} (_hc : 0 < C) (hlt : C < threshold k) :
    ∃ G : Net k, G.Expensive C := by
  obtain ⟨m,hm,hd,large⟩ := choose_mesh hk hlt
  exact ⟨_,Initial.expensive hk (show k ≤ m+k by omega) hm hd (by omega) C large⟩

end
end YK3
