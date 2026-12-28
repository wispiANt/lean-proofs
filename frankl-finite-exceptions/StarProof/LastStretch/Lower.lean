module

public import StarProof.LastStretch.Blocks

@[expose] public section

open Finset
namespace StarProofLastStretch

variable {ι : Type*} [DecidableEq ι] {V : Finset ℕ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ} {l : List ι}

theorem split_all {m a : ℕ} (hm : m ∈ V) (h : a ≤ V.card) (f : Finset ℕ → ℝ) :
    V.card * avg V a f = a * avg (V.erase m) (a-1) (fun A => f (insert m A)) +
      (V.card - a) * avg (V.erase m) a f := by
  have hV : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr ⟨m, hm⟩
  rcases a with _ | a
  · simp [avg_zero]
  · rw [avg_split hm h]; push_cast; field_simp

/-- block `i` receives the point `m` -/
def dU (d : ι → ℕ) (i : ι) : ι → ℕ := Function.update d i (d i - 1)
def gU (m : ℕ) (g : ι → Finset ℕ → ℝ) (i : ι) : ι → Finset ℕ → ℝ :=
  Function.update g i (fun A => g i (insert m A))

theorem avg_list_sum {κ : Type*} (l : List κ) (a : ℕ) (F : κ → Finset ℕ → ℝ) (h : a ≤ V.card) :
    avg V a (fun A => (l.map fun i => F i A).sum) = (l.map fun i => avg V a (F i)).sum := by
  induction l with
  | nil => simpa using avg_const h 0
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; rw [avg_add, ih]

/-- reveal which block contains the point `m` -/
theorem reveal {m : ℕ} : ∀ (l : List ι) (V : Finset ℕ), l.Nodup → m ∈ V → sz d l ≤ V.card →
    V.card * pr (fun _ => 1) d g l V =
      (l.map fun i => (d i : ℝ) * pr (fun _ => 1) (dU d i) (gU m g i) l (V.erase m)).sum +
        (V.card - sz d l) * pr (fun _ => 1) d g l (V.erase m) := by
  intro l
  induction l with
  | nil => intro V _ _ _; simp [pr, sz]
  | cons i l ih =>
    intro V hl hm hs
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    rw [sz_cons] at hs
    have hmV : m ∉ V.erase m := notMem_erase _ _
    have hc : (V.erase m).card + 1 = V.card := card_erase_add_one hm
    rw [pr, split_all hm (by omega), List.map_cons, List.sum_cons, add_assoc]
    congr 1
    · rw [pr]
      congr 1
      simp only [dU, gU, Function.update_self]
      refine avg_congr fun P hP _ => ?_
      have e1 : V \ insert m P = V.erase m \ P := by
        rw [sdiff_insert, erase_sdiff_comm]
      rw [e1]
      congr 1
      refine congrFun (pr_congr (fun j hj => ?_) fun j hj => ?_) _ <;>
      · have : j ≠ i := fun e => hil (e ▸ hj)
        rw [Function.update_of_ne this]
    · rcases Nat.lt_or_ge (V.erase m).card (d i) with h | h
      · -- block `i` is everything
        have h1 : d i = V.card := by omega
        have h2 : sz d l = 0 := by omega
        have h3 : ∀ j ∈ l, d j = 0 := fun j hj => by
          have : d j ≤ sz d l := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
          omega
        have h4 : (l.map fun j => (d j : ℝ) * pr (fun _ => 1) (dU d j) (gU m g j) (i :: l) (V.erase m)) =
            l.map fun _ => (0:ℝ) := List.map_congr_left fun j hj => by rw [h3 j hj]; simp
        rw [h4, sz_cons, h2, h1]; simp
      have h5 : ((V.card:ℝ) - d i) * avg (V.erase m) (d i) (fun P => g i P * pr (fun _ => 1) d g l (V \ P)) =
          avg (V.erase m) (d i) (fun P => (l.map fun j => (d j : ℝ) *
            (g i P * pr (fun _ => 1) (dU d j) (gU m g j) l (V.erase m \ P))).sum +
            (V.card - sz d (i :: l)) * (g i P * pr (fun _ => 1) d g l (V.erase m \ P))) := by
        rw [← avg_mul_left]
        refine avg_congr fun P hP hPc => ?_
        have hmP : m ∉ P := fun h => hmV (hP h)
        have hc2 := card_rest (hP.trans (erase_subset _ _)) hPc
        have h6 := ih (V \ P) hl (mem_sdiff.mpr ⟨hm, hmP⟩) (by omega)
        rw [hc2, Nat.cast_sub (by omega), ← erase_sdiff_comm] at h6
        have h7 : (l.map fun j => (d j : ℝ) *
            (g i P * pr (fun _ => 1) (dU d j) (gU m g j) l (V.erase m \ P))).sum =
            g i P * (l.map fun j => (d j : ℝ) *
              pr (fun _ => 1) (dU d j) (gU m g j) l (V.erase m \ P)).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          exact List.map_congr_left fun j _ => by ring
        rw [h7, sz_cons]
        push_cast
        linear_combination g i P * h6
      rw [h5, avg_add, avg_list_sum _ _ _ h, avg_mul_left, pr]
      congr 1
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hij : i ≠ j := fun e => hil (e ▸ hj)
      rw [avg_mul_left, pr]
      simp only [dU, gU, Function.update_of_ne hij]

end StarProofLastStretch
