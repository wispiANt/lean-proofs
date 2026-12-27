module

public import PachTardos.Sorted
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

variable (b : Sizes n) (e : Equiv.Perm (Fin n))

def back : Word (b ∘ e) ≃ Word b := Equiv.piCongrLeft (fun j => Fin (b j)) e

@[simp] lemma back_apply (x : Word (b ∘ e)) (j : Fin n) :
    back b e x (e j) = x j := Equiv.piCongrLeft_apply_apply (fun j => Fin (b j)) e x j

def restore (A : Row (b ∘ e)) := A.map (back b e).toEmbedding

lemma onto (X : Row b) : ∃ A, restore b e A = X := by
  refine ⟨X.map (back b e).symm.toEmbedding,?_⟩
  ext x
  simp [restore]

lemma same_back (x y : Word (b ∘ e)) :
    (same (back b e x) (back b e y)).card = (same x y).card := by
  have hh : same (back b e x) (back b e y) = (same x y).map e.toEmbedding := by
    ext j
    obtain ⟨j,rfl⟩ := e.surjective j
    simp
  rw [hh,card_map]

lemma restore_agree (X Y : Row (b ∘ e)) :
    agree t (restore b e X) (restore b e Y) ↔ agree t X Y := by
  constructor
  · intro h x hx y hy
    change t ≤ (same x y).card
    rw [← same_back b e]
    exact h _ (mem_map_of_mem (back b e).toEmbedding hx) _ (mem_map_of_mem (back b e).toEmbedding hy)
  intro h v hv w hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
  change t ≤ (same (back b e x) (back b e y)).card
  rw [same_back]
  exact h x hx y hy

lemma restore_max (X Y : Row (b ∘ e)) :
    MaxPair t (restore b e X) (restore b e Y) ↔ MaxPair t X Y := by
  rw [MaxPair,MaxPair,restore_agree]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h U V hc
    simpa [restore] using h _ _ ((restore_agree b e U V).mpr hc)
  intro h U V hc
  obtain ⟨C,rfl⟩ := onto b e U
  obtain ⟨D,rfl⟩ := onto b e V
  simpa [restore] using h C D ((restore_agree b e C D).mp hc)

lemma restore_ball {X : Row (b ∘ e)} (h : IsBall X) : IsBall (restore b e X) := by
  obtain ⟨J,z,r,rfl⟩ := h
  refine ⟨J.map e.toEmbedding,back b e z,r,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := (back b e).surjective x
  have hh : err (J.map e.toEmbedding) (back b e y) (back b e z) =
      (err J y z).map e.toEmbedding := by
    ext j
    obtain ⟨j,rfl⟩ := e.surjective j
    simp
  have he : dist (J.map e.toEmbedding) (back b e y) (back b e z) = dist J y z :=
    (congrArg card hh).trans (card_map _)
  simp [restore,ball,he]

theorem original (h : Result (b ∘ e) t) : Result b t := by
  obtain ⟨⟨X,Y,hc,hx,hy⟩,he⟩ := h
  refine ⟨⟨_,_,(restore_max b e X Y).mpr hc,restore_ball b e hx,restore_ball b e hy⟩,?_⟩
  intro hb U V hm
  obtain ⟨C,rfl⟩ := onto b e U
  obtain ⟨D,rfl⟩ := onto b e V
  obtain ⟨hC,hD⟩ := he (fun j => hb (e j)) C D ((restore_max b e C D).mp hm)
  exact ⟨restore_ball b e hC,restore_ball b e hD⟩
end PT.W

/-- Pach–Tardos, Conjecture 3. No ordering of the alphabets is assumed. -/
theorem PT.conjecture3_proof : PT.Conjecture3 := by
  intro n b t hb ht hn
  exact PT.W.original b (Tuple.sort b) (PT.W.sorted
    ⟨Tuple.monotone_sort b,fun i => hb _⟩ ht hn)
