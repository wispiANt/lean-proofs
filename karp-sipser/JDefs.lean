module
public import Original
@[expose] public section
namespace Joint
open KS KSRandom Finset Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n}
def highV (E : Fin n → Fin n → Prop) :=
  univ.filter fun i => i ∈ live (core E) ∧ 3 ≤ (univ.filter (core E i)).card
theorem mem_high {i : Fin n} : i ∈ highV (U.net s) ↔ Hi s i := by simp [highV,Hi,H,Pin.W]
abbrev Mark (n : ℕ) := Fin n × Fin n × Fin n × Fin n
def choices (s : Board n) (T : Finset (Fin n)) : Finset (Mark n) :=
  isoV (U.net s) ×ˢ ((T ×ˢ T ×ˢ T).filter fun e => e.1 < e.2.1 ∧ e.2.1 < e.2.2)
def forward (s : Board n) := choices s (highV (U.net s))
def move (s : Board n) (m : Mark n) := triple s m.1 m.2.1 m.2.2.1 m.2.2.2
theorem choice_mem {x y z w : Fin n} {T : Finset (Fin n)} :
    (x,y,z,w) ∈ choices s T ↔ x ∈ isoV (U.net s) ∧ y ∈ T ∧ z ∈ T ∧ w ∈ T ∧ y < z ∧ z < w := by
  simp [choices,and_assoc]
end
end Joint
