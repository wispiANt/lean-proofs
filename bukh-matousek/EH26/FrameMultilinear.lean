module

public import EH26.FrameKeys

@[expose] public section

/-! Compute the multilinear observation expansion from the columns
of the inverse maps. The ambient dimension is allowed to vary. -/
namespace EH26.Frame
open Lean.Grind Std
variable {F R : Type} [Field F] [DecidableEq R] {dim amb : R → Nat}

theorem total_flat {A B : Type} (xs : List A) (f : A → List B) (g : B → F) :
    total (xs.flatMap f) g = total xs (fun i => total (f i) g) := by
  have app (as bs : List B) : total (as ++ bs) g = total as g + total bs g := by
    induction as with
    | nil => simp [AddCommMonoid.zero_add]
    | cons a as ih =>
      rw [List.cons_append,total_cons,ih,total_cons,AddCommMonoid.add_assoc]
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,app,ih,total_cons]

def Multilinear (T : Columns F amb → F) : Prop :=
  ∀ x r, (∀ a b : Col F (amb r),
    T (put x r (fun j => a j + b j)) = T (put x r a) + T (put x r b)) ∧
    ∀ (t : F) (a : Col F (amb r)), T (put x r (fun j => t * a j)) = t * T (put x r a)

abbrev Inverse (F : Type) (dim amb : R → Nat) :=
  (r : R) → Fin (dim r) → Col F (amb r)

def assemble (C : Inverse F dim amb) (U : Columns F dim) : Columns F amb :=
  fun r j => total (List.finRange (dim r)) (fun i => U r i * C r i j)

def coefficient (T : Columns F amb → F) (C : Inverse F dim amb) (k : Key dim) :=
  T (fun r => C r (k r))

namespace Multilinear
variable {T : Columns F amb → F} (h : Multilinear T)
    (C : Inverse F dim amb) (U : Columns F dim)
include h

theorem extract (x : Columns F amb) (r : R) :
    T (put x r (assemble C U r)) =
      total (List.finRange (dim r)) (fun i => U r i * T (put x r (C r i))) := by
  suffices ∀ js : List (Fin (dim r)),
      T (put x r (fun j => total js (fun i => U r i * C r i j))) =
      total js (fun i => U r i * T (put x r (C r i))) from this _
  intro js
  induction js with
  | nil =>
    have e := (h x r).2 0 (fun _ => 0)
    simpa only [Semiring.zero_mul,total_nil] using e
  | cons i js ih =>
    simp only [total_cons]
    rw [(h x r).1 (fun j => U r i * C r i j)
      (fun j => total js (fun i => U r i * C r i j)),(h x r).2 (U r i) (C r i),ih]

theorem mixed (rs : List R) (nd : rs.Nodup) (seed : Key dim) (x : Columns F amb)
    (pending : ∀ r ∈ rs, x r = assemble C U r)
    (done : ∀ r, r ∉ rs → x r = C r (seed r)) :
    T x = evaluation U rs (enumerate rs seed) (coefficient T C) := by
  induction rs generalizing seed x with
  | nil =>
    have e : x = fun r => C r (seed r) := funext fun r => done r (by simp)
    simp [evaluation,enumerate,monomial,AddCommMonoid.add_zero,e,coefficient]
  | cons r rs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have expand := h.extract C U x r
    have same : put x r (assemble C U r) = x := by
      funext s
      by_cases eq : r = s
      · subst s
        exact (put_hit ..).trans (pending r (by simp)).symm
      exact put_miss _ _ _ eq
    rw [same] at expand
    rw [expand,evaluation,enumerate,total_flat]
    apply congrArg (total _)
    funext i
    have step := ih tail (put seed r i) (put x r (C r i))
      (fun s hs => (put_miss _ _ _ (fun eq : r = s => out (eq.symm ▸ hs))).trans
        (pending s (List.mem_cons_of_mem _ hs))) (by
        intro s ns
        by_cases eq : r = s
        · subst s
          rw [put_hit,put_hit]
        rw [put_miss _ _ _ eq,put_miss _ _ _ eq]
        exact done s (by simp [ns,Ne.symm eq]))
    rw [step,evaluation,← total_factor]
    have congr (ks : List (Key dim)) (f g : Key dim → F) (eq : ∀ k ∈ ks, f k = g k) :
        total ks f = total ks g := by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        rw [total_cons,total_cons,eq _ (by simp),ih (fun l hl => eq l (List.mem_cons_of_mem _ hl))]
    apply congr
    intro k hk
    have key := fixed_key hk out
    rw [put_hit] at key
    change U r i * _ = U r (k r) * _
    rw [key]; rfl

theorem expansion (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs)
    (seed : Key dim) : T (assemble C U) =
      evaluation U rs (enumerate rs seed) (coefficient T C) :=
  h.mixed C U rs nd seed _ (fun _ _ => rfl) (fun r out => False.elim (out (full r)))

end Multilinear
end EH26.Frame
