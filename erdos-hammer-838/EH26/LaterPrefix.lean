module

public import EH26.LaterBranch

/-! Synchronize at histories, never by the indices of the
remaining nonempty children. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

variable {D : Rat} {P : X → Prop} {xs : List X}
    {pa pb sa sb ts us : List (Test X)}

def At (D : Rat) (P : X → Prop) (xs : List X) (pa pb ts us : List (Test X)) :=
  ∀ x ∈ xs, Bound D P (pool pa xs x) (pool pb xs x) ts us

def Refines (xs : List X) (pa pb : List (Test X)) :=
  ∀ x ∈ xs, ∀ y ∈ xs, Process.agrees pa x y = true → Process.agrees pb x y = true

theorem same {x y : X} (h : Process.agrees pa x y = true) :
    pool pa xs x = pool pa xs y := by
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [Process.agrees,List.all_eq_true,beq_iff_eq] at *
  exact ⟨fun g t ht => (h t ht).symm.trans (g t ht),fun g t ht => (h t ht).trans (g t ht)⟩

theorem within {x y z : X} (h : y ∈ pool pa xs x) (g : z ∈ pool pa xs x) :
    Process.agrees pa y z = true := by
  rw [same (List.mem_filter.mp h).2] at g
  exact (List.mem_filter.mp g).2

theorem enter (hd : 0 ≤ D) (f : Refines xs pa pb)
    (a : ∀ t ∈ sa, t.branch = false) (b : ∀ t ∈ sb, t.branch = false)
    (g : Refines xs (pa++sa) (pb++sb))
    (u : At D P xs (pa++sa) (pb++sb) ts us) :
    At D P xs pa pb (sa++ts) (sb++us) := by
  intro x hx
  apply ask hd a b
  · intro y hy z hz e
    exact ((agree_append ..).mp (g _ (List.mem_filter.mp hy).1 _ (List.mem_filter.mp hz).1
      ((agree_append ..).mpr ⟨within hy hz,e⟩))).2
  intro y hy _
  obtain ⟨m,h⟩ := List.mem_filter.mp hy
  rw [same h,same (f _ hx _ m h),← pool_append,← pool_append]
  exact u y m

theorem extend (f : Refines xs pa pb) (sa : List (Test X)) :
    Refines xs (pa++sa) (pb++sa) := by
  intro x hx y hy e
  obtain ⟨a,b⟩ := (agree_append ..).mp e
  exact (agree_append ..).mpr ⟨f x hx y hy a,b⟩

theorem grow (hd : 0 ≤ D) (f : Refines xs pa pb)
    (a : ∀ t ∈ sa, t.branch = true)
    (safe : ∀ i j, sa = i++j → ∀ x ∈ xs, P x →
      ((pool (pb++i) xs x).length:Rat) ≤ D * (pool (pa++i) xs x).length)
    (u : At D P xs (pa++sa) (pb++sa) ts us) :
    At D P xs pa pb (sa++ts) (sa++us) := by
  induction sa generalizing pa pb with
  | nil => simpa using u
  | cons t sa ih =>
    have v : At D P xs (pa++[t]) (pb++[t]) (sa++ts) (sa++us) := by
      apply ih (extend f _) (fun _ h => a _ (List.mem_cons_of_mem _ h))
      · intro i j e
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          safe (t::i) j (by rw [List.cons_append,e])
      simpa using u
    intro x hx
    rw [List.cons_append,List.cons_append]
    apply branch hd (a _ List.mem_cons_self)
    · intro y hy g
      obtain ⟨m,h⟩ := List.mem_filter.mp hy
      rw [same h,same (f _ hx _ m h)]
      simpa using safe [] (t::sa) rfl y m g
    intro y hy _
    obtain ⟨m,h⟩ := List.mem_filter.mp hy
    rw [same h,same (f _ hx _ m h),← pool_append,← pool_append]
    exact v y m

theorem done (f : Refines xs pa pb)
    (e : ∀ x ∈ xs, P x → ∀ y ∈ xs, P y → Process.agrees pb x y = true → x = y) :
    At D P xs pa pb ts us := by
  intro x hx
  apply last
  · unfold pool
    have sub : ∀ ys : List X, ys ⊆ xs →
        (ys.filter (Process.agrees pa x)).Sublist (ys.filter (Process.agrees pb x)) := by
      intro ys
      induction ys with
      | nil => intro; exact .slnil
      | cons y ys ih =>
        intro hy
        have q := ih (fun _ m => hy (List.mem_cons_of_mem _ m))
        rw [List.filter_cons,List.filter_cons]
        split
        · rename_i h
          rw [if_pos (f x hx y (hy List.mem_cons_self) h)]
          exact .cons_cons _ q
        split
        · exact .cons _ q
        exact q
    exact sub _ (List.Subset.refl _)
  intro y hy p z hz q
  have m := (List.mem_filter.mp hy).1
  have n := (List.mem_filter.mp hz).1
  exact e y m p z n q (f y m z n (within hy hz))

end EH26.Later
