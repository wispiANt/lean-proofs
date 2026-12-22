module

public import EH26.TrajectoryDense

/-! Sample one position per block after thinning. The finite
common witness is chosen on the entire union *before* the thinning. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Std Lean.Grind.Preorder Trajectory EH25.SweepOnline
open scoped Classical
variable {C A W : Type}

structure Window where
  a : Index
  b : Index
  lt : a < b

def Window.In (J : Window) (i : Index) := J.a < i ∧ i < J.b
def Window.On (J : Window) (xs : List Index) :=
  Increasing xs ∧ ∀ x ∈ xs, J.In x

theorem Window.On.sub {J : Window} {xs ys : List Index} (h : J.On xs)
    (s : ys.Sublist xs) : J.On ys :=
  ⟨List.Pairwise.sublist s h.1,fun _ m => h.2 _ (s.subset m)⟩

theorem collect (J : Window) (xs : List Index) :
    ∃ ys, J.On ys ∧ ∀ i ∈ xs, J.In i → i ∈ ys := by
  obtain ⟨zs,inc,h⟩ := sorted xs
  refine ⟨zs.filter (fun x => decide (J.In x)),⟨List.Pairwise.sublist
    (List.filter_sublist) inc,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩,?_⟩
  exact fun _ m w => List.mem_filter.mpr ⟨h m,decide_eq_true w⟩

variable {c : Index → C}

theorem midpoint (paint : Index.painted c) (J : Window) : ∃ x, J.In x := by
  obtain ⟨x,p,q,_⟩ := paint.1 _ _ J.lt (c J.a)
  exact ⟨x,p,q⟩

theorem spell (paint : Index.painted c) (J : Window) (cs : List C) :
    ∃ xs, J.On xs ∧ xs.map c = cs := by
  induction cs generalizing J with
  | nil => exact ⟨[],by simp [Window.On,Increasing]⟩
  | cons a cs ih =>
    obtain ⟨x,l,r,e⟩ := paint.1 _ _ J.lt a
    obtain ⟨xs,⟨h,m⟩,t⟩ := ih ⟨x,J.b,r⟩
    exact ⟨x::xs,⟨List.pairwise_cons.mpr ⟨fun i hi => (m i hi).1,h⟩,
      List.forall_mem_cons.mpr ⟨⟨l,r⟩,fun i hi => ⟨Lean.Grind.Preorder.lt_trans l (m i hi).1,(m i hi).2⟩⟩⟩,
      by simp [e,t]⟩

abbrev Block (C : Type) := C → Index
def Separated (s t : Block C) := ∀ i j, s i < t j

theorem blocks (paint : Index.painted c) (J : Window) (n : Nat) :
    ∃ xs : List (Block C), xs.length = n ∧ xs.Pairwise Separated ∧
      ∀ s ∈ xs, ∀ a, J.In (s a) ∧ c (s a) = a := by
  induction n generalizing J with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨z,l,r⟩ := midpoint paint J
    have point (a : C) := paint.1 _ _ l a
    let f : Block C := fun a => (point a).choose
    have ok (a : C) : J.a < f a ∧ f a < z ∧ c (f a) = a := (point a).choose_spec
    obtain ⟨xs,len,sep,v⟩ := ih ⟨z,J.b,r⟩
    refine ⟨f::xs,by simp [len],List.pairwise_cons.mpr ⟨?_,sep⟩,
      List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact fun s m i j => Lean.Grind.Preorder.lt_trans (ok i).2.1 (v s m j).1.1
    · exact fun a => ⟨⟨(ok a).1,Lean.Grind.Preorder.lt_trans (ok a).2.1 r⟩,(ok a).2.2⟩
    · exact fun s m i => ⟨⟨Lean.Grind.Preorder.lt_trans l (v s m i).1.1,(v s m i).1.2⟩,(v s m i).2⟩

def pick : List C → List (Block C) → List Index
  | a::as,s::ss => s a :: pick as ss
  | _,_ => []

theorem pick_mem {ws : List C} {ss : List (Block C)} {x : Index}
    (h : x ∈ pick ws ss) : ∃ s ∈ ss, ∃ a, x = s a := by
  induction ws generalizing ss with
  | nil => cases ss <;> simp [pick] at h
  | cons a ws ih =>
    cases ss with
    | nil => simp [pick] at h
    | cons s ss =>
      rw [pick] at h
      rcases List.mem_cons.mp h with rfl | m
      · exact ⟨s,by simp,a,rfl⟩
      obtain ⟨t,w,b,e⟩ := ih m
      exact ⟨t,List.mem_cons_of_mem _ w,b,e⟩

theorem pick_sorted {ws : List C} {ss : List (Block C)} (sep : ss.Pairwise Separated) :
    Increasing (pick ws ss) := by
  induction ws generalizing ss with
  | nil => cases ss <;> simp [pick,Increasing]
  | cons a ws ih =>
    cases ss with
    | nil => simp [pick,Increasing]
    | cons s ss =>
      obtain ⟨h,m⟩ := List.pairwise_cons.mp sep
      rw [pick]
      refine List.pairwise_cons.mpr ⟨?_,ih m⟩
      intro x hx
      obtain ⟨t,w,b,rfl⟩ := pick_mem hx
      exact h t w a b

theorem pick_color {ws : List C} {ss : List (Block C)} (size : ws.length ≤ ss.length)
    (ok : ∀ s ∈ ss, ∀ a, c (s a) = a) :
    (pick ws ss).map c = ws := by
  induction ws generalizing ss with
  | nil => cases ss <;> rfl
  | cons a ws ih =>
    cases ss with
    | nil => simp at size
    | cons s ss =>
      obtain ⟨v,u⟩ := List.forall_mem_cons.mp ok
      rw [pick,List.map_cons,v,ih (by simpa using size) u]

theorem pick_sub {ws : List C} {ss : List (Block C)} (size : ws.length ≤ ss.length)
    (ok : ∀ s ∈ ss, ∀ a, c (s a) = a) {xs : List Index}
    (h : xs.Sublist (pick ws ss)) :
    ∃ ts, ts.Sublist ss ∧ ts.length = (xs.map c).length ∧ pick (xs.map c) ts = xs := by
  induction ws generalizing ss xs with
  | nil =>
    have : pick ([] : List C) ss = [] := by cases ss <;> rfl
    simp [this] at h
    subst xs
    exact ⟨[],List.nil_sublist _,rfl,rfl⟩
  | cons a ws ih =>
    cases ss with
    | nil => simp at size
    | cons s ss =>
      obtain ⟨v,u⟩ := List.forall_mem_cons.mp ok
      rw [pick] at h
      cases h with
      | cons _ h =>
        obtain ⟨ts,sub,l,e⟩ := ih (by simpa using size) u h
        exact ⟨ts,sub.cons _,l,e⟩
      | cons_cons _ h =>
        obtain ⟨ts,sub,l,e⟩ := ih (by simpa using size) u h
        exact ⟨s::ts,sub.cons_cons _,by simp [l],by rw [List.map_cons,v,pick,e]⟩

/-- One common witness satisfying all targets on a finite suborder and
all the requested indiscernibility tests, on a copy of the given word. -/
theorem thin (paint : Index.painted c) (cs : List C) (full : ∀ a, a ∈ cs)
    (J : Window) (ws : List C) (tests : List A)
    (target : List Index → W → Prop) (test : List Index → W → A → Prop)
    (avail : ∀ xs, J.On xs → ∃ w, ∀ zs : List Index, zs.Sublist xs → target zs w) :
    ∃ xs, J.On xs ∧ xs.map c = ws ∧ ∃ w,
      (∀ zs : List Index, zs.Sublist xs → target zs w) ∧
      ∀ us vs : List Index, us.Sublist xs → vs.Sublist xs → us.map c = vs.map c →
        ∀ a ∈ tests, test us w a ↔ test vs w a := by
  let ds := (subwords ws).flatMap fun u => tests.map fun a => (u,a)
  let ar : List C × A → Nat := fun i => i.1.length
  obtain ⟨ss,len,sep,p⟩ := blocks paint J (multiNeed 2 ar ws.length ds)
  obtain ⟨pool,sorted,inc⟩ := collect J (ss.flatMap fun s => cs.map s)
  obtain ⟨w,hw⟩ := avail pool sorted
  let f := fun (i : List C × A) (ts : List (Block C)) => decide (test (pick i.1 ts) w i.2)
  obtain ⟨ts,sub,size,h⟩ := all_arities [true,false] (by intro b; cases b <;> simp)
    ar ws.length ds f ss (by rw [len]; exact Nat.le_refl _)
  have col : ∀ s ∈ ts, ∀ a, c (s a) = a := fun s m a => (p s (sub.subset m) a).2
  have e := pick_color size col
  have r : (pick ws ts).Sublist pool := by
    refine embed (pick_sorted (List.Pairwise.sublist sub sep)) sorted.1 ?_
    intro z m
    obtain ⟨s,u,a,rfl⟩ := pick_mem m
    exact inc _ (List.mem_flatMap.mpr ⟨s,sub.subset u,List.mem_map.mpr ⟨a,full _,rfl⟩⟩)
      (p s (sub.subset u) a).1
  refine ⟨_,sorted.sub r,e,w,fun zs ss => hw zs (ss.trans r),?_⟩
  intro us vs su sv eq a ha
  have mem : (us.map c,a) ∈ ds :=
    List.mem_flatMap.mpr ⟨_,subwords_mem (e ▸ su.map c),List.mem_map.mpr ⟨_,ha,rfl⟩⟩
  obtain ⟨_,hom⟩ := h _ mem
  obtain ⟨u,mu,lu,eu⟩ := pick_sub size col su
  obtain ⟨v,mv,lv,ev⟩ := pick_sub size col sv
  rw [← eq] at lv ev
  have same : decide (test (pick (us.map c) u) w a) = decide (test (pick (us.map c) v) w a) :=
    (hom _ mu lu).trans (hom _ mv lv).symm
  simpa [eu,ev] using same

end EH26.Frame.Gap45
