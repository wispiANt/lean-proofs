module

public import Green24.Dimension
public import Green24.Domain

@[expose] public section

namespace Green24.Cone

/-- A face may discard redundant inequalities. Children are listed in
the order of the retained hyperplanes missing the chosen pivot. -/
inductive Fan where
  | stop
  | node (p : Ray) (mask : Nat) (children : List Fan)

def select : List Ray → Nat → List Ray
  | [], _ => []
  | v::H, k => if k%2=1 then v::select H (k/2) else select H (k/2)

theorem select_sub {v : Ray} {H : List Ray} {k : Nat} (h : v ∈ select H k) : v ∈ H := by
  induction H generalizing k with
  | nil => simp [select] at h
  | cons a H ih =>
    rw [select] at h
    split at h
    · rcases List.mem_cons.mp h with e|e
      · simp [e]
      exact List.mem_cons_of_mem _ (ih e)
    exact List.mem_cons_of_mem _ (ih h)

def active (H : List Ray) (p : Ray) := H.filter fun v => decide (0 < dot v p)

def fanOK : Nat → List Ray → List Ray → Fan → Bool
  | 0, _, _, .stop => true
  | n+1, H, F, .node p k ts =>
    let G := select H k
    let vs := active G p
    F.all (fun v => decide (dot v p = 0)) &&
    !vs.isEmpty && decide (vs.length = ts.length) &&
    (vs.zip ts).all fun e => fanOK n G (e.1::F) e.2
  | _, _, _, _ => false

def simplices : Nat → Fan → List (List Ray)
  | 0, _ => [[]]
  | n+1, .node p _ ts => (ts.flatMap (simplices n)).map (p :: ·)
  | _, .stop => []

theorem partner {α β : Type} {vs : List α} {ts : List β} (len : vs.length = ts.length)
    {v : α} (hv : v ∈ vs) : ∃ t, (v,t) ∈ vs.zip ts := by
  induction vs generalizing ts with
  | nil => simp at hv
  | cons a vs ih =>
    cases ts with
    | nil => simp at len
    | cons b ts =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rcases List.mem_cons.mp hv with rfl|e
      · exact ⟨b,by simp⟩
      obtain ⟨t,ht⟩ := ih len e
      exact ⟨t,by simp [ht]⟩

theorem fan_sound {n : Nat} {H F : List Ray} {t : Fan}
    (rank : RankBound F n) (ok : fanOK n H F t = true) :
    Region H F (simplices n t) := by
  induction n generalizing H F t with
  | zero =>
    intro q _ h
    rw [rank.done h]
    exact ⟨[],by simp [simplices],.zero⟩
  | succ n ih =>
    cases t with
    | stop => simp [fanOK] at ok
    | node p k ts =>
      let G := select H k
      simp only [fanOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      obtain ⟨⟨⟨hp,ne⟩,len⟩,sub⟩ := ok
      have pos : ∃ v ∈ G, 0 < dot v p := by
        have ex : active G p ≠ [] := by
          intro e
          change (! (active G p).isEmpty) = true at ne
          simp [e] at ne
        obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ex
        exact ⟨v,by simpa [active] using hv⟩
      intro x hx fx
      have gx : feasible G x := fun v hv => hx v (select_sub hv)
      apply pivot (H:=G) (F:=F) (T:=ts.flatMap (simplices n)) p hp pos _ x gx fx
      intro q gq fq bq
      obtain ⟨v,hv,vp,vq⟩ := bq
      have va : v ∈ active G p := by simp [active,hv,vp]
      obtain ⟨t,ht⟩ := partner len va
      have h := ih (rank.cut hp vp) (sub (v,t) ht) q gq (vanish_cons.mpr ⟨vq,fq⟩)
      obtain ⟨R,hR,s⟩ := h
      exact ⟨R,List.mem_flatMap.mpr ⟨t,(List.of_mem_zip ht).2,hR⟩,s⟩

theorem fan_cover {both : Bool} {t : Fan}
    (ok : fanOK 7 (halfspaces both) [] t = true)
    (cert : ∀ R ∈ simplices 7 t, Certified both R)
    (x : Ray) (hx : feasible (halfspaces both) x) : Covered both x := by
  obtain ⟨R,hR,s⟩ := fan_sound rank_seven ok x hx (by simp [vanish])
  exact cert R hR x s

end Green24.Cone
