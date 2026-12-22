module

public import EH26.CellsLabels

/-! One test family for all eligible readings, at fixed size parameters.
The dummy choice is available even when no valid copy exists. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker
open scoped Classical

abbrev Packet (C : Calendar) (k G : Nat) := Option (Address C k G) × Moves

variable {C : Calendar} {k G : Nat}

def test (T : Tower) (s : Nat) (p : Packet C k G) (d : Data) :=
  match p.1 with
  | none => False
  | some a => Q C (T.system G) a.copy (C.slots-(s+1)) (s+1)
      (a.copy.addr C s a.leaf) p.2 d

theorem compress (T : Tower) (s : Nat) :
    ∃ tags : List (Option (Address C k G)), ∃ r : Packet C k G → Packet C k G,
      (∀ p, (r p).1 ∈ tags) ∧ ∀ p d, test T s (r p) d ↔ test T s p d := by
  obtain ⟨l,h⟩ := (Address.limited (C:=C) (k:=k) (G:=G)).representatives
  let tags := none :: l.map some
  have pick (p : Packet C k G) : ∃ q : Packet C k G,
      q.1 ∈ tags ∧ ∀ d, test T s q d ↔ test T s p d := by
    obtain ⟨_|a,M⟩ := p
    · exact ⟨(none,M),List.mem_cons_self,fun _ => Iff.rfl⟩
    obtain ⟨b,hb,e⟩ := h a
    obtain ⟨same,eq⟩ := Address.same e
    obtain ⟨N,m⟩ := same.pattern.align M
    refine ⟨(some b,N),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hb,rfl⟩),fun d => ?_⟩
    simp only [test]
    rw [← eq,← same.addr C s _ a.small]
    exact (same.q _ _ _ _ _ (fun _ h => h.1) m).symm
  exact ⟨tags,fun p => (pick p).choose,fun _ => (pick _).choose_spec.1,
    fun _ => (pick _).choose_spec.2⟩

theorem test_sa (T : Tower) (s : Nat) :
    SA (external (Packet C k G) ⊗ᵣ Pixels) (fun x => test T s x.1 x.2) := by
  obtain ⟨tags,r,mem,e⟩ := compress (C:=C) (k:=k) (G:=G) T s
  let p (i : Option (Address C k G)) (x : Packet C k G × Data) :=
    test T s (i,(r x.1).2) x.2
  have h (i : Option (Address C k G)) (_ : i ∈ tags) :
      SA (external (Packet C k G) ⊗ᵣ Pixels) (p i) := by
    cases i with
    | none => exact .fixed False
    | some a =>
      have u : PolyMap (external (Packet C k G)) Canvas (fun t => (r t).2) :=
        fun _ _ => .coord trivial
      have v : a.copy.Valid C (T.system G) k := ⟨a.group,a.valid⟩
      exact (q_sa v (C.slots-(s+1)) (s+1) (a.copy.addr C s a.leaf) (fun _ t => t.1)).pull
        ((u.comp PolyMap.fst).pair PolyMap.snd)
  exact (SA.tag (tag:=fun t => (r t).1) tags mem (p:=p) h).congr (fun x => e x.1 x.2)

variable {H : Schedule k}

def address (B : Blocks H) (hg : B.group < G) (x : Nat) (hx : x ≤ B.last) :
    Address H.clock k G := ⟨B.copy,x,B.refinement,B.enumerated,hg,hx⟩

end EH26.Cells
