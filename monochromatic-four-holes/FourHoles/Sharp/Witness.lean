module
public import FourHoles.Sharp.Balanced

@[expose] public section
namespace FourHoles
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def leftTop : List P := [p0,p43,p1,p2,p44,p3,p45,p4,p46,p5,p47,p6,p7,p48,p8,p9,p49,p10,p50,p11,p12]
def rightTop : List P := [p51,p13,p52,p14,p53,p15,p54,p16,p55,p17,p56,p18,p57,p19,p20,p58,p21,p59,p22,p60,p23,p61]
def leftBot : List P := [p62,p24,p63,p64,p25,p65,p26,p66,p27,p67,p28,p68,p69,p29,p70,p71,p30,p72,p31,p73,p74]
def rightBot : List P := [p32,p75,p33,p76,p34,p77,p35,p78,p36,p79,p37,p80,p38,p81,p82,p39,p83,p40,p84,p41,p85,p42]
def topRow := leftTop ++ rightTop
def botRow := leftBot ++ rightBot

theorem same {l r : List P}
    (h : l.all (fun a => r.any (fun b => a.x == b.x && a.y == b.y)) = true)
    (n : (l.map P.x).Nodup) (m : (r.map P.x).Nodup) (e : l.length = r.length) :
    sites l = sites r := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨b,hb,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
    simp only [Bool.and_eq_true,beq_iff_eq] at t
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,by funext i; simp [pt,t.1,t.2]⟩)
  · rw [counts (distinct m),counts (distinct n),e]

theorem balancedDrawing : Nested (sites allSites) := by
  have nd : ((topRow ++ botRow).map P.x).Nodup := by decide +kernel
  have eq : sites (topRow ++ botRow) = sites allSites :=
    same (by decide +kernel) nd uniqueX rfl
  rw [← eq]
  refine ⟨sites topRow,sites botRow,sites leftTop,sites rightTop,sites leftBot,sites rightBot,
    split_ok nd (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    split_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    split_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩
end FourHoles
