module

public import SarvateZhang.PackedKernel

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def kernel_6_1_3_1_rows0 : List (List (Fin 6)) := [
  [4, 0, 3, 5, 1, 2],
  [2, 0, 3, 5, 1, 4],
  [3, 0, 1, 5, 2, 4]
]

private theorem kernel_6_1_3_1_rows0_ok :
    RowAudit .star 5 kernel_6_1_3_1_rows0 3 24 0x4210002008421084010842108021004210000108400 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_3_1_triangles : List (List (Fin 6)) := [
  [0, 1, 5]
]

theorem kernel_6_1_3_1 : NewPairPartition 1 6 3 (· = .star) := by
  exact packedKernel (k := 1) kernel_6_1_3_1_triangles kernel_6_1_3_1_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_9_3_rows0 : List (List (Fin 6)) := [
  [3, 1, 4, 5, 0, 2],
  [2, 1, 3, 5, 0, 4],
  [0, 1, 3, 5, 2, 4],
  [5, 1, 2, 4, 0, 3],
  [1, 0, 2, 4, 3, 5],
  [4, 0, 1, 5, 2, 3],
  [2, 0, 4, 5, 1, 3],
  [4, 1, 2, 3, 0, 5],
  [0, 2, 3, 4, 1, 5]
]

private theorem kernel_6_1_9_3_rows0_ok :
    RowAudit .star 7 kernel_6_1_9_3_rows0 9 72 0x81030408100040c1830408002040c1830400103040c1020008103060c100 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_9_3_triangles : List (List (Fin 6)) := [
  [0, 1, 5],
  [1, 2, 3],
  [3, 4, 5]
]

theorem kernel_6_1_9_3 : NewPairPartition 3 6 9 (· = .star) := by
  exact packedKernel (k := 3) kernel_6_1_9_3_triangles kernel_6_1_9_3_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_15_5_rows0 : List (List (Fin 6)) := [
  [0, 1, 3, 4, 2, 5],
  [5, 0, 3, 4, 1, 2],
  [2, 0, 3, 4, 1, 5],
  [3, 1, 2, 4, 0, 5],
  [4, 1, 2, 5, 0, 3],
  [2, 0, 1, 5, 3, 4],
  [1, 0, 2, 4, 3, 5],
  [1, 3, 4, 5, 0, 2],
  [0, 1, 3, 4, 2, 5],
  [3, 1, 2, 4, 0, 5],
  [5, 1, 3, 4, 0, 2],
  [4, 0, 1, 2, 3, 5],
  [0, 1, 3, 5, 2, 4],
  [2, 0, 1, 3, 4, 5],
  [4, 0, 1, 3, 2, 5]
]

private theorem kernel_6_1_15_5_rows0_ok :
    RowAudit .star 8 kernel_6_1_15_5_rows0 15 120 0x404040304040004040504040400040304040404000405030503040004040404050400 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_15_5_triangles : List (List (Fin 6)) := [
  [0, 1, 3],
  [0, 4, 5],
  [2, 3, 4],
  [1, 2, 5],
  [1, 3, 5]
]

theorem kernel_6_1_15_5 : NewPairPartition 5 6 15 (· = .star) := by
  exact packedKernel (k := 5) kernel_6_1_15_5_triangles kernel_6_1_15_5_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_21_7_rows0 : List (List (Fin 6)) := [
  [2, 0, 3, 4, 1, 5],
  [5, 2, 3, 4, 0, 1],
  [1, 2, 3, 5, 0, 4],
  [0, 2, 3, 5, 1, 4],
  [3, 0, 4, 5, 1, 2],
  [5, 0, 2, 4, 1, 3],
  [4, 0, 1, 2, 3, 5],
  [3, 2, 4, 5, 0, 1],
  [4, 0, 1, 3, 2, 5],
  [2, 1, 3, 4, 0, 5],
  [0, 1, 2, 3, 4, 5],
  [1, 0, 3, 5, 2, 4],
  [3, 0, 2, 4, 1, 5],
  [5, 0, 2, 4, 1, 3],
  [0, 1, 2, 4, 3, 5],
  [1, 3, 4, 5, 0, 2],
  [2, 1, 4, 5, 0, 3],
  [4, 0, 3, 5, 1, 2],
  [1, 0, 2, 4, 3, 5],
  [3, 1, 2, 4, 0, 5],
  [2, 0, 3, 4, 1, 5]
]

private theorem kernel_6_1_21_7_rows0_ok :
    RowAudit .star 8 kernel_6_1_21_7_rows0 21 168 0x506050605050006060505060600060605050606000606060506060006050505060600 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_21_7_triangles : List (List (Fin 6)) := [
  [0, 1, 3],
  [1, 2, 4],
  [1, 4, 5],
  [0, 2, 5],
  [2, 3, 5],
  [0, 3, 4],
  [0, 4, 5]
]

theorem kernel_6_1_21_7 : NewPairPartition 7 6 21 (· = .star) := by
  exact packedKernel (k := 7) kernel_6_1_21_7_triangles kernel_6_1_21_7_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_27_9_rows0 : List (List (Fin 6)) := [
  [1, 2, 3, 5, 0, 4],
  [0, 1, 2, 3, 4, 5],
  [4, 1, 2, 3, 0, 5],
  [5, 2, 3, 4, 0, 1],
  [2, 1, 3, 4, 0, 5],
  [3, 0, 2, 4, 1, 5],
  [5, 1, 2, 3, 0, 4],
  [1, 0, 3, 4, 2, 5],
  [4, 0, 1, 2, 3, 5],
  [2, 0, 1, 5, 3, 4],
  [0, 2, 4, 5, 1, 3],
  [4, 1, 2, 5, 0, 3],
  [3, 2, 4, 5, 0, 1],
  [5, 0, 1, 4, 2, 3],
  [2, 1, 4, 5, 0, 3],
  [3, 1, 4, 5, 0, 2],
  [0, 2, 3, 5, 1, 4],
  [1, 0, 2, 3, 4, 5],
  [1, 0, 4, 5, 2, 3],
  [0, 2, 3, 4, 1, 5],
  [5, 0, 2, 4, 1, 3],
  [4, 0, 1, 2, 3, 5],
  [2, 0, 1, 5, 3, 4],
  [3, 0, 2, 4, 1, 5],
  [3, 1, 2, 5, 0, 4],
  [5, 0, 3, 4, 1, 2],
  [4, 0, 2, 5, 1, 3]
]

private theorem kernel_6_1_27_9_rows0_ok :
    RowAudit .star 9 kernel_6_1_27_9_rows0 27 216 0x2010070381c10000381c0e080401c00070401c0e07038000e070381c1007000180e080381c0c00 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_27_9_triangles : List (List (Fin 6)) := [
  [0, 1, 2],
  [0, 1, 3],
  [0, 1, 4],
  [0, 2, 5],
  [0, 3, 5],
  [2, 3, 4],
  [2, 3, 4],
  [1, 2, 5],
  [1, 4, 5]
]

theorem kernel_6_1_27_9 : NewPairPartition 9 6 27 (· = .star) := by
  exact packedKernel (k := 9) kernel_6_1_27_9_triangles kernel_6_1_27_9_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_30_8_rows0 : List (List (Fin 6)) := [
  [0, 1, 2, 4, 3, 5],
  [0, 1, 2, 5, 3, 4],
  [0, 1, 3, 4, 2, 5],
  [1, 0, 2, 3, 4, 5],
  [1, 0, 2, 4, 3, 5],
  [1, 0, 4, 5, 2, 3],
  [2, 3, 4, 5, 0, 1],
  [4, 2, 3, 5, 0, 1],
  [0, 2, 3, 5, 1, 4],
  [2, 0, 1, 3, 4, 5],
  [2, 0, 1, 5, 3, 4],
  [1, 3, 4, 5, 0, 2],
  [2, 0, 4, 5, 1, 3],
  [5, 1, 3, 4, 0, 2],
  [0, 3, 4, 5, 1, 2],
  [3, 0, 4, 5, 1, 2],
  [3, 0, 1, 5, 2, 4],
  [4, 1, 2, 5, 0, 3],
  [3, 0, 2, 4, 1, 5],
  [5, 1, 2, 4, 0, 3],
  [1, 2, 3, 5, 0, 4],
  [3, 1, 2, 5, 0, 4],
  [4, 0, 1, 5, 2, 3],
  [4, 0, 1, 3, 2, 5],
  [4, 0, 2, 3, 1, 5],
  [2, 1, 3, 4, 0, 5],
  [3, 1, 2, 4, 0, 5],
  [5, 0, 2, 4, 1, 3],
  [5, 0, 2, 3, 1, 4],
  [5, 0, 1, 3, 2, 4]
]

private theorem kernel_6_1_30_8_rows0_ok :
    RowAudit .star 8 kernel_6_1_30_8_rows0 30 240 0x808080808080008080808080800080808080808000808080808080008080808080800 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_30_8_triangles : List (List (Fin 6)) := []

theorem kernel_6_1_30_8 : NewPairPartition 8 6 30 (· = .star) := by
  exact packedKernel (k := 8) kernel_6_1_30_8_triangles kernel_6_1_30_8_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_6_1_0_2_rows0 : List (List (Fin 6)) := []

private theorem kernel_6_1_0_2_rows0_ok :
    RowAudit .star 6 kernel_6_1_0_2_rows0 0 0 0x0 := by
  unfold RowAudit
  decide +kernel

private def kernel_6_1_0_2_triangles : List (List (Fin 6)) := [
  [5, 0, 1],
  [5, 1, 2],
  [5, 2, 3],
  [5, 3, 4],
  [5, 4, 0],
  [0, 2, 4],
  [1, 3, 0],
  [2, 4, 1],
  [3, 0, 2],
  [4, 1, 3]
]

theorem kernel_6_1_0_2 : NewPairPartition 2 6 0 (· = .star) := by
  exact packedKernel (k := 2) kernel_6_1_0_2_triangles kernel_6_1_0_2_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SarvateZhang
