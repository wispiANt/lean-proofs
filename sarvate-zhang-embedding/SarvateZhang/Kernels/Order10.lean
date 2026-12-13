module

public import SarvateZhang.PackedKernel

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def kernel_10_1_1_1_rows0 : List (List (Fin 10)) := [
  [4, 0, 2, 6, 1, 9, 3, 7, 5, 8]
]

private theorem kernel_10_1_1_1_rows0_ok :
    RowAudit .star 7 kernel_10_1_1_1_rows0 1 12 0x2000000000080000000000000000000080000000000000010000000000400000000000000000000400000040010000080000000000000000000001000000002000000000000000000000000010000000 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_1_1_triangles : List (List (Fin 10)) := [
  [6, 7, 8],
  [1, 2, 3],
  [0, 1, 6],
  [1, 4, 8],
  [1, 5, 7],
  [4, 7, 9],
  [0, 2, 7],
  [2, 8, 9],
  [0, 3, 8],
  [0, 5, 9],
  [2, 5, 6],
  [3, 4, 5],
  [3, 6, 9]
]

theorem kernel_10_1_1_1 : NewPairPartition 1 10 1 (· = .star) := by
  exact packedKernel (k := 1) kernel_10_1_1_1_triangles kernel_10_1_1_1_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_10_1_3_1_rows0 : List (List (Fin 10)) := [
  [1, 0, 2, 3, 4, 8, 5, 6, 7, 9],
  [8, 0, 1, 9, 2, 7, 3, 6, 4, 5],
  [6, 1, 8, 9, 0, 4, 2, 3, 5, 7]
]

private theorem kernel_10_1_3_1_rows0_ok :
    RowAudit .star 7 kernel_10_1_3_1_rows0 3 36 0x4081000000000000800004001000008102000000200001000008100000800200080000008100040000000001000008000000010000001000000102000000200000020008000040010000081000400100000010000080 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_3_1_triangles : List (List (Fin 10)) := [
  [1, 5, 9],
  [1, 4, 7],
  [2, 5, 8],
  [0, 3, 5],
  [0, 6, 7],
  [0, 2, 9],
  [2, 4, 6],
  [3, 4, 9],
  [3, 7, 8]
]

theorem kernel_10_1_3_1 : NewPairPartition 1 10 3 (· = .star) := by
  exact packedKernel (k := 1) kernel_10_1_3_1_triangles kernel_10_1_3_1_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_10_1_5_1_rows0 : List (List (Fin 10)) := [
  [1, 0, 5, 8, 2, 4, 3, 9, 6, 7],
  [2, 0, 1, 3, 4, 7, 5, 6, 8, 9],
  [6, 1, 2, 9, 0, 4, 3, 7, 5, 8],
  [9, 1, 2, 7, 0, 5, 3, 8, 4, 6],
  [8, 2, 4, 6, 0, 9, 1, 7, 3, 5]
]

private theorem kernel_10_1_5_1_rows0_ok :
    RowAudit .star 7 kernel_10_1_5_1_rows0 5 60 0x4081000008102040800004081020408002000010004080020008102000810004080000400100000800204001020400000040010204080020000100000810004001020008102040810200001000408000000810004080 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_5_1_triangles : List (List (Fin 10)) := [
  [0, 3, 6],
  [0, 7, 8],
  [1, 3, 4],
  [2, 5, 7],
  [4, 5, 9]
]

theorem kernel_10_1_5_1 : NewPairPartition 1 10 5 (· = .star) := by
  exact packedKernel (k := 1) kernel_10_1_5_1_triangles kernel_10_1_5_1_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_10_1_7_1_rows0 : List (List (Fin 10)) := [
  [1, 0, 5, 6, 2, 7, 3, 9, 4, 8],
  [2, 1, 4, 6, 0, 5, 3, 7, 8, 9],
  [6, 0, 3, 7, 1, 8, 2, 9, 4, 5],
  [4, 0, 1, 3, 2, 5, 6, 8, 7, 9],
  [0, 2, 7, 8, 1, 3, 4, 9, 5, 6],
  [3, 0, 2, 8, 1, 7, 4, 6, 5, 9],
  [9, 0, 1, 6, 2, 8, 3, 5, 4, 7]
]

private theorem kernel_10_1_7_1_rows0_ok :
    RowAudit .star 7 kernel_10_1_7_1_rows0 7 84 0x4081020408102040800004001020408102000010004081020408102000810204081020000100040810204081020408002040810204081020400102040810204081020008102040810204081000408102040810204080 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_7_1_triangles : List (List (Fin 10)) := [
  [5, 7, 8]
]

theorem kernel_10_1_7_1 : NewPairPartition 1 10 7 (· = .star) := by
  exact packedKernel (k := 1) kernel_10_1_7_1_triangles kernel_10_1_7_1_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_10_1_30_4_rows0 : List (List (Fin 10)) := [
  [5, 1, 3, 9, 0, 4, 2, 8, 6, 7],
  [2, 1, 5, 9, 0, 3, 4, 6, 7, 8],
  [0, 1, 6, 7, 2, 3, 4, 9, 5, 8],
  [4, 1, 3, 8, 0, 2, 5, 7, 6, 9],
  [5, 0, 3, 4, 1, 8, 2, 6, 7, 9],
  [8, 3, 5, 9, 0, 6, 1, 7, 2, 4],
  [9, 1, 3, 4, 0, 8, 2, 7, 5, 6],
  [9, 0, 5, 6, 1, 3, 2, 8, 4, 7],
  [6, 1, 4, 8, 0, 3, 2, 5, 7, 9],
  [6, 3, 5, 7, 0, 2, 1, 9, 4, 8],
  [1, 4, 5, 6, 0, 7, 2, 3, 8, 9],
  [2, 4, 6, 9, 0, 5, 1, 8, 3, 7],
  [3, 1, 4, 6, 0, 9, 2, 7, 5, 8],
  [7, 2, 4, 5, 0, 8, 1, 6, 3, 9],
  [1, 0, 2, 3, 4, 5, 6, 9, 7, 8],
  [0, 2, 4, 5, 1, 9, 3, 7, 6, 8],
  [1, 0, 2, 7, 3, 8, 4, 9, 5, 6],
  [9, 0, 2, 3, 1, 8, 4, 6, 5, 7],
  [4, 0, 2, 5, 1, 9, 3, 8, 6, 7],
  [0, 1, 3, 6, 2, 8, 4, 7, 5, 9],
  [3, 2, 6, 7, 0, 9, 1, 5, 4, 8],
  [8, 6, 7, 9, 0, 2, 1, 4, 3, 5],
  [7, 1, 5, 9, 0, 8, 2, 6, 3, 4],
  [4, 6, 8, 9, 0, 7, 1, 3, 2, 5],
  [8, 1, 3, 7, 0, 4, 2, 6, 5, 9],
  [6, 3, 5, 9, 0, 7, 1, 4, 2, 8],
  [7, 1, 3, 6, 0, 8, 2, 9, 4, 5],
  [2, 3, 4, 7, 0, 5, 1, 6, 8, 9],
  [3, 0, 4, 5, 1, 2, 6, 8, 7, 9],
  [5, 1, 2, 8, 0, 6, 3, 9, 4, 7]
]

private theorem kernel_10_1_30_4_rows0_ok :
    RowAudit .star 9 kernel_10_1_30_4_rows0 30 360 0x100804020100804020100800020100804020100804020100004020100804020100804020000804020100804020100804000100804020100804020100800020100804020100804020100004020100804020100804020000804020100804020100804000100804020100804020100800 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_30_4_triangles : List (List (Fin 10)) := []

theorem kernel_10_1_30_4 : NewPairPartition 4 10 30 (· = .star) := by
  exact packedKernel (k := 4) kernel_10_1_30_4_triangles kernel_10_1_30_4_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def kernel_10_1_0_2_rows0 : List (List (Fin 10)) := []

private theorem kernel_10_1_0_2_rows0_ok :
    RowAudit .star 8 kernel_10_1_0_2_rows0 0 0 0x0 := by
  unfold RowAudit
  decide +kernel

private def kernel_10_1_0_2_triangles : List (List (Fin 10)) := [
  [0, 7, 8],
  [1, 8, 0],
  [2, 0, 1],
  [3, 1, 2],
  [4, 2, 3],
  [5, 3, 4],
  [6, 4, 5],
  [7, 5, 6],
  [8, 6, 7],
  [0, 4, 7],
  [1, 5, 8],
  [2, 6, 0],
  [3, 7, 1],
  [4, 8, 2],
  [5, 0, 3],
  [6, 1, 4],
  [7, 2, 5],
  [8, 3, 6],
  [0, 3, 6],
  [1, 4, 7],
  [2, 5, 8],
  [9, 0, 4],
  [9, 1, 5],
  [9, 2, 6],
  [9, 3, 7],
  [9, 4, 8],
  [9, 5, 0],
  [9, 6, 1],
  [9, 7, 2],
  [9, 8, 3]
]

theorem kernel_10_1_0_2 : NewPairPartition 2 10 0 (· = .star) := by
  exact packedKernel (k := 2) kernel_10_1_0_2_triangles kernel_10_1_0_2_rows0_ok
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SarvateZhang
