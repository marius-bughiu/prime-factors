import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! A lower bound from distinct, certified primes. Completeness of the list is unnecessary. -/
namespace PrimeFactors.Primorial1481
open Finset
set_option exponentiation.threshold 4096

private def b0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
private theorem v0 : ∀ p∈b0, p.Prime ∧ p≤1481 := by
  unfold b0
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
private theorem v1 : ∀ p∈b1, p.Prime ∧ p≤1481 := by
  unfold b1
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b2 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
private theorem v2 : ∀ p∈b2, p.Prime ∧ p≤1481 := by
  unfold b2
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b3 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
private theorem v3 : ∀ p∈b3, p.Prime ∧ p≤1481 := by
  unfold b3
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b4 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
private theorem v4 : ∀ p∈b4, p.Prime ∧ p≤1481 := by
  unfold b4
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b5 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
private theorem v5 : ∀ p∈b5, p.Prime ∧ p≤1481 := by
  unfold b5
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b6 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
private theorem v6 : ∀ p∈b6, p.Prime ∧ p≤1481 := by
  unfold b6
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b7 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private theorem v7 : ∀ p∈b7, p.Prime ∧ p≤1481 := by
  unfold b7
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b8 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
private theorem v8 : ∀ p∈b8, p.Prime ∧ p≤1481 := by
  unfold b8
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b9 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
private theorem v9 : ∀ p∈b9, p.Prime ∧ p≤1481 := by
  unfold b9
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b10 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private theorem v10 : ∀ p∈b10, p.Prime ∧ p≤1481 := by
  unfold b10
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b11 : List ℕ := [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]
private theorem v11 : ∀ p∈b11, p.Prime ∧ p≤1481 := by
  unfold b11
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b12 : List ℕ := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283]
private theorem v12 : ∀ p∈b12, p.Prime ∧ p≤1481 := by
  unfold b12
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b13 : List ℕ := [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423]
private theorem v13 : ∀ p∈b13, p.Prime ∧ p≤1481 := by
  unfold b13
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def b14 : List ℕ := [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481]
private theorem v14 : ∀ p∈b14, p.Prime ∧ p≤1481 := by
  unfold b14
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num, by decide⟩,?_⟩
  simp
private def witness := b0++b1++b2++b3++b4++b5++b6++b7++b8++b9++b10++b11++b12++b13++b14
private theorem certified : ∀ p∈witness, p.Prime ∧ p≤1481 := by
  intro p hp
  simp only [witness,List.mem_append, or_assoc] at hp
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · exact v0 p hp
  · exact v1 p hp
  · exact v2 p hp
  · exact v3 p hp
  · exact v4 p hp
  · exact v5 p hp
  · exact v6 p hp
  · exact v7 p hp
  · exact v8 p hp
  · exact v9 p hp
  · exact v10 p hp
  · exact v11 p hp
  · exact v12 p hp
  · exact v13 p hp
  · exact v14 p hp
private theorem product_le : witness.prod ≤ primorial 1481 := by
  have nodup : witness.Nodup := by decide +kernel
  have eq : witness.toFinset.prod id = witness.prod := by simpa using List.prod_toFinset id nodup
  rw [←eq,primorial]
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    obtain ⟨prime,le⟩ := certified p (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩
  · intro p hp _
    exact (mem_filter.mp hp).2.one_le

theorem six_times_bound : 6*(2:ℕ)^2048 < primorial 1481 :=
  lt_of_lt_of_le (by decide +kernel : 6*(2:ℕ)^2048 < witness.prod) product_le

theorem bound : (2:ℕ)^2048 < primorial 1481 :=
  (by decide +kernel : (2:ℕ)^2048 ≤ 6*(2:ℕ)^2048).trans_lt six_times_bound

end PrimeFactors.Primorial1481
