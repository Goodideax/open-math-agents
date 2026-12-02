import OMAStatements.S_mo_485273

namespace MO485273

open OMA.S_mo_485273 Matrix Filter Topology

noncomputable section


private lemma isClosed_int_range : IsClosed {x : ℝ | ∃ z : ℤ, x = (z : ℝ)} := by
  rw [← isOpen_compl_iff]
  rw [Metric.isOpen_iff]
  intro x hx
  have hnot : ∀ z : ℤ, x ≠ (z : ℝ) := fun z hz => hx ⟨z, hz⟩
  have hlt1 : ((⌊x⌋ : ℤ) : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hnot ⌊x⌋))
  have hlt2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨min (x - ⌊x⌋) (⌊x⌋ + 1 - x), by positivity, ?_⟩
  intro y hy ⟨z, hz⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hy1 : (⌊x⌋ : ℝ) < (z : ℝ) := by
    have := hy.1
    have hmin : min (x - ⌊x⌋) (⌊x⌋ + 1 - x) ≤ x - ⌊x⌋ := min_le_left _ _
    linarith
  have hy2 : (z : ℝ) < (⌊x⌋ : ℝ) + 1 := by
    have := hy.2
    have hmin : min (x - ⌊x⌋) (⌊x⌋ + 1 - x) ≤ ⌊x⌋ + 1 - x := min_le_right _ _
    linarith
  have hz1 : ⌊x⌋ < z := by exact_mod_cast hy1
  have hz2 : z < ⌊x⌋ + 1 := by exact_mod_cast hy2
  omega

private def hurwitzLattice : Set (Fin 4 → ℝ) :=
  {v | (∀ i, ∃ z : ℤ, v i = z) ∨ (∀ i, ∃ z : ℤ, v i = z + (1 / 2 : ℝ))}

private lemma isClosed_hurwitzLattice : IsClosed hurwitzLattice := by
  have h1 : IsClosed {v : Fin 4 → ℝ | ∀ i, ∃ z : ℤ, v i = z} := by
    have : {v : Fin 4 → ℝ | ∀ i, ∃ z : ℤ, v i = z} =
        ⋂ i : Fin 4, (fun v : Fin 4 → ℝ => v i) ⁻¹' {x : ℝ | ∃ z : ℤ, x = z} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_int_range.preimage (continuous_apply i)
  have h2 : IsClosed {v : Fin 4 → ℝ | ∀ i, ∃ z : ℤ, v i = z + (1 / 2 : ℝ)} := by
    have : {v : Fin 4 → ℝ | ∀ i, ∃ z : ℤ, v i = z + (1 / 2 : ℝ)} =
        (fun v : Fin 4 → ℝ => fun i => v i - 1 / 2) ⁻¹'
          {v : Fin 4 → ℝ | ∀ i, ∃ z : ℤ, v i = z} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor <;> intro hv i <;> obtain ⟨z, hz⟩ := hv i <;> exact ⟨z, by linarith⟩
    rw [this]
    exact h1.preimage (continuous_pi fun i => (continuous_apply i).sub continuous_const)
  exact h1.union h2

private def hurwitzSubgroup : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {g | (∀ v ∈ hurwitzLattice, g.1.mulVec v ∈ hurwitzLattice) ∧
                  (∀ v ∈ hurwitzLattice, (g⁻¹).1.mulVec v ∈ hurwitzLattice)}
  one_mem' := by
    constructor <;> intro v hv <;> simpa using hv
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    constructor
    · intro v hv
      have hmul : (a * b).1.mulVec v = a.1.mulVec (b.1.mulVec v) := by
        simp [Matrix.mulVec_mulVec]
      rw [hmul]
      exact ha1 _ (hb1 _ hv)
    · intro v hv
      have hmul : ((a * b)⁻¹).1.mulVec v = (b⁻¹).1.mulVec ((a⁻¹).1.mulVec v) := by
        rw [_root_.mul_inv_rev]
        simp [Matrix.mulVec_mulVec]
      rw [hmul]
      exact hb2 _ (ha2 _ hv)
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨ha2, ?_⟩
    simpa using ha1

private lemma isClosed_hurwitzSubgroup :
    IsClosed (hurwitzSubgroup : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have hcont_mulVec : ∀ v : Fin 4 → ℝ,
      Continuous (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => g.1.mulVec v) := by
    intro v
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val :
        Continuous fun g : Matrix.orthogonalGroup (Fin 4) ℝ => (g.1 : Fin 4 → Fin 4 → ℝ)))).mul
        continuous_const
  have hcont_inv_mulVec : ∀ v : Fin 4 → ℝ,
      Continuous (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => (g⁻¹).1.mulVec v) := by
    intro v
    exact (hcont_mulVec v).comp continuous_inv
  have heq : (hurwitzSubgroup : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      (⋂ v : Fin 4 → ℝ, ⋂ (_ : v ∈ hurwitzLattice),
          (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => g.1.mulVec v) ⁻¹' hurwitzLattice) ∩
      (⋂ v : Fin 4 → ℝ, ⋂ (_ : v ∈ hurwitzLattice),
          (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => (g⁻¹).1.mulVec v) ⁻¹' hurwitzLattice) := by
    ext g
    simp [hurwitzSubgroup]
  rw [heq]
  refine (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_hurwitzLattice.preimage (hcont_mulVec v)).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_hurwitzLattice.preimage (hcont_inv_mulVec v))

private lemma orthogonalGroup_inv_val {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (g⁻¹).1 = g.1ᵀ := by
  have hmul : g.1 * (g⁻¹).1 = 1 := by
    have := congr_arg Subtype.val (mul_inv_cancel g)
    simpa using this
  have hmul' : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2
  calc (g⁻¹).1 = 1 * (g⁻¹).1 := by simp
    _ = (g.1ᵀ * g.1) * (g⁻¹).1 := by rw [hmul']
    _ = g.1ᵀ * (g.1 * (g⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = g.1ᵀ := by rw [hmul, Matrix.mul_one]

private lemma signedPerms_row_unique {n : ℕ} {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ signedPerms n) (i : Fin n) :
    ∃ j : Fin n, (g.1 i j = 1 ∨ g.1 i j = -1) ∧ ∀ k ≠ j, g.1 i k = 0 := by
  have hrow : ∑ k : Fin n, (g.1 i k) ^ 2 = 1 := by
    have hmul : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp g.2
    have h := congr_fun (congr_fun hmul i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    convert h using 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsq : ∀ k, (g.1 i k) ^ 2 = 0 ∨ (g.1 i k) ^ 2 = 1 := by
    intro k
    rcases hg i k with h | h | h <;> simp [h]
  have hex : ∃ j, g.1 i j ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ k : Fin n, (g.1 i k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [h k]
    linarith
  obtain ⟨j, hj⟩ := hex
  have hjsq : (g.1 i j) ^ 2 = 1 := by
    rcases hsq j with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hj
    · exact h
  have hjpm : g.1 i j = 1 ∨ g.1 i j = -1 := by
    rcases hg i j with h | h | h
    · exact absurd h hj
    · left; exact h
    · right; exact h
  refine ⟨j, hjpm, fun k hkj => ?_⟩
  by_contra hkz
  have hksq : (g.1 i k) ^ 2 = 1 := by
    rcases hsq k with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hkz
    · exact h
  have hge : (g.1 i j) ^ 2 + (g.1 i k) ^ 2 ≤ ∑ l : Fin n, (g.1 i l) ^ 2 := by
    have hsub : ({j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (g.1 i l) ^ 2) hsub
      (fun l _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hkj)] at hle
    exact hle
  linarith

private lemma signedPerms_inv {n : ℕ} {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ signedPerms n) : g⁻¹ ∈ signedPerms n := by
  intro i j
  rw [orthogonalGroup_inv_val, Matrix.transpose_apply]
  exact hg j i

private lemma signedPerms_mulVec_hurwitz {g : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hg : g ∈ signedPerms 4) {v : Fin 4 → ℝ} (hv : v ∈ hurwitzLattice) :
    g.1.mulVec v ∈ hurwitzLattice := by
  have hentry : ∀ i, ∃ j, g.1.mulVec v i = v j ∨ g.1.mulVec v i = -v j := by
    intro i
    obtain ⟨j, hjpm, hzero⟩ := signedPerms_row_unique hg i
    refine ⟨j, ?_⟩
    have hsum : g.1.mulVec v i = g.1 i j * v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · intro k _ hkj; simp [hzero k hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum]
    rcases hjpm with h | h <;> simp [h]
  rcases hv with hv | hv
  · left
    intro i
    obtain ⟨j, h | h⟩ := hentry i
    · obtain ⟨z, hz⟩ := hv j
      exact ⟨z, by rw [h, hz]⟩
    · obtain ⟨z, hz⟩ := hv j
      exact ⟨-z, by rw [h, hz]; push_cast; ring⟩
  · right
    intro i
    obtain ⟨j, h | h⟩ := hentry i
    · obtain ⟨z, hz⟩ := hv j
      exact ⟨z, by rw [h, hz]⟩
    · obtain ⟨z, hz⟩ := hv j
      exact ⟨-z - 1, by rw [h, hz]; push_cast; ring⟩

private lemma signedPerms_subset_hurwitzSubgroup :
    signedPerms 4 ⊆ (hurwitzSubgroup : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  intro g hg
  exact ⟨fun v hv => signedPerms_mulVec_hurwitz hg hv,
         fun v hv => signedPerms_mulVec_hurwitz (signedPerms_inv hg) hv⟩

private def hadamard4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1/2 : ℝ),  1/2,  1/2,  1/2;
     (1/2 : ℝ), -1/2,  1/2, -1/2;
     (1/2 : ℝ),  1/2, -1/2, -1/2;
     (1/2 : ℝ), -1/2, -1/2,  1/2]

private lemma hadamard4_mem_O4 : hadamard4Mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard4Mat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private def hadamard4 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨hadamard4Mat, hadamard4_mem_O4⟩

private lemma hadamard4_inv_eq : hadamard4⁻¹ = hadamard4 := by
  have hsq : hadamard4Mat * hadamard4Mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard4Mat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hmul : hadamard4 * hadamard4 = 1 := Subtype.ext hsq
  exact mul_eq_one_iff_inv_eq.mp hmul

private lemma hadamard4_mulVec_hurwitz {v : Fin 4 → ℝ} (hv : v ∈ hurwitzLattice) :
    hadamard4Mat.mulVec v ∈ hurwitzLattice := by
  have h0 : hadamard4Mat.mulVec v 0 = (v 0 + v 1 + v 2 + v 3) / 2 := by
    simp [hadamard4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h1 : hadamard4Mat.mulVec v 1 = (v 0 - v 1 + v 2 - v 3) / 2 := by
    simp [hadamard4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h2 : hadamard4Mat.mulVec v 2 = (v 0 + v 1 - v 2 - v 3) / 2 := by
    simp [hadamard4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h3 : hadamard4Mat.mulVec v 3 = (v 0 - v 1 - v 2 + v 3) / 2 := by
    simp [hadamard4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rcases hv with hv | hv
  · obtain ⟨z0, hz0⟩ := hv 0
    obtain ⟨z1, hz1⟩ := hv 1
    obtain ⟨z2, hz2⟩ := hv 2
    obtain ⟨z3, hz3⟩ := hv 3
    by_cases heven : Even (z0 + z1 + z2 + z3)
    · obtain ⟨k, hk⟩ := heven
      have hsum : (z0 + z1 + z2 + z3 : ℝ) = 2 * k := by
        exact_mod_cast (by omega : z0 + z1 + z2 + z3 = 2 * k)
      left
      intro i
      match i with
      | 0 => exact ⟨k, by rw [h0, hz0, hz1, hz2, hz3]; linarith⟩
      | 1 => exact ⟨k - z1 - z3, by rw [h1, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 2 => exact ⟨k - z2 - z3, by rw [h2, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 3 => exact ⟨k - z1 - z2, by rw [h3, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
    · rw [Int.not_even_iff_odd] at heven
      obtain ⟨k, hk⟩ := heven
      have hsum : (z0 + z1 + z2 + z3 : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      right
      intro i
      match i with
      | 0 => exact ⟨k, by rw [h0, hz0, hz1, hz2, hz3]; linarith⟩
      | 1 => exact ⟨k - z1 - z3, by rw [h1, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 2 => exact ⟨k - z2 - z3, by rw [h2, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 3 => exact ⟨k - z1 - z2, by rw [h3, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
  · obtain ⟨z0, hz0⟩ := hv 0
    obtain ⟨z1, hz1⟩ := hv 1
    obtain ⟨z2, hz2⟩ := hv 2
    obtain ⟨z3, hz3⟩ := hv 3
    by_cases heven : Even (z0 + z1 + z2 + z3)
    · obtain ⟨k, hk⟩ := heven
      have hsum : (z0 + z1 + z2 + z3 : ℝ) = 2 * k := by
        exact_mod_cast (by omega : z0 + z1 + z2 + z3 = 2 * k)
      left
      intro i
      match i with
      | 0 => exact ⟨k + 1, by rw [h0, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 1 => exact ⟨k - z1 - z3, by rw [h1, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 2 => exact ⟨k - z2 - z3, by rw [h2, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 3 => exact ⟨k - z1 - z2, by rw [h3, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
    · rw [Int.not_even_iff_odd] at heven
      obtain ⟨k, hk⟩ := heven
      have hsum : (z0 + z1 + z2 + z3 : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      right
      intro i
      match i with
      | 0 => exact ⟨k + 1, by rw [h0, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 1 => exact ⟨k - z1 - z3, by rw [h1, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 2 => exact ⟨k - z2 - z3, by rw [h2, hz0, hz1, hz2, hz3]; push_cast; linarith⟩
      | 3 => exact ⟨k - z1 - z2, by rw [h3, hz0, hz1, hz2, hz3]; push_cast; linarith⟩

private def rot35Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(3/5 : ℝ), -4/5, 0, 0;
     (4/5 : ℝ),  3/5, 0, 0;
     0,          0,   1, 0;
     0,          0,   0, 1]

private lemma rot35_mem_O4 : rot35Mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot35Mat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma not_maximal_four :
    ¬ (∀ K : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) →
      signedPerms 4 ⊆ (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) →
        (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) = signedPerms 4 ∨ K = ⊤) := by
  intro hmax
  rcases hmax hurwitzSubgroup isClosed_hurwitzSubgroup signedPerms_subset_hurwitzSubgroup with h1 | h2
  · have hmem : hadamard4 ∈ (hurwitzSubgroup : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
      refine ⟨fun v hv => hadamard4_mulVec_hurwitz hv, ?_⟩
      rw [hadamard4_inv_eq]
      exact fun v hv => hadamard4_mulVec_hurwitz hv
    rw [h1] at hmem
    have h00 := hmem 0 0
    simp [hadamard4, hadamard4Mat] at h00
    norm_num at h00
  · let r : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨rot35Mat, rot35_mem_O4⟩
    have hr : r ∈ hurwitzSubgroup := by rw [h2]; trivial
    let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    have he0 : e0 ∈ hurwitzLattice := by
      left
      intro i
      match i with
      | 0 => exact ⟨1, by simp [e0]⟩
      | 1 => exact ⟨0, by simp [e0]⟩
      | 2 => exact ⟨0, by simp [e0]⟩
      | 3 => exact ⟨0, by simp [e0]⟩
    have hre0 := hr.1 e0 he0
    have hval : rot35Mat.mulVec e0 0 = 3 / 5 := by
      simp [rot35Mat, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rcases hre0 with h | h
    · obtain ⟨z, hz⟩ := h 0
      rw [hval] at hz
      have h1 : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < z)
      have h2 : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
      omega
    · obtain ⟨z, hz⟩ := h 0
      rw [hval] at hz
      have h1 : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < z)
      have h2 : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
      omega


/-! ### Basic signed permutation elements in `O(n)` -/

private def diagSignMat (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i = k then (-1 : ℝ) else 1

private lemma diagSignMat_mem_O (n : ℕ) (k : Fin n) :
    diagSignMat n k ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simp only [diagSignMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  by_cases h : i = k <;> simp [h]

private def diagSign (n : ℕ) (k : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨diagSignMat n k, diagSignMat_mem_O n k⟩

private lemma diagSign_mem_signedPerms (n : ℕ) (k : Fin n) :
    diagSign n k ∈ signedPerms n := by
  intro i j
  simp only [diagSign, diagSignMat, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k <;> simp [hik]
  · simp [hij]

private lemma diagSign_conj_apply {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (diagSignMat n k * A * diagSignMat n k) i j =
      (if i = k then (-1 : ℝ) else 1) * A i j * (if j = k then (-1 : ℝ) else 1) := by
  simp [diagSignMat, Matrix.diagonal_mul, Matrix.mul_diagonal]

private def permOMat (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if σ j = i then (1 : ℝ) else 0

private lemma permOMat_mem_O (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOMat n σ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [permOMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp [Equiv.Perm.inv_def]
  · intro k _ hk
    have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def permO (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨permOMat n σ, permOMat_mem_O n σ⟩

private lemma permO_mem_signedPerms (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permO n σ ∈ signedPerms n := by
  intro i j
  simp only [permO, permOMat, Matrix.of_apply]
  split_ifs <;> simp

private lemma permOMat_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permOMat n σ * A * (permOMat n σ)ᵀ) i j = A (σ⁻¹ i) (σ⁻¹ j) := by
  simp only [Matrix.mul_apply, permOMat, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp [Equiv.Perm.inv_def]
    · intro k _ hk
      have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Elementary skew-symmetric generators `Jmat` and Givens rotations -/

private def Jmat {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = a ∧ j = b then (1 : ℝ) else 0) - (if i = b ∧ j = a then (1 : ℝ) else 0)

private lemma Jmat_transpose {n : ℕ} (a b : Fin n) : (Jmat a b)ᵀ = -Jmat a b := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Jmat, Matrix.of_apply]
  have h1 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
  have h2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
  simp only [h1, h2]
  ring

private lemma Jmat_sq_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (Jmat a b * Jmat a b) i j =
      if (i = a ∧ j = a) ∨ (i = b ∧ j = b) then (-1 : ℝ) else 0 := by
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply]
  by_cases hia : i = a
  · rw [Finset.sum_eq_single b]
    · by_cases hja : j = a
      · simp [hia, hja, hab, hab.symm]
      · by_cases hjb : j = b
        · simp [hia, hjb, hab, hab.symm]
        · simp [hia, hja, hjb, hab, hab.symm]
    · intro k _ hkb
      have h1 : ¬ (i = a ∧ k = b) := fun h => hkb h.2
      have h2 : ¬ (i = b ∧ k = a) := fun h => hab (hia.symm.trans h.1)
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hib : i = b
    · rw [Finset.sum_eq_single a]
      · by_cases hjb : j = b
        · simp [hib, hjb, hab, hab.symm]
        · by_cases hja : j = a
          · simp [hib, hja, hab, hab.symm]
          · simp [hib, hja, hjb, hab, hab.symm]
      · intro k _ hka
        have h1 : ¬ (i = a ∧ k = b) := fun h => hab (h.1.symm.trans hib)
        have h2 : ¬ (i = b ∧ k = a) := fun h => hka h.2
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hia, hib]

private lemma Jmat_cube {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Jmat a b * (Jmat a b * Jmat a b) = -Jmat a b := by
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply]
  have h1 : ∀ k, Jmat a b i k * (Jmat a b * Jmat a b) k j =
      Jmat a b i k * (if (k = a ∧ j = a) ∨ (k = b ∧ j = b) then (-1 : ℝ) else 0) := by
    intro k; rw [Jmat_sq_apply hab]
  simp_rw [h1]
  by_cases hja : j = a
  · rw [Finset.sum_eq_single a]
    · simp [Jmat, hja, hab]
    · intro k _ hka
      simp [hka, hja, hab]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hjb : j = b
    · rw [Finset.sum_eq_single b]
      · simp [Jmat, hjb, hab.symm]
      · intro k _ hkb
        simp [hkb, hjb, hab.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Jmat, hja, hjb]

private def givensMat {n : ℕ} (a b : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Real.sin θ • Jmat a b + (1 - Real.cos θ) • (Jmat a b * Jmat a b)

private lemma givensMat_zero {n : ℕ} (a b : Fin n) : givensMat a b 0 = 1 := by
  simp [givensMat]

private lemma givensMat_mul_apply_a {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensMat a b θ * M) a j = Real.cos θ * M a j + Real.sin θ * M b j := by
  simp only [givensMat, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hJ : (Jmat a b * M) a j = M b j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [Jmat, hab]
    · intro k _ hkb
      simp [Jmat, hkb, hab]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ2 : (Jmat a b * Jmat a b * M) a j = -M a j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Jmat_sq_apply hab]; simp
    · intro k _ hka
      rw [Jmat_sq_apply hab]; simp [hab, hka]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hJ, hJ2]; ring

private lemma givensMat_mul_apply_b {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensMat a b θ * M) b j = -Real.sin θ * M a j + Real.cos θ * M b j := by
  simp only [givensMat, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hJ : (Jmat a b * M) b j = -M a j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [Jmat, hab.symm]
    · intro k _ hka
      simp [Jmat, hka, hab.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ2 : (Jmat a b * Jmat a b * M) b j = -M b j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Jmat_sq_apply hab]; simp
    · intro k _ hkb
      rw [Jmat_sq_apply hab]; simp [hab.symm, hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hJ, hJ2]; ring

private lemma givensMat_mul_apply_other {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (j : Fin n) :
    (givensMat a b θ * M) i j = M i j := by
  simp only [givensMat, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hJ : (Jmat a b * M) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [Jmat, hia, hib]
  have hJ2 : (Jmat a b * Jmat a b * M) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [Jmat_sq_apply hab]; simp [hia, hib]
  rw [hJ, hJ2]; ring

private lemma givensMat_mem_O {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ) :
    givensMat a b θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have htr : (givensMat a b θ)ᵀ = givensMat a b (-θ) := by
    simp only [givensMat, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Jmat_transpose, Real.sin_neg, Real.cos_neg, neg_mul_neg, neg_smul,
      smul_neg]
  rw [htr]
  have h_entry_a : ∀ j : Fin n, givensMat a b (-θ) a j =
      if j = a then Real.cos θ else if j = b then -Real.sin θ else 0 := by
    intro j
    have := givensMat_mul_apply_a hab (-θ) (1 : Matrix (Fin n) (Fin n) ℝ) j
    rw [Matrix.mul_one, Real.cos_neg, Real.sin_neg] at this
    rw [this]
    by_cases hja : j = a
    · simp [hja, hab.symm, Matrix.one_apply]
    · by_cases hjb : j = b
      · simp [hjb, hab, hab.symm, Matrix.one_apply]
      · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
  have h_entry_b : ∀ j : Fin n, givensMat a b (-θ) b j =
      if j = a then Real.sin θ else if j = b then Real.cos θ else 0 := by
    intro j
    have := givensMat_mul_apply_b hab (-θ) (1 : Matrix (Fin n) (Fin n) ℝ) j
    rw [Matrix.mul_one, Real.cos_neg, Real.sin_neg] at this
    rw [this]
    by_cases hja : j = a
    · simp [hja, hab, hab.symm, Matrix.one_apply]
    · by_cases hjb : j = b
      · simp [hjb, hab, hab.symm, Matrix.one_apply]
      · simp [hja, hjb, Ne.symm hja, Ne.symm hjb, Matrix.one_apply]
  ext i j
  by_cases hia : i = a
  · rw [hia, givensMat_mul_apply_a hab, h_entry_a j, h_entry_b j]
    by_cases hja : j = a
    · rw [hja]; simp only [↓reduceIte, Matrix.one_apply_eq]; nlinarith [Real.cos_sq_add_sin_sq θ]
    · by_cases hjb : j = b
      · rw [hjb]; simp only [hab.symm, ↓reduceIte, Matrix.one_apply_ne hab]; ring
      · simp [hja, hjb, Matrix.one_apply_ne (Ne.symm hja)]
  · by_cases hib : i = b
    · rw [hib, givensMat_mul_apply_b hab, h_entry_a j, h_entry_b j]
      by_cases hja : j = a
      · rw [hja]; simp only [↓reduceIte, Matrix.one_apply_ne hab.symm]; ring
      · by_cases hjb : j = b
        · rw [hjb]; simp only [hab.symm, ↓reduceIte, Matrix.one_apply_eq]; nlinarith [Real.cos_sq_add_sin_sq θ]
        · simp [hja, hjb, Matrix.one_apply_ne (Ne.symm hjb)]
    · rw [givensMat_mul_apply_other hab θ _ hia hib]
      have := givensMat_mul_apply_other hab (-θ) (1 : Matrix (Fin n) (Fin n) ℝ) hia hib j
      rw [Matrix.mul_one] at this
      exact this

private def givens {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨givensMat a b θ, givensMat_mem_O hab θ⟩

/-! ### Exponential & tangent-cone section via `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)` -/

section ExpCLM

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Op (n : ℕ) := Euc n →L[ℝ] Euc n

private def toCLM {n : ℕ} : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Op n :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

private def ofCLM {n : ℕ} : Op n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap

private lemma ofCLM_toCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ofCLM (toCLM A) = A := by
  simp [ofCLM, toCLM]

private lemma toCLM_ofCLM {n : ℕ} (T : Op n) : toCLM (ofCLM T) = T := by
  ext x
  simp [ofCLM, toCLM]

private lemma toCLM_injective {n : ℕ} : Function.Injective (@toCLM n) :=
  Function.LeftInverse.injective ofCLM_toCLM

private lemma toCLM_one {n : ℕ} : toCLM (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext x i
  simp [toCLM]

private lemma toCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    toCLM (A * B) = toCLM A * toCLM B := by
  ext x i
  change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toCLM_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m : ℕ, toCLM (A ^ m) = (toCLM A) ^ m
  | 0 => toCLM_one
  | m + 1 => by rw [pow_succ, pow_succ, toCLM_mul, toCLM_pow A m]

private lemma toCLM_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toCLM Aᵀ = (toCLM A).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h1 : @inner ℝ (Euc n) _ (toCLM Aᵀ x) y = dotProduct (Aᵀ.mulVec x.ofLp) y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [toCLM, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have h2 : @inner ℝ (Euc n) _ x (toCLM A y) = dotProduct x.ofLp (A.mulVec y.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [toCLM, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma toCLM_orth_opNorm_le_one {n : ℕ} {T : Op n} (hT : T.adjoint * T = 1) :
    ‖T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x => ?_
  rw [one_mul]
  have hinner : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_left]
    have h1 : T.adjoint (T x) = (T.adjoint * T) x := rfl
    rw [h1, hT]
    rfl
  nlinarith [norm_nonneg (T x), norm_nonneg x]

private lemma op_norm_pow_sub_pow {n : ℕ} {A B : Op n} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ∀ m : ℕ, ‖A ^ m - B ^ m‖ ≤ (m : ℝ) * ‖A - B‖
  | 0 => by simp
  | m + 1 => by
    have hsplit : A ^ (m + 1) - B ^ (m + 1) = A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
      have hcomm : B ^ m * B = B * B ^ m := (Commute.pow_self B m).eq
      rw [pow_succ', pow_succ, hcomm, mul_sub, sub_mul]
      abel
    have hBm : ‖B ^ m‖ ≤ 1 := by
      cases m with
      | zero =>
        have : ‖(1 : Op n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        simpa using this
      | succ k =>
        exact (norm_pow_le' B (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg B) hB)
    have h1 : ‖A * (A ^ m - B ^ m)‖ ≤ ‖A ^ m - B ^ m‖ := by
      calc ‖A * (A ^ m - B ^ m)‖ ≤ ‖A‖ * ‖A ^ m - B ^ m‖ := norm_mul_le _ _
        _ ≤ 1 * ‖A ^ m - B ^ m‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
        _ = ‖A ^ m - B ^ m‖ := one_mul _
    have h2 : ‖(A - B) * B ^ m‖ ≤ ‖A - B‖ := by
      calc ‖(A - B) * B ^ m‖ ≤ ‖A - B‖ * ‖B ^ m‖ := norm_mul_le _ _
        _ ≤ ‖A - B‖ * 1 := mul_le_mul_of_nonneg_left hBm (norm_nonneg _)
        _ = ‖A - B‖ := mul_one _
    calc ‖A ^ (m + 1) - B ^ (m + 1)‖
        = ‖A * (A ^ m - B ^ m) + (A - B) * B ^ m‖ := by rw [hsplit]
      _ ≤ ‖A * (A ^ m - B ^ m)‖ + ‖(A - B) * B ^ m‖ := norm_add_le _ _
      _ ≤ ‖A ^ m - B ^ m‖ + ‖A - B‖ := add_le_add h1 h2
      _ ≤ (m : ℝ) * ‖A - B‖ + ‖A - B‖ := by linarith [op_norm_pow_sub_pow hA hB m]
      _ = ((m + 1 : ℕ) : ℝ) * ‖A - B‖ := by push_cast; ring

private def adjCLM (n : ℕ) : Op n →L[ℝ] Op n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => T.adjoint
      map_add' := fun T S => map_add ContinuousLinearMap.adjoint T S
      map_smul' := fun r T => by simp }

private lemma op_zero_smul {n : ℕ} (X : Op n) : (0 : ℝ) • X = 0 := by ext x; simp
private lemma op_add_smul {n : ℕ} (s t : ℝ) (X : Op n) : (s + t) • X = s • X + t • X := by
  ext x; simp [add_smul]
private lemma op_mul_smul_comm {n : ℕ} (r : ℝ) (A B : Op n) : A * (r • B) = r • (A * B) := by
  ext x; simp
private lemma op_smul_mul_assoc {n : ℕ} (r : ℝ) (A B : Op n) : (r • A) * B = r • (A * B) := by
  ext x; simp
private lemma op_adjoint_mul {n : ℕ} (A B : Op n) : (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B
private lemma op_adjoint_one {n : ℕ} : (1 : Op n).adjoint = 1 :=
  ContinuousLinearMap.adjoint_id

private lemma exp_smul_add {n : ℕ} (X : Op n) (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  let _instQ : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℝ (Op n)
  rw [op_add_smul]
  exact NormedSpace.exp_add_of_commute (by
    show (s • X) * (t • X) = (t • X) * (s • X)
    rw [op_smul_mul_assoc, op_mul_smul_comm, op_smul_mul_assoc, op_mul_smul_comm, smul_comm])

private lemma exp_smul_mul_neg {n : ℕ} (X : Op n) (t : ℝ) :
    NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, op_zero_smul, NormedSpace.exp_zero]

private lemma exp_neg_mul_smul {n : ℕ} (X : Op n) (t : ℝ) :
    NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X) = 1 := by
  rw [← exp_smul_add, neg_add_cancel, op_zero_smul, NormedSpace.exp_zero]

private lemma exp_skew_orth {n : ℕ} {X : Op n} (hX : X.adjoint = -X) (t : ℝ) :
    NormedSpace.exp (t • X) * (NormedSpace.exp (t • X)).adjoint = 1 ∧
    (NormedSpace.exp (t • X)).adjoint * NormedSpace.exp (t • X) = 1 := by
  have h1 : ∀ s : ℝ, NormedSpace.exp (s • X) * (NormedSpace.exp (s • X)).adjoint = 1 := by
    intro s
    let f : ℝ → Op n := fun u => NormedSpace.exp (u • X) * (NormedSpace.exp (u • X)).adjoint
    have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
      intro u
      have hd1 := hasDerivAt_exp_smul_const X u
      have hd2 : HasDerivAt (fun v => (NormedSpace.exp (v • X)).adjoint)
          (NormedSpace.exp (u • X) * X).adjoint u :=
        (adjCLM n).hasFDerivAt.comp_hasDerivAt u hd1
      have hmul := hd1.mul hd2
      have h0 : NormedSpace.exp (u • X) * X * (NormedSpace.exp (u • X)).adjoint +
          NormedSpace.exp (u • X) * (NormedSpace.exp (u • X) * X).adjoint = 0 := by
        rw [op_adjoint_mul, hX]
        rw [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
      rwa [h0] at hmul
    have hconst : f s = f 0 := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) s 0
    simpa [f, op_zero_smul, NormedSpace.exp_zero, op_adjoint_one] using hconst
  have hadj : (NormedSpace.exp (t • X)).adjoint = NormedSpace.exp ((-t) • X) := by
    calc (NormedSpace.exp (t • X)).adjoint
        = 1 * (NormedSpace.exp (t • X)).adjoint := by simp
      _ = (NormedSpace.exp ((-t) • X) * NormedSpace.exp (t • X)) *
            (NormedSpace.exp (t • X)).adjoint := by rw [exp_neg_mul_smul]
      _ = NormedSpace.exp ((-t) • X) *
            (NormedSpace.exp (t • X) * (NormedSpace.exp (t • X)).adjoint) := by rw [mul_assoc]
      _ = NormedSpace.exp ((-t) • X) := by rw [h1 t, mul_one]
  exact ⟨h1 t, by rw [hadj, exp_neg_mul_smul]⟩

private lemma exp_skew_ofCLM_mem_O {n : ℕ} {X : Op n} (hX : X.adjoint = -X) (t : ℝ) :
    ofCLM (NormedSpace.exp (t • X)) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  apply toCLM_injective
  rw [toCLM_mul, toCLM_transpose, toCLM_ofCLM, toCLM_one]
  exact (exp_skew_orth hX t).1

private lemma exp_nat_mul_smul {n : ℕ} (X : Op n) (t : ℝ) :
    ∀ m : ℕ, (NormedSpace.exp (t • X)) ^ m = NormedSpace.exp (((m : ℝ) * t) • X)
  | 0 => by simp [op_zero_smul, NormedSpace.exp_zero]
  | m + 1 => by
    rw [pow_succ, exp_nat_mul_smul X t m, ← exp_smul_add]
    congr 1
    push_cast; ring

private lemma exp_conj_op {n : ℕ} {U : Op n} (hU1 : U * U.adjoint = 1) (hU2 : U.adjoint * U = 1)
    (X : Op n) (t : ℝ) :
    U * NormedSpace.exp (t • X) * U.adjoint = NormedSpace.exp (t • (U * X * U.adjoint)) := by
  let _instQ : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℝ (Op n)
  let Φ : Op n →L[ℝ] Op n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T => U * T * U.adjoint
        map_add' := fun A B => by rw [mul_add, add_mul]
        map_smul' := fun r A => by simp [op_mul_smul_comm, op_smul_mul_assoc] }
  have hΦ_pow : ∀ (A : Op n) (k : ℕ), Φ (A ^ k) = (Φ A) ^ k := by
    intro A k
    induction k with
    | zero => simp [Φ, hU1]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      change U * (A ^ k * A) * U.adjoint = (U * A ^ k * U.adjoint) * (U * A * U.adjoint)
      calc U * (A ^ k * A) * U.adjoint
          = U * A ^ k * 1 * A * U.adjoint := by simp [mul_assoc]
        _ = U * A ^ k * (U.adjoint * U) * A * U.adjoint := by rw [hU2]
        _ = (U * A ^ k * U.adjoint) * (U * A * U.adjoint) := by simp [mul_assoc]
  have hsumm : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • X) ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖t • X‖ ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    cases k with
    | zero =>
      have : ‖(1 : Op n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      simpa using this
    | succ m =>
      exact mul_le_mul_of_nonneg_left (norm_pow_le' (t • X) (Nat.succ_pos m)) (by positivity)
  have h1 : NormedSpace.exp (t • X) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (t • X) ^ k) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have h2 : NormedSpace.exp (t • (U * X * U.adjoint)) =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (Φ (t • X)) ^ k) := by
    have hsm : Φ (t • X) = t • (U * X * U.adjoint) := by
      simp [Φ, op_mul_smul_comm, op_smul_mul_assoc]
    rw [hsm, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change Φ (NormedSpace.exp (t • X)) = NormedSpace.exp (t • (U * X * U.adjoint))
  rw [h1, h2, Φ.map_tsum hsumm]
  congr 1
  ext k
  rw [map_smul, hΦ_pow]

private lemma exp_Jmat_eq_givens {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ) :
    NormedSpace.exp (θ • toCLM (Jmat a b)) = toCLM (givensMat a b θ) := by
  let J : Op n := toCLM (Jmat a b)
  have hJ3 : J * (J * J) = -J := by
    simp only [J, ← toCLM_mul, Jmat_cube hab, map_neg]
  have hG : ∀ u : ℝ, toCLM (givensMat a b u) =
      1 + Real.sin u • J + (1 - Real.cos u) • (J * J) := by
    intro u
    simp only [givensMat, map_add, toCLM_one, map_smul, toCLM_mul, J]
  let f : ℝ → Op n := fun u => NormedSpace.exp (u • (-J)) * toCLM (givensMat a b u)
  have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hA : HasDerivAt (fun v => NormedSpace.exp (v • (-J)))
        (NormedSpace.exp (u • (-J)) * (-J)) u :=
      hasDerivAt_exp_smul_const (-J) u
    have hB : HasDerivAt (fun v => toCLM (givensMat a b v))
        (J * toCLM (givensMat a b u)) u := by
      simp_rw [hG]
      have h1 : HasDerivAt (fun _ : ℝ => (1 : Op n)) 0 u := hasDerivAt_const u _
      have h2 : HasDerivAt (fun v : ℝ => Real.sin v • J) (Real.cos u • J) u :=
        (Real.hasDerivAt_sin u).smul_const J
      have h3 : HasDerivAt (fun v : ℝ => (1 - Real.cos v) • (J * J))
          (Real.sin u • (J * J)) u := by
        have hcos : HasDerivAt (fun v : ℝ => 1 - Real.cos v) (Real.sin u) u := by
          have h := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)
          have hval : (0 : ℝ) - (-Real.sin u) = Real.sin u := by ring
          rwa [hval] at h
        exact hcos.smul_const (J * J)
      have hsum := (h1.add h2).add h3
      have hEq : 0 + Real.cos u • J + Real.sin u • (J * J) =
          J * (1 + Real.sin u • J + (1 - Real.cos u) • (J * J)) := by
        rw [zero_add, mul_add, mul_add, mul_one, op_mul_smul_comm, op_mul_smul_comm, hJ3]
        ext x i
        simp
        ring
      rwa [hEq] at hsum
    have hmul := hA.mul hB
    have h0 : NormedSpace.exp (u • (-J)) * (-J) * toCLM (givensMat a b u) +
        NormedSpace.exp (u • (-J)) * (J * toCLM (givensMat a b u)) = 0 := by
      ext x; simp
    rwa [h0] at hmul
  have hconst : f θ = f 0 := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) θ 0
  simp only [f, op_zero_smul, NormedSpace.exp_zero, one_mul, givensMat_zero,
    toCLM_one] at hconst
  have hneg : θ • (-J) = (-θ) • J := by ext x; simp
  rw [hneg] at hconst
  calc NormedSpace.exp (θ • J)
      = NormedSpace.exp (θ • J) * 1 := by simp
    _ = NormedSpace.exp (θ • J) * (NormedSpace.exp ((-θ) • J) * toCLM (givensMat a b θ)) := by
        rw [hconst]
    _ = (NormedSpace.exp (θ • J) * NormedSpace.exp ((-θ) • J)) * toCLM (givensMat a b θ) := by
        rw [mul_assoc]
    _ = toCLM (givensMat a b θ) := by rw [exp_smul_mul_neg, one_mul]

private lemma exp_mem_of_tangent {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {g : ℕ → Matrix.orthogonalGroup (Fin n) ℝ} (hg : ∀ k, g k ∈ K)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (nhds 0))
    {X : Op n} (hX_skew : X.adjoint = -X)
    (hX_lim : Tendsto (fun k => (t k)⁻¹ • (toCLM (g k).1 - 1)) atTop (nhds X)) :
    ∀ s : ℝ, (⟨ofCLM (NormedSpace.exp (s • X)), exp_skew_ofCLM_mem_O hX_skew s⟩ :
      Matrix.orthogonalGroup (Fin n) ℝ) ∈ K := by
  have hpos : ∀ s : ℝ, 0 < s →
      (⟨ofCLM (NormedSpace.exp (s • X)), exp_skew_ofCLM_mem_O hX_skew s⟩ :
        Matrix.orthogonalGroup (Fin n) ℝ) ∈ K := by
    intro s hs
    let m : ℕ → ℕ := fun k => Nat.floor (s / t k)
    let hseq : ℕ → Matrix.orthogonalGroup (Fin n) ℝ := fun k => (g k) ^ (m k)
    have hhmem : ∀ k, hseq k ∈ K := fun k => K.pow_mem (hg k) (m k)
    have hmt_le : ∀ k, (m k : ℝ) * t k ≤ s := fun k =>
      (le_div_iff₀ (ht_pos k)).mp (Nat.floor_le (div_nonneg hs.le (ht_pos k).le))
    have hmt_gt : ∀ k, s - t k < (m k : ℝ) * t k := fun k => by
      have h1 : s < ((m k : ℝ) + 1) * t k :=
        (div_lt_iff₀ (ht_pos k)).mp (Nat.lt_floor_add_one (s / t k))
      linarith
    have hmt_lim : Tendsto (fun k => (m k : ℝ) * t k) atTop (nhds s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => s - t k)
        (h := fun _ => s) ?_ tendsto_const_nhds (fun k => (hmt_gt k).le) hmt_le
      simpa using tendsto_const_nhds.sub ht_zero
    have hexp_deriv : Tendsto (fun k => (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1)) atTop (nhds X) := by
      have hd := hasDerivAt_exp_smul_const X (0 : ℝ)
      simp only [op_zero_smul, NormedSpace.exp_zero, one_mul] at hd
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have ht_nhdsWithin : Tendsto t atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_zero
          (Eventually.of_forall fun k => Set.mem_compl_singleton_iff.mpr (ht_pos k).ne')
      refine (hd.comp ht_nhdsWithin).congr fun k => ?_
      simp [slope, vsub_eq_sub, op_zero_smul, NormedSpace.exp_zero]
    have hdiff_zero : Tendsto
        (fun k => ‖(t k)⁻¹ • (toCLM (g k).1 - 1) - (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1)‖)
        atTop (nhds 0) := by
      simpa using (hX_lim.sub hexp_deriv).norm
    have hpow_diff : Tendsto
        (fun k => ‖toCLM (hseq k).1 - NormedSpace.exp (((m k : ℝ) * t k) • X)‖)
        atTop (nhds 0) := by
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (by simpa using hdiff_zero.const_mul s)
      have hgk_norm : ‖toCLM (g k).1‖ ≤ 1 := by
        apply toCLM_orth_opNorm_le_one
        rw [← toCLM_transpose, ← toCLM_mul,
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (g k).2, toCLM_one]
      have hB_norm : ‖NormedSpace.exp (t k • X)‖ ≤ 1 :=
        toCLM_orth_opNorm_le_one (exp_skew_orth hX_skew (t k)).2
      have hstep1 : ‖toCLM (hseq k).1 - NormedSpace.exp (((m k : ℝ) * t k) • X)‖ ≤
          (m k : ℝ) * ‖toCLM (g k).1 - NormedSpace.exp (t k • X)‖ := by
        have hh_pow : toCLM (hseq k).1 = (toCLM (g k).1) ^ (m k) := by
          change toCLM ((g k).1 ^ (m k)) = _
          exact toCLM_pow (g k).1 (m k)
        rw [hh_pow, ← exp_nat_mul_smul X (t k) (m k)]
        exact op_norm_pow_sub_pow hgk_norm hB_norm (m k)
      have hstep2 : ‖toCLM (g k).1 - NormedSpace.exp (t k • X)‖ =
          t k * ‖(t k)⁻¹ • (toCLM (g k).1 - 1) - (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1)‖ := by
        have hsub : (t k)⁻¹ • (toCLM (g k).1 - 1) - (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1) =
            (t k)⁻¹ • (toCLM (g k).1 - NormedSpace.exp (t k • X)) := by
          ext x; simp [smul_sub, sub_sub_sub_cancel_right]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht_pos k)]
        field_simp [(ht_pos k).ne']
      calc ‖toCLM (hseq k).1 - NormedSpace.exp (((m k : ℝ) * t k) • X)‖
          ≤ (m k : ℝ) * ‖toCLM (g k).1 - NormedSpace.exp (t k • X)‖ := hstep1
        _ = ((m k : ℝ) * t k) *
              ‖(t k)⁻¹ • (toCLM (g k).1 - 1) - (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1)‖ := by
            rw [hstep2]; ring
        _ ≤ s * ‖(t k)⁻¹ • (toCLM (g k).1 - 1) - (t k)⁻¹ • (NormedSpace.exp (t k • X) - 1)‖ :=
            mul_le_mul_of_nonneg_right (hmt_le k) (norm_nonneg _)
    have hexp_cont : Continuous (fun u : ℝ => NormedSpace.exp (u • X)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const X u).continuousAt
    have hexp_lim : Tendsto (fun k => NormedSpace.exp (((m k : ℝ) * t k) • X))
        atTop (nhds (NormedSpace.exp (s • X))) :=
      (hexp_cont.tendsto s).comp hmt_lim
    have hlim_op : Tendsto (fun k => toCLM (hseq k).1) atTop (nhds (NormedSpace.exp (s • X))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hexp_lim ⊢
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
        (by simpa using hpow_diff.add hexp_lim)
      calc ‖toCLM (hseq k).1 - NormedSpace.exp (s • X)‖
          = ‖(toCLM (hseq k).1 - NormedSpace.exp (((m k : ℝ) * t k) • X)) +
              (NormedSpace.exp (((m k : ℝ) * t k) • X) - NormedSpace.exp (s • X))‖ := by
            congr 1; abel
        _ ≤ ‖toCLM (hseq k).1 - NormedSpace.exp (((m k : ℝ) * t k) • X)‖ +
            ‖NormedSpace.exp (((m k : ℝ) * t k) • X) - NormedSpace.exp (s • X)‖ :=
            norm_add_le _ _
    have hlim_mat : Tendsto (fun k => (hseq k).1) atTop (nhds (ofCLM (NormedSpace.exp (s • X)))) := by
      have hcont := (ofCLM (n := n)).continuous_of_finiteDimensional
      have h := (hcont.tendsto _).comp hlim_op
      exact h.congr fun k => ofCLM_toCLM (hseq k).1
    have hlim_O : Tendsto hseq atTop
        (nhds ⟨ofCLM (NormedSpace.exp (s • X)), exp_skew_ofCLM_mem_O hX_skew s⟩) :=
      tendsto_subtype_rng.mpr hlim_mat
    exact hK_closed.mem_of_tendsto hlim_O (Eventually.of_forall hhmem)
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hmem := hpos (-s) (neg_pos.mpr hs)
    have hinv := K.inv_mem hmem
    convert hinv using 1
    apply Subtype.ext
    apply toCLM_injective
    have hval : ((⟨ofCLM (NormedSpace.exp ((-s) • X)), exp_skew_ofCLM_mem_O hX_skew (-s)⟩ :
        Matrix.orthogonalGroup (Fin n) ℝ)⁻¹).1 = (ofCLM (NormedSpace.exp ((-s) • X)))ᵀ := by
      let u : Matrix.orthogonalGroup (Fin n) ℝ :=
        ⟨ofCLM (NormedSpace.exp ((-s) • X)), exp_skew_ofCLM_mem_O hX_skew (-s)⟩
      have h1 : u.1 * (u⁻¹).1 = 1 := by
        have := congr_arg Subtype.val (mul_inv_cancel u); simpa using this
      have h2 : u.1ᵀ * u.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp u.2
      calc (u⁻¹).1 = 1 * (u⁻¹).1 := by simp
        _ = (u.1ᵀ * u.1) * (u⁻¹).1 := by rw [h2]
        _ = u.1ᵀ * (u.1 * (u⁻¹).1) := by rw [Matrix.mul_assoc]
        _ = u.1ᵀ := by rw [h1, Matrix.mul_one]
    rw [hval, toCLM_transpose, toCLM_ofCLM, toCLM_ofCLM]
    have hprod1 : NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X) = 1 := exp_neg_mul_smul X s
    have hprod2 := (exp_skew_orth hX_skew (-s)).2
    calc NormedSpace.exp (s • X)
        = 1 * NormedSpace.exp (s • X) := by simp
      _ = ((NormedSpace.exp ((-s) • X)).adjoint * NormedSpace.exp ((-s) • X)) *
            NormedSpace.exp (s • X) := by rw [hprod2]
      _ = (NormedSpace.exp ((-s) • X)).adjoint *
            (NormedSpace.exp ((-s) • X) * NormedSpace.exp (s • X)) := by rw [mul_assoc]
      _ = (NormedSpace.exp ((-s) • X)).adjoint := by rw [hprod1, mul_one]
  · convert K.one_mem using 1
    apply Subtype.ext
    apply toCLM_injective
    simp [toCLM_ofCLM, op_zero_smul, NormedSpace.exp_zero, toCLM_one]
  · exact hpos s hs

private lemma exp_add_mem_of_mem {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {Z W : Op n} (hZ : Z.adjoint = -Z) (hW : W.adjoint = -W)
    (hZmem : ∀ s : ℝ, (⟨ofCLM (NormedSpace.exp (s • Z)), exp_skew_ofCLM_mem_O hZ s⟩ :
      Matrix.orthogonalGroup (Fin n) ℝ) ∈ K)
    (hWmem : ∀ s : ℝ, (⟨ofCLM (NormedSpace.exp (s • W)), exp_skew_ofCLM_mem_O hW s⟩ :
      Matrix.orthogonalGroup (Fin n) ℝ) ∈ K) :
    ∃ hZW : (Z + W).adjoint = -(Z + W), ∀ s : ℝ,
      (⟨ofCLM (NormedSpace.exp (s • (Z + W))), exp_skew_ofCLM_mem_O hZW s⟩ :
        Matrix.orthogonalGroup (Fin n) ℝ) ∈ K := by
  have hZW : (Z + W).adjoint = -(Z + W) := by rw [map_add, hZ, hW, neg_add]
  refine ⟨hZW, ?_⟩
  let u : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hu_pos : ∀ k, 0 < u k := fun k => by positivity
  have hu_zero : Tendsto u atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let seq : ℕ → Matrix.orthogonalGroup (Fin n) ℝ := fun k =>
    ⟨ofCLM (NormedSpace.exp (u k • Z)), exp_skew_ofCLM_mem_O hZ (u k)⟩ *
    ⟨ofCLM (NormedSpace.exp (u k • W)), exp_skew_ofCLM_mem_O hW (u k)⟩
  have hseq_mem : ∀ k, seq k ∈ K := fun k => K.mul_mem (hZmem (u k)) (hWmem (u k))
  have hderiv_Z : Tendsto (fun k => (u k)⁻¹ • (NormedSpace.exp (u k • Z) - 1)) atTop (nhds Z) := by
    have hd := hasDerivAt_exp_smul_const Z (0 : ℝ)
    simp only [op_zero_smul, NormedSpace.exp_zero, one_mul] at hd
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hu_nhds : Tendsto u atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_zero
        (Eventually.of_forall fun k => Set.mem_compl_singleton_iff.mpr (hu_pos k).ne')
    refine (hd.comp hu_nhds).congr fun k => ?_
    simp [slope, vsub_eq_sub, op_zero_smul, NormedSpace.exp_zero]
  have hderiv_W : Tendsto (fun k => (u k)⁻¹ • (NormedSpace.exp (u k • W) - 1)) atTop (nhds W) := by
    have hd := hasDerivAt_exp_smul_const W (0 : ℝ)
    simp only [op_zero_smul, NormedSpace.exp_zero, one_mul] at hd
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hu_nhds : Tendsto u atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_zero
        (Eventually.of_forall fun k => Set.mem_compl_singleton_iff.mpr (hu_pos k).ne')
    refine (hd.comp hu_nhds).congr fun k => ?_
    simp [slope, vsub_eq_sub, op_zero_smul, NormedSpace.exp_zero]
  have hexpW_one : Tendsto (fun k => NormedSpace.exp (u k • W)) atTop (nhds 1) := by
    have hcont : ContinuousAt (fun v : ℝ => NormedSpace.exp (v • W)) (0 : ℝ) :=
      (hasDerivAt_exp_smul_const W (0 : ℝ)).continuousAt
    have h := hcont.tendsto.comp hu_zero
    rwa [op_zero_smul, NormedSpace.exp_zero] at h
  have hlim : Tendsto (fun k => (u k)⁻¹ • (toCLM (seq k).1 - 1)) atTop (nhds (Z + W)) := by
    have hprod := (hderiv_Z.mul hexpW_one).add hderiv_W
    simp only [mul_one] at hprod
    refine hprod.congr fun k => ?_
    have hseq_op : toCLM (seq k).1 = NormedSpace.exp (u k • Z) * NormedSpace.exp (u k • W) := by
      change toCLM (ofCLM (NormedSpace.exp (u k • Z)) * ofCLM (NormedSpace.exp (u k • W))) = _
      rw [toCLM_mul, toCLM_ofCLM, toCLM_ofCLM]
    rw [hseq_op, op_smul_mul_assoc]
    ext x
    have hid : (NormedSpace.exp (u k • Z) - 1) * NormedSpace.exp (u k • W) +
        (NormedSpace.exp (u k • W) - 1) = NormedSpace.exp (u k • Z) * NormedSpace.exp (u k • W) - 1 := by
      rw [sub_mul, one_mul]; abel
    have hx := congr_arg (fun T : Op n => T x) hid
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at hx ⊢
    rw [← smul_add, hx]
  exact exp_mem_of_tangent hK_closed hseq_mem hu_pos hu_zero hZW hlim

private lemma givens_mem_of_seq_tendsto_one {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {g : ℕ → Matrix.orthogonalGroup (Fin n) ℝ}
    (hg_mem : ∀ k, g k ∈ K) (hg_ne : ∀ k, g k ≠ 1)
    (hg_lim : Tendsto (fun k => (g k).1) atTop (nhds (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∀ (a b : Fin n) (hab : a ≠ b) (θ : ℝ), givens hab θ ∈ K := by
  have hg_op : Tendsto (fun k => toCLM (g k).1) atTop (nhds (1 : Op n)) := by
    have hcont := (toCLM (n := n)).continuous_of_finiteDimensional
    have h := (hcont.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp hg_lim
    rwa [toCLM_one] at h
  let t : ℕ → ℝ := fun k => ‖toCLM (g k).1 - 1‖
  have ht_pos : ∀ k, 0 < t k := fun k =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hg_ne k (Subtype.ext (toCLM_injective (by simpa [toCLM_one] using h))))
  have ht_zero : Tendsto t atTop (nhds 0) := tendsto_iff_norm_sub_tendsto_zero.mp hg_op
  let Y : ℕ → Op n := fun k => (t k)⁻¹ • (toCLM (g k).1 - 1)
  have hY_norm : ∀ k, ‖Y k‖ = 1 := fun k => by
    simp only [Y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht_pos k), t]
    exact inv_mul_cancel₀ (ht_pos k).ne'
  have hY_ball : ∀ k, Y k ∈ Metric.closedBall (0 : Op n) 1 := fun k => by
    simp [Metric.mem_closedBall, dist_zero_right, hY_norm k]
  obtain ⟨X, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Op n) 1).tendsto_subseq hY_ball
  have hX_norm : ‖X‖ = 1 := by
    have h1 : Tendsto (fun k => ‖Y (φ k)‖) atTop (nhds ‖X‖) := hφ_lim.norm
    have h2 : (fun k => ‖Y (φ k)‖) = fun _ => (1 : ℝ) := funext fun k => hY_norm (φ k)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hX_ne : X ≠ 0 := fun h => by rw [h, norm_zero] at hX_norm; norm_num at hX_norm
  have hX_skew : X.adjoint = -X := by
    have htr : Tendsto (fun k => (Y (φ k)).adjoint) atTop (nhds X.adjoint) :=
      ((adjCLM n).continuous.tendsto X).comp hφ_lim
    have hid : ∀ k, (Y (φ k)).adjoint + Y (φ k) + t (φ k) • ((Y (φ k)).adjoint * Y (φ k)) = 0 := by
      intro k
      have hO : (toCLM (g (φ k)).1).adjoint * toCLM (g (φ k)).1 = 1 := by
        rw [← toCLM_transpose, ← toCLM_mul,
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (g (φ k)).2, toCLM_one]
      let D : Op n := toCLM (g (φ k)).1 - 1
      have hD : D.adjoint + D + D.adjoint * D = 0 := by
        have hg_eq : toCLM (g (φ k)).1 = 1 + D := by simp [D]
        rw [hg_eq, map_add, op_adjoint_one] at hO
        have hexp : (1 + D.adjoint) * (1 + D) = 1 + (D.adjoint + D + D.adjoint * D) := by
          rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]; abel
        rw [hexp] at hO
        have := congr_arg (fun M => M - 1) hO
        simpa [add_sub_cancel_left] using this
      have hY_eq : Y (φ k) = (t (φ k))⁻¹ • D := rfl
      have htrY : (Y (φ k)).adjoint = (t (φ k))⁻¹ • D.adjoint := by simp [hY_eq]
      rw [hY_eq, htrY, op_smul_mul_assoc, op_mul_smul_comm, smul_smul, smul_smul]
      have hmul : t (φ k) * (t (φ k))⁻¹ * (t (φ k))⁻¹ = (t (φ k))⁻¹ := by
        field_simp [(ht_pos (φ k)).ne']
      rw [hmul]
      ext x
      have hx := congr_arg (fun T : Op n => T x) hD
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply] at hx ⊢
      rw [← smul_add, ← smul_add, hx, smul_zero]
    have hlim_sum : Tendsto (fun k => (Y (φ k)).adjoint + Y (φ k) +
        t (φ k) • ((Y (φ k)).adjoint * Y (φ k))) atTop (nhds (X.adjoint + X + (0 : ℝ) • (X.adjoint * X))) :=
      (htr.add hφ_lim).add ((ht_zero.comp hφ_mono.tendsto_atTop).smul (htr.mul hφ_lim))
    simp_rw [hid] at hlim_sum
    have h0 := tendsto_nhds_unique hlim_sum tendsto_const_nhds
    rw [op_zero_smul, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  let inL : Op n → Prop := fun Z =>
    ∃ hZ : Z.adjoint = -Z, ∀ s : ℝ,
      (⟨ofCLM (NormedSpace.exp (s • Z)), exp_skew_ofCLM_mem_O hZ s⟩ :
        Matrix.orthogonalGroup (Fin n) ℝ) ∈ K
  have hX_inL : inL X :=
    ⟨hX_skew, exp_mem_of_tangent hK_closed (fun k => hg_mem (φ k)) (fun k => ht_pos (φ k))
      (ht_zero.comp hφ_mono.tendsto_atTop) hX_skew hφ_lim⟩
  have hL_smul : ∀ (c : ℝ) {Z : Op n}, inL Z → inL (c • Z) := by
    rintro c Z ⟨hZ, hmem⟩
    have hcZ : (c • Z).adjoint = -(c • Z) := by simp [hZ]
    refine ⟨hcZ, fun s => ?_⟩
    convert hmem (s * c) using 1
    apply Subtype.ext
    simp [mul_smul]
  have hL_add : ∀ {Z W : Op n}, inL Z → inL W → inL (Z + W) := by
    rintro Z W ⟨hZ, hZmem⟩ ⟨hW, hWmem⟩
    exact exp_add_mem_of_mem hK_closed hZ hW hZmem hWmem
  have hL_sub : ∀ {Z W : Op n}, inL Z → inL W → inL (Z - W) := by
    intro Z W hZ hW
    rw [sub_eq_add_neg]
    have hsm := hL_smul (-1) hW
    have hneg : (-1 : ℝ) • W = -W := by ext x; simp
    rw [hneg] at hsm
    exact hL_add hZ hsm
  have hL_conj : ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) {Z : Op n},
      U ∈ K → inL Z → inL (toCLM U.1 * Z * (toCLM U.1).adjoint) := by
    rintro U Z hU ⟨hZ, hZmem⟩
    have hU1 : toCLM U.1 * (toCLM U.1).adjoint = 1 := by
      rw [← toCLM_transpose, ← toCLM_mul, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2, toCLM_one]
    have hU2 : (toCLM U.1).adjoint * toCLM U.1 = 1 := by
      rw [← toCLM_transpose, ← toCLM_mul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2, toCLM_one]
    have hUZ : (toCLM U.1 * Z * (toCLM U.1).adjoint).adjoint =
        -(toCLM U.1 * Z * (toCLM U.1).adjoint) := by
      rw [op_adjoint_mul, op_adjoint_mul, ContinuousLinearMap.adjoint_adjoint, hZ]
      ext x; simp
    refine ⟨hUZ, fun s => ?_⟩
    have hmem := K.mul_mem (K.mul_mem hU (hZmem s)) (K.inv_mem hU)
    convert hmem using 1
    apply Subtype.ext
    apply toCLM_injective
    have hUinv : (U⁻¹).1 = U.1ᵀ := by
      have h1 : U.1 * (U⁻¹).1 = 1 := by
        have := congr_arg Subtype.val (mul_inv_cancel U); simpa using this
      have h2 : U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
      calc (U⁻¹).1 = 1 * (U⁻¹).1 := by simp
        _ = (U.1ᵀ * U.1) * (U⁻¹).1 := by rw [h2]
        _ = U.1ᵀ * (U.1 * (U⁻¹).1) := by rw [Matrix.mul_assoc]
        _ = U.1ᵀ := by rw [h1, Matrix.mul_one]
    simp only [Submonoid.coe_mul, toCLM_mul, toCLM_ofCLM, hUinv, toCLM_transpose]
    exact (exp_conj_op hU1 hU2 Z s).symm
  -- Step 2: Work in matrix coordinates on XM := ofCLM X
  let XM : Matrix (Fin n) (Fin n) ℝ := ofCLM X
  have hXM_skew : XMᵀ = -XM := by
    apply toCLM_injective
    rw [toCLM_transpose, map_neg, toCLM_ofCLM]
    exact hX_skew
  have hXM_ne : XM ≠ 0 := fun h => hX_ne (by rw [← toCLM_ofCLM X]; simp [XM, h])
  have hex : ∃ i0 j0 : Fin n, i0 ≠ j0 ∧ XM i0 j0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hXM_ne
    ext i j
    by_cases hij : i = j
    · subst hij
      have hdiag := congr_fun (congr_fun hXM_skew i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
      simp only [Matrix.zero_apply]
      linarith
    · exact h i j hij
  obtain ⟨i0, j0, hi0j0, hXij⟩ := hex
  have hXM_inL : inL (toCLM XM) := by simpa [XM, toCLM_ofCLM] using hX_inL
  let X1M := XM - diagSignMat n i0 * XM * (diagSignMat n i0)ᵀ
  have hX1_inL : inL (toCLM X1M) := by
    have := hL_sub hXM_inL (hL_conj (diagSign n i0) (hB (diagSign_mem_signedPerms n i0)) hXM_inL)
    simpa [X1M, map_sub, toCLM_mul, toCLM_transpose, diagSign] using this
  let X2M := X1M - diagSignMat n j0 * X1M * (diagSignMat n j0)ᵀ
  have hX2_inL : inL (toCLM X2M) := by
    have := hL_sub hX1_inL (hL_conj (diagSign n j0) (hB (diagSign_mem_signedPerms n j0)) hX1_inL)
    simpa [X2M, map_sub, toCLM_mul, toCLM_transpose, diagSign] using this
  have hX2_eq : X2M = (4 * XM i0 j0) • Jmat i0 j0 := by
    have htr_i0 : (diagSignMat n i0)ᵀ = diagSignMat n i0 := by simp [diagSignMat]
    have htr_j0 : (diagSignMat n j0)ᵀ = diagSignMat n j0 := by simp [diagSignMat]
    have hXji : XM j0 i0 = -XM i0 j0 := by
      have := congr_fun (congr_fun hXM_skew i0) j0
      simpa using this
    ext i j
    simp only [X2M, X1M, htr_i0, htr_j0, Matrix.sub_apply, diagSign_conj_apply, Matrix.smul_apply,
      smul_eq_mul, Jmat, Matrix.of_apply]
    by_cases hi1 : i = i0
    · rw [hi1]
      by_cases hj2 : j = j0
      · rw [hj2]; simp [hi0j0, hi0j0.symm]; ring
      · by_cases hj1 : j = i0
        · rw [hj1]; simp [hi0j0]
        · simp [hj1, hj2, hi0j0]
    · by_cases hi2 : i = j0
      · rw [hi2]
        by_cases hj1 : j = i0
        · rw [hj1]; simp [hi0j0, hi0j0.symm, hXji]; ring
        · by_cases hj2 : j = j0
          · rw [hj2]; simp [hi0j0.symm]
          · simp [hj1, hj2, hi0j0.symm]
      · by_cases hj1 : j = i0
        · rw [hj1]; simp [hi1, hi2, hi0j0]
        · by_cases hj2 : j = j0
          · rw [hj2]; simp [hi1, hi2, hi0j0.symm]
          · simp [hi1, hi2, hj1, hj2]
  have hJ0_inL : inL (toCLM (Jmat i0 j0)) := by
    have hsc := hL_smul (4 * XM i0 j0)⁻¹ hX2_inL
    rw [hX2_eq, map_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hXij),
      one_smul] at hsc
    exact hsc
  -- Step 3: Conjugate Jmat i0 j0 by permutation to get Jmat a b
  intro a b hab θ
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap i0 a
  let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 j0) b
  let σ : Equiv.Perm (Fin n) := σ2 * σ1
  have hσ_i0 : σ i0 = a := by
    have h1 : σ1 i0 = a := Equiv.swap_apply_left i0 a
    have h2 : σ1 j0 ≠ a := fun h => hi0j0 (σ1.injective (h.trans h1.symm)).symm
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, h1, σ2]
    exact Equiv.swap_apply_of_ne_of_ne h2.symm hab
  have hσ_j0 : σ j0 = b := by
    simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, σ2]
    exact Equiv.swap_apply_left _ _
  have hconj_J : permOMat n σ * Jmat i0 j0 * (permOMat n σ)ᵀ = Jmat a b := by
    ext i j
    rw [permOMat_conj_apply]
    simp only [Jmat, Matrix.of_apply]
    have heq1 : (σ⁻¹ i = i0) ↔ (i = a) := by
      constructor
      · intro h; rw [← hσ_i0, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · intro h; rw [h, ← hσ_i0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have heq2 : (σ⁻¹ j = j0) ↔ (j = b) := by
      constructor
      · intro h; rw [← hσ_j0, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · intro h; rw [h, ← hσ_j0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have heq3 : (σ⁻¹ i = j0) ↔ (i = b) := by
      constructor
      · intro h; rw [← hσ_j0, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · intro h; rw [h, ← hσ_j0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have heq4 : (σ⁻¹ j = i0) ↔ (j = a) := by
      constructor
      · intro h; rw [← hσ_i0, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · intro h; rw [h, ← hσ_i0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    simp only [heq1, heq2, heq3, heq4]
  have hJab_inL : inL (toCLM (Jmat a b)) := by
    have := hL_conj (permO n σ) (hB (permO_mem_signedPerms n σ)) hJ0_inL
    rw [← hconj_J]
    simpa [toCLM_mul, toCLM_transpose, permO] using this
  obtain ⟨_, hmem⟩ := hJab_inL
  convert hmem θ using 1
  apply Subtype.ext
  apply toCLM_injective
  rw [toCLM_ofCLM]
  exact (exp_Jmat_eq_givens hab θ).symm

end ExpCLM

/-! ### Givens QR elimination: Givens rotations + `signedPerms n` generate all of `O(n)` -/

private lemma exists_angle_eliminate (x y : ℝ) :
    ∃ θ : ℝ, -Real.sin θ * x + Real.cos θ * y = 0 := by
  by_cases hr : x = 0 ∧ y = 0
  · exact ⟨0, by simp [hr.1, hr.2]⟩
  · let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.mpr
      rcases not_and_or.mp hr with hx | hy
      · positivity
      · positivity
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      linarith
    have hx_le : -1 ≤ x / r ∧ x / r ≤ 1 := by
      have hsq : (x / r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y / r)]
      constructor <;> nlinarith
    let α := Real.arccos (x / r)
    have hcos : Real.cos α = x / r := Real.cos_arccos hx_le.1 hx_le.2
    have hsin : Real.sin α = |y| / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x / r) ^ 2 = (|y| / r) ^ 2 := by
        have hy2 : (|y| / r) ^ 2 = (y / r) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
        linarith
      rw [h1, Real.sqrt_sq (by positivity)]
    by_cases hy : 0 ≤ y
    · refine ⟨α, ?_⟩
      rw [hcos, hsin, abs_of_nonneg hy]
      ring
    · refine ⟨-α, ?_⟩
      rw [Real.sin_neg, Real.cos_neg, hcos, hsin, abs_of_neg (not_le.mp hy)]
      ring

private lemma eq_top_of_givens {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hG : ∀ (a b : Fin n) (hab : a ≠ b) (θ : ℝ), givens hab θ ∈ K) :
    K = ⊤ := by
  have hcol_ind : ∀ k : ℕ, k ≤ n → ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      ∃ h ∈ K, ∀ (j : Fin n), j.val < k → ∀ (i : Fin n), (h * g).1 i j = if i = j then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ g
      exact ⟨1, K.one_mem, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkn g
      obtain ⟨h0, hh0K, hh0⟩ := ih (Nat.le_of_succ_le hkn) g
      let kFin : Fin n := ⟨k, hkn⟩
      have hzero_ind : ∀ m : ℕ, m ≤ n →
          ∃ h1 ∈ K,
            (∀ (j : Fin n), j.val < k → ∀ (i : Fin n), (h1 * g).1 i j = if i = j then 1 else 0) ∧
            (∀ (i : Fin n), k < i.val → i.val < m → (h1 * g).1 i kFin = 0) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨h0, hh0K, hh0, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          intro hmn
          obtain ⟨h1, hh1K, hh1_prev, hh1_zero⟩ := ihm (Nat.le_of_succ_le hmn)
          by_cases hkm : k < m
          · let mFin : Fin n := ⟨m, hmn⟩
            have hne : kFin ≠ mFin := by
              intro h; have := congr_arg Fin.val h; exact (Nat.ne_of_lt hkm) this
            obtain ⟨θ, hθ⟩ := exists_angle_eliminate ((h1 * g).1 kFin kFin) ((h1 * g).1 mFin kFin)
            refine ⟨givens hne θ * h1, K.mul_mem (hG kFin mFin hne θ) hh1K, ?_, ?_⟩
            · intro j hj i
              rw [mul_assoc]
              have hval : (givens hne θ * (h1 * g)).1 i j =
                  (givensMat kFin mFin θ * (h1 * g).1) i j := rfl
              rw [hval]
              have hj_k : kFin ≠ j := fun h => Nat.ne_of_lt hj (congr_arg Fin.val h).symm
              have hj_m : mFin ≠ j := fun h => Nat.ne_of_lt (lt_trans hj hkm) (congr_arg Fin.val h).symm
              by_cases hik : i = kFin
              · rw [hik, givensMat_mul_apply_a hne, hh1_prev j hj kFin, hh1_prev j hj mFin]
                simp [hj_k, hj_m]
              · by_cases him : i = mFin
                · rw [him, givensMat_mul_apply_b hne, hh1_prev j hj kFin, hh1_prev j hj mFin]
                  simp [hj_k, hj_m]
                · rw [givensMat_mul_apply_other hne θ _ hik him]
                  exact hh1_prev j hj i
            · intro i hik him
              rw [mul_assoc]
              have hval : (givens hne θ * (h1 * g)).1 i kFin =
                  (givensMat kFin mFin θ * (h1 * g).1) i kFin := rfl
              rw [hval]
              by_cases him_eq : i = mFin
              · rw [him_eq, givensMat_mul_apply_b hne]
                exact hθ
              · have hik_ne : i ≠ kFin := fun h => Nat.ne_of_gt hik (congr_arg Fin.val h)
                rw [givensMat_mul_apply_other hne θ _ hik_ne him_eq]
                have him_lt : i.val < m := by
                  have : i.val ≠ m := fun h => him_eq (Fin.ext h)
                  omega
                exact hh1_zero i hik him_lt
          · refine ⟨h1, hh1K, hh1_prev, fun i hik him => hh1_zero i hik (by omega)⟩
      obtain ⟨h1, hh1K, hh1_prev, hh1_zero⟩ := hzero_ind n le_rfl
      have hh1_above : ∀ (i : Fin n), i.val < k → (h1 * g).1 i kFin = 0 := by
        intro i hi
        have horth : ((h1 * g).1ᵀ * (h1 * g).1) i kFin = 0 := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (h1 * g).2]
          apply Matrix.one_apply_ne
          intro h; have := congr_arg Fin.val h; exact Nat.ne_of_lt hi this
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at horth
        · rw [Matrix.transpose_apply, hh1_prev i hi i] at horth
          simpa using horth
        · intro r _ hri
          rw [Matrix.transpose_apply, hh1_prev i hi r]
          simp [hri]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hh1_off : ∀ (i : Fin n), i ≠ kFin → (h1 * g).1 i kFin = 0 := by
        intro i hik
        have hne : i.val ≠ k := fun h => hik (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hh1_above i hlt
        · exact hh1_zero i hgt i.isLt
      have hdiag_sq : ((h1 * g).1 kFin kFin) ^ 2 = 1 := by
        have hunit : ((h1 * g).1ᵀ * (h1 * g).1) kFin kFin = 1 := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (h1 * g).2]
          simp
        rw [Matrix.mul_apply, Finset.sum_eq_single kFin] at hunit
        · simp only [Matrix.transpose_apply] at hunit; linarith [sq ((h1 * g).1 kFin kFin)]
        · intro r _ hrk
          simp [Matrix.transpose_apply, hh1_off r hrk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases sq_eq_one_iff.mp hdiag_sq with hpos | hneg
      · refine ⟨h1, hh1K, fun j hj i => ?_⟩
        by_cases hjk : j = kFin
        · rw [hjk]
          by_cases hik : i = kFin
          · simp [hik, hpos]
          · simp [hik, hh1_off i hik]
        · exact hh1_prev j (by have : j.val ≠ k := fun h => hjk (Fin.ext h); omega) i
      · refine ⟨diagSign n kFin * h1, K.mul_mem (hB (diagSign_mem_signedPerms n kFin)) hh1K,
          fun j hj i => ?_⟩
        rw [mul_assoc]
        have hval : (diagSign n kFin * (h1 * g)).1 i j =
            (if i = kFin then (-1 : ℝ) else 1) * (h1 * g).1 i j := by
          change (diagSignMat n kFin * (h1 * g).1) i j = _
          simp [diagSignMat, Matrix.diagonal_mul]
        rw [hval]
        by_cases hjk : j = kFin
        · rw [hjk]
          by_cases hik : i = kFin
          · simp [hik, hneg]
          · simp [hik, hh1_off i hik]
        · have hjlt : j.val < k := by have : j.val ≠ k := fun h => hjk (Fin.ext h); omega
          rw [hh1_prev j hjlt i]
          by_cases hij : i = j
          · rw [hij]; simp [hjk]
          · simp [hij]
  rw [eq_top_iff]
  intro g _
  obtain ⟨h, hhK, hh⟩ := hcol_ind n le_rfl g
  have hhg : h * g = 1 := by
    apply Subtype.ext
    ext i j
    exact hh j j.isLt i
  have hg_eq : g = h⁻¹ := eq_inv_of_mul_eq_one_right hhg
  rw [hg_eq]
  exact K.inv_mem hhK

/-! ### Main Part 2 theorem: Infinite closed subgroup containing `signedPerms n` equals `⊤` -/

private lemma eq_top_of_infinite {n : ℕ}
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hK_inf : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Infinite) :
    K = ⊤ := by
  obtain ⟨f, hf_inj⟩ := hK_inf.natEmbedding
  have hf_ball : ∀ k, toCLM (f k).1.1 ∈ Metric.closedBall (0 : Op n) 1 := by
    intro k
    simp only [Metric.mem_closedBall, dist_zero_right]
    apply toCLM_orth_opNorm_le_one
    rw [← toCLM_transpose, ← toCLM_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (f k).1.2, toCLM_one]
  obtain ⟨T, _, φ, hφ_mono, hφ_op⟩ :=
    (isCompact_closedBall (0 : Op n) 1).tendsto_subseq hf_ball
  let L : Matrix (Fin n) (Fin n) ℝ := ofCLM T
  have hφ_lim : Tendsto (fun k => (f (φ k)).1.1) atTop (nhds L) := by
    have hcont := (ofCLM (n := n)).continuous_of_finiteDimensional
    have h := (hcont.tendsto T).comp hφ_op
    exact h.congr fun k => ofCLM_toCLM (f (φ k)).1.1
  have hL_orth : L ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hlim_ij : Tendsto (fun k => ((f (φ k)).1.1 * (f (φ k)).1.1ᵀ) i j) atTop
        (nhds ((L * Lᵀ) i j)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine tendsto_finset_sum _ fun l _ => ?_
      exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_lim i)) l).mul
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_lim j)) l)
    have hconst : (fun k => ((f (φ k)).1.1 * (f (φ k)).1.1ᵀ) i j) =
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      funext k
      rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (f (φ k)).1.2]
    rw [hconst] at hlim_ij
    exact tendsto_nhds_unique hlim_ij tendsto_const_nhds
  let g : ℕ → Matrix.orthogonalGroup (Fin n) ℝ := fun k => (f (φ k)).1⁻¹ * (f (φ (k + 1))).1
  have hg_mem : ∀ k, g k ∈ K := fun k => K.mul_mem (K.inv_mem (f (φ k)).2) (f (φ (k + 1))).2
  have hg_ne : ∀ k, g k ≠ 1 := by
    intro k h
    have heq : (f (φ k)).1 = (f (φ (k + 1))).1 := by
      have := mul_eq_one_iff_inv_eq.mp h
      simpa using this
    have hsub : f (φ k) = f (φ (k + 1)) := Subtype.ext heq
    have hk : φ k = φ (k + 1) := hf_inj hsub
    exact Nat.ne_of_lt (hφ_mono (Nat.lt_succ_self k)) hk
  have hg_lim : Tendsto (fun k => (g k).1) atTop (nhds (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hinv_val : ∀ k, ((f (φ k)).1⁻¹).1 = (f (φ k)).1.1ᵀ := by
      intro k
      have h1 : (f (φ k)).1.1 * ((f (φ k)).1⁻¹).1 = 1 := by
        have := congr_arg Subtype.val (mul_inv_cancel (f (φ k)).1); simpa using this
      have h2 : (f (φ k)).1.1ᵀ * (f (φ k)).1.1 = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (f (φ k)).1.2
      calc ((f (φ k)).1⁻¹).1 = 1 * ((f (φ k)).1⁻¹).1 := by simp
        _ = ((f (φ k)).1.1ᵀ * (f (φ k)).1.1) * ((f (φ k)).1⁻¹).1 := by rw [h2]
        _ = (f (φ k)).1.1ᵀ * ((f (φ k)).1.1 * ((f (φ k)).1⁻¹).1) := by rw [Matrix.mul_assoc]
        _ = (f (φ k)).1.1ᵀ := by rw [h1, Matrix.mul_one]
    have hT_orth : T.adjoint * T = 1 := by
      have hL := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hL_orth
      have := congr_arg (toCLM (n := n)) hL
      rw [toCLM_mul, toCLM_transpose, toCLM_one] at this
      simpa [L, toCLM_ofCLM] using this
    have hg_op : Tendsto (fun k => toCLM (g k).1) atTop (nhds (1 : Op n)) := by
      have h1 : Tendsto (fun k => (toCLM (f (φ k)).1.1).adjoint) atTop (nhds T.adjoint) :=
        ((adjCLM n).continuous.tendsto T).comp hφ_op
      have h2 : Tendsto (fun k => toCLM (f (φ (k + 1))).1.1) atTop (nhds T) :=
        hφ_op.comp (tendsto_add_atTop_nat 1)
      have hprod := h1.mul h2
      rw [hT_orth] at hprod
      refine hprod.congr fun k => ?_
      change (toCLM (f (φ k)).1.1).adjoint * toCLM (f (φ (k + 1))).1.1 =
        toCLM (((f (φ k)).1⁻¹).1 * (f (φ (k + 1))).1.1)
      rw [hinv_val, toCLM_mul, toCLM_transpose]
    have hcont := (ofCLM (n := n)).continuous_of_finiteDimensional
    have h := (hcont.tendsto (1 : Op n)).comp hg_op
    have h1 : ofCLM (1 : Op n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← toCLM_one, ofCLM_toCLM]
    rw [h1] at h
    exact h.congr fun k => ofCLM_toCLM (g k).1
  exact eq_top_of_givens hB (givens_mem_of_seq_tendsto_one hK_closed hB hg_mem hg_ne hg_lim)


/-! ### Part 3: Any finite subgroup `K ≤ O(3)` containing `signedPerms 3` equals `signedPerms 3` -/

private lemma orthogonalGroup_det_sq {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g.1.det ^ 2 = 1 := by
  have h : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp g.2
  have hdet := congr_arg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  nlinarith

private lemma orthogonalGroup_det_eq_one_or_neg_one {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g.1.det = 1 ∨ g.1.det = -1 :=
  sq_eq_one_iff.mp (orthogonalGroup_det_sq g)

private lemma orthogonalGroup_inv_val' {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (g⁻¹).1 = g.1ᵀ := by
  have hmul : g.1 * (g⁻¹).1 = 1 := by
    have := congr_arg Subtype.val (mul_inv_cancel g)
    simpa using this
  have hmul' : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2
  calc (g⁻¹).1 = 1 * (g⁻¹).1 := by simp
    _ = (g.1ᵀ * g.1) * (g⁻¹).1 := by rw [hmul']
    _ = g.1ᵀ * (g.1 * (g⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = g.1ᵀ := by rw [hmul, Matrix.mul_one]

/-! #### Cardinality of `signedPerms 3` is `48` -/

private def signedPermMat3 (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if p.1 j = i then (if p.2 j then (1 : ℝ) else -1) else 0

private lemma signedPermMat3_mem_O (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    signedPermMat3 p ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedPermMat3, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (p.1 i)]
  · by_cases hij : i = j
    · subst hij
      cases p.2 i <;> simp
    · have hne : p.1 j ≠ p.1 i := fun h => hij (p.1.injective h).symm
      simp [hij, hne]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ _) h

private def toSignedPerm3 (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨signedPermMat3 p, signedPermMat3_mem_O p⟩

private lemma toSignedPerm3_mem (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :
    toSignedPerm3 p ∈ signedPerms 3 := by
  intro i j
  simp only [toSignedPerm3, signedPermMat3, Matrix.of_apply]
  by_cases h : p.1 j = i
  · cases p.2 j <;> simp [h]
  · simp [h]

private lemma toSignedPerm3_injective : Function.Injective toSignedPerm3 := by
  intro ⟨σ1, ε1⟩ ⟨σ2, ε2⟩ h
  have hmat : signedPermMat3 (σ1, ε1) = signedPermMat3 (σ2, ε2) := congr_arg Subtype.val h
  have hσ : σ1 = σ2 := by
    apply Equiv.ext
    intro j
    have hij := congr_fun (congr_fun hmat (σ1 j)) j
    simp only [signedPermMat3, Matrix.of_apply, ↓reduceIte] at hij
    by_contra hne
    have hne' : σ2 j ≠ σ1 j := Ne.symm hne
    simp only [hne', ↓reduceIte] at hij
    cases hε1 : ε1 j <;> simp [hε1] at hij <;> norm_num at hij
  subst hσ
  have hε : ε1 = ε2 := by
    ext j
    have hij := congr_fun (congr_fun hmat (σ1 j)) j
    simp only [signedPermMat3, Matrix.of_apply, ↓reduceIte] at hij
    cases h1 : ε1 j <;> cases h2 : ε2 j <;> simp_all <;> norm_num at hij
  rw [hε]

private lemma signedPerms3_col_unique {g : Matrix.orthogonalGroup (Fin 3) ℝ}
    (hg : g ∈ signedPerms 3) (j : Fin 3) :
    ∃ i : Fin 3, (g.1 i j = 1 ∨ g.1 i j = -1) ∧ ∀ k ≠ i, g.1 k j = 0 := by
  have hcol : ∑ k : Fin 3, (g.1 k j) ^ 2 = 1 := by
    have hmul : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2
    have h := congr_fun (congr_fun hmul j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    convert h using 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsq : ∀ k, (g.1 k j) ^ 2 = 0 ∨ (g.1 k j) ^ 2 = 1 := by
    intro k; rcases hg k j with h | h | h <;> simp [h]
  have hex : ∃ i, g.1 i j ≠ 0 := by
    by_contra h; push Not at h
    have : ∑ k : Fin 3, (g.1 k j) ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [h k]
    linarith
  obtain ⟨i, hi⟩ := hex
  have hisq : (g.1 i j) ^ 2 = 1 := by
    rcases hsq i with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hi
    · exact h
  have hipm : g.1 i j = 1 ∨ g.1 i j = -1 := by
    rcases hg i j with h | h | h
    · exact absurd h hi
    · left; exact h
    · right; exact h
  refine ⟨i, hipm, fun k hki => ?_⟩
  by_contra hkz
  have hksq : (g.1 k j) ^ 2 = 1 := by
    rcases hsq k with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hkz
    · exact h
  have hge : (g.1 i j) ^ 2 + (g.1 k j) ^ 2 ≤ ∑ l : Fin 3, (g.1 l j) ^ 2 := by
    have hsub : ({i, k} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => (g.1 l j) ^ 2) hsub
      (fun l _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hki)] at hle
    exact hle
  linarith

private lemma toSignedPerm3_surj {g : Matrix.orthogonalGroup (Fin 3) ℝ}
    (hg : g ∈ signedPerms 3) : ∃ p, toSignedPerm3 p = g := by
  choose f hf_pm hf_zero using fun j => signedPerms3_col_unique hg j
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    by_contra hne
    have horth : (g.1ᵀ * g.1) j1 j2 = 0 := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2]
      exact Matrix.one_apply_ne hne
    rw [Matrix.mul_apply, Finset.sum_eq_single (f j1)] at horth
    · simp only [Matrix.transpose_apply] at horth
      rw [heq] at horth
      rcases hf_pm j1 with h1 | h1 <;> rcases hf_pm j2 with h2 | h2
      · rw [heq] at h1; rw [h1, h2] at horth; norm_num at horth
      · rw [heq] at h1; rw [h1, h2] at horth; norm_num at horth
      · rw [heq] at h1; rw [h1, h2] at horth; norm_num at horth
      · rw [heq] at h1; rw [h1, h2] at horth; norm_num at horth
    · intro k _ hkf
      simp [Matrix.transpose_apply, hf_zero j1 k hkf]
    · intro h; exact absurd (Finset.mem_univ _) h
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let ε : Fin 3 → Bool := fun j => decide (g.1 (f j) j = 1)
  refine ⟨(σ, ε), ?_⟩
  apply Subtype.ext
  ext i j
  simp only [toSignedPerm3, signedPermMat3, Matrix.of_apply, σ, Equiv.ofBijective_apply, ε]
  by_cases hi : f j = i
  · subst hi
    simp only [↓reduceIte]
    rcases hf_pm j with h | h
    · simp [h]
    · simp [h]; norm_num
  · simp [hi, hf_zero j i (Ne.symm hi)]

private lemma card_signedPerms3 :
    ∃ (fin : (signedPerms 3).Finite), fin.toFinset.card = 48 := by
  have heq : signedPerms 3 = Set.range toSignedPerm3 := by
    ext g
    constructor
    · intro hg; exact toSignedPerm3_surj hg
    · rintro ⟨p, rfl⟩; exact toSignedPerm3_mem p
  have hfin : (signedPerms 3).Finite := by
    rw [heq]; exact Set.finite_range toSignedPerm3
  refine ⟨hfin, ?_⟩
  have hfs : hfin.toFinset = Finset.univ.image toSignedPerm3 := by
    ext g
    simp [heq]
  rw [hfs, Finset.card_image_of_injective _ toSignedPerm3_injective]
  simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial]

/-! #### 3D rotation axis lemma for `SO(3) \ {1}` -/

private def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def dot3 (u w : Fin 3 → ℝ) : ℝ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2

private def cross3 (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

private lemma orth3_dot3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    dot3 (A.mulVec u) (A.mulVec w) = dot3 u w := by
  have h1 : dotProduct (A.mulVec u) (A.mulVec w) = dotProduct u w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA, Matrix.vecMul_one]
  simpa [dot3, dotProduct, Fin.sum_univ_three] using h1

private lemma orth3_normSq3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    normSq3 (A.mulVec u) = normSq3 u := by
  have := orth3_dot3 hA u u
  simp only [normSq3, dot3] at this ⊢
  linarith

private lemma exists_fixed_unit_of_SO3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : A.det = 1) :
    ∃ v : Fin 3 → ℝ, normSq3 v = 1 ∧ A.mulVec v = v := by
  have hdet0 : (A - 1).det = 0 := by
    have hmul : A - 1 = A * (1 - Aᵀ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA]
    have h1 : (A - 1).det = (1 - Aᵀ).det := by
      rw [hmul, Matrix.det_mul, hdet, one_mul]
    have h2 : (1 - Aᵀ).det = (1 - A).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose]
    have h3 : (1 - A).det = -(A - 1).det := by
      have : (1 - A : Matrix (Fin 3) (Fin 3) ℝ) = (-1 : ℝ) • (A - 1) := by
        ext i j; simp
      rw [this, Matrix.det_smul, Fintype.card_fin]
      norm_num
    linarith
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAw : A.mulVec w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
    exact hw_eq
  have hw_pos : 0 < normSq3 w := by
    have hnonneg : 0 ≤ normSq3 w := by unfold normSq3; positivity
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · exfalso; apply hw_ne
      ext i
      unfold normSq3 at h0
      match i with
      | 0 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      | 1 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      | 2 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    · exact hpos
  let r := Real.sqrt (normSq3 w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · simp only [normSq3, Pi.smul_apply, smul_eq_mul]
    have hsq : r ^ 2 = normSq3 w := Real.sq_sqrt hw_pos.le
    unfold normSq3 at hsq
    field_simp [hr_pos.ne']
    nlinarith
  · rw [Matrix.mulVec_smul, hAw]

private lemma fixed_unit_unique_up_to_sign {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : A.det = 1) (hAne : A ≠ 1)
    {u w : Fin 3 → ℝ} (hu : normSq3 u = 1) (hw : normSq3 w = 1)
    (hAu : A.mulVec u = u) (hAw : A.mulVec w = w) :
    w = u ∨ w = -u := by
  let c := cross3 u w
  have hlagrange : normSq3 c = 1 - dot3 u w ^ 2 := by
    have h1 : normSq3 c = normSq3 u * normSq3 w - dot3 u w ^ 2 := by
      simp only [c, cross3, normSq3, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [h1, hu, hw, one_mul]
  by_cases hc : normSq3 c = 0
  · have hdot_sq : dot3 u w ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hdot_sq with h1 | hneg1
    · left
      have hdiff : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 + (w 2 - u 2) ^ 2 = 0 := by
        simp only [normSq3, dot3] at hu hw h1
        linarith
      ext i
      match i with
      | 0 => nlinarith [sq_nonneg (w 0 - u 0), sq_nonneg (w 1 - u 1), sq_nonneg (w 2 - u 2)]
      | 1 => nlinarith [sq_nonneg (w 0 - u 0), sq_nonneg (w 1 - u 1), sq_nonneg (w 2 - u 2)]
      | 2 => nlinarith [sq_nonneg (w 0 - u 0), sq_nonneg (w 1 - u 1), sq_nonneg (w 2 - u 2)]
    · right
      have hsum : (w 0 + u 0) ^ 2 + (w 1 + u 1) ^ 2 + (w 2 + u 2) ^ 2 = 0 := by
        simp only [normSq3, dot3] at hu hw hneg1
        linarith
      ext i
      match i with
      | 0 => simp only [Pi.neg_apply]; nlinarith [sq_nonneg (w 0 + u 0), sq_nonneg (w 1 + u 1), sq_nonneg (w 2 + u 2)]
      | 1 => simp only [Pi.neg_apply]; nlinarith [sq_nonneg (w 0 + u 0), sq_nonneg (w 1 + u 1), sq_nonneg (w 2 + u 2)]
      | 2 => simp only [Pi.neg_apply]; nlinarith [sq_nonneg (w 0 + u 0), sq_nonneg (w 1 + u 1), sq_nonneg (w 2 + u 2)]
  · exfalso
    -- Form 3×3 matrix M with columns u, w, c
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
      match j with | 0 => u i | 1 => w i | 2 => c i
    have hdetM : M.det = normSq3 c := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, c, cross3, normSq3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hAM_cols : A * M = Matrix.of fun i j =>
        match j with | 0 => u i | 1 => w i | 2 => (A.mulVec c) i := by
      ext i j
      match j with
      | 0 =>
        have h := congr_fun hAu i
        simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      | 1 =>
        have h := congr_fun hAw i
        simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      | 2 =>
        simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hdetAM : (A * M).det = dot3 c (A.mulVec c) := by
      rw [hAM_cols, Matrix.det_fin_three]
      simp only [Matrix.of_apply, c, cross3, dot3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hdot_eq : dot3 c (A.mulVec c) = normSq3 c := by
      rw [← hdetAM, Matrix.det_mul, hdet, one_mul, hdetM]
    have hnormAc : normSq3 (A.mulVec c) = normSq3 c := orth3_normSq3 hA c
    have hAc : A.mulVec c = c := by
      have hdiff : ((A.mulVec c) 0 - c 0) ^ 2 + ((A.mulVec c) 1 - c 1) ^ 2 +
          ((A.mulVec c) 2 - c 2) ^ 2 = 0 := by
        simp only [normSq3, dot3] at hdot_eq hnormAc
        linarith
      ext i
      match i with
      | 0 => nlinarith [sq_nonneg ((A.mulVec c) 0 - c 0), sq_nonneg ((A.mulVec c) 1 - c 1), sq_nonneg ((A.mulVec c) 2 - c 2)]
      | 1 => nlinarith [sq_nonneg ((A.mulVec c) 0 - c 0), sq_nonneg ((A.mulVec c) 1 - c 1), sq_nonneg ((A.mulVec c) 2 - c 2)]
      | 2 => nlinarith [sq_nonneg ((A.mulVec c) 0 - c 0), sq_nonneg ((A.mulVec c) 1 - c 1), sq_nonneg ((A.mulVec c) 2 - c 2)]
    have hAM_eq : A * M = M := by
      rw [hAM_cols]
      ext i j
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact congr_fun hAc i
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdetM]; exact hc)
    have hA_eq : A = 1 := by
      have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
      calc A = A * 1 := (Matrix.mul_one A).symm
        _ = A * (M * M⁻¹) := by rw [hMinv]
        _ = (A * M) * M⁻¹ := by rw [Matrix.mul_assoc]
        _ = M * M⁻¹ := by rw [hAM_eq]
        _ = 1 := hMinv
    exact hAne hA_eq

/-! #### Explicit elements of `B_3^+` for ruling out orbit sizes `1` and `2` -/

private def diag1nn : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
private def diagn1n : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
private def diagnn1 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
private def diagNeg0 : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]
private def cyc1Mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
private def cyc2Mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 0, 0, 1; -1, 0, 0]

private lemma diag1nn_spec :
    diag1nn ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ diag1nn.det = 1 ∧
      ∀ i j, diag1nn i j = 0 ∨ diag1nn i j = 1 ∨ diag1nn i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diag1nn, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [diag1nn]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [diag1nn]

private lemma diagn1n_spec :
    diagn1n ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ diagn1n.det = 1 ∧
      ∀ i j, diagn1n i j = 0 ∨ diagn1n i j = 1 ∨ diagn1n i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagn1n, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [diagn1n]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [diagn1n]

private lemma diagnn1_spec :
    diagnn1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ diagnn1.det = 1 ∧
      ∀ i j, diagnn1 i j = 0 ∨ diagnn1 i j = 1 ∨ diagnn1 i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagnn1, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [diagnn1]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [diagnn1]

private lemma diagNeg0_spec :
    diagNeg0 ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ diagNeg0.det = -1 ∧
      ∀ i j, diagNeg0 i j = 0 ∨ diagNeg0 i j = 1 ∨ diagNeg0 i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagNeg0, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [diagNeg0]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [diagNeg0]

private lemma cyc1Mat_spec :
    cyc1Mat ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ cyc1Mat.det = 1 ∧
      ∀ i j, cyc1Mat i j = 0 ∨ cyc1Mat i j = 1 ∨ cyc1Mat i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [cyc1Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [cyc1Mat]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [cyc1Mat]

private lemma cyc2Mat_spec :
    cyc2Mat ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ cyc2Mat.det = 1 ∧
      ∀ i j, cyc2Mat i j = 0 ∨ cyc2Mat i j = 1 ∨ cyc2Mat i j = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [cyc2Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]; simp [cyc2Mat]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [cyc2Mat]

/-! #### Burnside / orbit-stabilizer arithmetic lemma -/

private lemma burnside_SO3_arith {N : ℕ} (h24 : 24 ∣ N) (hNpos : 0 < N)
    {r : ℕ} (o n : Fin r → ℕ)
    (hprod : ∀ i, o i * n i = N)
    (hn : ∀ i, 2 ≤ n i)
    (ho : ∀ i, 3 ≤ o i)
    (hsum : 2 * (N - 1) = ∑ i : Fin r, (N - o i)) :
    N = 24 := by
  -- Step 1: Show r = 3
  have ho_le : ∀ i, 2 * o i ≤ N := fun i => by
    calc 2 * o i = o i * 2 := by ring
      _ ≤ o i * n i := Nat.mul_le_mul_left _ (hn i)
      _ = N := hprod i
  have hterm_ge : ∀ i, N ≤ 2 * (N - o i) := fun i => by have := ho_le i; omega
  have hterm_le : ∀ i, N - o i ≤ N - 3 := fun i => by have := ho i; omega
  have hr_le : r ≤ 3 := by
    by_contra hgt
    have hr4 : 4 ≤ r := by omega
    have h1 : r * N ≤ 2 * ∑ i : Fin r, (N - o i) := by
      rw [Finset.mul_sum]
      calc r * N = ∑ _i : Fin r, N := by simp
        _ ≤ ∑ i : Fin r, 2 * (N - o i) := Finset.sum_le_sum fun i _ => hterm_ge i
    rw [← hsum] at h1
    have h4N : 4 * N ≤ r * N := Nat.mul_le_mul_right N hr4
    omega
  have hr_ge : 3 ≤ r := by
    by_contra hlt
    have hr2 : r ≤ 2 := by omega
    have h1 : ∑ i : Fin r, (N - o i) ≤ r * (N - 3) := by
      calc ∑ i : Fin r, (N - o i) ≤ ∑ _i : Fin r, (N - 3) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = r * (N - 3) := by simp
    rw [← hsum] at h1
    have hN24 : 24 ≤ N := Nat.le_of_dvd hNpos h24
    have h2N : r * (N - 3) ≤ 2 * (N - 3) := Nat.mul_le_mul_right (N - 3) hr2
    omega
  have hr3 : r = 3 := by omega
  subst hr3
  -- Now we have o 0, o 1, o 2 and n 0, n 1, n 2
  have hsum3 : o 0 + o 1 + o 2 = N + 2 := by
    rw [Fin.sum_univ_three] at hsum
    have h0 := ho_le 0; have h1 := ho_le 1; have h2 := ho_le 2
    omega
  -- Pure symmetric casework on (n 0, n 1, n 2)
  have hsolve : ∀ a b c oa ob oc : ℕ,
      2 ≤ a → a ≤ b → b ≤ c →
      3 ≤ oa → 3 ≤ ob → 3 ≤ oc →
      oa * a = N → ob * b = N → oc * c = N →
      oa + ob + oc = N + 2 → N = 24 := by
    intro a b c oa ob oc ha hab hbc hoa hob hoc hpa hpb hpc hs
    have hN24 : 24 ≤ N := Nat.le_of_dvd hNpos h24
    have ha_lt3 : a < 3 := by
      -- oa ≥ ob ≥ oc, so 3 * oa ≥ N + 2, hence 3 * N = 3 * oa * a ≥ a * (N + 2)
      have hob_le : ob ≤ oa := by
        have : ob * a ≤ oa * a := by
          calc ob * a ≤ ob * b := Nat.mul_le_mul_left _ hab
            _ = N := hpb
            _ = oa * a := hpa.symm
        exact Nat.le_of_mul_le_mul_right this (by omega)
      have hoc_le : oc ≤ oa := by
        have : oc * a ≤ oa * a := by
          calc oc * a ≤ oc * c := Nat.mul_le_mul_left _ (hab.trans hbc)
            _ = N := hpc
            _ = oa * a := hpa.symm
        exact Nat.le_of_mul_le_mul_right this (by omega)
      have h3oa : N + 2 ≤ 3 * oa := by omega
      have h3N : a * (N + 2) ≤ 3 * N := by
        calc a * (N + 2) ≤ a * (3 * oa) := Nat.mul_le_mul_left _ h3oa
          _ = 3 * (oa * a) := by ring
          _ = 3 * N := by rw [hpa]
      nlinarith
    have ha2 : a = 2 := by omega
    subst ha2
    -- oa * 2 = N, so ob + oc = oa + 2
    have hbc_sum : ob + oc = oa + 2 := by omega
    have hoc_le_ob : oc ≤ ob := by
      have : oc * b ≤ ob * b := by
        calc oc * b ≤ oc * c := Nat.mul_le_mul_left _ hbc
          _ = N := hpc
          _ = ob * b := hpb.symm
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hb_lt4 : b < 4 := by
      have h2ob : oa + 2 ≤ 2 * ob := by omega
      have h4ob : N + 4 ≤ 4 * ob := by omega
      have h4N : b * (N + 4) ≤ 4 * N := by
        calc b * (N + 4) ≤ b * (4 * ob) := Nat.mul_le_mul_left _ h4ob
          _ = 4 * (ob * b) := by ring
          _ = 4 * N := by rw [hpb]
      nlinarith
    have hb_cases : b = 2 ∨ b = 3 := by omega
    rcases hb_cases with rfl | rfl
    · -- b = 2 implies ob = oa, so oc = 2, contradicting 3 ≤ oc
      omega
    · -- b = 3: 6 * oc = N + 12, so c * (N + 12) = 6 * N
      have h6oc : 6 * oc = N + 12 := by omega
      have hc_eq : c * (N + 12) = 6 * N := by
        calc c * (N + 12) = c * (6 * oc) := by rw [h6oc]
          _ = 6 * (oc * c) := by ring
          _ = 6 * N := by rw [hpc]
      have hc_lt6 : c < 6 := by nlinarith
      have hc_cases : c = 3 ∨ c = 4 ∨ c = 5 := by omega
      rcases hc_cases with rfl | rfl | rfl
      · omega
      · omega
      · -- c = 5 gives N = 60, contradicting 24 ∣ N
        have hN60 : N = 60 := by omega
        rw [hN60] at h24
        omega
  -- Sort (n 0, n 1, n 2) into a ≤ b ≤ c
  by_cases h01 : n 0 ≤ n 1
  · by_cases h12 : n 1 ≤ n 2
    · exact hsolve (n 0) (n 1) (n 2) (o 0) (o 1) (o 2) (hn 0) h01 h12 (ho 0) (ho 1) (ho 2)
        (hprod 0) (hprod 1) (hprod 2) hsum3
    · by_cases h02 : n 0 ≤ n 2
      · exact hsolve (n 0) (n 2) (n 1) (o 0) (o 2) (o 1) (hn 0) h02 (by omega) (ho 0) (ho 2) (ho 1)
          (hprod 0) (hprod 2) (hprod 1) (by omega)
      · exact hsolve (n 2) (n 0) (n 1) (o 2) (o 0) (o 1) (hn 2) (by omega) h01 (ho 2) (ho 0) (ho 1)
          (hprod 2) (hprod 0) (hprod 1) (by omega)
  · by_cases h02 : n 0 ≤ n 2
    · exact hsolve (n 1) (n 0) (n 2) (o 1) (o 0) (o 2) (hn 1) (by omega) h02 (ho 1) (ho 0) (ho 2)
        (hprod 1) (hprod 0) (hprod 2) (by omega)
    · by_cases h12 : n 1 ≤ n 2
      · exact hsolve (n 1) (n 2) (n 0) (o 1) (o 2) (o 0) (hn 1) h12 (by omega) (ho 1) (ho 2) (ho 0)
          (hprod 1) (hprod 2) (hprod 0) (by omega)
      · exact hsolve (n 2) (n 1) (n 0) (o 2) (o 1) (o 0) (hn 2) (by omega) (by omega) (ho 2) (ho 1) (ho 0)
          (hprod 2) (hprod 1) (hprod 0) (by omega)

/-! #### Generic orbit-stabilizer fiber sum helper -/

private lemma burnside_orbit_sum {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    open Classical in
    (Finset.univ.filter fun p : G × X => p.1 ≠ 1 ∧ p.1 • p.2 = p.2).card =
      ∑ q : MulAction.orbitRel.Quotient G X,
        (Fintype.card G - Fintype.card (MulAction.orbit G (Quotient.out q))) := by
  classical
  have hfib_p : (Finset.univ.filter fun p : G × X => p.1 ≠ 1 ∧ p.1 • p.2 = p.2).card =
      ∑ x : X, (Finset.univ.filter fun g : G => g ≠ 1 ∧ g • x = x).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type_right]
  rw [hfib_p]
  have hstab_x : ∀ x : X, (Finset.univ.filter fun g : G => g ≠ 1 ∧ g • x = x).card =
      Fintype.card (MulAction.stabilizer G x) - 1 := by
    intro x
    have hset : (Finset.univ.filter fun g : G => g ≠ 1 ∧ g • x = x) =
        (Finset.univ.filter fun g : G => g • x = x).erase 1 := by
      ext g; simp
    rw [hset, Finset.card_erase_of_mem (by simp), ← Fintype.card_subtype]
    rfl
  simp_rw [hstab_x]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel G X))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  let rep : X := Quotient.out q
  have hrep : Quotient.mk (MulAction.orbitRel G X) rep = q := Quotient.out_eq q
  have hsame : ∀ x ∈ Finset.univ.filter (fun x : X => Quotient.mk (MulAction.orbitRel G X) x = q),
      Fintype.card (MulAction.stabilizer G x) - 1 = Fintype.card (MulAction.stabilizer G rep) - 1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨g, hg⟩ := Quotient.exact (hx.trans hrep.symm)
    dsimp only at hg
    have hcard_eq : Fintype.card (MulAction.stabilizer G x) = Fintype.card (MulAction.stabilizer G rep) := by
      refine Fintype.card_of_bijective (f := fun s : MulAction.stabilizer G x =>
          (⟨g⁻¹ * s.1 * g, by
            change (g⁻¹ * s.1 * g) • rep = rep
            rw [mul_smul, mul_smul, hg, s.2, ← hg, inv_smul_smul]⟩ : MulAction.stabilizer G rep)) ⟨?_, ?_⟩
      · intro a b hab
        have hval : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congr_arg Subtype.val hab
        have := congr_arg (fun z => g * z * g⁻¹) hval
        simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at this
        exact Subtype.ext this
      · rintro ⟨y, hy⟩
        refine ⟨⟨g * y * g⁻¹, by
            change (g * y * g⁻¹) • x = x
            rw [mul_smul, mul_smul, ← hg, inv_smul_smul, hy]⟩, ?_⟩
        apply Subtype.ext
        simp [mul_assoc]
    rw [hcard_eq]
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul]
  have hfib_card : (Finset.univ.filter fun x : X =>
      Quotient.mk (MulAction.orbitRel G X) x = q).card =
      Fintype.card (MulAction.orbit G rep) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x :
        {y : X // y ∈ Finset.univ.filter fun y : X => Quotient.mk (MulAction.orbitRel G X) y = q} =>
        (⟨x.1, by
          have hx := x.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Quotient.exact (hx.trans hrep.symm)⟩ : MulAction.orbit G rep)) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (congr_arg (fun z : MulAction.orbit G rep => z.1) hab)
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Quotient.sound hx).trans hrep
  rw [hfib_card, Nat.mul_sub_left_distrib, mul_one,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group G rep]

private lemma burnside_SO3_card {H : Type*} [Group H] [Fintype H]
    (act : H →* Matrix.orthogonalGroup (Fin 3) ℝ) (hinj : Function.Injective act)
    (hdet : ∀ h : H, (act h).1.det = 1)
    (h24 : 24 ∣ Fintype.card H)
    (hc1 : ∃ h : H, (act h).1 = cyc1Mat)
    (hc2 : ∃ h : H, (act h).1 = cyc2Mat) :
    Fintype.card H = 24 := by
  classical
  let Pset : Set (Fin 3 → ℝ) :=
    {v | normSq3 v = 1 ∧ ∃ h : H, h ≠ 1 ∧ (act h).1.mulVec v = v}
  have hpole_ex : ∀ h : H, ∃ v : Fin 3 → ℝ, normSq3 v = 1 ∧ (act h).1.mulVec v = v :=
    fun h => exists_fixed_unit_of_SO3 (act h).2 (hdet h)
  let chosenPole : H → (Fin 3 → ℝ) := fun h => Classical.choose (hpole_ex h)
  have hchosen_norm : ∀ h : H, normSq3 (chosenPole h) = 1 :=
    fun h => (Classical.choose_spec (hpole_ex h)).1
  have hchosen_fix : ∀ h : H, (act h).1.mulVec (chosenPole h) = chosenPole h :=
    fun h => (Classical.choose_spec (hpole_ex h)).2
  have hPset_sub : Pset ⊆ (Finset.univ.image (fun p : H × Bool =>
      if p.2 then chosenPole p.1 else -chosenPole p.1) : Set (Fin 3 → ℝ)) := by
    rintro v ⟨hv_norm, h, hh_ne, hh_fix⟩
    have hAne : (act h).1 ≠ 1 := fun heq => hh_ne (hinj (Subtype.ext (by simpa using heq)))
    rcases fixed_unit_unique_up_to_sign (act h).2 (hdet h) hAne (hchosen_norm h) hv_norm
        (hchosen_fix h) hh_fix with rfl | rfl
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨(h, true), rfl⟩
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨(h, false), rfl⟩
  have hPfin : Pset.Finite := (Finset.finite_toSet _).subset hPset_sub
  let P := {v : Fin 3 → ℝ // v ∈ Pset}
  let _instFP : Fintype P := hPfin.fintype
  let _instAct : MulAction H P :=
    { smul := fun g p => ⟨(act g).1.mulVec p.1, by
        refine ⟨by rw [orth3_normSq3 (act g).2, p.2.1], ?_⟩
        obtain ⟨h, hh_ne, hh_fix⟩ := p.2.2
        refine ⟨g * h * g⁻¹, ?_, ?_⟩
        · intro heq
          apply hh_ne
          have := congr_arg (fun x => g⁻¹ * x * g) heq
          simpa [mul_assoc] using this
        · rw [map_mul, map_mul]
          change ((act g).1 * (act h).1 * (act g⁻¹).1).mulVec ((act g).1.mulVec p.1) =
            (act g).1.mulVec p.1
          have hginv : (act g⁻¹).1 * (act g).1 = 1 := by
            have := congr_arg Subtype.val (show act g⁻¹ * act g = 1 by rw [← map_mul, inv_mul_cancel, map_one])
            simpa using this
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hginv, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, hh_fix]⟩
      one_smul := fun p => Subtype.ext (by
        change (act 1).1.mulVec p.1 = p.1
        rw [map_one]
        exact Matrix.one_mulVec p.1)
      mul_smul := fun g1 g2 p => Subtype.ext (by
        change (act (g1 * g2)).1.mulVec p.1 = (act g1).1.mulVec ((act g2).1.mulVec p.1)
        rw [map_mul]
        exact (Matrix.mulVec_mulVec p.1 (act g1).1 (act g2).1).symm) }
  let S : Finset (H × P) := Finset.univ.filter fun x => x.1 ≠ 1 ∧ x.1 • x.2 = x.2
  have hS_left : S.card = 2 * (Fintype.card H - 1) := by
    have hfib : S.card = ∑ h : H, (Finset.univ.filter fun p : P => h ≠ 1 ∧ h • p = p).card := by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type]
    rw [hfib]
    have hterm : ∀ h : H, (Finset.univ.filter fun p : P => h ≠ 1 ∧ h • p = p).card =
        if h = 1 then 0 else 2 := by
      intro h
      by_cases hh1 : h = 1
      · simp [hh1]
      · simp only [hh1, ↓reduceIte]
        let p1 : P := ⟨chosenPole h, hchosen_norm h, h, hh1, hchosen_fix h⟩
        let p2 : P := ⟨-chosenPole h, by
            simp only [normSq3, Pi.neg_apply, neg_sq]; exact hchosen_norm h,
            h, hh1, by rw [Matrix.mulVec_neg, hchosen_fix h]⟩
        have hp_ne : p1 ≠ p2 := by
          intro heq
          have hv : chosenPole h = -chosenPole h := congr_arg Subtype.val heq
          have h0 : ∀ i, chosenPole h i = 0 := fun i => by
            have := congr_fun hv i; simp at this; linarith
          have hn := hchosen_norm h
          simp [normSq3, h0 0, h0 1, h0 2] at hn
        have hset : (Finset.univ.filter fun p : P => h ≠ 1 ∧ h • p = p) = {p1, p2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hfix⟩
            have hAne : (act h).1 ≠ 1 := fun heq => hh1 (hinj (Subtype.ext (by simpa using heq)))
            rcases fixed_unit_unique_up_to_sign (act h).2 (hdet h) hAne (hchosen_norm h) p.2.1
                (hchosen_fix h) (congr_arg Subtype.val hfix) with heq | heq
            · left; exact Subtype.ext heq
            · right; exact Subtype.ext heq
          · rintro (rfl | rfl)
            · exact ⟨hh1, Subtype.ext (hchosen_fix h)⟩
            · exact ⟨hh1, Subtype.ext (by
                change (act h).1.mulVec (-chosenPole h) = -chosenPole h
                rw [Matrix.mulVec_neg, hchosen_fix h])⟩
        rw [hset, Finset.card_pair hp_ne]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hcard_ne : (Finset.univ.filter fun h : H => ¬ h = 1).card = Fintype.card H - 1 := by
      have hcompl : (Finset.univ.filter fun h : H => ¬ h = 1) = Finset.univ.erase (1 : H) := by
        ext h; simp
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hcard_ne]; ring
  let Ω := MulAction.orbitRel.Quotient H P
  let rep : Ω → P := fun q => Quotient.out q
  let orbCard : Ω → ℕ := fun q => Fintype.card (MulAction.orbit H (rep q))
  let stabCard : Ω → ℕ := fun q => Fintype.card (MulAction.stabilizer H (rep q))
  have horb_prod : ∀ q : Ω, orbCard q * stabCard q = Fintype.card H :=
    fun q => MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (rep q)
  have hS_right : S.card = ∑ q : Ω, (Fintype.card H - orbCard q) := by
    simpa [S, Ω, orbCard, rep] using (burnside_orbit_sum (G := H) (X := P))
  have hstab_ge2 : ∀ q : Ω, 2 ≤ stabCard q := by
    intro q
    obtain ⟨h, hh_ne, hh_fix⟩ := (rep q).2.2
    have h1 : (1 : H) ∈ MulAction.stabilizer H (rep q) := one_mem _
    have h2 : h ∈ MulAction.stabilizer H (rep q) := Subtype.ext hh_fix
    have hpair : ({⟨1, h1⟩, ⟨h, h2⟩} : Finset (MulAction.stabilizer H (rep q))).card = 2 :=
      Finset.card_pair (fun heq => hh_ne (congr_arg Subtype.val heq).symm)
    rw [← hpair]
    exact Finset.card_le_univ _
  have horb_ge3 : ∀ q : Ω, 3 ≤ orbCard q := by
    intro q
    by_contra hlt
    have hle2 : orbCard q ≤ 2 := by omega
    have hsq_fix : ∀ g : H, (g * g) • rep q = rep q := by
      intro g
      let p0 := rep q
      by_cases h1 : g • p0 = p0
      · rw [mul_smul, h1, h1]
      · let x0 : MulAction.orbit H p0 := ⟨p0, MulAction.mem_orbit_self p0⟩
        let x1 : MulAction.orbit H p0 := ⟨g • p0, MulAction.mem_orbit p0 g⟩
        let x2 : MulAction.orbit H p0 := ⟨g • (g • p0), by
          rw [← mul_smul]; exact MulAction.mem_orbit p0 (g * g)⟩
        have hx01 : x0 ≠ x1 := fun h => h1 (congr_arg Subtype.val h).symm
        have hx12 : x1 ≠ x2 := fun h => by
          have hv : g • p0 = g • (g • p0) := congr_arg Subtype.val h
          exact h1 ((MulAction.injective g) hv).symm
        have hx02 : x2 = x0 := by
          by_contra hne
          have h3 : ({x0, x1, x2} : Finset (MulAction.orbit H p0)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hx12]
            simp [hx01, Ne.symm hne]
          have hle : ({x0, x1, x2} : Finset (MulAction.orbit H p0)).card ≤ orbCard q :=
            Finset.card_le_univ _
          omega
        rw [mul_smul]
        exact congr_arg Subtype.val hx02
    obtain ⟨c1, hc1_eq⟩ := hc1
    obtain ⟨c2, hc2_eq⟩ := hc2
    let v := (rep q).1
    have hc1v : (cyc1Mat * cyc1Mat).mulVec v = v := by
      have h := congr_arg Subtype.val (hsq_fix c1)
      change (act (c1 * c1)).1.mulVec v = v at h
      rwa [map_mul, Submonoid.coe_mul, hc1_eq] at h
    have hc2v : (cyc2Mat * cyc2Mat).mulVec v = v := by
      have h := congr_arg Subtype.val (hsq_fix c2)
      change (act (c2 * c2)).1.mulVec v = v at h
      rwa [map_mul, Submonoid.coe_mul, hc2_eq] at h
    have hc1_0 := congr_fun hc1v 0
    have hc1_1 := congr_fun hc1v 1
    have hc2_0 := congr_fun hc2v 0
    simp [cyc1Mat, cyc2Mat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hc1_0 hc1_1 hc2_0
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    have hnorm := (rep q).2.1
    simp [normSq3, v, hv0, hv1, hv2] at hnorm
  let eΩ : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  refine burnside_SO3_arith h24 Fintype.card_pos
    (fun i => orbCard (eΩ i)) (fun i => stabCard (eΩ i))
    (fun i => horb_prod (eΩ i)) (fun i => hstab_ge2 (eΩ i)) (fun i => horb_ge3 (eΩ i)) ?_
  rw [← hS_left, hS_right]
  exact (Equiv.sum_comp eΩ (fun q => Fintype.card H - orbCard q)).symm

/-! #### Main Part 3 theorem -/

private lemma finite_three_eq_signedPerms
    {K : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ)}
    (hB : signedPerms 3 ⊆ (K : Set (Matrix.orthogonalGroup (Fin 3) ℝ)))
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin 3) ℝ)).Finite) :
    (K : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) = signedPerms 3 := by
  classical
  letI : Fintype K := hfin.fintype
  -- Subgroup H = K ∩ SO(3) inside K
  let H : Subgroup K :=
    { carrier := {g : K | g.1.1.det = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change (a.1.1 * b.1.1).det = 1
        rw [Matrix.det_mul, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        change (a.1⁻¹).1.det = 1
        rw [orthogonalGroup_inv_val', Matrix.det_transpose]
        exact ha }
  letI : Fintype H := Subtype.fintype _
  -- Helper: d0 = diagNeg0 ∈ K with det = -1
  let d0 : K := ⟨⟨diagNeg0, diagNeg0_spec.1⟩, hB diagNeg0_spec.2.2⟩
  have hd0_det : d0.1.1.det = -1 := diagNeg0_spec.2.1
  -- Show |K| = 2 * |H| using left multiplication by d0
  have hcardK : Fintype.card K = 2 * Fintype.card H := by
    let Hpos : Finset K := Finset.univ.filter fun g : K => g.1.1.det = 1
    let Hneg : Finset K := Finset.univ.filter fun g : K => g.1.1.det = -1
    have hunion : Hpos ∪ Hneg = Finset.univ := by
      ext g
      simp only [Hpos, Hneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact orthogonalGroup_det_eq_one_or_neg_one g.1
    have hdisj : Disjoint Hpos Hneg := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Hpos, Hneg, Finset.mem_filter] at h1 h2
      linarith
    have hbij : Hneg = Hpos.image (fun g => d0 * g) := by
      ext g
      simp only [Hneg, Hpos, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hg
        refine ⟨d0⁻¹ * g, ?_, by simp⟩
        change (d0⁻¹.1.1 * g.1.1).det = 1
        rw [Matrix.det_mul]
        have hd0inv : (d0⁻¹).1.1.det = -1 := by
          change (d0.1⁻¹).1.det = -1
          rw [orthogonalGroup_inv_val', Matrix.det_transpose]
          exact hd0_det
        rw [hd0inv, hg]; ring
      · rintro ⟨x, hx, rfl⟩
        change (d0.1.1 * x.1.1).det = -1
        rw [Matrix.det_mul, hd0_det, hx]; ring
    have hcard_neg : Hneg.card = Hpos.card := by
      rw [hbij, Finset.card_image_of_injective _ (mul_right_injective d0)]
    have hcard_H : Fintype.card H = Hpos.card := by
      rw [Fintype.card_subtype]; rfl
    have htot : (Finset.univ : Finset K).card = Hpos.card + Hneg.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_univ] at htot
    omega
  -- Show 24 ∣ |H| by exhibiting B3+ = B3 ∩ SO(3) as a subgroup of H with card 24
  obtain ⟨hBfin, hBcard⟩ := card_signedPerms3
  let B3sub : Subgroup K :=
    { carrier := {g : K | g.1 ∈ signedPerms 3}
      one_mem' := by
        intro i j
        simp only [Subgroup.coe_one, Submonoid.coe_one, Matrix.one_apply]
        split_ifs <;> simp
      mul_mem' := fun {a b} ha hb => by
        intro i j
        have hrow := signedPerms3_col_unique hb j
        obtain ⟨k, hkpm, hkzero⟩ := hrow
        have hentry : (a.1.1 * b.1.1) i j = a.1.1 i k * b.1.1 k j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · intro l _ hlk; simp [hkzero l hlk]
          · intro h; exact absurd (Finset.mem_univ _) h
        change (a.1.1 * b.1.1) i j = 0 ∨ (a.1.1 * b.1.1) i j = 1 ∨ (a.1.1 * b.1.1) i j = -1
        rw [hentry]
        rcases ha i k with h1 | h1 | h1 <;> rcases hkpm with h2 | h2 <;> simp [h1, h2]
      inv_mem' := fun {a} ha => by
        intro i j
        change (a.1⁻¹).1 i j = 0 ∨ (a.1⁻¹).1 i j = 1 ∨ (a.1⁻¹).1 i j = -1
        rw [orthogonalGroup_inv_val', Matrix.transpose_apply]
        exact ha j i }
  let B3plus : Subgroup H :=
    { carrier := {h : H | h.1.1 ∈ signedPerms 3}
      one_mem' := B3sub.one_mem
      mul_mem' := fun {a b} ha hb => B3sub.mul_mem ha hb
      inv_mem' := fun {a} ha => B3sub.inv_mem ha }
  letI : Fintype B3sub := Subtype.fintype _
  letI : Fintype B3plus := Subtype.fintype _
  have hcardB3sub : Fintype.card B3sub = 48 := by
    have hbij : Fintype.card B3sub = hBfin.toFinset.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun x : B3sub =>
          (⟨x.1.1, hBfin.mem_toFinset.mpr x.2⟩ : hBfin.toFinset)) ⟨?_, ?_⟩
      · intro x y h
        exact Subtype.ext (Subtype.ext (congr_arg (fun z : hBfin.toFinset => z.1) h))
      · rintro ⟨g, hg⟩
        have hgB : g ∈ signedPerms 3 := hBfin.mem_toFinset.mp hg
        exact ⟨⟨⟨g, hB hgB⟩, hgB⟩, rfl⟩
    rw [hbij, hBcard]
  have hcardB3plus : Fintype.card B3plus = 24 := by
    let Bpos : Finset B3sub := Finset.univ.filter fun g : B3sub => g.1.1.1.det = 1
    let Bneg : Finset B3sub := Finset.univ.filter fun g : B3sub => g.1.1.1.det = -1
    have hunion : Bpos ∪ Bneg = Finset.univ := by
      ext g
      simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact orthogonalGroup_det_eq_one_or_neg_one g.1.1
    have hdisj : Disjoint Bpos Bneg := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Bpos, Bneg, Finset.mem_filter] at h1 h2
      linarith
    let d0B : B3sub := ⟨d0, diagNeg0_spec.2.2⟩
    have hbij : Bneg = Bpos.image (fun g => d0B * g) := by
      ext g
      simp only [Bneg, Bpos, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hg
        refine ⟨d0B⁻¹ * g, ?_, by simp⟩
        change (d0⁻¹.1.1 * g.1.1.1).det = 1
        rw [Matrix.det_mul]
        have hd0inv : (d0⁻¹).1.1.det = -1 := by
          change (d0.1⁻¹).1.det = -1
          rw [orthogonalGroup_inv_val', Matrix.det_transpose]
          exact hd0_det
        rw [hd0inv, hg]; ring
      · rintro ⟨x, hx, rfl⟩
        change (d0.1.1 * x.1.1.1).det = -1
        rw [Matrix.det_mul, hd0_det, hx]; ring
    have hcard_neg : Bneg.card = Bpos.card := by
      rw [hbij, Finset.card_image_of_injective _ (mul_right_injective d0B)]
    have hcard_Bp : Fintype.card B3plus = Bpos.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective
        (f := fun x : B3plus => (⟨⟨x.1.1, x.2⟩, by
          simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and]
          exact x.1.2⟩ : Bpos)) ⟨?_, ?_⟩
      · intro x y h
        exact Subtype.ext (Subtype.ext (congr_arg (fun z : Bpos => z.1.1) h))
      · rintro ⟨⟨g, hgB⟩, hgpos⟩
        simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and] at hgpos
        exact ⟨⟨⟨g, hgpos⟩, hgB⟩, rfl⟩
    have htot : (Finset.univ : Finset B3sub).card = Bpos.card + Bneg.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_univ, hcardB3sub] at htot
    omega
  have h24dvd : 24 ∣ Fintype.card H := by
    rw [← hcardB3plus]
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card B3plus
  have hH24 : Fintype.card H = 24 := by
    let act : H →* Matrix.orthogonalGroup (Fin 3) ℝ :=
      { toFun := fun h => h.1.1
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine burnside_SO3_card act
      (fun a b h => Subtype.ext (Subtype.ext h))
      (fun h => h.2)
      h24dvd
      ⟨⟨⟨⟨cyc1Mat, cyc1Mat_spec.1⟩, hB cyc1Mat_spec.2.2⟩, cyc1Mat_spec.2.1⟩, rfl⟩
      ⟨⟨⟨⟨cyc2Mat, cyc2Mat_spec.1⟩, hB cyc2Mat_spec.2.2⟩, cyc2Mat_spec.2.1⟩, rfl⟩
  -- Hence |K| = 48 = |signedPerms 3|, so K = signedPerms 3
  have hK48 : Fintype.card K = 48 := by omega
  have hsub_fin : hBfin.toFinset ⊆ hfin.toFinset := by
    intro g hg
    exact hfin.mem_toFinset.mpr (hB (hBfin.mem_toFinset.mp hg))
  have hcard_eq : hBfin.toFinset.card = hfin.toFinset.card := by
    rw [hBcard]
    have : hfin.toFinset.card = Fintype.card K := by
      rw [← Fintype.card_coe]
      exact Fintype.card_of_bijective (f := fun x : hfin.toFinset =>
          (⟨x.1, hfin.mem_toFinset.mp x.2⟩ : K))
        ⟨fun a b h => Subtype.ext (congr_arg (fun z : K => z.1) h),
         fun y => ⟨⟨y.1, hfin.mem_toFinset.mpr y.2⟩, rfl⟩⟩
    omega
  have heq_fs := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
  ext g
  rw [← hfin.mem_toFinset, ← hBfin.mem_toFinset, heq_fs]


/-! ### Part 4: Finite `K ≤ O(n)` (`n ≥ 5`) containing `signedPerms n` equals `signedPerms n` -/

private def eVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

private lemma eVec_apply_self {n : ℕ} (i : Fin n) : eVec i i = 1 := by simp [eVec]

private lemma eVec_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : eVec i j = 0 := by simp [eVec, h]

private lemma dotProduct_eVec_left {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    dotProduct (eVec i) v = v i := by
  simp only [dotProduct, eVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dotProduct_eVec_right {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    dotProduct v (eVec i) = v i := by
  rw [dotProduct_comm, dotProduct_eVec_left]

private lemma orth_dotProduct {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (u w : Fin n → ℝ) :
    dotProduct (g.1.mulVec u) (g.1.mulVec w) = dotProduct u w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2, Matrix.vecMul_one]

private lemma orth_inv_val_p4 {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (g⁻¹).1 = g.1ᵀ := by
  have h1 : g.1 * (g⁻¹).1 = 1 := by
    have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
  have h2 : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2
  calc (g⁻¹).1 = 1 * (g⁻¹).1 := by simp
    _ = (g.1ᵀ * g.1) * (g⁻¹).1 := by rw [h2]
    _ = g.1ᵀ * (g.1 * (g⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = g.1ᵀ := by rw [h1, Matrix.mul_one]

private def diagVecO {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal ε, by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    rcases hε i with h | h <;> simp [h]⟩

private lemma diagVecO_mem_signedPerms {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    diagVecO ε hε ∈ signedPerms n := by
  intro i j
  simp only [diagVecO, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rcases hε i with h | h <;> simp [h]
  · simp [hij]

private lemma diagVecO_mulVec {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (v : Fin n → ℝ) (i : Fin n) :
    (diagVecO ε hε).1.mulVec v i = ε i * v i := by
  simp [diagVecO, Matrix.mulVec_diagonal]

private def diagSignP4 (n : ℕ) (k : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  diagVecO (fun i => if i = k then (-1 : ℝ) else 1) (fun i => by by_cases h : i = k <;> simp [h])

private lemma diagSignP4_mem_signedPerms (n : ℕ) (k : Fin n) :
    diagSignP4 n k ∈ signedPerms n := diagVecO_mem_signedPerms _ _

private def permOP4 (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of fun i j => if σ j = i then (1 : ℝ) else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp [Equiv.Perm.inv_def]
    · intro k _ hk
      have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma permOP4_mem_signedPerms (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permOP4 n σ ∈ signedPerms n := by
  intro i j
  simp only [permOP4, Matrix.of_apply]
  split_ifs <;> simp

private lemma permOP4_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    (permOP4 n σ).1.mulVec v i = v (σ⁻¹ i) := by
  simp only [Matrix.mulVec, dotProduct, permOP4, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro k _ hk
    have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every vector on `Fin n` can be permuted into non-increasing order. -/
private lemma exists_perm_antitone {n : ℕ} (u : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → u (σ⁻¹ j) ≤ u (σ⁻¹ i) := by
  let score : Equiv.Perm (Fin n) → ℝ := fun τ =>
    ∑ i : Fin n, ((n - i.val : ℕ) : ℝ) * u (τ⁻¹ i)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσmax⟩ := Finset.exists_max_image Finset.univ score hne
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · let σ' : Equiv.Perm (Fin n) := Equiv.swap i j * σ
    have hle := hσmax σ' (Finset.mem_univ _)
    have hinv : ∀ k : Fin n, σ'⁻¹ k = σ⁻¹ (Equiv.swap i j k) := fun k => by
      simp [σ', Equiv.Perm.mul_def]
    have hdiff : score σ' - score σ =
        (((n - i.val : ℕ) : ℝ) - ((n - j.val : ℕ) : ℝ)) * (u (σ⁻¹ j) - u (σ⁻¹ i)) := by
      simp only [score, ← Finset.sum_sub_distrib, hinv]
      have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (ne_of_lt hlt)]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
    have hcoeff : 0 < (((n - i.val : ℕ) : ℝ) - ((n - j.val : ℕ) : ℝ)) := by
      have hi : i.val < n := i.isLt
      have hj : j.val < n := j.isLt
      have hij' : i.val < j.val := hlt
      have hnat : n - j.val < n - i.val := by omega
      have hcast : ((n - j.val : ℕ) : ℝ) < ((n - i.val : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hprod_le : (((n - i.val : ℕ) : ℝ) - ((n - j.val : ℕ) : ℝ)) * (u (σ⁻¹ j) - u (σ⁻¹ i)) ≤ 0 := by
      linarith
    nlinarith

/-- Reflection across `v` via `g * diagSign 0 * g⁻¹` when `g *ᵥ e_0 = v`. -/
private lemma reflection_mulVec {n : ℕ} (hn : 0 < n) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin n → ℝ) :
    let v := g.1.mulVec (eVec ⟨0, hn⟩)
    (g * diagSignP4 n ⟨0, hn⟩ * g⁻¹).1.mulVec x =
      fun i => x i - 2 * dotProduct v x * v i := by
  intro v
  have h1 : (g * diagSignP4 n ⟨0, hn⟩ * g⁻¹).1.mulVec x =
      g.1.mulVec ((diagSignP4 n ⟨0, hn⟩).1.mulVec ((g⁻¹).1.mulVec x)) := by
    change (g.1 * (diagSignP4 n ⟨0, hn⟩).1 * (g⁻¹).1).mulVec x = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1]
  let y := (g⁻¹).1.mulVec x
  have hy0 : y ⟨0, hn⟩ = dotProduct v x := by
    have hgy : g.1.mulVec y = x := by
      simp only [y, Matrix.mulVec_mulVec]
      have hmul : g.1 * (g⁻¹).1 = 1 := by
        have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
      rw [hmul, Matrix.one_mulVec]
    calc y ⟨0, hn⟩ = dotProduct (eVec ⟨0, hn⟩) y := (dotProduct_eVec_left _ _).symm
      _ = dotProduct (g.1.mulVec (eVec ⟨0, hn⟩)) (g.1.mulVec y) := (orth_dotProduct g _ _).symm
      _ = dotProduct v x := by rw [hgy]
  have hDy : (diagSignP4 n ⟨0, hn⟩).1.mulVec y = y - (2 * y ⟨0, hn⟩) • eVec ⟨0, hn⟩ := by
    ext i
    simp only [diagSignP4, diagVecO_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eVec]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp; ring
    · simp [hi]
  rw [hDy, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hgy : g.1.mulVec y = x := by
    simp only [y, Matrix.mulVec_mulVec]
    have hmul : g.1 * (g⁻¹).1 = 1 := by
      have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
    rw [hmul, Matrix.one_mulVec]
  rw [hgy, hy0]
  ext i
  simp [v]

/-- Upper-left `3 × 3` projection of elements of `O(n)` fixing `e_i` for `i ≥ 3`. -/
private lemma block_orth_of_fix {n : ℕ} (hn : 3 ≤ n) {h : Matrix.orthogonalGroup (Fin n) ℝ}
    (hfix : ∀ i : Fin n, 3 ≤ i.val → h.1.mulVec (eVec i) = eVec i) :
    (Matrix.of fun (a b : Fin 3) => h.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) ∈
      Matrix.orthogonalGroup (Fin 3) ℝ ∧
    (∀ (a : Fin 3) (j : Fin n), 3 ≤ j.val → h.1 ⟨a.val, by omega⟩ j = 0) ∧
    (∀ (i : Fin n) (b : Fin 3), 3 ≤ i.val → h.1 i ⟨b.val, by omega⟩ = 0) := by
  have hcol : ∀ (i j : Fin n), 3 ≤ j.val → h.1 i j = if i = j then 1 else 0 := by
    intro i j hj
    have h1 := congr_fun (hfix j hj) i
    have h2 : h.1.mulVec (eVec j) i = h.1 i j := by
      simp only [Matrix.mulVec]
      exact dotProduct_eVec_right (fun k => h.1 i k) j
    rw [h2] at h1
    simpa [eVec] using h1
  have htop_right : ∀ (a : Fin 3) (j : Fin n), 3 ≤ j.val → h.1 ⟨a.val, by omega⟩ j = 0 := by
    intro a j hj
    rw [hcol _ j hj]
    have hne : (⟨a.val, by omega⟩ : Fin n) ≠ j := fun heq => by
      have hval : a.val = j.val := congr_arg Fin.val heq
      omega
    simp [hne]
  have hbot_left : ∀ (i : Fin n) (b : Fin 3), 3 ≤ i.val → h.1 i ⟨b.val, by omega⟩ = 0 := by
    intro i b hi
    -- Since h fixes e_i, hᵀ fixes e_i too: hᵀ *ᵥ e_i = e_i, so h i j = δ i j
    have hfix_t : (h⁻¹).1.mulVec (eVec i) = eVec i := by
      have := congr_arg (fun w => (h⁻¹).1.mulVec w) (hfix i hi)
      rw [Matrix.mulVec_mulVec] at this
      have hmul : (h⁻¹).1 * h.1 = 1 := by
        have := congr_arg Subtype.val (inv_mul_cancel h); simpa using this
      rw [hmul, Matrix.one_mulVec] at this
      exact this.symm
    have h1 := congr_fun hfix_t ⟨b.val, by omega⟩
    have h2 : (h⁻¹).1.mulVec (eVec i) ⟨b.val, by omega⟩ = h.1 i ⟨b.val, by omega⟩ := by
      rw [orth_inv_val_p4]
      simp only [Matrix.mulVec]
      rw [dotProduct_eVec_right]
      rfl
    rw [h2] at h1
    have hne : (⟨b.val, by omega⟩ : Fin n) ≠ i := fun heq => by
      have hval : b.val = i.val := congr_arg Fin.val heq
      omega
    simpa [eVec, hne] using h1
  refine ⟨?_, htop_right, hbot_left⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hO := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h.2)
    ⟨a.val, by omega⟩) ⟨b.val, by omega⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hO
  have hsum_eq : ∑ k : Fin n, h.1 ⟨a.val, by omega⟩ k * h.1 ⟨b.val, by omega⟩ k =
      ∑ x : Fin 3, h.1 ⟨a.val, by omega⟩ ⟨x.val, by omega⟩ *
        h.1 ⟨b.val, by omega⟩ ⟨x.val, by omega⟩ := by
    let emb : Fin 3 ↪ Fin n :=
      ⟨fun x => ⟨x.val, by omega⟩, fun x y hxy => Fin.ext (congr_arg (fun z : Fin n => z.val) hxy)⟩
    have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      rfl
    · intro k _ hk
      have hk3 : 3 ≤ k.val := by
        by_contra hlt
        apply hk
        rw [Finset.mem_map]
        exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [htop_right a k hk3, zero_mul]
  rw [← hsum_eq, hO]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ := fun heq =>
      hab (Fin.ext (congr_arg (fun z : Fin n => z.val) heq))
    simp [hab, hne]

/-! #### Helper subcases for `s = 2` in Part 4 -/

private lemma case_M_sq_gt_half
    (h_three : ∀ K3 : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ),
      signedPerms 3 ⊆ (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) →
      (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)).Finite →
      (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) = signedPerms 3)
    {n : ℕ} (hn5 : 5 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    {M : ℝ} (hM_pos : 0 < M) (hM_lt_one : M < 1) (hM2_gt : 1 / 2 < M ^ 2)
    {v : Fin n → ℝ} (hv_0 : v ⟨0, by omega⟩ = M)
    (hv_rest : ∀ i : Fin n, 2 ≤ i.val → v i = 0)
    {gv : Matrix.orthogonalGroup (Fin n) ℝ} (hgvK : gv ∈ K)
    (hgv_eq : gv.1.mulVec (eVec ⟨0, by omega⟩) = v) : False := by
  have hn0 : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  let e0 : Fin n := ⟨0, hn0⟩
  let proj3 : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun A => Matrix.of fun a b => A ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  let K3carrier : Set (Matrix.orthogonalGroup (Fin 3) ℝ) :=
    {A | ∃ h ∈ K, (∀ i : Fin n, 3 ≤ i.val → h.1.mulVec (eVec i) = eVec i) ∧ proj3 h.1 = A.1}
  let K3 : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) :=
    { carrier := K3carrier
      one_mem' := ⟨1, K.one_mem, fun i _ => Matrix.one_mulVec _, by
        ext a b
        simp only [proj3, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ :=
            fun heq => hab (Fin.ext (congr_arg (fun z : Fin n => z.val) heq))
          simp [hab, hne]⟩
      mul_mem' := by
        rintro A B ⟨h1, hh1K, hfix1, hproj1⟩ ⟨h2, hh2K, hfix2, hproj2⟩
        refine ⟨h1 * h2, K.mul_mem hh1K hh2K, fun i hi => ?_, ?_⟩
        · change (h1.1 * h2.1).mulVec (eVec i) = eVec i
          rw [← Matrix.mulVec_mulVec, hfix2 i hi, hfix1 i hi]
        · have hblk1 := block_orth_of_fix hn3 hfix1
          ext a b
          simp only [proj3, Matrix.of_apply, Submonoid.coe_mul, Matrix.mul_apply]
          rw [← hproj1, ← hproj2]
          simp only [proj3, Matrix.of_apply]
          let emb : Fin 3 ↪ Fin n :=
            ⟨fun x => ⟨x.val, by omega⟩, fun x y hxy => Fin.ext (congr_arg (fun z : Fin n => z.val) hxy)⟩
          have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_map]; rfl
          · intro k _ hk
            have hk3 : 3 ≤ k.val := by
              by_contra hlt; apply hk; rw [Finset.mem_map]
              exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [hblk1.2.1 a k hk3, zero_mul]
      inv_mem' := by
        rintro A ⟨h, hhK, hfix, hproj⟩
        refine ⟨h⁻¹, K.inv_mem hhK, fun i hi => ?_, ?_⟩
        · have := congr_arg (fun w => (h⁻¹).1.mulVec w) (hfix i hi)
          rw [Matrix.mulVec_mulVec] at this
          have hmul : (h⁻¹).1 * h.1 = 1 := by
            have := congr_arg Subtype.val (inv_mul_cancel h); simpa using this
          rw [hmul, Matrix.one_mulVec] at this
          exact this.symm
        · ext a b
          rw [orth_inv_val_p4, orth_inv_val_p4]
          have := congr_fun (congr_fun hproj b) a
          simpa [proj3] using this }
  have hK3_fin : (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)).Finite := by
    let img : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
      (fun h : Matrix.orthogonalGroup (Fin n) ℝ => proj3 h.1) '' (K : Set _)
    have himg_fin : img.Finite := hfin.image _
    have hsub : Subtype.val '' (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) ⊆ img := by
      rintro M ⟨A, ⟨h, hhK, _, hproj⟩, rfl⟩
      exact ⟨h, hhK, hproj⟩
    exact Set.Finite.of_finite_image (himg_fin.subset hsub) Subtype.val_injective.injOn
  have hB3_sub : signedPerms 3 ⊆ (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) := by
    intro A hA
    let extMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then A.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0
    have hext_O : extMat ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      by_cases hi : i.val < 3
      · by_cases hj : j.val < 3
        · let emb : Fin 3 ↪ Fin n :=
            ⟨fun x => ⟨x.val, by omega⟩, fun x y hxy => Fin.ext (congr_arg (fun z : Fin n => z.val) hxy)⟩
          have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_map]
            have hO3 := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp A.2)
              ⟨i.val, hi⟩) ⟨j.val, hj⟩
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hO3
            have hsum : ∑ x : Fin 3, extMat i (emb x) * extMat j (emb x) =
                ∑ x : Fin 3, A.1 ⟨i.val, hi⟩ x * A.1 ⟨j.val, hj⟩ x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hx : (emb x).val < 3 := x.isLt
              simp only [extMat, Matrix.of_apply, hi, hj, hx, ↓reduceDIte]
              rfl
            rw [hsum, hO3]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := fun heq =>
                hij (Fin.ext (congr_arg (fun z : Fin 3 => z.val) heq))
              simp [hij, hne]
          · intro k _ hk
            have hk3 : ¬ k.val < 3 := fun hlt => hk (Finset.mem_map.mpr
              ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [extMat, hi, hk3]
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.val < 3
          · have hjk : j ≠ k := fun h => hj (h ▸ hk)
            simp [extMat, hj, hjk]
          · simp [extMat, hi, hk]
      · by_cases hj : j.val < 3
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k.val < 3
          · have hik : i ≠ k := fun h => hi (h ▸ hk)
            simp [extMat, hi, hik]
          · simp [extMat, hj, hk]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [extMat, hi]
            · simp [extMat, hi, hj, hij, Ne.symm hij]
          · intro k _ hki
            simp [extMat, hi, Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ _) h
    let hExt : Matrix.orthogonalGroup (Fin n) ℝ := ⟨extMat, hext_O⟩
    have hhExt_B : hExt ∈ signedPerms n := by
      intro i j
      simp only [hExt, extMat, Matrix.of_apply]
      split_ifs with hi hj
      · exact hA ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · left; rfl
      · right; left; rfl
      · left; rfl
    refine ⟨hExt, hB hhExt_B, fun i hi => ?_, ?_⟩
    · ext j
      simp only [Matrix.mulVec, dotProduct_eVec_right, hExt, extMat, Matrix.of_apply, eVec]
      by_cases hj : j.val < 3
      · have hnot : ¬ i.val < 3 := by omega
        have hji : j ≠ i := fun h => hnot (h ▸ hj)
        simp [hj, hnot, hji]
      · simp [hj]
    · ext a b
      simp [proj3, hExt, extMat, a.isLt, b.isLt]
  have hK3_eq : (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) = signedPerms 3 :=
    h_three K3 hB3_sub hK3_fin
  let r : Matrix.orthogonalGroup (Fin n) ℝ := gv * diagSignP4 n e0 * gv⁻¹
  have hrK : r ∈ K :=
    K.mul_mem (K.mul_mem hgvK (hB (diagSignP4_mem_signedPerms n e0))) (K.inv_mem hgvK)
  have hr_fix : ∀ i : Fin n, 3 ≤ i.val → r.1.mulVec (eVec i) = eVec i := by
    intro i hi
    have href := reflection_mulVec hn0 gv (eVec i)
    dsimp only at href
    rw [hgv_eq, dotProduct_eVec_right, hv_rest i (by omega)] at href
    simpa [r, e0] using href
  have hr_proj_O : proj3 r.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (block_orth_of_fix hn3 hr_fix).1
  let r3 : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨proj3 r.1, hr_proj_O⟩
  have hr3_mem : r3 ∈ (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) := ⟨r, hrK, hr_fix, rfl⟩
  rw [hK3_eq] at hr3_mem
  have hr00 := hr3_mem 0 0
  have hr00_val : r3.1 0 0 = 1 - 2 * M ^ 2 := by
    have href := reflection_mulVec hn0 gv (eVec e0)
    dsimp only at href
    have h0 := congr_fun href e0
    rw [hgv_eq, dotProduct_eVec_right, eVec_apply_self, hv_0] at h0
    have hcol : r.1.mulVec (eVec e0) e0 = r.1 e0 e0 := by
      simp only [Matrix.mulVec]; exact dotProduct_eVec_right _ _
    change r.1.mulVec (eVec e0) e0 = 1 - 2 * M * M at h0
    rw [hcol] at h0
    change r.1 e0 e0 = 1 - 2 * M ^ 2
    linarith [sq M]
  rw [hr00_val] at hr00
  rcases hr00 with h | h | h <;> nlinarith

private lemma case_M_sq_half
    {n : ℕ} (hn5 : 5 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {Oset O' : Set (Fin n → ℝ)}
    (hOset_def : Oset = {u | ∃ g ∈ K, g.1.mulVec (eVec ⟨0, by omega⟩) = u})
    (hO'_def : O' = {u ∈ Oset | ∀ i : Fin n, u ≠ eVec i ∧ u ≠ -eVec i})
    (hOset_mul : ∀ {g : Matrix.orthogonalGroup (Fin n) ℝ} {u : Fin n → ℝ},
      g ∈ K → u ∈ Oset → g.1.mulVec u ∈ Oset)
    (hOset_unit : ∀ {u : Fin n → ℝ}, u ∈ Oset → dotProduct u u = 1)
    (heVec_mem : ∀ i : Fin n, eVec i ∈ Oset)
    (hO'_lt_one : ∀ {u : Fin n → ℝ}, u ∈ O' → ∀ i : Fin n, |u i| < 1)
    {M : ℝ} (hM_pos : 0 < M) (hM_lt_one : M < 1) (hM_sq : M ^ 2 = 1 / 2)
    (hM_le_all : ∀ {u : Fin n → ℝ}, u ∈ O' → ∀ i : Fin n, |u i| ≤ M)
    (tool1 : ∀ {u : Fin n → ℝ}, u ∈ Oset → ∀ k : Fin n, 0 < |u k| → |u k| < 1 →
      (1 - M) / 2 ≤ (u k) ^ 2)
    (tool2 : ∀ {u : Fin n → ℝ}, u ∈ Oset → ∀ i j : Fin n, 0 ≤ u j → u j < u i →
      1 - M ≤ (u i - u j) ^ 2)
    (normalize_vec : ∀ {u : Fin n → ℝ}, u ∈ Oset →
      ∃ u' ∈ Oset, (∀ i, 0 ≤ u' i) ∧ (∀ i j : Fin n, i ≤ j → u' j ≤ u' i) ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i, u' i = |u (σ⁻¹ i)|)
    {v : Fin n → ℝ} (hv_mem : v ∈ Oset) (hv_0 : v ⟨0, by omega⟩ = M)
    (hv_rest : ∀ i : Fin n, 2 ≤ i.val → v i = 0)
    {gv : Matrix.orthogonalGroup (Fin n) ℝ} (hgvK : gv ∈ K)
    (hgv_eq : gv.1.mulVec (eVec ⟨0, by omega⟩) = v) : False := by
  classical
  have hn0 : 0 < n := by omega
  let _instNZ : NeZero n := ⟨by omega⟩
  let e0 : Fin n := ⟨0, hn0⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  -- Step A: For any u ∈ O', all nonzero entries have equal absolute value
  have hO'_eq_nonzero : ∀ {u : Fin n → ℝ}, u ∈ O' →
      ∀ i j : Fin n, u i ≠ 0 → u j ≠ 0 → |u i| = |u j| := by
    intro u hu
    have hu_Oset : u ∈ Oset := by rw [hO'_def] at hu; exact hu.1
    obtain ⟨u', hu'_mem, hu'_nn, hu'_anti, σu, hu'_abs⟩ := normalize_vec hu_Oset
    have hu'_O' : u' ∈ O' := by
      rw [hO'_def]
      refine ⟨hu'_mem, fun i => ⟨?_, ?_⟩⟩ <;> intro heq
      · have h1 := congr_fun heq i
        rw [hu'_abs, eVec_apply_self] at h1
        exact (hO'_lt_one hu (σu⁻¹ i)).ne h1
      · have h1 := congr_fun heq i
        rw [hu'_abs, Pi.neg_apply, eVec_apply_self] at h1
        linarith [abs_nonneg (u (σu⁻¹ i))]
    have hall_eq : ∀ a : Fin n, 0 < u' a → u' a = u' e0 := by
      intro a hapos
      have hale : u' a ≤ u' e0 := hu'_anti e0 a (Fin.zero_le _)
      rcases eq_or_lt_of_le hale with heq | hlt
      · exact heq
      · exfalso
        have h0leM : u' e0 ≤ M := by
          have := hM_le_all hu'_O' e0
          rwa [abs_of_nonneg (hu'_nn e0)] at this
        have ha_t1 : (1 - M) / 2 ≤ (u' a) ^ 2 :=
          tool1 hu'_mem a (by rwa [abs_of_pos hapos]) (by rw [abs_of_pos hapos]; linarith)
        have hd_t2 : 1 - M ≤ (u' e0 - u' a) ^ 2 := tool2 hu'_mem e0 a (hu'_nn a) hlt
        let aVal := u' a
        let dVal := u' e0 - u' a
        have ha_pos : 0 < aVal := hapos
        have hd_pos : 0 < dVal := by simp [dVal]; linarith
        have had_sq : (M * (1 - M)) ^ 2 ≤ (aVal * dVal) ^ 2 := by
          have h1 : (M * (1 - M)) ^ 2 = ((1 - M) / 2) * (1 - M) := by
            calc (M * (1 - M)) ^ 2 = M ^ 2 * (1 - M) ^ 2 := by ring
              _ = (1 / 2) * (1 - M) ^ 2 := by rw [hM_sq]
              _ = ((1 - M) / 2) * (1 - M) := by ring
          rw [h1, mul_pow]
          exact mul_le_mul ha_t1 hd_t2 (by linarith) (sq_nonneg _)
        have had_ge : M * (1 - M) ≤ aVal * dVal := by
          nlinarith [mul_pos hM_pos (show 0 < 1 - M by linarith), mul_pos ha_pos hd_pos]
        have h0sq : (u' e0) ^ 2 = aVal ^ 2 + dVal ^ 2 + 2 * (aVal * dVal) := by
          simp only [aVal, dVal]; ring
        nlinarith [sq_nonneg M]
    intro i j hi hj
    have h1 : u' (σu i) = u' e0 := hall_eq (σu i) (by
      rw [hu'_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact abs_pos.mpr hi)
    have h2 : u' (σu j) = u' e0 := hall_eq (σu j) (by
      rw [hu'_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact abs_pos.mpr hj)
    rw [hu'_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1 h2
    linarith
  -- Step B: Every u ∈ O' has support size 2, hence every nonzero entry has (u i)^2 = 1/2
  have hO'_sq_half : ∀ {u : Fin n → ℝ}, u ∈ O' → ∀ i : Fin n, u i ≠ 0 → (u i) ^ 2 = 1 / 2 := by
    intro u hu
    have hu_Oset : u ∈ Oset := by rw [hO'_def] at hu; exact hu.1
    let Tu : Finset (Fin n) := Finset.univ.filter fun i => u i ≠ 0
    have hTu_ne : Tu.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∀ i, u i = 0 := fun i => by
        by_contra hi
        have : i ∈ Tu := by simp [Tu, hi]
        rw [h] at this; exact Finset.notMem_empty _ this
      have hunit := hOset_unit hu_Oset
      have : dotProduct u u = 0 := Finset.sum_eq_zero fun i _ => by simp [h0 i]
      linarith
    obtain ⟨i0, hi0_mem⟩ := hTu_ne
    have hi0_ne : u i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
    have hc_sq : ∀ i ∈ Tu, (u i) ^ 2 = (u i0) ^ 2 := fun i hi => by
      have := hO'_eq_nonzero hu i i0 (Finset.mem_filter.mp hi).2 hi0_ne
      rw [← sq_abs (u i), ← sq_abs (u i0), this]
    have hcard_mul : (Tu.card : ℝ) * (u i0) ^ 2 = 1 := by
      have hunit := hOset_unit hu_Oset
      have hsum : ∑ i ∈ Tu, (u i) ^ 2 = 1 := by
        rw [← hunit]; simp only [dotProduct]
        rw [Finset.sum_subset (Finset.subset_univ Tu)]
        · exact Finset.sum_congr rfl fun i _ => by ring
        · intro i _ hi
          simp only [Tu, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          simp [hi]
      rw [← hsum, Finset.sum_congr rfl hc_sq, Finset.sum_const, nsmul_eq_mul]
    have hTu_ge2 : 2 ≤ Tu.card := by
      by_contra hlt
      have h1 : Tu.card = 1 := by
        have := Finset.card_pos.mpr ⟨i0, hi0_mem⟩; omega
      rw [h1, Nat.cast_one, one_mul] at hcard_mul
      have hlt1 := hO'_lt_one hu i0
      nlinarith [sq_abs (u i0), abs_nonneg (u i0)]
    have hTu_eq2 : Tu.card = 2 := by
      by_contra hne2
      have hTu_ge3 : 3 ≤ Tu.card := by omega
      have hu_ex : ∃ g ∈ K, g.1.mulVec (eVec e0) = u := by
        rw [hOset_def] at hu_Oset; exact hu_Oset
      obtain ⟨gu, hguK, hgu_eq⟩ := hu_ex
      let w := (gu * diagSignP4 n e0 * gu⁻¹).1.mulVec (eVec i0)
      have hw_mem : w ∈ Oset :=
        hOset_mul (K.mul_mem (K.mul_mem hguK (hB (diagSignP4_mem_signedPerms n e0)))
          (K.inv_mem hguK)) (heVec_mem i0)
      have hw_formula : ∀ j : Fin n, w j = eVec i0 j - 2 * u i0 * u j := by
        intro j
        have href := reflection_mulVec hn0 gu (eVec i0)
        have h1 := congr_fun href j
        dsimp only [e0] at hgu_eq ⊢
        dsimp only [w, e0]
        rw [h1, hgu_eq, dotProduct_eVec_right]
      have hex_j : ∃ j0 ∈ Tu, j0 ≠ i0 := by
        have hlt : ({i0} : Finset (Fin n)).card < Tu.card := by
          rw [Finset.card_singleton]; omega
        obtain ⟨j0, hj0, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨j0, hj0, by rwa [Finset.mem_singleton] at hnot⟩
      obtain ⟨j0, hj0_mem, hj0_ne⟩ := hex_j
      have hj0_ne0 : u j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
      have hu_sq_eq : (u i0) ^ 2 = 1 / (Tu.card : ℝ) := by
        have hpos : (0 : ℝ) < Tu.card := by exact_mod_cast (by omega : 0 < Tu.card)
        field_simp [hpos.ne']; linarith
      have hw_i0 : w i0 = 1 - 2 / (Tu.card : ℝ) := by
        rw [hw_formula i0, eVec_apply_self]
        have hmul2 : 2 * u i0 * u i0 = 2 * (u i0) ^ 2 := by ring
        rw [hmul2, hu_sq_eq]
        ring
      have hw_j0_abs : |w j0| = 2 / (Tu.card : ℝ) := by
        rw [hw_formula j0, eVec_apply_ne hj0_ne, zero_sub, abs_neg, abs_mul, abs_mul]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2, hO'_eq_nonzero hu j0 i0 hj0_ne0 hi0_ne, mul_assoc, ← sq, sq_abs, hu_sq_eq]
        ring
      have hw_i0_pos : 0 < w i0 := by
        rw [hw_i0]
        have h3 : (3 : ℝ) ≤ Tu.card := by exact_mod_cast hTu_ge3
        have hpos : (0 : ℝ) < Tu.card := by linarith
        rw [sub_pos, div_lt_one hpos]
        linarith
      have hw_j0_ne : w j0 ≠ 0 := by
        intro h; rw [h, abs_zero] at hw_j0_abs
        have hpos : (0 : ℝ) < Tu.card := by exact_mod_cast (by omega : 0 < Tu.card)
        have : (0 : ℝ) < 2 / (Tu.card : ℝ) := div_pos (by norm_num) hpos
        linarith
      have hw_O' : w ∈ O' := by
        rw [hO'_def]
        refine ⟨hw_mem, fun a => ⟨?_, ?_⟩⟩ <;> intro heq
        · by_cases ha : a = i0
          · subst ha
            have := congr_fun heq j0
            rw [eVec_apply_ne hj0_ne] at this; exact hw_j0_ne this
          · have := congr_fun heq i0
            rw [eVec_apply_ne (Ne.symm ha)] at this; linarith
        · by_cases ha : a = i0
          · subst ha
            have := congr_fun heq j0
            rw [Pi.neg_apply, eVec_apply_ne hj0_ne, neg_zero] at this; exact hw_j0_ne this
          · have := congr_fun heq i0
            rw [Pi.neg_apply, eVec_apply_ne (Ne.symm ha), neg_zero] at this; linarith
      have heq_abs := hO'_eq_nonzero hw_O' i0 j0 hw_i0_pos.ne' hw_j0_ne
      rw [abs_of_pos hw_i0_pos, hw_i0, hw_j0_abs] at heq_abs
      have hTu_eq4 : Tu.card = 4 := by
        have hpos : (0 : ℝ) < Tu.card := by exact_mod_cast (by omega : 0 < Tu.card)
        have hmul := congr_arg (fun x : ℝ => x * (Tu.card : ℝ)) heq_abs
        have h1 : (1 - 2 / (Tu.card : ℝ)) * (Tu.card : ℝ) = (Tu.card : ℝ) - 2 := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        have h2 : (2 / (Tu.card : ℝ)) * (Tu.card : ℝ) = 2 := div_mul_cancel₀ _ hpos.ne'
        have h4 : (Tu.card : ℝ) = 4 := by linarith
        exact_mod_cast h4
      have hex_zero : ∃ k : Fin n, u k = 0 := by
        have hlt : Tu.card < (Finset.univ : Finset (Fin n)).card := by
          rw [hTu_eq4, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Tu, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact ⟨k, hk⟩
      obtain ⟨k, hk0⟩ := hex_zero
      obtain ⟨u', hu'_mem, _, _, σu, hu'_abs⟩ := normalize_vec hu_Oset
      have h1 : u' (σu i0) = |u i0| := by rw [hu'_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      have h2 : u' (σu k) = 0 := by rw [hu'_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hk0, abs_zero]
      have ht2 := tool2 hu'_mem (σu i0) (σu k) (by rw [h2]) (by rw [h1, h2]; exact abs_pos.mpr hi0_ne)
      rw [h1, h2, sub_zero, sq_abs, hu_sq_eq, hTu_eq4] at ht2
      nlinarith
    intro i hi
    have hi_mem : i ∈ Tu := by simp [Tu, hi]
    rw [hc_sq i hi_mem]
    rw [hTu_eq2] at hcard_mul
    norm_num at hcard_mul
    linarith
  -- Step C: Final 3-line kill via w = gv⁻¹ * (swap 1 2) * v ∈ Oset, whose 0-th entry is 1/2!
  let u2 := (permOP4 n (Equiv.swap e1 e2)).1.mulVec v
  have hu2_mem : u2 ∈ Oset := hOset_mul (hB (permOP4_mem_signedPerms n _)) hv_mem
  let w := (gv⁻¹).1.mulVec u2
  have hw_mem : w ∈ Oset := hOset_mul (K.inv_mem hgvK) hu2_mem
  have hw0 : w e0 = 1 / 2 := by
    have hgw : gv.1.mulVec w = u2 := by
      simp only [w, Matrix.mulVec_mulVec]
      have hmul : gv.1 * (gv⁻¹).1 = 1 := by
        have := congr_arg Subtype.val (mul_inv_cancel gv); simpa using this
      rw [hmul, Matrix.one_mulVec]
    calc w e0 = dotProduct (eVec e0) w := (dotProduct_eVec_left _ _).symm
      _ = dotProduct (gv.1.mulVec (eVec e0)) (gv.1.mulVec w) := (orth_dotProduct gv _ _).symm
      _ = dotProduct v u2 := by rw [hgv_eq, hgw]
      _ = ∑ i : Fin n, v i * v (Equiv.swap e1 e2 i) := by
          simp only [dotProduct, u2, permOP4_mulVec, Equiv.Perm.inv_def, Equiv.symm_swap]
      _ = v e0 * v e0 := by
          rw [Finset.sum_eq_single e0]
          · have h01 : e0 ≠ e1 := fun h => by have := congr_arg Fin.val h; simp [e0, e1] at this
            have h02 : e0 ≠ e2 := fun h => by have := congr_arg Fin.val h; simp [e0, e2] at this
            rw [Equiv.swap_apply_of_ne_of_ne h01 h02]
          · intro i _ hie0
            by_cases hi1 : i = e1
            · subst hi1; rw [Equiv.swap_apply_left, hv_rest e2 (by simp [e2]), mul_zero]
            · have hi2 : 2 ≤ i.val := by
                have h0 : i.val ≠ 0 := fun h => hie0 (Fin.ext h)
                have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
                omega
              rw [hv_rest i hi2, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = 1 / 2 := by rw [hv_0]; linarith [sq M]
  by_cases hwO' : w ∈ O'
  · have hsq := hO'_sq_half hwO' e0 (by rw [hw0]; norm_num)
    rw [hw0] at hsq; norm_num at hsq
  · have hex : ∃ a : Fin n, w = eVec a ∨ w = -eVec a := by
      by_contra h; push Not at h; rw [hO'_def] at hwO'; exact hwO' ⟨hw_mem, h⟩
    obtain ⟨a, ha | ha⟩ := hex
    · have := congr_fun ha e0; rw [hw0] at this; simp only [eVec] at this
      split_ifs at this <;> norm_num at this
    · have := congr_fun ha e0; rw [hw0, Pi.neg_apply] at this; simp only [eVec] at this
      split_ifs at this <;> norm_num at this

/-! #### Main Part 4 theorem -/

private lemma finite_ge_five_eq_signedPerms
    (h_three : ∀ K3 : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ),
      signedPerms 3 ⊆ (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) →
      (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)).Finite →
      (K3 : Set (Matrix.orthogonalGroup (Fin 3) ℝ)) = signedPerms 3)
    {n : ℕ} (hn5 : 5 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite) :
    (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = signedPerms n := by
  classical
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  let e0 : Fin n := ⟨0, hn0⟩
  by_contra hne
  -- Orbit Oset = K · e_0
  let Oset : Set (Fin n → ℝ) := {u | ∃ g ∈ K, g.1.mulVec (eVec e0) = u}
  have hOset_fin : Oset.Finite :=
    hfin.image (fun g : Matrix.orthogonalGroup (Fin n) ℝ => g.1.mulVec (eVec e0))
  have hOset_mul : ∀ {g : Matrix.orthogonalGroup (Fin n) ℝ} {u : Fin n → ℝ},
      g ∈ K → u ∈ Oset → g.1.mulVec u ∈ Oset := by
    rintro g u hg ⟨h, hhK, rfl⟩
    exact ⟨g * h, K.mul_mem hg hhK, by simp [Matrix.mulVec_mulVec]⟩
  have hOset_unit : ∀ {u : Fin n → ℝ}, u ∈ Oset → dotProduct u u = 1 := by
    rintro u ⟨g, _, rfl⟩
    rw [orth_dotProduct, dotProduct_eVec_left, eVec_apply_self]
  have heVec_mem : ∀ i : Fin n, eVec i ∈ Oset := by
    intro i
    refine ⟨permOP4 n (Equiv.swap e0 i), hB (permOP4_mem_signedPerms n _), ?_⟩
    ext j
    rw [permOP4_mulVec]
    simp only [eVec, Equiv.Perm.inv_def, Equiv.symm_swap]
    by_cases hji : j = i
    · subst hji; simp
    · have hne' : Equiv.swap e0 i j ≠ e0 := by
        intro h
        have := congr_arg (Equiv.swap e0 i) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hji this
      simp [hji, hne']
  -- Non-basis orbit vectors O'
  let O' : Set (Fin n → ℝ) := {u ∈ Oset | ∀ i : Fin n, u ≠ eVec i ∧ u ≠ -eVec i}
  have hO'_fin : O'.Finite := hOset_fin.subset (fun _ hu => hu.1)
  have hO'_nonempty : O'.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    apply Set.Subset.antisymm _ hB
    intro g hgK i j
    have hcol_mem : g.1.mulVec (eVec j) ∈ Oset := hOset_mul hgK (heVec_mem j)
    have hnot : g.1.mulVec (eVec j) ∉ O' := by rw [hemp]; exact Set.notMem_empty _
    have hbasis : ∃ a : Fin n, g.1.mulVec (eVec j) = eVec a ∨ g.1.mulVec (eVec j) = -eVec a := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hcol_mem, hall⟩
    obtain ⟨a, ha | ha⟩ := hbasis
    · have hval : g.1 i j = eVec a i := by
        have := congr_fun ha i
        rw [Matrix.mulVec, dotProduct_eVec_right] at this
        exact this
      rw [hval]; simp only [eVec]; split_ifs <;> simp
    · have hval : g.1 i j = -(eVec a i) := by
        have := congr_fun ha i
        rw [Matrix.mulVec, dotProduct_eVec_right] at this
        exact this
      rw [hval]; simp only [eVec]; split_ifs <;> simp
  -- Every u ∈ O' has |u i| < 1 for all i
  have hO'_lt_one : ∀ {u : Fin n → ℝ}, u ∈ O' → ∀ i : Fin n, |u i| < 1 := by
    intro u hu i
    have hunit := hOset_unit hu.1
    have hsq_le : (u i) ^ 2 ≤ 1 := by
      rw [← hunit]; simp only [dotProduct]
      calc (u i) ^ 2 = u i * u i := sq _
        _ ≤ ∑ j : Fin n, u j * u j :=
            Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have habs_le : |u i| ≤ 1 := by nlinarith [sq_abs (u i), abs_nonneg (u i)]
    rcases eq_or_lt_of_le habs_le with heq | hlt
    · exfalso
      have hsq1 : (u i) ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have hzero : ∀ j ≠ i, u j = 0 := by
        intro j hji
        have hpair : u i * u i + u j * u j ≤ ∑ k : Fin n, u k * u k := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => u k * u k) hsub
            (fun k _ _ => mul_self_nonneg _)
          rw [Finset.sum_pair (Ne.symm hji)] at hle
          exact hle
        rw [show ∑ k : Fin n, u k * u k = 1 from hunit] at hpair
        nlinarith [sq_nonneg (u j)]
      rcases eq_or_eq_neg_of_abs_eq heq with h1 | hneg1
      · apply (hu.2 i).1
        ext j
        by_cases hji : j = i
        · subst hji; simp [eVec, h1]
        · simp [eVec, hji, hzero j hji]
      · apply (hu.2 i).2
        ext j
        by_cases hji : j = i
        · subst hji; simp [eVec, hneg1]
        · simp [eVec, hji, hzero j hji]
    · exact hlt
  -- Define M = max {|u i| : u ∈ O', i : Fin n}
  let pairs : Finset ((Fin n → ℝ) × Fin n) := hO'_fin.toFinset ×ˢ (Finset.univ : Finset (Fin n))
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨u0, hu0⟩ := hO'_nonempty
    exact ⟨(u0, e0), Finset.mem_product.mpr ⟨hO'_fin.mem_toFinset.mpr hu0, Finset.mem_univ _⟩⟩
  obtain ⟨⟨uMax, iMax⟩, hMax_mem, hMax_ge⟩ :=
    Finset.exists_max_image pairs (fun p => |p.1 p.2|) hpairs_ne
  let M : ℝ := |uMax iMax|
  have huMax_mem : uMax ∈ O' := hO'_fin.mem_toFinset.mp (Finset.mem_product.mp hMax_mem).1
  have hM_lt_one : M < 1 := hO'_lt_one huMax_mem iMax
  have hM_le_all : ∀ {u : Fin n → ℝ}, u ∈ O' → ∀ i : Fin n, |u i| ≤ M := by
    intro u hu i
    exact hMax_ge (u, i) (Finset.mem_product.mpr ⟨hO'_fin.mem_toFinset.mpr hu, Finset.mem_univ i⟩)
  have hM_pos : 0 < M := by
    have hunit := hOset_unit huMax_mem.1
    have hex : ∃ i : Fin n, uMax i ≠ 0 := by
      by_contra h; push Not at h
      have : dotProduct uMax uMax = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
      linarith
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hM_le_all huMax_mem i)
  -- Key property: ∀ u w ∈ Oset, u ≠ w → u ≠ -w → |dotProduct u w| ≤ M
  have hM_dot : ∀ {u w : Fin n → ℝ}, u ∈ Oset → w ∈ Oset → u ≠ w → u ≠ -w →
      |dotProduct u w| ≤ M := by
    intro u w hu hw hne1 hne2
    obtain ⟨g, hgK, rfl⟩ := hw
    let u' := (g⁻¹).1.mulVec u
    have hu'_mem : u' ∈ Oset := hOset_mul (K.inv_mem hgK) hu
    have hdot_eq : dotProduct u (g.1.mulVec (eVec e0)) = u' e0 := by
      have hgu' : g.1.mulVec u' = u := by
        simp only [u', Matrix.mulVec_mulVec]
        have hmul : g.1 * (g⁻¹).1 = 1 := by
          have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
        rw [hmul, Matrix.one_mulVec]
      calc dotProduct u (g.1.mulVec (eVec e0))
          = dotProduct (g.1.mulVec u') (g.1.mulVec (eVec e0)) := by rw [hgu']
        _ = dotProduct u' (eVec e0) := orth_dotProduct g _ _
        _ = u' e0 := dotProduct_eVec_right _ _
    rw [hdot_eq]
    by_cases hu'_O' : u' ∈ O'
    · exact hM_le_all hu'_O' e0
    · have hex : ∃ j : Fin n, u' = eVec j ∨ u' = -eVec j := by
        by_contra h; push Not at h; exact hu'_O' ⟨hu'_mem, h⟩
      obtain ⟨j, hj | hj⟩ := hex
      · have hjne : j ≠ e0 := by
          rintro rfl
          apply hne1
          have hgu' : g.1.mulVec u' = u := by
            simp only [u', Matrix.mulVec_mulVec]
            have hmul : g.1 * (g⁻¹).1 = 1 := by
              have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
            rw [hmul, Matrix.one_mulVec]
          rw [← hgu', hj]
        rw [hj, eVec_apply_ne (Ne.symm hjne), abs_zero]
        exact hM_pos.le
      · have hjne : j ≠ e0 := by
          rintro rfl
          apply hne2
          have hgu' : g.1.mulVec u' = u := by
            simp only [u', Matrix.mulVec_mulVec]
            have hmul : g.1 * (g⁻¹).1 = 1 := by
              have := congr_arg Subtype.val (mul_inv_cancel g); simpa using this
            rw [hmul, Matrix.one_mulVec]
          rw [← hgu', hj, Matrix.mulVec_neg]
        rw [hj, Pi.neg_apply, eVec_apply_ne (Ne.symm hjne), neg_zero, abs_zero]
        exact hM_pos.le
  -- Tool 1: sign flip gives (1 - M) / 2 ≤ (u k)^2 whenever 0 < |u k| < 1
  have tool1 : ∀ {u : Fin n → ℝ}, u ∈ Oset → ∀ k : Fin n, 0 < |u k| → |u k| < 1 →
      (1 - M) / 2 ≤ (u k) ^ 2 := by
    intro u hu k hk_pos hk_lt
    let w := (diagSignP4 n k).1.mulVec u
    have hw_mem : w ∈ Oset := hOset_mul (hB (diagSignP4_mem_signedPerms n k)) hu
    have hw_ne1 : u ≠ w := by
      intro heq
      have hk := congr_fun heq k
      simp only [w, diagSignP4, diagVecO_mulVec, ↓reduceIte, neg_one_mul] at hk
      have : u k = 0 := by linarith
      rw [this, abs_zero] at hk_pos
      linarith
    have hw_ne2 : u ≠ -w := by
      intro heq
      have hzero : ∀ j ≠ k, u j = 0 := by
        intro j hjk
        have hj := congr_fun heq j
        simp only [w, Pi.neg_apply, diagSignP4, diagVecO_mulVec, hjk, ↓reduceIte, one_mul] at hj
        linarith
      have hunit := hOset_unit hu
      simp only [dotProduct] at hunit
      rw [Finset.sum_eq_single k] at hunit
      · have : (u k) ^ 2 = 1 := by linarith [sq (u k)]
        rw [← sq_abs] at this
        nlinarith [abs_nonneg (u k)]
      · intro j _ hjk; simp [hzero j hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdot : dotProduct u w = 1 - 2 * (u k) ^ 2 := by
      have hunit := hOset_unit hu
      have hdiff : dotProduct u u - dotProduct u w = 2 * (u k) ^ 2 := by
        simp only [dotProduct, ← Finset.sum_sub_distrib, w, diagSignP4, diagVecO_mulVec]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    have hle := hM_dot hu hw_mem hw_ne1 hw_ne2
    rw [hdot] at hle
    have := (abs_le.mp hle).2
    linarith
  -- Tool 2: coordinate swap gives 1 - M ≤ (u i - u j)^2 whenever 0 ≤ u j < u i
  have tool2 : ∀ {u : Fin n → ℝ}, u ∈ Oset → ∀ i j : Fin n, 0 ≤ u j → u j < u i →
      1 - M ≤ (u i - u j) ^ 2 := by
    intro u hu i j hj_nn hij
    have hne_ij : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    let w := (permOP4 n (Equiv.swap i j)).1.mulVec u
    have hw_mem : w ∈ Oset := hOset_mul (hB (permOP4_mem_signedPerms n _)) hu
    have hw_ne1 : u ≠ w := by
      intro heq
      have hi := congr_fun heq i
      dsimp only [w] at hi
      rw [permOP4_mulVec, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left] at hi
      linarith
    have hw_ne2 : u ≠ -w := by
      intro heq
      have hi := congr_fun heq i
      dsimp only [w] at hi
      rw [Pi.neg_apply, permOP4_mulVec, Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left] at hi
      linarith
    have hdot : dotProduct u w = 1 - (u i - u j) ^ 2 := by
      have hunit := hOset_unit hu
      have hdiff : dotProduct u u - dotProduct u w = (u i - u j) ^ 2 := by
        simp only [dotProduct, ← Finset.sum_sub_distrib, w, permOP4_mulVec, Equiv.Perm.inv_def, Equiv.symm_swap]
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne_ij, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
      linarith
    have hle := hM_dot hu hw_mem hw_ne1 hw_ne2
    rw [hdot] at hle
    have := (abs_le.mp hle).2
    linarith
  -- Helper: normalize any u ∈ Oset to nonneg antitone u' ∈ Oset preserving O' membership & entries
  have normalize_vec : ∀ {u : Fin n → ℝ}, u ∈ Oset →
      ∃ u' ∈ Oset, (∀ i, 0 ≤ u' i) ∧ (∀ i j : Fin n, i ≤ j → u' j ≤ u' i) ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i, u' i = |u (σ⁻¹ i)| := by
    intro u hu
    let ε : Fin n → ℝ := fun i => if 0 ≤ u i then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by by_cases h : 0 ≤ u i <;> simp [ε, h]
    let u1 := (diagVecO ε hε).1.mulVec u
    have hu1_mem : u1 ∈ Oset := hOset_mul (hB (diagVecO_mem_signedPerms ε hε)) hu
    have hu1_abs : ∀ i, u1 i = |u i| := fun i => by
      dsimp only [u1]
      rw [diagVecO_mulVec]
      by_cases h : 0 ≤ u i
      · simp [ε, h, abs_of_nonneg h]
      · simp [ε, h, abs_of_neg (not_le.mp h)]
    obtain ⟨σ, hσ⟩ := exists_perm_antitone u1
    let u' := (permOP4 n σ).1.mulVec u1
    have hu'_mem : u' ∈ Oset := hOset_mul (hB (permOP4_mem_signedPerms n σ)) hu1_mem
    refine ⟨u', hu'_mem, fun i => ?_, fun i j hij => ?_, σ, fun i => ?_⟩
    · dsimp only [u']; rw [permOP4_mulVec, hu1_abs]; exact abs_nonneg _
    · dsimp only [u']; rw [permOP4_mulVec, permOP4_mulVec]; exact hσ i j hij
    · dsimp only [u']; rw [permOP4_mulVec, hu1_abs]
  -- Normalize uMax to v ∈ O' with v 0 = M ≥ v 1 ≥ ... ≥ v (n-1) ≥ 0
  obtain ⟨v, hv_mem, hv_nn, hv_anti, σv, hv_abs⟩ := normalize_vec huMax_mem.1
  have hv_0 : v e0 = M := by
    have hv_O' : v ∈ O' := by
      refine ⟨hv_mem, fun i => ?_⟩
      constructor <;> intro heq
      · have h1 := congr_fun heq i
        rw [hv_abs, eVec_apply_self] at h1
        exact (hO'_lt_one huMax_mem (σv⁻¹ i)).ne h1
      · have h1 := congr_fun heq i
        rw [hv_abs, Pi.neg_apply, eVec_apply_self] at h1
        linarith [abs_nonneg (uMax (σv⁻¹ i))]
    have hle : v e0 ≤ M := by
      have := hM_le_all hv_O' e0
      rwa [abs_of_nonneg (hv_nn e0)] at this
    have hge : M ≤ v e0 := by
      have hidx := hv_anti e0 (σv iMax) (Fin.zero_le _)
      have heq : v (σv iMax) = M := by rw [hv_abs, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      linarith
    linarith
  have hv_unit : ∑ i : Fin n, (v i) ^ 2 = 1 := by
    have := hOset_unit hv_mem
    simpa [dotProduct, sq] using this
  -- Support S = {i | 0 < v i} of v
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < v i
  let s : ℕ := S.card
  have hS_iff : ∀ i : Fin n, i ∈ S ↔ i.val < s := by
    -- Since v is antitone and nonneg, S is a downward-closed initial segment of Fin n
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_lt_of_le hb (hv_anti a b hab)
    have hsub_eq : S = Finset.univ.filter fun i : Fin n => i.val < s := by
      -- Every element of S has val < s, or else some j < i is not in S, contradicting hdown
      have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < s).card = s := by
        have hsn : s ≤ n := by
          calc s = S.card := rfl
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        let emb : Fin s ↪ Fin n :=
          ⟨fun x => ⟨x.val, by omega⟩, fun x y hxy => Fin.ext (congr_arg (fun z : Fin n => z.val) hxy)⟩
        have heq : (Finset.univ.filter fun i : Fin n => i.val < s) = Finset.univ.map emb := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨x, rfl⟩; exact x.isLt
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_lt])
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hle_all : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) ⊆ S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hdown j i hj hi
      have hcard_le : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card ≤ s :=
        Finset.card_le_card hle_all
      have hcard_eq : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card = i.val + 1 := by
        let emb : Fin (i.val + 1) ↪ Fin n :=
          ⟨fun x => ⟨x.val, by omega⟩, fun x y hxy => Fin.ext (congr_arg (fun z : Fin n => z.val) hxy)⟩
        have heq : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) = Finset.univ.map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
          · rintro ⟨x, rfl⟩; exact Nat.le_of_lt_succ x.isLt
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    intro i
    rw [hsub_eq]
    simp
  have hs_ge2 : 2 ≤ s := by
    have h0mem : e0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hv_0]; exact hM_pos
    have hex1 : ∃ j : Fin n, j ≠ e0 ∧ 0 < v j := by
      by_contra h; push Not at h
      have hsum : ∑ i : Fin n, (v i) ^ 2 = (v e0) ^ 2 := by
        rw [Finset.sum_eq_single e0]
        · intro j _ hje
          have h0 : v j = 0 := le_antisymm (h j hje) (hv_nn j)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv_unit, hv_0] at hsum
      nlinarith
    obtain ⟨j, hje, hjpos⟩ := hex1
    have hjmem : j ∈ S := by simp [S, hjpos]
    have hpair : ({e0, j} : Finset (Fin n)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hpair
    rw [Finset.card_pair (Ne.symm hje)] at this
    exact this
  -- Tool 1 bounds s ≤ 4
  have hS_sum : ∑ i ∈ S.erase e0, (v i) ^ 2 = 1 - M ^ 2 := by
    have h0mem : e0 ∈ S := (hS_iff e0).mpr (by show 0 < s; omega)
    have hS_full : ∑ i ∈ S, (v i) ^ 2 = 1 := by
      rw [← hv_unit]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have : v i = 0 := le_antisymm hi (hv_nn i)
      simp [this]
    have hsplit := Finset.add_sum_erase S (fun i => (v i) ^ 2) h0mem
    rw [hv_0, hS_full] at hsplit
    linarith
  have hs_le4 : s ≤ 4 := by
    have h0mem : e0 ∈ S := (hS_iff e0).mpr (by show 0 < s; omega)
    have hterm : ∀ i ∈ S.erase e0, (1 - M) / 2 ≤ (v i) ^ 2 := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hipos : 0 < v i := (Finset.mem_filter.mp hiS).2
      have hile : v i ≤ M := by rw [← hv_0]; exact hv_anti e0 i (Fin.zero_le _)
      exact tool1 hv_mem i (by rwa [abs_of_pos hipos]) (by rw [abs_of_pos hipos]; linarith)
    have hsum_ge : ((s - 1 : ℕ) : ℝ) * ((1 - M) / 2) ≤ 1 - M ^ 2 := by
      rw [← hS_sum]
      calc ((s - 1 : ℕ) : ℝ) * ((1 - M) / 2)
          = ((S.erase e0).card : ℝ) * ((1 - M) / 2) := by
            rw [Finset.card_erase_of_mem h0mem]
        _ = ∑ _i ∈ S.erase e0, ((1 - M) / 2) := by simp
        _ ≤ ∑ i ∈ S.erase e0, (v i) ^ 2 := Finset.sum_le_sum hterm
    have h1M_pos : 0 < 1 - M := by linarith
    have hs1_lt4 : ((s - 1 : ℕ) : ℝ) < 4 := by
      have hfact : 1 - M ^ 2 = (1 - M) * (1 + M) := by ring
      rw [hfact] at hsum_ge
      nlinarith
    have hs1_nat : s - 1 < 4 := by exact_mod_cast hs1_lt4
    omega
  -- Eliminate s ∈ {3, 4} in 10 lines using tool2 on (s - 1, n - 1)!
  by_cases hs3 : 3 ≤ s
  · let idx : Fin n := ⟨s - 1, by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have h0mem : e0 ∈ S := (hS_iff e0).mpr (by show 0 < s; omega)
    have hidx_pos : 0 < v idx := (Finset.mem_filter.mp ((hS_iff idx).mpr (by simp [idx]; omega))).2
    have hlast_zero : v last = 0 := by
      have hnot : last ∉ S := fun h => by
        have := (hS_iff last).mp h; simp [last] at this; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hv_nn last)
    have hidx_sq_le : ((s - 1 : ℕ) : ℝ) * (v idx) ^ 2 ≤ 1 - M ^ 2 := by
      rw [← hS_sum]
      calc ((s - 1 : ℕ) : ℝ) * (v idx) ^ 2
          = ((S.erase e0).card : ℝ) * (v idx) ^ 2 := by rw [Finset.card_erase_of_mem h0mem]
        _ = ∑ _i ∈ S.erase e0, (v idx) ^ 2 := by simp
        _ ≤ ∑ i ∈ S.erase e0, (v i) ^ 2 := Finset.sum_le_sum fun i hi => by
            have hiS := (hS_iff i).mp (Finset.mem_of_mem_erase hi)
            have hle : v idx ≤ v i := hv_anti i idx (by change i.val ≤ s - 1; omega)
            nlinarith [hv_nn idx]
    have h2le : (2 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ s - 1)
    have hvidx_le : (v idx) ^ 2 ≤ (1 - M ^ 2) / 2 := by nlinarith [sq_nonneg (v idx)]
    have hswap := tool2 hv_mem idx last (by rw [hlast_zero]) (by rw [hlast_zero]; exact hidx_pos)
    rw [hlast_zero, sub_zero] at hswap
    nlinarith
  · -- Remaining case: s = 2!
    have hs2 : s = 2 := by omega
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    have hv_rest : ∀ i : Fin n, 2 ≤ i.val → v i = 0 := by
      intro i hi
      have hnot : i ∉ S := fun h => by have := (hS_iff i).mp h; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hv_nn i)
    have hv1_pos : 0 < v e1 := (Finset.mem_filter.mp ((hS_iff e1).mpr (by simp [e1, hs2]))).2
    have hM2_add : M ^ 2 + (v e1) ^ 2 = 1 := by
      have hsum : ∑ i : Fin n, (v i) ^ 2 = (v e0) ^ 2 + (v e1) ^ 2 := by
        have hsub : ({e0, e1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp [e0, e1] at this)]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have hi2 : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
            omega
          simp [hv_rest i hi2]
      rw [hv_unit, hv_0] at hsum
      linarith
    have hM2_ge : 1 / 2 ≤ M ^ 2 := by
      have hv1_le : v e1 ≤ M := by rw [← hv_0]; exact hv_anti e0 e1 (Fin.zero_le _)
      nlinarith [hv_nn e1]
    obtain ⟨gv, hgvK, hgv_eq⟩ := hv_mem
    rcases eq_or_lt_of_le hM2_ge with hM2_eq | hM2_gt
    · exact case_M_sq_half hn5 hB rfl rfl hOset_mul hOset_unit heVec_mem hO'_lt_one
        hM_pos hM_lt_one hM2_eq.symm hM_le_all tool1 tool2 normalize_vec ⟨gv, hgvK, hgv_eq⟩ hv_0 hv_rest
        hgvK hgv_eq
    · exact case_M_sq_gt_half h_three hn5 hB hfin hM_pos hM_lt_one hM2_gt hv_0 hv_rest hgvK hgv_eq

/-! ### Final assembly -/

private lemma maximal_of_ne_four {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≠ 4)
    (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hB : OMA.S_mo_485273.signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = OMA.S_mo_485273.signedPerms n ∨ K = ⊤ := by
  by_cases hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite
  · left
    by_cases hn_eq3 : n = 3
    · subst hn_eq3
      exact finite_three_eq_signedPerms hB hfin
    · have hn5 : 5 ≤ n := by omega
      exact finite_ge_five_eq_signedPerms
        (fun K3 hB3 hfin3 => finite_three_eq_signedPerms hB3 hfin3) hn5 hB hfin
  · right
    exact eq_top_of_infinite hK_closed hB hfin

private theorem mo_485273_main : type_of% @OMA.S_mo_485273.main := by
  intro n hn3
  constructor
  · intro hmax hn4
    subst hn4
    exact not_maximal_four hmax
  · intro hn4 K hK_closed hB
    exact maximal_of_ne_four hn3 hn4 K hK_closed hB

end
end MO485273

theorem OMA.solution : type_of% @OMA.S_mo_485273.main :=
  MO485273.mo_485273_main
