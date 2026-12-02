import OMAStatements.S_mo_284119

/-!
# Proof of mo-284119: Four disk pieces as the faces of a tetrahedron

We establish all seven parts of `OMA.S_mo_284119.main`:
1. Four real numbers are the face areas of a nondegenerate Euclidean tetrahedron iff all four are
   positive and each is strictly less than the sum of the other three.
2. Computing the planar Lebesgue areas of the four disk regions via polar coordinates centered at
   `(-r, 0)` and the Fundamental Theorem of Calculus yields `realizesCut r a b ↔ F r a + F r b < π/2`.
3. Polar integration of closed disks proves that `radius` pushes the normalized unit-disk area
   measure forward to the pushforward of `U(0, 1)` under `Real.sqrt`.
4. Combining (3) with translation invariance of Haar measure on `UnitAddCircle` gives the joint
   measure-preservation of `(radius, shift + θ₁, shift + θ₂)`.
5. Splitting the cut event by `t₁ > t₂` vs `t₁ < t₂` and changing variables `(t₁, t₂) ↦ (1 - t₁, t₂)`
   identifies `chance f` with `integralValue f` for both `Real.sqrt` and `id`.
6. Strict monotonicity of `F` in the radius and angle together with an Intermediate Value Theorem
   witness produces a nonempty open set in `goodSet id \ goodSet Real.sqrt`, yielding
   `chance Real.sqrt < chance id`.
-/

namespace OMA.Mo284119Proof

namespace Mo284119Part1

open Real Matrix
open OMA.S_mo_284119.TetraAreas

private lemma sub_cross_sub (u v w : Point) :
    (v - u) ⨯₃ (w - u) = (v ⨯₃ w) + (w ⨯₃ u) + (u ⨯₃ v) := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

private lemma triple_cross_triple (u v w : Point) :
    (v ⨯₃ w) ⬝ᵥ ((w ⨯₃ u) ⨯₃ (u ⨯₃ v)) = (u ⬝ᵥ (v ⨯₃ w)) ^ 2 := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

private lemma lagrange_identity (x y : Point) :
    (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 = (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

private lemma dot_self_nonneg (x : Point) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dot_self_pos_of_ne_zero {x : Point} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hnn := dot_self_nonneg x
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    apply hx
    ext i
    simp only [dotProduct, Fin.sum_univ_three] at h0
    have h0' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    fin_cases i <;> simpa
  · exact hpos

private lemma length_nonneg (x : Point) : 0 ≤ length x :=
  Real.sqrt_nonneg _

private lemma length_sq (x : Point) : (length x) ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (dot_self_nonneg x)

private lemma length_pos_of_ne_zero {x : Point} (hx : x ≠ 0) : 0 < length x :=
  Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hx)

private lemma dot_le_mul_length (x y : Point) : x ⬝ᵥ y ≤ length x * length y := by
  have hlag := lagrange_identity x y
  have hnn : 0 ≤ (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) := dot_self_nonneg _
  have hsq : (x ⬝ᵥ y) ^ 2 ≤ (length x * length y) ^ 2 := by
    rw [mul_pow, length_sq, length_sq]
    linarith
  have hmul_nn : 0 ≤ length x * length y := mul_nonneg (length_nonneg x) (length_nonneg y)
  nlinarith [sq_nonneg (x ⬝ᵥ y - length x * length y)]

private lemma dot_lt_mul_length_of_cross_ne_zero {x y : Point} (h : x ⨯₃ y ≠ 0) :
    x ⬝ᵥ y < length x * length y := by
  have hlag := lagrange_identity x y
  have hpos : 0 < (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) := dot_self_pos_of_ne_zero h
  have hsq : (x ⬝ᵥ y) ^ 2 < (length x * length y) ^ 2 := by
    rw [mul_pow, length_sq, length_sq]
    linarith
  have hmul_nn : 0 ≤ length x * length y := mul_nonneg (length_nonneg x) (length_nonneg y)
  nlinarith

private lemma length_add_three_lt {p q r : Point} (h : p ⬝ᵥ (q ⨯₃ r) ≠ 0) :
    length (p + q + r) < length p + length q + length r := by
  have hqr : q ⨯₃ r ≠ 0 := by
    intro h0
    apply h
    rw [h0]
    simp [dotProduct]
  have h1 : p ⬝ᵥ q ≤ length p * length q := dot_le_mul_length p q
  have h2 : q ⬝ᵥ r < length q * length r := dot_lt_mul_length_of_cross_ne_zero hqr
  have h3 : r ⬝ᵥ p ≤ length r * length p := dot_le_mul_length r p
  have hdot : (p + q + r) ⬝ᵥ (p + q + r) =
      p ⬝ᵥ p + q ⬝ᵥ q + r ⬝ᵥ r + 2 * (p ⬝ᵥ q) + 2 * (q ⬝ᵥ r) + 2 * (r ⬝ᵥ p) := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hsq : (length (p + q + r)) ^ 2 < (length p + length q + length r) ^ 2 := by
    rw [length_sq, hdot]
    have hp := length_sq p
    have hq := length_sq q
    have hr := length_sq r
    nlinarith
  have hrhs : 0 ≤ length p + length q + length r := by
    linarith [length_nonneg p, length_nonneg q, length_nonneg r]
  nlinarith [length_nonneg (p + q + r)]

private lemma dual_cross_1 (n₁ n₂ n₃ : Point) :
    (n₃ ⨯₃ n₁) ⨯₃ (n₁ ⨯₃ n₂) = (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) • n₁ := by
  ext i
  fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

private lemma dual_cross_2 (n₁ n₂ n₃ : Point) :
    (n₁ ⨯₃ n₂) ⨯₃ (n₂ ⨯₃ n₃) = (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) • n₂ := by
  ext i
  fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

private lemma dual_cross_3 (n₁ n₂ n₃ : Point) :
    (n₂ ⨯₃ n₃) ⨯₃ (n₃ ⨯₃ n₁) = (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) • n₃ := by
  ext i
  fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

private lemma realizes_mp {a b c d : ℝ} (h : Realizes a b c d) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a < b + c + d ∧ b < a + c + d ∧ c < a + b + d ∧ d < a + b + c := by
  rcases h with ⟨u, v, w, hdet, ha, hb, hc, hd⟩
  set n₁ : Point := v ⨯₃ w
  set n₂ : Point := w ⨯₃ u
  set n₃ : Point := u ⨯₃ v
  set n₄ : Point := n₁ + n₂ + n₃
  have ha' : a = length n₁ / 2 := by simpa [faceArea, n₁] using ha.symm
  have hb' : b = length n₂ / 2 := by simpa [faceArea, n₂] using hb.symm
  have hc' : c = length n₃ / 2 := by simpa [faceArea, n₃] using hc.symm
  have hd' : d = length n₄ / 2 := by
    rw [faceArea, sub_cross_sub] at hd
    exact hd.symm
  have hD : n₁ ⬝ᵥ (n₂ ⨯₃ n₃) ≠ 0 := by
    rw [triple_cross_triple]
    exact pow_ne_zero 2 hdet
  have hn1 : n₁ ≠ 0 := by
    intro h0; apply hD; rw [h0]; simp [dotProduct]
  have hn2 : n₂ ≠ 0 := by
    intro h0; apply hD; rw [h0]; simp [dotProduct]
  have hn3 : n₃ ≠ 0 := by
    intro h0; apply hD; rw [h0]; simp [dotProduct, cross_apply, Fin.sum_univ_three]
  have hn4 : n₄ ≠ 0 := by
    intro h0
    have heq : n₁ = -(n₂ + n₃) := by
      ext i
      have hi := congr_fun h0 i
      simp only [n₄, Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.neg_apply, Pi.add_apply]
      linarith
    apply hD
    rw [heq]
    simp [dotProduct, cross_apply, Fin.sum_univ_three]
    ring
  have hpos_a : 0 < a := by rw [ha']; exact div_pos (length_pos_of_ne_zero hn1) two_pos
  have hpos_b : 0 < b := by rw [hb']; exact div_pos (length_pos_of_ne_zero hn2) two_pos
  have hpos_c : 0 < c := by rw [hc']; exact div_pos (length_pos_of_ne_zero hn3) two_pos
  have hpos_d : 0 < d := by rw [hd']; exact div_pos (length_pos_of_ne_zero hn4) two_pos
  have hlen_neg : ∀ x : Point, length (-x) = length x := by
    intro x; simp [length, dotProduct, Fin.sum_univ_three]
  have hlt_d : d < a + b + c := by
    rw [ha', hb', hc', hd']
    linarith [length_add_three_lt hD]
  have hlt_a : a < b + c + d := by
    have hDa : (-n₂) ⬝ᵥ ((-n₃) ⨯₃ n₄) ≠ 0 := by
      have : (-n₂) ⬝ᵥ ((-n₃) ⨯₃ n₄) = n₁ ⬝ᵥ (n₂ ⨯₃ n₃) := by
        simp [n₄, dotProduct, cross_apply, Fin.sum_univ_three]; ring
      rw [this]; exact hD
    have hsum : -n₂ + -n₃ + n₄ = n₁ := by ext i; simp [n₄]; ring
    have := length_add_three_lt hDa
    rw [hsum, hlen_neg, hlen_neg] at this
    rw [ha', hb', hc', hd']; linarith
  have hlt_b : b < a + c + d := by
    have hDb : (-n₁) ⬝ᵥ ((-n₃) ⨯₃ n₄) ≠ 0 := by
      have : (-n₁) ⬝ᵥ ((-n₃) ⨯₃ n₄) = -(n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) := by
        simp [n₄, dotProduct, cross_apply, Fin.sum_univ_three]; ring
      rw [this]; exact neg_ne_zero.mpr hD
    have hsum : -n₁ + -n₃ + n₄ = n₂ := by ext i; simp [n₄]; ring
    have := length_add_three_lt hDb
    rw [hsum, hlen_neg, hlen_neg] at this
    rw [ha', hb', hc', hd']; linarith
  have hlt_c : c < a + b + d := by
    have hDc : (-n₁) ⬝ᵥ ((-n₂) ⨯₃ n₄) ≠ 0 := by
      have : (-n₁) ⬝ᵥ ((-n₂) ⨯₃ n₄) = n₁ ⬝ᵥ (n₂ ⨯₃ n₃) := by
        simp [n₄, dotProduct, cross_apply, Fin.sum_univ_three]; ring
      rw [this]; exact hD
    have hsum : -n₁ + -n₂ + n₄ = n₃ := by ext i; simp [n₄]; ring
    have := length_add_three_lt hDc
    rw [hsum, hlen_neg, hlen_neg] at this
    rw [ha', hb', hc', hd']; linarith
  exact ⟨hpos_a, hpos_b, hpos_c, hpos_d, hlt_a, hlt_b, hlt_c, hlt_d⟩

private lemma realizes_mpr {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hta : a < b + c + d) (htb : b < a + c + d) (htc : c < a + b + d) (htd : d < a + b + c) :
    Realizes a b c d := by
  let A : ℝ := 2 * a
  let B : ℝ := 2 * b
  let C : ℝ := 2 * c
  let D : ℝ := 2 * d
  let lo : ℝ := max |A - B| |C - D|
  let hi : ℝ := min (A + B) (C + D)
  have hlo_lt_hi : lo < hi := by
    simp only [lo, hi, A, B, C, D, max_lt_iff, lt_min_iff, abs_lt]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hlo_nn : 0 ≤ lo := le_trans (abs_nonneg (A - B)) (le_max_left _ _)
  let s : ℝ := (lo + hi) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hlo_lt_s : lo < s := by dsimp only [s]; linarith
  have hs_lt_hi : s < hi := by dsimp only [s]; linarith
  have hAB_lo : |A - B| < s := lt_of_le_of_lt (le_max_left _ _) hlo_lt_s
  have hCD_lo : |C - D| < s := lt_of_le_of_lt (le_max_right _ _) hlo_lt_s
  have hAB_hi : s < A + B := lt_of_lt_of_le hs_lt_hi (min_le_left _ _)
  have hCD_hi : s < C + D := lt_of_lt_of_le hs_lt_hi (min_le_right _ _)
  have hAB_1 : 0 < A + B + s := by dsimp only [A, B]; linarith
  have hAB_2 : 0 < A + s - B := by linarith [(abs_lt.mp hAB_lo).1]
  have hAB_3 : 0 < B + s - A := by linarith [(abs_lt.mp hAB_lo).2]
  have hAB_4 : 0 < A + B - s := by linarith
  have hCD_1 : 0 < C + D + s := by dsimp only [C, D]; linarith
  have hCD_2 : 0 < C + s - D := by linarith [(abs_lt.mp hCD_lo).1]
  have hCD_3 : 0 < D + s - C := by linarith [(abs_lt.mp hCD_lo).2]
  have hCD_4 : 0 < C + D - s := by linarith
  let x₁ : ℝ := (s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)
  have hy1_sq_pos : 0 < A ^ 2 - x₁ ^ 2 := by
    have hfac : A ^ 2 - x₁ ^ 2 =
        (A + B + s) * (A + s - B) * (B + s - A) * (A + B - s) / (4 * s ^ 2) := by
      dsimp only [x₁]
      field_simp [hs_pos.ne']
      ring
    rw [hfac]
    exact div_pos (mul_pos (mul_pos (mul_pos hAB_1 hAB_2) hAB_3) hAB_4)
      (mul_pos (by norm_num) (sq_pos_of_pos hs_pos))
  let y₁ : ℝ := Real.sqrt (A ^ 2 - x₁ ^ 2)
  have hy1_pos : 0 < y₁ := Real.sqrt_pos.mpr hy1_sq_pos
  have hy1_sq : y₁ ^ 2 = A ^ 2 - x₁ ^ 2 := Real.sq_sqrt hy1_sq_pos.le
  let x₃ : ℝ := (D ^ 2 - C ^ 2 - s ^ 2) / (2 * s)
  have hz3_sq_pos : 0 < C ^ 2 - x₃ ^ 2 := by
    have hfac : C ^ 2 - x₃ ^ 2 =
        (C + D + s) * (C + s - D) * (D + s - C) * (C + D - s) / (4 * s ^ 2) := by
      dsimp only [x₃]
      field_simp [hs_pos.ne']
      ring
    rw [hfac]
    exact div_pos (mul_pos (mul_pos (mul_pos hCD_1 hCD_2) hCD_3) hCD_4)
      (mul_pos (by norm_num) (sq_pos_of_pos hs_pos))
  let z₃ : ℝ := -Real.sqrt (C ^ 2 - x₃ ^ 2)
  have hz3_neg : z₃ < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hz3_sq_pos)
  have hz3_sq : z₃ ^ 2 = C ^ 2 - x₃ ^ 2 := by
    dsimp only [z₃]
    rw [neg_sq]
    exact Real.sq_sqrt hz3_sq_pos.le
  let n₁ : Point := ![x₁, y₁, 0]
  let n₂ : Point := ![s - x₁, -y₁, 0]
  let n₃ : Point := ![x₃, 0, z₃]
  have hΔ_eq : n₁ ⬝ᵥ (n₂ ⨯₃ n₃) = -(s * y₁ * z₃) := by
    simp [n₁, n₂, n₃, dotProduct, cross_apply, Fin.sum_univ_three]
    ring
  let Δ : ℝ := n₁ ⬝ᵥ (n₂ ⨯₃ n₃)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    rw [hΔ_eq]
    have hneg : s * y₁ * z₃ < 0 := mul_neg_of_pos_of_neg (mul_pos hs_pos hy1_pos) hz3_neg
    linarith
  let t : ℝ := (Real.sqrt Δ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hΔ_pos)
  have ht_sq : t * t * Δ = 1 := by
    have hsq : t ^ 2 * Δ = 1 := by
      dsimp only [t]
      rw [inv_pow, Real.sq_sqrt hΔ_pos.le, inv_mul_cancel₀ hΔ_pos.ne']
    linarith
  let u : Point := t • (n₂ ⨯₃ n₃)
  let v : Point := t • (n₃ ⨯₃ n₁)
  let w : Point := t • (n₁ ⨯₃ n₂)
  have hvw : v ⨯₃ w = n₁ := by
    dsimp only [v, w]
    rw [LinearMap.map_smul₂, LinearMap.map_smul, dual_cross_1, smul_smul, smul_smul]
    have h1 : t * t * (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) = 1 := ht_sq
    rw [h1, one_smul]
  have hwu : w ⨯₃ u = n₂ := by
    dsimp only [w, u]
    rw [LinearMap.map_smul₂, LinearMap.map_smul, dual_cross_2, smul_smul, smul_smul]
    have h1 : t * t * (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) = 1 := ht_sq
    rw [h1, one_smul]
  have huv : u ⨯₃ v = n₃ := by
    dsimp only [u, v]
    rw [LinearMap.map_smul₂, LinearMap.map_smul, dual_cross_3, smul_smul, smul_smul]
    have h1 : t * t * (n₁ ⬝ᵥ (n₂ ⨯₃ n₃)) = 1 := ht_sq
    rw [h1, one_smul]
  have hdet : u ⬝ᵥ (v ⨯₃ w) ≠ 0 := by
    rw [hvw]
    dsimp only [u]
    rw [smul_dotProduct, dotProduct_comm]
    exact mul_ne_zero ht_pos.ne' hΔ_pos.ne'
  have hdot1 : n₁ ⬝ᵥ n₁ = A ^ 2 := by
    simp only [n₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h : x₁ * x₁ + y₁ * y₁ + 0 * 0 = x₁ ^ 2 + y₁ ^ 2 := by ring
    linarith [hy1_sq]
  have hdot2 : n₂ ⬝ᵥ n₂ = B ^ 2 := by
    simp only [n₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx1s : 2 * s * x₁ = s ^ 2 + A ^ 2 - B ^ 2 := by
      dsimp only [x₁]; field_simp [hs_pos.ne']
    have h : (s - x₁) * (s - x₁) + -y₁ * -y₁ + 0 * 0 = s ^ 2 - 2 * s * x₁ + (x₁ ^ 2 + y₁ ^ 2) := by
      ring
    linarith [hy1_sq, hx1s]
  have hdot3 : n₃ ⬝ᵥ n₃ = C ^ 2 := by
    simp only [n₃, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h : x₃ * x₃ + 0 * 0 + z₃ * z₃ = x₃ ^ 2 + z₃ ^ 2 := by ring
    linarith [hz3_sq]
  have hdot4 : (n₁ + n₂ + n₃) ⬝ᵥ (n₁ + n₂ + n₃) = D ^ 2 := by
    simp only [n₁, n₂, n₃, dotProduct, Fin.sum_univ_three, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx3s : 2 * s * x₃ = D ^ 2 - C ^ 2 - s ^ 2 := by
      dsimp only [x₃]; field_simp [hs_pos.ne']
    have h : (x₁ + (s - x₁) + x₃) * (x₁ + (s - x₁) + x₃) +
        (y₁ + -y₁ + 0) * (y₁ + -y₁ + 0) + (0 + 0 + z₃) * (0 + 0 + z₃) =
        s ^ 2 + 2 * s * x₃ + (x₃ ^ 2 + z₃ ^ 2) := by ring
    linarith [hz3_sq, hx3s]
  refine ⟨u, v, w, hdet, ?_, ?_, ?_, ?_⟩
  · rw [faceArea, sub_zero, sub_zero, hvw, length, hdot1, Real.sqrt_sq (by dsimp only [A]; linarith)]
    dsimp only [A]; ring
  · rw [faceArea, sub_zero, sub_zero, hwu, length, hdot2, Real.sqrt_sq (by dsimp only [B]; linarith)]
    dsimp only [B]; ring
  · rw [faceArea, sub_zero, sub_zero, huv, length, hdot3, Real.sqrt_sq (by dsimp only [C]; linarith)]
    dsimp only [C]; ring
  · rw [faceArea, sub_cross_sub, hvw, hwu, huv, length, hdot4,
      Real.sqrt_sq (by dsimp only [D]; linarith)]
    dsimp only [D]; ring

theorem realizes_iff (a b c d : ℝ) :
    Realizes a b c d ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        a < b + c + d ∧ b < a + c + d ∧ c < a + b + d ∧ d < a + b + c :=
  ⟨realizes_mp, fun ⟨ha, hb, hc, hd, hta, htb, htc, htd⟩ =>
    realizes_mpr ha hb hc hd hta htb htc htd⟩

end Mo284119Part1

namespace Mo284119Part2

open Real Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_284119.DiskCDF OMA.S_mo_284119.DiskWedge OMA.S_mo_284119.DiskOtherPieces

/-- Radial distance from `(-r, 0)` to the unit circle along angle `u`. -/
noncomputable def ρMax (r u : ℝ) : ℝ :=
  r * cos u + √(1 - (r * sin u) ^ 2)

lemma abs_mul_sin_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    |r * sin u| < 1 := by
  rw [abs_mul, abs_of_nonneg hr0]
  calc r * |sin u| ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one u) hr0
    _ = r := mul_one r
    _ < 1 := hr1

lemma one_sub_rsin_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    0 < 1 - (r * sin u) ^ 2 := by
  have h := abs_mul_sin_lt_one hr0 hr1 u
  have hsq : (r * sin u) ^ 2 < 1 := by
    nlinarith [abs_lt.mp h]
  linarith

lemma rcos_lt_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    |r * cos u| < √(1 - (r * sin u) ^ 2) := by
  have h1 : (r * cos u) ^ 2 < 1 - (r * sin u) ^ 2 := by
    have htrig : (r * cos u) ^ 2 + (r * sin u) ^ 2 = r ^ 2 := by
      have := cos_sq_add_sin_sq u
      nlinarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) h1

lemma ρMax_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    0 < ρMax r u := by
  unfold ρMax
  have h := rcos_lt_sqrt hr0 hr1 u
  linarith [(abs_lt.mp h).1]

lemma rcos_sub_sqrt_neg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    r * cos u - √(1 - (r * sin u) ^ 2) < 0 := by
  have h := rcos_lt_sqrt hr0 hr1 u
  linarith [(abs_lt.mp h).2]

lemma continuous_ρMax (r : ℝ) : Continuous (ρMax r) := by
  unfold ρMax
  fun_prop

lemma polar_disk_iff {r ρ u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : 0 < ρ) :
    (ρ * cos u - r) ^ 2 + (ρ * sin u) ^ 2 ≤ 1 ↔ ρ ≤ ρMax r u := by
  have hpos := one_sub_rsin_sq_pos hr0 hr1 u
  have hsq_eq : (ρ * cos u - r) ^ 2 + (ρ * sin u) ^ 2 - 1 =
      (ρ - r * cos u) ^ 2 - (1 - (r * sin u) ^ 2) := by
    have htrig := cos_sq_add_sin_sq u
    calc (ρ * cos u - r) ^ 2 + (ρ * sin u) ^ 2 - 1
        = ρ ^ 2 * (cos u ^ 2 + sin u ^ 2) - 2 * r * ρ * cos u + r ^ 2 - 1 := by ring
      _ = ρ ^ 2 * 1 - 2 * r * ρ * cos u + r ^ 2 * (cos u ^ 2 + sin u ^ 2) - 1 := by
          rw [htrig]; ring
      _ = (ρ - r * cos u) ^ 2 - (1 - (r * sin u) ^ 2) := by ring
  set s := √(1 - (r * sin u) ^ 2)
  have hs_sq : s ^ 2 = 1 - (r * sin u) ^ 2 := Real.sq_sqrt hpos.le
  have hfac : (ρ - r * cos u) ^ 2 - (1 - (r * sin u) ^ 2) =
      (ρ - (r * cos u + s)) * (ρ - (r * cos u - s)) := by
    rw [← hs_sq]; ring
  have h2pos : 0 < ρ - (r * cos u - s) := by
    linarith [rcos_sub_sqrt_neg hr0 hr1 u]
  constructor
  · intro h
    have hmul : (ρ - (r * cos u + s)) * (ρ - (r * cos u - s)) ≤ 0 := by
      rw [← hfac, ← hsq_eq]; linarith
    have hle : ρ - (r * cos u + s) ≤ 0 := nonpos_of_mul_nonpos_left hmul h2pos
    unfold ρMax; linarith
  · intro h
    have hle : ρ - (r * cos u + s) ≤ 0 := by unfold ρMax at h; linarith
    have hmul : (ρ - (r * cos u + s)) * (ρ - (r * cos u - s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle h2pos.le
    rw [← hfac, ← hsq_eq] at hmul
    linarith

lemma hasDerivAt_cap {v : ℝ} (hv : |v| < 1) :
    HasDerivAt cap (√(1 - v ^ 2)) v := by
  have hv_lo : -1 < v := (abs_lt.mp hv).1
  have hv_hi : v < 1 := (abs_lt.mp hv).2
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have hs_pos : 0 < √(1 - v ^ 2) := Real.sqrt_pos.mpr h1
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * v) v := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have hsub := (hasDerivAt_const v (1 : ℝ)).sub hp
    have hval : (0 : ℝ) - 2 * v = -2 * v := by ring
    rwa [hval] at hsub
  have hsqrt : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) ((-2 * v) / (2 * √(1 - v ^ 2))) v :=
    hinner.sqrt h1.ne'
  have hprod : HasDerivAt (fun t : ℝ => t * √(1 - t ^ 2))
      (1 * √(1 - v ^ 2) + v * ((-2 * v) / (2 * √(1 - v ^ 2)))) v :=
    (hasDerivAt_id v).mul hsqrt
  have harcsin : HasDerivAt arcsin (1 / √(1 - v ^ 2)) v :=
    Real.hasDerivAt_arcsin hv_lo.ne' hv_hi.ne
  have hsum : HasDerivAt cap
      ((1 * √(1 - v ^ 2) + v * ((-2 * v) / (2 * √(1 - v ^ 2))) + 1 / √(1 - v ^ 2)) / 2) v :=
    (hprod.add harcsin).div_const 2
  have hval : (1 * √(1 - v ^ 2) + v * ((-2 * v) / (2 * √(1 - v ^ 2))) + 1 / √(1 - v ^ 2)) / 2 =
      √(1 - v ^ 2) := by
    have hsq : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1.le
    field_simp [hs_pos.ne']
    nlinarith [hsq]
  rwa [hval] at hsum

lemma cap_zero : cap 0 = 0 := by
  simp [cap]

lemma cap_nonneg {v : ℝ} (hv0 : 0 ≤ v) : 0 ≤ cap v := by
  unfold cap
  have h1 : 0 ≤ v * √(1 - v ^ 2) := mul_nonneg hv0 (Real.sqrt_nonneg _)
  have h2 : 0 ≤ arcsin v := Real.arcsin_nonneg.mpr hv0
  linarith

lemma hasDerivAt_F_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    HasDerivAt (F r) ((ρMax r u) ^ 2 / 2) u := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
  have hsc : HasDerivAt (fun t : ℝ => sin t * cos t) (cos u * cos u + sin u * (-sin u)) u :=
    (hasDerivAt_sin u).mul (hasDerivAt_cos u)
  have h2 : HasDerivAt (fun t : ℝ => r ^ 2 * (sin t * cos t) / 2)
      (r ^ 2 * (cos u * cos u + sin u * (-sin u)) / 2) u :=
    (hsc.const_mul (r ^ 2)).div_const 2
  have hv : |r * sin u| < 1 := abs_mul_sin_lt_one hr0 hr1 u
  have h3 : HasDerivAt (fun t : ℝ => cap (r * sin t))
      (√(1 - (r * sin u) ^ 2) * (r * cos u)) u := by
    change HasDerivAt (cap ∘ fun t : ℝ => r * sin t) _ u
    exact (hasDerivAt_cap hv).comp u ((hasDerivAt_sin u).const_mul r)
  have htot : HasDerivAt (F r)
      (1 / 2 + r ^ 2 * (cos u * cos u + sin u * (-sin u)) / 2 +
        √(1 - (r * sin u) ^ 2) * (r * cos u)) u :=
    (h1.add h2).add h3
  have hval : 1 / 2 + r ^ 2 * (cos u * cos u + sin u * (-sin u)) / 2 +
      √(1 - (r * sin u) ^ 2) * (r * cos u) = (ρMax r u) ^ 2 / 2 := by
    unfold ρMax
    have hsq : √(1 - (r * sin u) ^ 2) ^ 2 = 1 - (r * sin u) ^ 2 :=
      Real.sq_sqrt (one_sub_rsin_sq_pos hr0 hr1 u).le
    have htrig := cos_sq_add_sin_sq u
    nlinarith [hsq, htrig]
  rwa [hval] at htot

lemma hasDerivAt_F_radius {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    HasDerivAt (fun t : ℝ => F t u) (sin u * ρMax r u) r := by
  have h1 : HasDerivAt (fun _ : ℝ => u / 2) 0 r := hasDerivAt_const r (u / 2)
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (sin u * cos u) / 2)
      ((2 * r) * (sin u * cos u) / 2) r :=
    (hp.mul_const (sin u * cos u)).div_const 2
  have hv : |r * sin u| < 1 := abs_mul_sin_lt_one hr0 hr1 u
  have h3 : HasDerivAt (fun t : ℝ => cap (t * sin u))
      (√(1 - (r * sin u) ^ 2) * (1 * sin u)) r := by
    change HasDerivAt (cap ∘ fun t : ℝ => t * sin u) _ r
    exact (hasDerivAt_cap hv).comp r ((hasDerivAt_id r).mul_const (sin u))
  have htot : HasDerivAt (fun t : ℝ => F t u)
      (0 + (2 * r) * (sin u * cos u) / 2 + √(1 - (r * sin u) ^ 2) * (1 * sin u)) r :=
    (h1.add h2).add h3
  have hval : 0 + (2 * r) * (sin u * cos u) / 2 + √(1 - (r * sin u) ^ 2) * (1 * sin u) =
      sin u * ρMax r u := by
    unfold ρMax; ring
  rwa [hval] at htot

lemma F_zero (r : ℝ) : F r 0 = 0 := by
  simp [F, cap]

lemma F_pi (r : ℝ) : F r π = π / 2 := by
  simp [F, cap]

lemma F_add_F_pi_sub (r x : ℝ) :
    F r x + F r (π - x) = π / 2 + 2 * cap (r * sin x) := by
  simp only [F, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

lemma F_strictMono_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    StrictMono (F r) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_F_angle hr0 hr1 u).deriv]
  exact div_pos (sq_pos_of_pos (ρMax_pos hr0 hr1 u)) two_pos

lemma F_strictMonoOn_radius {u : ℝ} (hu0 : 0 < u) (hu1 : u < π) :
    StrictMonoOn (fun r => F r u) (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · intro r hr
    exact (hasDerivAt_F_radius hr.1 hr.2 u).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ico] at hr
    rw [(hasDerivAt_F_radius hr.1.le hr.2 u).deriv]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hu1) (ρMax_pos hr.1.le hr.2 u)

lemma F_ge_half_angle {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u < π) :
    u / 2 ≤ F r u := by
  have h0 : F 0 u = u / 2 := by simp [F, cap]
  rw [← h0]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact le_rfl
  · exact (F_strictMonoOn_radius hu0 hu1 ⟨le_rfl, zero_lt_one⟩ ⟨hr0, hr1⟩ hrpos).le

lemma intervalIntegral_rhoMax_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, (ρMax r u) ^ 2 / 2 = F r x := by
  have hcont : Continuous (fun u : ℝ => (ρMax r u) ^ 2 / 2) :=
    ((continuous_ρMax r).pow 2).div_const 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F r) (f' := fun u => (ρMax r u) ^ 2 / 2)
    (fun u _ => hasDerivAt_F_angle hr0 hr1 u)
    (hcont.intervalIntegrable 0 x)
  rw [F_zero, sub_zero] at h
  exact h

lemma measurable_polarCoord_toFun : Measurable (polarCoord : ℝ × ℝ → ℝ × ℝ) := by
  have h1 : Measurable (fun q : ℝ × ℝ => √(q.1 ^ 2 + q.2 ^ 2)) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have h2 : Measurable (fun q : ℝ × ℝ => Complex.arg (Complex.equivRealProd.symm q)) :=
    Complex.measurable_arg.comp Complex.equivRealProdCLM.symm.continuous.measurable
  exact h1.prodMk h2

/-- Polar-coordinate computation of `volume (wedge r x)`. -/
lemma volume_wedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x ≤ π) :
    volume (wedge r x) = ENNReal.ofReal (F r x) := by
  set W' : Set (ℝ × ℝ) :=
    {w | (w.1 - r) ^ 2 + w.2 ^ 2 ≤ 1 ∧ ∃ ρ > 0, ∃ u ∈ Ioo (0 : ℝ) x, w = (ρ * cos u, ρ * sin u)}
  set S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) x ∧ p.1 ∈ Ioc (0 : ℝ) (ρMax r p.2)}
  have hS_sub : S ⊆ polarCoord.target := by
    rintro ⟨ρ, u⟩ ⟨hu, hρ⟩
    exact ⟨hρ.1, lt_trans (neg_lt_zero.mpr pi_pos) hu.1, lt_of_lt_of_le hu.2 hx1⟩
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) x} :=
      measurableSet_Ioo.preimage measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ ρMax r p.2} :=
      measurableSet_le measurable_fst ((continuous_ρMax r).measurable.comp measurable_snd)
    exact h1.inter (h2.inter h3)
  have hW'_eq : W' = polarCoord.source ∩ polarCoord ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨hdisk, ρ, hρ, u, hu, rfl⟩
      have hp_t : (ρ, u) ∈ polarCoord.target :=
        ⟨hρ, lt_trans (neg_lt_zero.mpr pi_pos) hu.1, lt_of_lt_of_le hu.2 hx1⟩
      have hsrc : polarCoord.symm (ρ, u) ∈ polarCoord.source := polarCoord.map_target hp_t
      have hpc : polarCoord (polarCoord.symm (ρ, u)) = (ρ, u) := polarCoord.right_inv hp_t
      refine ⟨hsrc, ?_⟩
      change polarCoord (polarCoord.symm (ρ, u)) ∈ S
      rw [hpc]
      exact ⟨hu, hρ, (polar_disk_iff hr0 hr1 hρ).mp hdisk⟩
    · rintro ⟨hsrc, hmem⟩
      set p := polarCoord w
      have hp_eq : polarCoord.symm p = w := polarCoord.left_inv hsrc
      have hρ : 0 < p.1 := hmem.2.1
      have hu : p.2 ∈ Ioo (0 : ℝ) x := hmem.1
      have hρle : p.1 ≤ ρMax r p.2 := hmem.2.2
      have hw : w = (p.1 * cos p.2, p.1 * sin p.2) := hp_eq.symm
      refine ⟨?_, p.1, hρ, p.2, hu, hw⟩
      rw [hw]
      exact (polar_disk_iff hr0 hr1 hρ).mpr hρle
  have hW'_meas : MeasurableSet W' := by
    rw [hW'_eq]
    exact polarCoord.open_source.measurableSet.inter (hS_meas.preimage measurable_polarCoord_toFun)
  have htrans : wedge r x = (fun z : ℝ × ℝ => z + (r, 0)) ⁻¹' W' := by
    ext ⟨z₁, z₂⟩
    simp only [wedge, W', mem_preimage, mem_ofPred_eq, Prod.mk_add_mk, add_zero,
      add_sub_cancel_right]
    constructor
    · rintro ⟨hd, ρ, hρ, u, hu, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact ⟨hd, ρ, hρ, u, hu, Prod.ext (by linarith) h2⟩
    · rintro ⟨hd, ρ, hρ, u, hu, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact ⟨hd, ρ, hρ, u, hu, Prod.ext (by linarith) h2⟩
  have hvol_eq : volume (wedge r x) = volume W' := by
    rw [htrans]
    exact (measurePreserving_add_right volume (r, 0)).measure_preimage hW'_meas.nullMeasurableSet
  rw [hvol_eq, ← lintegral_indicator_one hW'_meas, ← lintegral_comp_polarCoord_symm]
  have hfun_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • W'.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) =
        S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) p := by
    intro p hp
    have hiff : polarCoord.symm p ∈ W' ↔ p ∈ S := by
      rw [hW'_eq]
      simp only [mem_inter_iff, mem_preimage, polarCoord.map_target hp, polarCoord.right_inv hp,
        true_and]
    by_cases hmem : p ∈ S
    · simp only [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem, Pi.one_apply,
        smul_eq_mul, mul_one]
    · simp only [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem,
        smul_eq_mul, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hfun_eq]
  rw [setLIntegral_indicator hS_meas, inter_eq_left.mpr hS_sub]
  rw [← lintegral_indicator hS_meas]
  have hmeas_ind : Measurable (S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1)) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).indicator hS_meas
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_ind.aemeasurable]
  have hinner : ∀ u : ℝ,
      ∫⁻ ρ : ℝ, S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (ρ, u) =
        (Ioo (0 : ℝ) x).indicator (fun t => ENNReal.ofReal ((ρMax r t) ^ 2 / 2)) u := by
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) x
    · simp only [indicator_of_mem hu]
      have hslice : ∀ ρ : ℝ,
          S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (ρ, u) =
            (Ioc (0 : ℝ) (ρMax r u)).indicator (fun ρ => ENNReal.ofReal ρ) ρ := by
        intro ρ
        by_cases hρ : ρ ∈ Ioc (0 : ℝ) (ρMax r u)
        · have : (ρ, u) ∈ S := ⟨hu, hρ⟩
          simp [this, hρ]
        · have : (ρ, u) ∉ S := fun h => hρ h.2
          simp [this, hρ]
      simp_rw [hslice]
      rw [lintegral_indicator measurableSet_Ioc]
      have hρpos := ρMax_pos hr0 hr1 u
      have hint_id : ∫ ρ in (0 : ℝ)..ρMax r u, ρ = (ρMax r u) ^ 2 / 2 := by
        simp [integral_id]
      rw [← hint_id, intervalIntegral.integral_of_le hρpos.le]
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact continuous_id.integrableOn_Ioc
      · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun ρ hρ => hρ.1.le)
    · simp only [indicator_of_notMem hu]
      have hslice : ∀ ρ : ℝ, S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) (ρ, u) = 0 := by
        intro ρ
        have : (ρ, u) ∉ S := fun h => hu h.1
        simp [this]
      simp [hslice]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  have hIoo_Ioc : (Ioo (0 : ℝ) x : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) x := Ioo_ae_eq_Ioc
  rw [setLIntegral_congr hIoo_Ioc]
  rw [← intervalIntegral_rhoMax_sq hr0 hr1 x, intervalIntegral.integral_of_le hx0.le]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (((continuous_ρMax r).pow 2).div_const 2).integrableOn_Ioc
  · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u _ => by positivity)

lemma volume_real_wedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x ≤ π) :
    volume.real (wedge r x) = F r x := by
  rw [Measure.real, volume_wedge hr0 hr1 hx0 hx1]
  have hFnn : 0 ≤ F r x := by
    rw [← F_zero r]
    exact (F_strictMono_angle hr0 hr1 hx0).le
  exact ENNReal.toReal_ofReal hFnn

lemma measurableSet_wedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (_hx0 : 0 < x) (hx1 : x ≤ π) :
    MeasurableSet (wedge r x) := by
  set W' : Set (ℝ × ℝ) :=
    {w | (w.1 - r) ^ 2 + w.2 ^ 2 ≤ 1 ∧ ∃ ρ > 0, ∃ u ∈ Ioo (0 : ℝ) x, w = (ρ * cos u, ρ * sin u)}
  set S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) x ∧ p.1 ∈ Ioc (0 : ℝ) (ρMax r p.2)}
  have hS_meas : MeasurableSet S := by
    exact (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_le measurable_fst ((continuous_ρMax r).measurable.comp measurable_snd)))
  have hW'_eq : W' = polarCoord.source ∩ polarCoord ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨hdisk, ρ, hρ, u, hu, rfl⟩
      have hp_t : (ρ, u) ∈ polarCoord.target :=
        ⟨hρ, lt_trans (neg_lt_zero.mpr pi_pos) hu.1, lt_of_lt_of_le hu.2 hx1⟩
      refine ⟨polarCoord.map_target hp_t, ?_⟩
      change polarCoord (polarCoord.symm (ρ, u)) ∈ S
      rw [polarCoord.right_inv hp_t]
      exact ⟨hu, hρ, (polar_disk_iff hr0 hr1 hρ).mp hdisk⟩
    · rintro ⟨hsrc, hmem⟩
      set p := polarCoord w
      have hw : w = (p.1 * cos p.2, p.1 * sin p.2) := (polarCoord.left_inv hsrc).symm
      refine ⟨?_, p.1, hmem.2.1, p.2, hmem.1, hw⟩
      rw [hw]
      exact (polar_disk_iff hr0 hr1 hmem.2.1).mpr hmem.2.2
  have hW'_meas : MeasurableSet W' := by
    rw [hW'_eq]
    exact polarCoord.open_source.measurableSet.inter (hS_meas.preimage measurable_polarCoord_toFun)
  have htrans : wedge r x = (fun z : ℝ × ℝ => z + (r, 0)) ⁻¹' W' := by
    ext ⟨z₁, z₂⟩
    simp only [wedge, W', mem_preimage, mem_ofPred_eq, Prod.mk_add_mk, add_zero,
      add_sub_cancel_right]
    constructor
    · rintro ⟨hd, ρ, hρ, u, hu, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact ⟨hd, ρ, hρ, u, hu, Prod.ext (by linarith) h2⟩
    · rintro ⟨hd, ρ, hρ, u, hu, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact ⟨hd, ρ, hρ, u, hu, Prod.ext (by linarith) h2⟩
  rw [htrans]
  exact hW'_meas.preimage (measurable_id.add_const (r, 0))

/-- Measure of the closed disk of radius `R ≥ 0` is `π * R^2`. -/
lemma volume_closedDisk {R : ℝ} (hR : 0 ≤ R) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} = ENNReal.ofReal (π * R ^ 2) := by
  set D : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2}
  have hD_meas : MeasurableSet D :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  rw [← lintegral_indicator_one hD_meas, ← lintegral_comp_polarCoord_symm]
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ Ioo (-π) π
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hS_sub : S ⊆ polarCoord.target := prod_mono Ioc_subset_Ioi_self Subset.rfl
  have hfun_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) =
        S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) p := by
    intro p hp
    have hiff : polarCoord.symm p ∈ D ↔ p ∈ S := by
      simp only [D, S, polarCoord_symm_apply, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ioo]
      have hsq : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
        have := cos_sq_add_sin_sq p.2; nlinarith
      rw [hsq]
      have hp1 : 0 < p.1 := hp.1
      constructor
      · intro h
        exact ⟨⟨hp1, by nlinarith⟩, hp.2⟩
      · rintro ⟨⟨_, hle⟩, _⟩
        nlinarith
    by_cases hmem : p ∈ S
    · simp only [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem, Pi.one_apply,
        smul_eq_mul, mul_one]
    · simp only [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem,
        smul_eq_mul, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hfun_eq]
  rw [setLIntegral_indicator hS_meas, inter_eq_left.mpr hS_sub]
  dsimp only [S]
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm (fun q : ℝ × ℝ => ENNReal.ofReal q.1)
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).aemeasurable]
  have hinner : ∫⁻ ρ in Ioc (0 : ℝ) R, ENNReal.ofReal ρ = ENNReal.ofReal (R ^ 2 / 2) := by
    have hint : ∫ ρ in (0 : ℝ)..R, ρ = R ^ 2 / 2 := by simp [integral_id]
    rw [← hint, intervalIntegral.integral_of_le hR]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact continuous_id.integrableOn_Ioc
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun ρ hρ => hρ.1.le)
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma volume_disk : volume disk = ENNReal.ofReal π := by
  have h := volume_closedDisk (R := 1) zero_le_one
  simpa [disk] using h

lemma volume_real_disk : volume.real disk = π := by
  rw [Measure.real, volume_disk, ENNReal.toReal_ofReal pi_pos.le]

lemma measurePreserving_reflect :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1, -z.2)) volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

lemma volume_reflectedWedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x ≤ π) :
    volume (reflectedWedge r x) = ENNReal.ofReal (F r x) := by
  rw [reflectedWedge, measurePreserving_reflect.measure_preimage
    (measurableSet_wedge hr0 hr1 hx0 hx1).nullMeasurableSet]
  exact volume_wedge hr0 hr1 hx0 hx1

lemma measurableSet_reflectedWedge {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x ≤ π) :
    MeasurableSet (reflectedWedge r x) :=
  (measurableSet_wedge hr0 hr1 hx0 hx1).preimage (measurable_fst.prodMk measurable_snd.neg)

lemma volume_centerRay (r : ℝ) : volume (centerRay r) = 0 := by
  have hsub : centerRay r ⊆ (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    intro p hp; exact ⟨trivial, hp.1⟩
  have hzero : volume ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact measure_mono_null hsub hzero

lemma wedge_snd_pos {r x : ℝ} (hx1 : x ≤ π) {z : ℝ × ℝ} (hz : z ∈ wedge r x) : 0 < z.2 := by
  rcases hz with ⟨_, ρ, hρ, u, hu, rfl⟩
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_of_lt_of_le hu.2 hx1))

lemma reflectedWedge_snd_neg {r x : ℝ} (hx1 : x ≤ π) {z : ℝ × ℝ} (hz : z ∈ reflectedWedge r x) :
    z.2 < 0 := by
  have h := wedge_snd_pos hx1 hz
  simpa using h

lemma volume_inwardWedge {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ π) (hb0 : 0 < b) (hb1 : b ≤ π) :
    volume (inwardWedge r a b) = ENNReal.ofReal (F r a + F r b) := by
  unfold inwardWedge
  have hdisj1 : Disjoint (wedge r a) (reflectedWedge r b) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    linarith [wedge_snd_pos ha1 hz1, reflectedWedge_snd_neg hb1 hz2]
  have hnull : volume (centerRay r) = 0 := volume_centerRay r
  have hdrop : volume (wedge r a ∪ reflectedWedge r b ∪ centerRay r) =
      volume (wedge r a ∪ reflectedWedge r b) :=
    le_antisymm
      ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  rw [hdrop,
    measure_union hdisj1 (measurableSet_reflectedWedge hr0 hr1 hb0 hb1),
    volume_wedge hr0 hr1 ha0 ha1, volume_reflectedWedge hr0 hr1 hb0 hb1,
    ← ENNReal.ofReal_add]
  · rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 ha0).le
  · rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 hb0).le

lemma volume_real_inwardWedge {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (ha1 : a ≤ π) (hb0 : 0 < b) (hb1 : b ≤ π) :
    volume.real (inwardWedge r a b) = F r a + F r b := by
  rw [Measure.real, volume_inwardWedge hr0 hr1 ha0 ha1 hb0 hb1]
  have hFa : 0 ≤ F r a := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 ha0).le
  have hFb : 0 ≤ F r b := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 hb0).le
  exact ENNReal.toReal_ofReal (add_nonneg hFa hFb)

lemma wedge_subset_of_le {r x y : ℝ} (hxy : x ≤ y) : wedge r x ⊆ wedge r y := by
  rintro z ⟨hd, ρ, hρ, u, hu, hEq⟩
  exact ⟨hd, ρ, hρ, u, ⟨hu.1, lt_of_lt_of_le hu.2 hxy⟩, hEq⟩

lemma volume_real_upperPiece {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < π) :
    volume.real (upperPiece r a b) = F r (π - b) - F r a := by
  unfold upperPiece
  have hsub : wedge r a ⊆ wedge r (π - b) := wedge_subset_of_le (by linarith)
  have hmeas : MeasurableSet (wedge r a) := measurableSet_wedge hr0 hr1 ha0 (by linarith)
  have hfin : volume (wedge r a) ≠ ⊤ := by
    rw [volume_wedge hr0 hr1 ha0 (by linarith)]; exact ENNReal.ofReal_ne_top
  rw [Measure.real, measure_sdiff hsub hmeas.nullMeasurableSet hfin]
  rw [volume_wedge hr0 hr1 (by linarith) (by linarith), volume_wedge hr0 hr1 ha0 (by linarith)]
  have hFa : 0 ≤ F r a := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 ha0).le
  have hFlt : F r a ≤ F r (π - b) := (F_strictMono_angle hr0 hr1 (by linarith : a < π - b)).le
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal hFlt) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_trans hFa hFlt), ENNReal.toReal_ofReal hFa]

lemma volume_real_lowerPiece {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < π) :
    volume.real (lowerPiece r a b) = F r (π - a) - F r b := by
  unfold lowerPiece
  have hsub : reflectedWedge r b ⊆ reflectedWedge r (π - a) :=
    preimage_mono (wedge_subset_of_le (by linarith))
  have hmeas : MeasurableSet (reflectedWedge r b) :=
    measurableSet_reflectedWedge hr0 hr1 hb0 (by linarith)
  have hfin : volume (reflectedWedge r b) ≠ ⊤ := by
    rw [volume_reflectedWedge hr0 hr1 hb0 (by linarith)]; exact ENNReal.ofReal_ne_top
  rw [Measure.real, measure_sdiff hsub hmeas.nullMeasurableSet hfin]
  rw [volume_reflectedWedge hr0 hr1 (by linarith) (by linarith),
    volume_reflectedWedge hr0 hr1 hb0 (by linarith)]
  have hFb : 0 ≤ F r b := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 hb0).le
  have hFlt : F r b ≤ F r (π - a) := (F_strictMono_angle hr0 hr1 (by linarith : b < π - a)).le
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal hFlt) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_trans hFb hFlt), ENNReal.toReal_ofReal hFb]

lemma inwardWedge_subset_disk (r a b : ℝ) : inwardWedge r a b ⊆ disk := by
  rintro p ((hp | hp) | hp)
  · exact hp.1
  · simpa [disk, reflectedWedge, wedge] using hp.1
  · simp only [disk, mem_ofPred_eq, hp.1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact hp.2.2

lemma volume_real_oppositePiece {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < π) :
    volume.real (oppositePiece r a b) = π - (F r (π - b) + F r (π - a)) := by
  unfold oppositePiece
  have hsub : inwardWedge r (π - b) (π - a) ⊆ disk := inwardWedge_subset_disk _ _ _
  have hmeas_w : MeasurableSet (wedge r (π - b) ∪ reflectedWedge r (π - a)) :=
    (measurableSet_wedge hr0 hr1 (by linarith) (by linarith)).union
      (measurableSet_reflectedWedge hr0 hr1 (by linarith) (by linarith))
  have hnull_c : NullMeasurableSet (centerRay r) volume :=
    NullMeasurableSet.of_null (volume_centerRay r)
  have hmeas : NullMeasurableSet (inwardWedge r (π - b) (π - a)) volume :=
    hmeas_w.nullMeasurableSet.union hnull_c
  have hfin : volume (inwardWedge r (π - b) (π - a)) ≠ ⊤ := by
    rw [volume_inwardWedge hr0 hr1 (by linarith) (by linarith) (by linarith) (by linarith)]
    exact ENNReal.ofReal_ne_top
  rw [Measure.real, measure_sdiff hsub hmeas hfin, volume_disk,
    volume_inwardWedge hr0 hr1 (by linarith) (by linarith) (by linarith) (by linarith)]
  have hF1 : F r (π - b) < π / 2 := by
    rw [← F_pi r]; exact F_strictMono_angle hr0 hr1 (by linarith)
  have hF2 : F r (π - a) < π / 2 := by
    rw [← F_pi r]; exact F_strictMono_angle hr0 hr1 (by linarith)
  have hsum_le : F r (π - b) + F r (π - a) ≤ π := by linarith
  have hsum_nn : 0 ≤ F r (π - b) + F r (π - a) := by
    have h1 : 0 ≤ F r (π - b) := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 (by linarith)).le
    have h2 : 0 ≤ F r (π - a) := by rw [← F_zero r]; exact (F_strictMono_angle hr0 hr1 (by linarith)).le
    linarith
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_ofReal hsum_le) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal pi_pos.le, ENNReal.toReal_ofReal hsum_nn]

end Mo284119Part2

namespace Mo284119Part3

open Real Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_284119.DiskRadialLaw

lemma volume_closedDisk {R : ℝ} (hR : 0 ≤ R) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} = ENNReal.ofReal (π * R ^ 2) := by
  set D : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2}
  have hD_meas : MeasurableSet D :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  rw [← lintegral_indicator_one hD_meas, ← lintegral_comp_polarCoord_symm]
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ Ioo (-π) π
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hS_sub : S ⊆ polarCoord.target := prod_mono Ioc_subset_Ioi_self Subset.rfl
  have hfun_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) =
        S.indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1) p := by
    intro p hp
    have hiff : polarCoord.symm p ∈ D ↔ p ∈ S := by
      simp only [D, S, polarCoord_symm_apply, mem_ofPred_eq, mem_prod, mem_Ioc, mem_Ioo]
      have hsq : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
        have := cos_sq_add_sin_sq p.2; nlinarith
      rw [hsq]
      have hp1 : 0 < p.1 := hp.1
      constructor
      · intro h
        exact ⟨⟨hp1, by nlinarith⟩, hp.2⟩
      · rintro ⟨⟨_, hle⟩, _⟩
        nlinarith
    by_cases hmem : p ∈ S
    · simp only [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem, Pi.one_apply,
        smul_eq_mul, mul_one]
    · simp only [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem,
        smul_eq_mul, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hfun_eq]
  rw [setLIntegral_indicator hS_meas, inter_eq_left.mpr hS_sub]
  dsimp only [S]
  rw [Measure.volume_eq_prod, setLIntegral_prod_symm (fun q : ℝ × ℝ => ENNReal.ofReal q.1)
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).aemeasurable]
  have hinner : ∫⁻ ρ in Ioc (0 : ℝ) R, ENNReal.ofReal ρ = ENNReal.ofReal (R ^ 2 / 2) := by
    have hint : ∫ ρ in (0 : ℝ)..R, ρ = R ^ 2 / 2 := by simp [integral_id]
    rw [← hint, intervalIntegral.integral_of_le hR]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact continuous_id.integrableOn_Ioc
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun ρ hρ => hρ.1.le)
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

lemma measurable_radius : Measurable radius :=
  continuous_radius.measurable

lemma disk_eq_closedDisk {R : ℝ} (hR : 0 ≤ R) :
    disk R = {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} := by
  ext z
  simp only [disk, radius, mem_preimage, mem_Iic, mem_ofPred_eq]
  constructor
  · intro h
    have hnn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
    calc z.1 ^ 2 + z.2 ^ 2 = (√(z.1 ^ 2 + z.2 ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg (z.1 ^ 2 + z.2 ^ 2)]
  · intro h
    exact Real.sqrt_le_iff.mpr ⟨hR, h⟩

lemma volume_radialDisk {R : ℝ} (hR : 0 ≤ R) :
    volume (disk R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [disk_eq_closedDisk hR]
  exact volume_closedDisk hR

lemma areaLaw_univ : areaLaw (univ : Set (ℝ × ℝ)) = 1 := by
  simp only [areaLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  rw [volume_radialDisk zero_le_one]
  simp only [one_pow, mul_one]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top

instance isFiniteMeasure_areaLaw : IsFiniteMeasure areaLaw :=
  ⟨by rw [areaLaw_univ]; exact ENNReal.one_lt_top⟩

theorem map_radius_areaLaw :
    Measure.map radius areaLaw = Measure.map Real.sqrt (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (Measure.map radius areaLaw) :=
    Measure.isFiniteMeasure_map areaLaw radius
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply measurable_radius measurableSet_Iic,
    Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic]
  simp only [areaLaw, Measure.smul_apply, Measure.restrict_apply (measurableSet_Iic.preimage measurable_radius),
    Measure.restrict_apply (measurableSet_Iic.preimage Real.continuous_sqrt.measurable), smul_eq_mul]
  by_cases ht0 : t < 0
  · have h1 : radius ⁻¹' Iic t = ∅ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (Real.sqrt_nonneg _)
    have h2 : Real.sqrt ⁻¹' Iic t = ∅ := by
      ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (Real.sqrt_nonneg _)
    simp [h1, h2]
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · have hinter1 : radius ⁻¹' Iic t ∩ disk 1 = disk t := by
        ext z
        simp only [disk, mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h => h.1, fun h => ⟨h, le_trans h ht1⟩⟩
      rw [hinter1, volume_radialDisk ht0, ENNReal.ofReal_mul pi_pos.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      have hsub1 : Ioo (0 : ℝ) (t ^ 2) ⊆ Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 := by
        intro u hu
        refine ⟨?_, hu.1, lt_of_lt_of_le hu.2 (by nlinarith)⟩
        exact Real.sqrt_le_iff.mpr ⟨ht0, hu.2.le⟩
      have hsub2 : Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (t ^ 2) := by
        intro u hu
        refine ⟨hu.2.1, ?_⟩
        exact (Real.sqrt_le_iff.mp hu.1).2
      have hle1 : volume (Ioo (0 : ℝ) (t ^ 2)) ≤ volume (Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1) :=
        measure_mono hsub1
      have hle2 : volume (Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1) ≤ volume (Ioc (0 : ℝ) (t ^ 2)) :=
        measure_mono hsub2
      rw [Real.volume_Ioo, sub_zero] at hle1
      rw [Real.volume_Ioc, sub_zero] at hle2
      exact (le_antisymm hle2 hle1).symm
    · push Not at ht1
      have hinter1 : radius ⁻¹' Iic t ∩ disk 1 = disk 1 := by
        ext z
        simp only [disk, mem_inter_iff, mem_preimage, mem_Iic]
        exact ⟨fun h => h.2, fun h => ⟨le_trans h ht1.le, h⟩⟩
      rw [hinter1, volume_radialDisk zero_le_one]
      simp only [one_pow, mul_one]
      rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top]
      have hinter2 : Real.sqrt ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        intro hu
        have h1 : √u ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hu.2]⟩
        linarith
      rw [hinter2, Real.volume_Ioo]
      simp

lemma measurePreserving_coe_unitAddCircle :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioo (0 : ℝ) 1)) volume := by
  have hres : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hres]
  simpa using AddCircle.measurePreserving_mk (1 : ℝ) 0

theorem measurePreserving_shift_radial
    (shift : ℝ × ℝ → UnitAddCircle) (hshift : Measurable shift) :
    let U := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    MeasurePreserving (fun z : (ℝ × ℝ) × ℝ × ℝ =>
      (radius z.1, shift z.1 + (z.2.1 : UnitAddCircle), shift z.1 + (z.2.2 : UnitAddCircle)))
      (areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume)) := by
  intro U
  let f₁ : (ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × UnitAddCircle × UnitAddCircle :=
    fun z => (z.1, (z.2.1 : UnitAddCircle), (z.2.2 : UnitAddCircle))
  let f₂ : (ℝ × ℝ) × UnitAddCircle × UnitAddCircle → (ℝ × ℝ) × UnitAddCircle × UnitAddCircle :=
    fun z => (z.1, shift z.1 + z.2.1, shift z.1 + z.2.2)
  let f₃ : (ℝ × ℝ) × UnitAddCircle × UnitAddCircle → ℝ × UnitAddCircle × UnitAddCircle :=
    fun z => (radius z.1, z.2.1, z.2.2)
  have hf1 : MeasurePreserving f₁ (areaLaw.prod (U.prod U)) (areaLaw.prod (volume.prod volume)) :=
    (MeasurePreserving.id areaLaw).prod
      (measurePreserving_coe_unitAddCircle.prod measurePreserving_coe_unitAddCircle)
  have hf3 : MeasurePreserving f₃ (areaLaw.prod (volume.prod volume))
      ((Measure.map Real.sqrt U).prod (volume.prod volume)) :=
    MeasurePreserving.prod ⟨measurable_radius, map_radius_areaLaw⟩ (MeasurePreserving.id _)
  have hf2_meas : Measurable f₂ :=
    measurable_fst.prodMk
      (((hshift.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        ((hshift.comp measurable_fst).add (measurable_snd.comp measurable_snd)))
  have hf2 : MeasurePreserving f₂ (areaLaw.prod (volume.prod volume))
      (areaLaw.prod (volume.prod volume)) := by
    refine ⟨hf2_meas, ?_⟩
    set ν : Measure (UnitAddCircle × UnitAddCircle) := volume.prod volume
    ext s hs
    rw [Measure.map_apply hf2_meas hs, Measure.prod_apply (hf2_meas hs), Measure.prod_apply hs]
    refine lintegral_congr fun x => ?_
    have hslice : Prod.mk x ⁻¹' (f₂ ⁻¹' s) =
        (fun p : UnitAddCircle × UnitAddCircle => (shift x + p.1, shift x + p.2)) ⁻¹'
          (Prod.mk x ⁻¹' s) := rfl
    rw [hslice]
    have hmp_add : MeasurePreserving
        (fun p : UnitAddCircle × UnitAddCircle => (shift x + p.1, shift x + p.2)) ν ν :=
      (measurePreserving_add_left volume (shift x)).prod
        (measurePreserving_add_left volume (shift x))
    exact hmp_add.measure_preimage (hs.preimage (measurable_prodMk_left)).nullMeasurableSet
  exact hf3.comp (hf2.comp hf1)

end Mo284119Part3

namespace Mo284119Part4

open Real Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_284119.DiskCDF OMA.S_mo_284119.DiskModel OMA.S_mo_284119.DiskAnswer

lemma continuous_F_uncurry : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
  unfold F cap
  fun_prop

def goodSet (f : ℝ → ℝ) : Set Sample :=
  {z | z ∈ cube ∧ F (f z.1) (π * z.2.1) + F (f z.1) (π * z.2.2) < π / 2}

lemma isOpen_cube : IsOpen cube :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

lemma isOpen_goodSet {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (goodSet f) := by
  have h1 : Continuous (fun z : Sample => F (f z.1) (π * z.2.1)) :=
    continuous_F_uncurry.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))
  have h2 : Continuous (fun z : Sample => F (f z.1) (π * z.2.2)) :=
    continuous_F_uncurry.comp ((hf.comp continuous_fst).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd)))
  exact isOpen_cube.inter (isOpen_lt (h1.add h2) continuous_const)

lemma volume_cube : volume cube = 1 := by
  rw [cube, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo]
  simp

lemma measurePreserving_one_sub :
    MeasurePreserving (fun t : ℝ => 1 - t) volume volume := by
  have heq : (fun t : ℝ => 1 - t) = (fun t : ℝ => (1 : ℝ) + t) ∘ (fun t : ℝ => -t) := by
    ext t; simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)

lemma chance_eq_two_mul_goodSet
    (hrealizes : ∀ r a b : ℝ, 0 ≤ r → r < 1 → 0 < a → 0 < b → a + b < π →
      (realizesCut r a b ↔ F r a + F r b < π / 2))
    (hF_ge : ∀ {r u : ℝ}, 0 ≤ r → r < 1 → 0 < u → u < π → u / 2 ≤ F r u)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mem : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u ∧ f u < 1) :
    chance f = 2 * volume.real (goodSet f) := by
  set E₁ : Set Sample := {z | z ∈ physicalEvent f ∧ z.2.2 < z.2.1}
  set E₂ : Set Sample := {z | z ∈ physicalEvent f ∧ z.2.1 < z.2.2}
  let T : Sample → Sample := fun z => (z.1, 1 - z.2.1, z.2.2)
  let sw : Sample → Sample := fun z => (z.1, z.2.2, z.2.1)
  have hT_mp : MeasurePreserving T volume volume := by
    change MeasurePreserving (Prod.map id (Prod.map (fun t : ℝ => 1 - t) id))
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume))
    exact (MeasurePreserving.id volume).prod
      (measurePreserving_one_sub.prod (MeasurePreserving.id volume))
  have hsw_mp : MeasurePreserving sw volume volume := by
    change MeasurePreserving (Prod.map id Prod.swap)
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume))
    exact (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have hE1_eq : E₁ = T ⁻¹' goodSet f := by
    ext ⟨u, t₁, t₂⟩
    simp only [E₁, physicalEvent, goodSet, T, cube, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨hu, ht1, ht2⟩, _, hcut⟩, hlt⟩
      have hfm := hf_mem u hu
      have hmax : max t₁ t₂ = t₁ := max_eq_left hlt.le
      have hmin : min t₁ t₂ = t₂ := min_eq_right hlt.le
      rw [hmax, hmin] at hcut
      have ha0 : 0 < π * (1 - t₁) := mul_pos pi_pos (by linarith [ht1.2])
      have hb0 : 0 < π * t₂ := mul_pos pi_pos ht2.1
      have hab : π * (1 - t₁) + π * t₂ < π := by nlinarith [pi_pos]
      exact ⟨⟨hu, ⟨by linarith [ht1.2], by linarith [ht1.1]⟩, ht2⟩,
        (hrealizes (f u) (π * (1 - t₁)) (π * t₂) hfm.1 hfm.2 ha0 hb0 hab).mp hcut⟩
    · rintro ⟨⟨hu, ht1', ht2⟩, hFlt⟩
      have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht1'.2], by linarith [ht1'.1]⟩
      have hfm := hf_mem u hu
      have ha0 : 0 < π * (1 - t₁) := mul_pos pi_pos ht1'.1
      have ha1 : π * (1 - t₁) < π := by nlinarith [pi_pos, ht1'.2]
      have hb0 : 0 < π * t₂ := mul_pos pi_pos ht2.1
      have hb1 : π * t₂ < π := by nlinarith [pi_pos, ht2.2]
      have hge1 := hF_ge hfm.1 hfm.2 ha0 ha1
      have hge2 := hF_ge hfm.1 hfm.2 hb0 hb1
      have hlt : t₂ < t₁ := by nlinarith [pi_pos]
      have hmax : max t₁ t₂ = t₁ := max_eq_left hlt.le
      have hmin : min t₁ t₂ = t₂ := min_eq_right hlt.le
      have hab : π * (1 - t₁) + π * t₂ < π := by nlinarith [pi_pos]
      refine ⟨⟨⟨hu, ht1, ht2⟩, hlt.ne', ?_⟩, hlt⟩
      rw [hmax, hmin]
      exact (hrealizes (f u) (π * (1 - t₁)) (π * t₂) hfm.1 hfm.2 ha0 hb0 hab).mpr hFlt
  have hE2_eq : E₂ = sw ⁻¹' E₁ := by
    ext ⟨u, t₁, t₂⟩
    simp only [E₂, E₁, physicalEvent, sw, cube, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨⟨⟨hu, ht1, ht2⟩, hne, hcut⟩, hlt⟩
      refine ⟨⟨⟨hu, ht2, ht1⟩, hne.symm, ?_⟩, hlt⟩
      rwa [max_comm, min_comm]
    · rintro ⟨⟨⟨hu, ht2, ht1⟩, hne, hcut⟩, hlt⟩
      refine ⟨⟨⟨hu, ht1, ht2⟩, hne.symm, ?_⟩, hlt⟩
      rwa [max_comm, min_comm]
  have hunion : physicalEvent f = E₁ ∪ E₂ := by
    ext z
    simp only [E₁, E₂, mem_union, mem_ofPred_eq]
    constructor
    · intro hz
      rcases lt_or_gt_of_ne hz.2.1 with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro z h1 h2
    linarith [h1.2, h2.2]
  have hgood_meas : MeasurableSet (goodSet f) := (isOpen_goodSet hf_cont).measurableSet
  have hE1_meas : MeasurableSet E₁ := by
    rw [hE1_eq]; exact hgood_meas.preimage hT_mp.measurable
  have hE2_meas : MeasurableSet E₂ := by
    rw [hE2_eq]; exact hE1_meas.preimage hsw_mp.measurable
  have hvolE1 : volume E₁ = volume (goodSet f) := by
    rw [hE1_eq]; exact hT_mp.measure_preimage hgood_meas.nullMeasurableSet
  have hvolE2 : volume E₂ = volume (goodSet f) := by
    rw [hE2_eq, hsw_mp.measure_preimage hE1_meas.nullMeasurableSet, hvolE1]
  have hvol_ev : volume (physicalEvent f) = volume (goodSet f) + volume (goodSet f) := by
    rw [hunion, measure_union hdisj hE2_meas, hvolE1, hvolE2]
  have hfin : volume (goodSet f) ≠ ⊤ := by
    have hle : volume (goodSet f) ≤ volume cube := measure_mono (fun z hz => hz.1)
    rw [volume_cube] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [chance, Measure.real, hvol_ev, ENNReal.toReal_add hfin hfin]
  rw [Measure.real]; ring

lemma volume_real_goodSet_eq_iterated_integral {f : ℝ → ℝ} (hf_cont : Continuous f) :
    volume.real (goodSet f) =
      ∫ u in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        if F (f u) (π * x) + F (f u) (π * y) < π / 2 then (1 : ℝ) else 0 := by
  have hgood_meas : MeasurableSet (goodSet f) := (isOpen_goodSet hf_cont).measurableSet
  have hfin_good : volume (goodSet f) < ⊤ := by
    have hle : volume (goodSet f) ≤ volume cube := measure_mono (fun z hz => hz.1)
    rw [volume_cube] at hle
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  let h : Sample → ℝ := (goodSet f).indicator (fun _ => (1 : ℝ))
  have hh_int : Integrable h volume := by
    rw [integrable_indicator_iff hgood_meas]
    exact integrableOn_const hfin_good.ne
  have h1 : volume.real (goodSet f) = ∫ z, h z := by
    change volume.real (goodSet f) = ∫ z, (goodSet f).indicator (1 : Sample → ℝ) z
    exact (integral_indicator_one hgood_meas).symm
  rw [h1]
  have hh_int' : Integrable h (volume.prod (volume : Measure (ℝ × ℝ))) := by
    rwa [← Measure.volume_eq_prod]
  rw [show (volume : Measure Sample) = volume.prod (volume : Measure (ℝ × ℝ)) from
    Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  rw [MeasureTheory.integral_prod h hh_int']
  have hinner_eq : ∀ u : ℝ,
      ∫ p : ℝ × ℝ, h (u, p) ∂volume =
        (Ioo (0 : ℝ) 1).indicator (fun u =>
          ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
            if F (f u) (π * x) + F (f u) (π * y) < π / 2 then (1 : ℝ) else 0) u := by
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hu]
      let g : ℝ × ℝ → ℝ := fun p => h (u, p)
      have hslice_meas : MeasurableSet (Prod.mk u ⁻¹' goodSet f) :=
        hgood_meas.preimage measurable_prodMk_left
      have hslice_sub : Prod.mk u ⁻¹' goodSet f ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
        intro p hp; exact hp.1.2
      have hslice_fin : (volume.prod volume) (Prod.mk u ⁻¹' goodSet f) < ⊤ := by
        have hle : (volume.prod volume) (Prod.mk u ⁻¹' goodSet f) ≤
            (volume.prod volume) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := measure_mono hslice_sub
        rw [Measure.prod_prod, Real.volume_Ioo] at hle
        exact lt_of_le_of_lt hle (by simp)
      have hg_int : Integrable g (volume.prod volume) := by
        have hg_eq : g = (Prod.mk u ⁻¹' goodSet f).indicator (fun _ => (1 : ℝ)) := by
          ext p
          by_cases hp : p ∈ Prod.mk u ⁻¹' goodSet f
          · have hmem : (u, p) ∈ goodSet f := hp
            simp [g, h, hp, hmem]
          · have hnot : (u, p) ∉ goodSet f := hp
            simp [g, h, hp, hnot]
        rw [hg_eq, integrable_indicator_iff hslice_meas]
        exact integrableOn_const hslice_fin.ne
      rw [Measure.volume_eq_prod]
      change ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) = _
      rw [MeasureTheory.integral_prod g hg_int]
      have hx_eq : ∀ x : ℝ,
          ∫ y : ℝ, g (x, y) =
            (Ioo (0 : ℝ) 1).indicator (fun x =>
              ∫ y in Ioo (0 : ℝ) 1,
                if F (f u) (π * x) + F (f u) (π * y) < π / 2 then (1 : ℝ) else 0) x := by
        intro x
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · simp only [indicator_of_mem hx]
          have hy_eq : ∀ y : ℝ,
              g (x, y) = (Ioo (0 : ℝ) 1).indicator
                (fun y => if F (f u) (π * x) + F (f u) (π * y) < π / 2 then (1 : ℝ) else 0) y := by
            intro y
            by_cases hy : y ∈ Ioo (0 : ℝ) 1
            · rw [indicator_of_mem hy]
              by_cases hP : F (f u) (π * x) + F (f u) (π * y) < π / 2
              · have hmem : (u, x, y) ∈ goodSet f := ⟨⟨hu, hx, hy⟩, hP⟩
                simp [g, h, hmem, hP]
              · have hnot : (u, x, y) ∉ goodSet f := fun hm => hP hm.2
                simp [g, h, hnot, hP]
            · have hnot : (u, x, y) ∉ goodSet f := fun hm => hy hm.1.2.2
              simp [indicator_of_notMem hy, g, h, hnot]
          simp_rw [hy_eq]
          exact integral_indicator measurableSet_Ioo
        · simp only [indicator_of_notMem hx]
          have hy_zero : ∀ y : ℝ, g (x, y) = 0 := by
            intro y
            have hnot : (u, x, y) ∉ goodSet f := fun hm => hx hm.1.2.1
            simp [g, h, hnot]
          simp [hy_zero]
      simp_rw [hx_eq]
      exact integral_indicator measurableSet_Ioo
    · simp only [indicator_of_notMem hu]
      have hp_zero : ∀ p : ℝ × ℝ, h (u, p) = 0 := by
        intro p
        have hnot : (u, p) ∉ goodSet f := fun hm => hu hm.1.1
        simp [h, hnot]
      simp [hp_zero]
  simp_rw [hinner_eq]
  exact integral_indicator measurableSet_Ioo

lemma chance_eq_integralValue
    (hrealizes : ∀ r a b : ℝ, 0 ≤ r → r < 1 → 0 < a → 0 < b → a + b < π →
      (realizesCut r a b ↔ F r a + F r b < π / 2))
    (hF_ge : ∀ {r u : ℝ}, 0 ≤ r → r < 1 → 0 < u → u < π → u / 2 ≤ F r u)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mem : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u ∧ f u < 1) :
    chance f = integralValue f := by
  rw [chance_eq_two_mul_goodSet hrealizes hF_ge hf_cont hf_mem,
    volume_real_goodSet_eq_iterated_integral hf_cont, integralValue]

lemma chance_sqrt_lt_chance_id
    (hrealizes : ∀ r a b : ℝ, 0 ≤ r → r < 1 → 0 < a → 0 < b → a + b < π →
      (realizesCut r a b ↔ F r a + F r b < π / 2))
    (hF_ge : ∀ {r u : ℝ}, 0 ≤ r → r < 1 → 0 < u → u < π → u / 2 ≤ F r u)
    (hF_mono_angle : ∀ {r : ℝ}, 0 ≤ r → r < 1 → StrictMono (F r))
    (hF_mono_rad : ∀ {u : ℝ}, 0 < u → u < π → StrictMonoOn (fun r => F r u) (Ico 0 1)) :
    chance Real.sqrt < chance id := by
  have hmem_sqrt : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ √u ∧ √u < 1 := fun u hu =>
    ⟨Real.sqrt_nonneg u, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2⟩
  have hmem_id : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ id u ∧ id u < 1 := fun u hu => ⟨hu.1.le, hu.2⟩
  rw [chance_eq_two_mul_goodSet hrealizes hF_ge Real.continuous_sqrt hmem_sqrt,
    chance_eq_two_mul_goodSet hrealizes hF_ge continuous_id hmem_id]
  have hsub : goodSet Real.sqrt ⊆ goodSet id := by
    rintro ⟨u, x, y⟩ ⟨hcube, hlt⟩
    refine ⟨hcube, ?_⟩
    rcases hcube with ⟨hu, hx, hy⟩
    have hu_lt_sqrt : u < √u := by
      have hsq : u ^ 2 < u := by nlinarith [hu.1, hu.2]
      exact Real.lt_sqrt_of_sq_lt hsq
    have hsu_lt1 : √u < 1 := (hmem_sqrt u hu).2
    have hpx0 : 0 < π * x := mul_pos pi_pos hx.1
    have hpx1 : π * x < π := by nlinarith [pi_pos, hx.2]
    have hpy0 : 0 < π * y := mul_pos pi_pos hy.1
    have hpy1 : π * y < π := by nlinarith [pi_pos, hy.2]
    have hFx : F u (π * x) < F (√u) (π * x) :=
      hF_mono_rad hpx0 hpx1 ⟨hu.1.le, hu.2⟩ ⟨Real.sqrt_nonneg u, hsu_lt1⟩ hu_lt_sqrt
    have hFy : F u (π * y) < F (√u) (π * y) :=
      hF_mono_rad hpy0 hpy1 ⟨hu.1.le, hu.2⟩ ⟨Real.sqrt_nonneg u, hsu_lt1⟩ hu_lt_sqrt
    dsimp only [id]
    linarith
  -- Construct a nonempty open set W ⊆ goodSet id \ goodSet sqrt via IVT
  let φ : ℝ → ℝ := fun x => 2 * F (1 / 4) (π * x)
  let ψ : ℝ → ℝ := fun x => 2 * F (1 / 2) (π * x)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (continuous_F_uncurry.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (continuous_F_uncurry.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hφ0 : φ 0 = 0 := by simp [φ, F, cap]
  have hφ1 : φ 1 = π := by simp [φ, F, cap]; ring
  have hivt : π / 2 ∈ φ '' Icc (0 : ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one hφ_cont.continuousOn
    rw [hφ0, hφ1]
    exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rcases hivt with ⟨x₀, hx0_Icc, hφx0⟩
  have hx0_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx0_Icc.1 with rfl | hpos
    · linarith [pi_pos, hφ0, hφx0]
    · exact hpos
  have hx0_lt1 : x₀ < 1 := by
    rcases eq_or_lt_of_le hx0_Icc.2 with rfl | hlt
    · linarith [pi_pos, hφ1, hφx0]
    · exact hlt
  have hψx0_gt : π / 2 < ψ x₀ := by
    rw [← hφx0]
    have hpx0 : 0 < π * x₀ := mul_pos pi_pos hx0_pos
    have hpx1 : π * x₀ < π := by nlinarith [pi_pos, hx0_lt1]
    have hlt := hF_mono_rad hpx0 hpx1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    dsimp only [φ, ψ]
    linarith
  have hψ_open : IsOpen {x : ℝ | π / 2 < ψ x} := isOpen_lt continuous_const hψ_cont
  rcases Metric.isOpen_iff.mp hψ_open x₀ hψx0_gt with ⟨δ, hδ_pos, hball⟩
  let ε : ℝ := min (x₀ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  let x₁ : ℝ := x₀ - ε
  have hx1_pos : 0 < x₁ := by
    have : ε ≤ x₀ / 2 := min_le_left _ _
    dsimp only [x₁]; linarith
  have hx1_lt_x0 : x₁ < x₀ := by dsimp only [x₁]; linarith
  have hx1_lt1 : x₁ < 1 := lt_trans hx1_lt_x0 hx0_lt1
  have hψx1_gt : π / 2 < ψ x₁ := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hε_le : ε ≤ δ / 2 := min_le_right _ _
    have hdiff : x₁ - x₀ = -ε := by dsimp only [x₁]; ring
    rw [hdiff, abs_neg, abs_of_pos hε_pos]
    linarith
  have hφx1_lt : φ x₁ < π / 2 := by
    rw [← hφx0]
    have hlt := hF_mono_angle (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      (mul_lt_mul_of_pos_left hx1_lt_x0 pi_pos)
    dsimp only [φ]
    linarith
  have hsqrt_quarter : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set W : Set Sample :=
    {z | z ∈ cube ∧ F z.1 (π * z.2.1) + F z.1 (π * z.2.2) < π / 2 ∧
      π / 2 < F (√z.1) (π * z.2.1) + F (√z.1) (π * z.2.2)}
  have hW_open : IsOpen W := by
    have h1 : Continuous (fun z : Sample => F z.1 (π * z.2.1) + F z.1 (π * z.2.2)) :=
      (continuous_F_uncurry.comp (continuous_fst.prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
        (continuous_F_uncurry.comp (continuous_fst.prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
    have h2 : Continuous (fun z : Sample => F (√z.1) (π * z.2.1) + F (√z.1) (π * z.2.2)) :=
      (continuous_F_uncurry.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_const.mul (continuous_fst.comp continuous_snd)))).add
        (continuous_F_uncurry.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd))))
    exact isOpen_cube.inter ((isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2))
  have hz0_mem : ((1 / 4 : ℝ), x₁, x₁) ∈ W := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨hx1_pos, hx1_lt1⟩, ⟨hx1_pos, hx1_lt1⟩⟩, ?_, ?_⟩
    · dsimp only [φ] at hφx1_lt; linarith
    · rw [hsqrt_quarter]; dsimp only [ψ] at hψx1_gt; linarith
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨_, hz0_mem⟩
  have hW_sub : W ⊆ goodSet id \ goodSet Real.sqrt := by
    rintro z ⟨hc, hlt_id, hgt_sq⟩
    refine ⟨⟨hc, hlt_id⟩, ?_⟩
    intro hmem
    linarith [hmem.2]
  have hdiff_pos : 0 < volume (goodSet id \ goodSet Real.sqrt) :=
    lt_of_lt_of_le hW_pos (measure_mono hW_sub)
  have hsqrt_meas : MeasurableSet (goodSet Real.sqrt) :=
    (isOpen_goodSet Real.continuous_sqrt).measurableSet
  have hid_fin : volume (goodSet id) ≠ ⊤ := by
    have hle : volume (goodSet id) ≤ volume cube := measure_mono (fun z hz => hz.1)
    rw [volume_cube] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hsqrt_fin : volume (goodSet Real.sqrt) ≠ ⊤ :=
    ne_top_of_le_ne_top hid_fin (measure_mono hsub)
  have hadd : volume (goodSet id) = volume (goodSet Real.sqrt) + volume (goodSet id \ goodSet Real.sqrt) := by
    have hun : goodSet Real.sqrt ∪ (goodSet id \ goodSet Real.sqrt) = goodSet id :=
      union_sdiff_cancel hsub
    conv_lhs => rw [← hun]
    rw [measure_union disjoint_sdiff_self_right
      ((isOpen_goodSet continuous_id).measurableSet.diff hsqrt_meas)]
  have hlt_vol : volume (goodSet Real.sqrt) < volume (goodSet id) := by
    rw [hadd]
    exact ENNReal.lt_add_right hsqrt_fin hdiff_pos.ne'
  have hlt_real : volume.real (goodSet Real.sqrt) < volume.real (goodSet id) :=
    (ENNReal.toReal_lt_toReal hsqrt_fin hid_fin).mpr hlt_vol
  linarith

end Mo284119Part4

section MainAssembly

open Real Set MeasureTheory
open OMA.S_mo_284119.DiskCDF OMA.S_mo_284119.DiskWedge OMA.S_mo_284119.DiskOtherPieces
  OMA.S_mo_284119.TetraAreas OMA.S_mo_284119.DiskRadialLaw OMA.S_mo_284119.DiskModel
  OMA.S_mo_284119.DiskAnswer

lemma realizesCut_iff (r a b : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < π) :
    realizesCut r a b ↔ F r a + F r b < π / 2 := by
  unfold realizesCut
  rw [Mo284119Part2.volume_real_inwardWedge hr0 hr1 ha0 (by linarith) hb0 (by linarith),
    Mo284119Part2.volume_real_upperPiece hr0 hr1 ha0 hb0 hab,
    Mo284119Part2.volume_real_lowerPiece hr0 hr1 ha0 hb0 hab,
    Mo284119Part2.volume_real_oppositePiece hr0 hr1 ha0 hb0 hab,
    Mo284119Part1.realizes_iff]
  have hmono := Mo284119Part2.F_strictMono_angle hr0 hr1
  have hFa_pos : 0 < F r a := by rw [← Mo284119Part2.F_zero r]; exact hmono ha0
  have hFb_pos : 0 < F r b := by rw [← Mo284119Part2.F_zero r]; exact hmono hb0
  have hFpb_lt : F r (π - b) < π / 2 := by rw [← Mo284119Part2.F_pi r]; exact hmono (by linarith)
  have hFpa_lt : F r (π - a) < π / 2 := by rw [← Mo284119Part2.F_pi r]; exact hmono (by linarith)
  have hFa_lt_Fpb : F r a < F r (π - b) := hmono (by linarith)
  have hFb_lt_Fpa : F r b < F r (π - a) := hmono (by linarith)
  have hcap_a : 0 ≤ cap (r * sin a) :=
    Mo284119Part2.cap_nonneg (mul_nonneg hr0 (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)).le)
  have hcap_b : 0 ≤ cap (r * sin b) :=
    Mo284119Part2.cap_nonneg (mul_nonneg hr0 (Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)).le)
  have hsym_a := Mo284119Part2.F_add_F_pi_sub r a
  have hsym_b := Mo284119Part2.F_add_F_pi_sub r b
  constructor
  · intro h
    linarith [h.2.2.2.2.1]
  · intro hlt
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

end MainAssembly

end OMA.Mo284119Proof

theorem OMA.solution : type_of% @OMA.S_mo_284119.main := by
  refine ⟨OMA.Mo284119Proof.Mo284119Part1.realizes_iff,
    OMA.Mo284119Proof.realizesCut_iff,
    OMA.Mo284119Proof.Mo284119Part3.map_radius_areaLaw,
    OMA.Mo284119Proof.Mo284119Part3.measurePreserving_shift_radial,
    ?_, ?_, ?_⟩
  · exact OMA.Mo284119Proof.Mo284119Part4.chance_eq_integralValue
      OMA.Mo284119Proof.realizesCut_iff
      OMA.Mo284119Proof.Mo284119Part2.F_ge_half_angle
      Real.continuous_sqrt
      (fun u hu => ⟨Real.sqrt_nonneg u, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1.le hu.2⟩)
  · exact OMA.Mo284119Proof.Mo284119Part4.chance_eq_integralValue
      OMA.Mo284119Proof.realizesCut_iff
      OMA.Mo284119Proof.Mo284119Part2.F_ge_half_angle
      continuous_id
      (fun u hu => ⟨hu.1.le, hu.2⟩)
  · exact OMA.Mo284119Proof.Mo284119Part4.chance_sqrt_lt_chance_id
      OMA.Mo284119Proof.realizesCut_iff
      OMA.Mo284119Proof.Mo284119Part2.F_ge_half_angle
      OMA.Mo284119Proof.Mo284119Part2.F_strictMono_angle
      OMA.Mo284119Proof.Mo284119Part2.F_strictMonoOn_radius
