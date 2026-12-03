import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_112_H1_R1_H2

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private def rootR_0 : Nat := 0x2000000000000000000080000011020000000000000000000000000
private def rootB_0 : Nat := 0x800000e000000000000000000000000000

private def p512 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (Nat.shiftLeft (p512 xs) 512)

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 101 ∨ x.val = 139 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 135 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x200000000000000000008000001102000000c000000000000000000, 0x800200e000000000400000000000000000) :=
  (br 79
   (chk 8 5 2 2 5 16 (p512 [
  0xb34d3a4457234c3cc1e0a13b286c23b903b58dc4f6ee90a62729e456972a516632394699736b1723ba8e729e61aeb2765089d3d482bad725454a294c94355ae3,
  0xab917223bee3e2e49d8c96b3f49d17252c64c956c0c9889d858b30c17ea424ebec56a630b8f863bb5032b47da069d8c84e9ca569930b86b4c2b4a17d9922eef,
  0x3b2ba86c2c85a12a57790b7ac645eca3a933550dfa4ec813e6428695951d0b1e54313afd2963f61635a464efb19230c8ab260e0a52dd1ccf28e831adf626eb32,
  0xaf1337e9f24dd5f3b0ad8690228cbf993334ed7e42499993072fd42ef28e648af33cc930cc79b897cccc71ea8fb3e0b0b082cce0e21caf41c2119a9aa2252e1b,
  0x17359224831ac7a9467cb0c
   ]) (by decide +kernel))
   (br 67
    (chk 8 5 3 3 4 15 (p512 [
  0xf15a8547e0e0d37ea27475fc2c64a7221b29919f6285192e494ab44355ac99984eabcc532486842649f6ad758751d6e50aec9529354f55923244c24f53ee4eef,
  0x960f031213f5a6758eb49eb62b94b3f57b8f835abc6f2a6a3d2c09e8311e3e37c0c35b4e0e34d275fbec3b63e72854df69ba1217a1ad35795a4bc435a69995a6,
  0x8689bf4435332bc2bd4ad31a6bf0ea999669c9cb050deb9a860e435d6f90fd609721934747c37a3264a5ead1da7a9fa9d1da47d727ea848c992568de698d397a,
  0x13914d1323e4bd5a6188c9a650b94435a64e6330727286a0f0557bac5f8af17e82c851583bd4999051a55e2857e4cdaa2bd4b57c50afe824cd
    ]) (by decide +kernel))
    (chk 9 3 2 2 5 18 (p512 [
  0x932446673331525c9930321a7ac9d9e4e47a9da3b50d37b255a47cc73bcaf3ec4bd8e72a32649de628d3579135c9bc8c8fd3ee7264b3c3b9373ed9e2bab54b0b,
  0xca9c95ecf206679392bce57db0dfa81266769de5f87ecccfb38d031f27e9c67da0669618b33bcbf1ea819f6c324272b5493a12819da8f13337986fd409392431,
  0x5cc0d9e0ea3b906fb424f538d0310d6097e5cb3c8699a679bd1e285053b4cd0ae304fa6ab3d4a28cbf206729d6c30819db073acef979bd9220e81b54608d27c9,
  0x3247ea2a81a662750d64905454fd9cc1c27552e33ab0c6687db94cd19a729943aa8472c64f51f653a0e8fc4c7299a796185c9ca3e65289bac305caef0fa4e942,
  0x9a9a5eb981b3c15e86b953551c91325d6415197d8fb6688f718e520d31435f21930338c41c1dea33448c0c83123077e927272eb51c828a9466062bdf6cf24ebf,
  0x341ce33d5de4ccb334d135dce386b2412344c8375bec6abf472c154a41515444f5106fb1eafd15a2b5d67dc347dc4cea54d292746f1923eea2729824eab4a897,
  0x51d6769221b5212065772cbc3ed03729033ee72394911dc7d91b540d357b95391b67a628c13e8c566be423291398d63a8ee30ab4399c6454979cce38391e4cc7,
  0x1fa7ac1ce33bcfb0fd175224
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000000040080000011020000008000000000000000000, 0x800200e000000004000000000000000000) :=
  (br 126
   (chk 7 3 2 1 4 13 (p512 [
  0xc5996f5789cd3d1f105a3a72cfa589f0a3b39823a94b6f19f4b13ea15d8cf44cbb34caf21d5a5a44f986a98c3159a74b5f9054f430dca54afc434b29aa7e4efb,
  0x21d1f44ca3a66bf13349e26ad8e52fca38690d3d55747a6e8fb3
   ]) (by decide +kernel))
   (br 124
    (chk 8 3 2 1 6 15 (p512 [
  0xe47d0d8491d4ec47daaeb11f22daa7ab8c679c70bab81ccba4f8df6b1d6b714639a965ead1055291f132a53567a3bce316671c7c59568ad1f6e523e71a966339,
  0x6d5c7aa3e1de999d73d5da3b2f14947c7da1671a3f6ba38b727cbb4bd4a3e8fb72a84449d629542719ea08f2eee2d53943e942a51c677d16af311f6a58e34ce3,
  0x27ceb17e71a765d93f0d15271bd4a51de4ecb391ee32cd0b7a8cf38c6697e719ea60aec4c9829f216a98
    ]) (by decide +kernel))
    (br 156
     (chk 6 3 2 1 4 12 (p512 [
  0xac45de2ec5cc44ed5793d4c55a23c2ec8d6a8415c93a9f27ab799a61abca5d1e323b50520a76cdc9d67bec465a69499e93851d5dde71a3a14b1911e8cae5db0b,
  0xcf13ee33b4a09a64d6220b29
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 18 (p512 [
  0xb6a94553d31075a1e5ead10256a1a9f0d34c54f5d95a8d1465995ea78b45faa277afe56d6153d7735888939a686a7ccf19e2fd4f23ccf2c867d2ceb9ac468efb,
  0x26e520abfaa65ad0b51a265ac4fa6a93da5a6bb176cf2b2c3978bf414a930c678d3378b38fab449cd3b58a334d4a9f24652a6a1a69f33ed6414a3978cd22e32b,
  0x94cd64e5145ccc54130ea0941a7a4e44e625915b93cd4899bc8cc7cb7a4f2317149d4f565894faa6416834b5d8d33ac216528ad94abcbf698990a59d95d0b51a,
  0x464794356b1417aa1aad30c8f89f1eb8560ab623d29a097d47d86e5a590d414295ca56abc89a52a5afda6464f5294828b67aa1689b94a091a8c90d4fa0a592b6,
  0xb91bd60ae30c74f8c75f88cdc4adc84bba8c3997e43d845da672f77852c6513698a4c9d314dc51a4f3b4cc519339daeeef67c2c296a69d93b4dd1f7291944d5a,
  0x311e5bace61d85ea16eef3d42dce256a7c508f55698613e61bd4ebb48c39ad84568a928cbf7aa12d50b221a6b1186886a7c8f276a7a26b08a7d5ca517761ad8b,
  0xa651cbc9e97e285ca1cb3d2fd9225eb7acd335dcec519762ba962ee768f8685dacc56977331932323deaef11f4f53e4785191155d37ada669db14cd475de2dcc,
  0x1f6293d8a9531e4bb5046495a5ddfd1d4a666888c92c28ca94bb1768ea3e76584eb4cc54d454f5d66488d27cd5396c239535356227905b2cc9f2222da35d6bb2,
  0x3ba7c469868f176434b72e59e8ec4c2756e2bccfacc8e98aa18c856b3d5f2e25da7e1a354b34351d2b456976b5a7e3e33c9ec6459c7d0d47c242af5b2b6a5cf5,
  0x26e4eb3c57d7c
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000000000084000011020000008000000000000000000, 0x4000800000e000000004000000000000000000) :=
  (br 138
   (chk 7 3 2 1 3 13 (p512 [
  0xc515314a66f07296c928e63c2c9e8bf5d992e315e768e35d871a853e808e56492935552d31713966e7194b648ef29ce32a4a3919013f53d514ed354c12e5a68d,
  0x1cb371612873580a53232ec2eec29bba
   ]) (by decide +kernel))
   (br 126
    (chk 7 3 2 1 4 14 (p512 [
  0x769bec55d4ba385f9472952caba673d7a894d1c94bd50a42559728568e53ce4569266caa1291946a1077568e521ccab4a368b072762bcbf93a9652d274f99f35,
  0x1a7371aa2fd6f23cafa282d9e8e524d4e52c53982ad99f470c3a588f2bd2237cf65228a9ec9e469b93
    ]) (by decide +kernel))
    (br 132
     (chk 8 3 2 2 5 18 (p512 [
  0x531e439aaa1a5f350bb56d1632604c11e43cbad2913e72a1c94b0e0e8516d64860c65379d8af9993d4ddd6899193adc61df6b192794a60e4cc69584e341e469d,
  0xa5d67c8ad1a66f6a8f93ad8650cf93acbb44cd315ae31da3ca530720e69b550e354c51424c9d46a9f53e911a62b4cd50e0217f4b778ad17672c8d37758b8dd4d,
  0x80afc6f3ae463be32e31f22b56175c4c399d64bcd5438e5c0872a8a91a6551464f24dd2335653070ef3e4c5568fac10b715a3a9a5de3bc649e52983913264931,
  0xa2932651d4c53e4439766f1353a98aa30a12b5924ce6f431f226aa18ca6f3b0795095a4cd3d14256d5cd54382b6aea13549951bac56875ab5a6135
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 20 (p512 [
  0xca29276a992728eb4cd6e42ce34cd262e47c8af85a0e75cccde1f3013b4828af7d9c72715eeb4389dc049bc2c4bc59cedf727394439c68f88d244e53cbad3ed3,
  0x9e82dac5190e7d85320d5ebb146a9a8e173693e60a6363254dca7911a5792747dca8ea3e8a26a77b3c57961a395b332c22ed4e3e6af459183c94799a53079bba,
  0x8e44e0a4167633cef2629db954709e48a7cf210a9a93f053ed3a5854b15b071765395f051725da3a5793522caf829be66107abc74fb27a9db94778bf9caef8c9,
  0xcbf21e86979593b5232d77127e64918bf2cc9f3c842a7cc36096f52d3b50d2f57a45f60f260bee263d43057f231267ac65c620272bec7d9929333d4f271de98a,
  0x97e8c9922b4c92ec4ec75de8091941437c759e1e4ef2621bd1d1d76c2c7a93b48c5f840a46329f076519239a83328d0a8713a93779432fcef24c1df454d6c22b,
  0x72b4bb38d8219279579bc10e0a8c860a1cbb779866784be763050e7983a8cb6a469aa862763a578c94dd510ed5fd1e0e2fc8ebbd073e5c7290a35fa3f1309f82,
  0xf0dc5f1de8393a5c8b92b4af1b976870f2499764ecad71a0e9f30c9ba46cf0ef1aa3e5324fadc83ae483a9cf22dcad2ed23246e333d0515aa3c1c499c6c9458a,
  0x276e
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000000000080000011020000008000000000000000000, 0x4000c00000e000000004000000000000000000) :=
  (br 140
   (br 71
    (chk 8 3 2 2 4 17 (p512 [
  0xa27616a52227da0a1d6a12929d27aa5848fb3bcf39c93985bb44596e778b7938a530e12cd0ca628ef939c62ec399c661c15d61b49d1647731e0629caf295e68d,
  0x9e3af516e475ea2dc5bc0c449030575a162ddc6c51033ad6645875acc77a2c8fc256e30cd54bcc916e8979839adca71dd9e31d0385a742bcda19e6d2b9aa3553,
  0xda2e43a8b6da1425c9b4751a8cf329831d1425ccf4579422048528a728673950aa18eb543053120a53c
    ]) (by decide +kernel))
    (br 70
     (chk 8 3 2 2 5 16 (p512 [
  0xb52ca5a8b1179bac57e821d5454c4c5ab8e328eb92b4a58f92214639d5c651aa4e9d43aa448b678fb3145b5416a9cb451731d838b9274c163851b0cf31bd4f03,
  0xca57b55374f883c85332daf33bd16ad0c5245764e99241ccf619233b50708b62c155e3ed074e5722e4d512651c1d5a4a49d2048b898e52b4a7246220a71f4e46,
  0xed44d0527a89a0b275cce427dc6195de1ae0e0ca8115e9d13e7aae5f61727aa95412829f06521efa45abde62750722635992f338d4f210be7793323a652c8a51,
  0x3d6ae979e71d20e989ea82bb438d79314e5808ed3949e99b4528a9ea74a77d94b7a8bb8e9415160b2713e579da8299a4e852976cd3b8c7358fb33cf3538c5474,
  0x414a1c053d47d0719a80a3e7abbc3d5df0b25e2e49d42daaf31ea
     ]) (by decide +kernel))
     (br 122
      (chk 7 3 2 1 4 14 (p512 [
  0x49b9c62e4a3c0d1356c84939277d9de82a1699bb4618d62998a30d6630c53578b9768815390349c728ea38d3e3b2070b528fb4bc7db3e263ed0b22703206529d,
  0x349c9babc5c98a29c6297242a8d05819414a64e5e4b3315231d2061094a939332079322c93bed725d4af395279493319caf9bab4a58d542d035d867c0d0b94d1,
  0x57ccf5d4296eb3
      ]) (by decide +kernel))
      (br 118
       (chk 7 4 3 2 4 13 (p512 [
  0x9414a74e89d4a5f64d48131d228521242484a0e579ea0a44509081ca9cb3d173059793d222b91dcad4fa9441521a4a66988aedd521173059c86531cb92b54b0b,
  0x3349d4f53526e2cc44d5b3731e6a2853d82c2498a7a84a0b2710516caf9e5134ec844d50520b6b4e97640923390ad2066e9498e16f0
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 19 (p512 [
  0xa22c9f284a72e282a3a9cc1dd649d2f4e4bb1014e68a8ec1d092029ea9497cd5de1335696657976ef85833ce4bb0732955a5dc841dd3b277d8809d6939e522cd,
  0xe0247c9f17640cbd1379882bacf31d679cbc79dac97ca475a5e809e7134e8910bb426ae83afc9ba026aa0f2f12997a74395425ca8ddf1d0bf48d3949c6f5093,
  0x9da623ee0aaec84415cb2f18e67c4e169d27a2e542175315196e94881538af28c851aa498c52cc6e5da5239626a10cf27daa9ba0e89ab4509396295a71a45d65,
  0x52772c0410ea11ae1283881295aaf39789ed4d2105779cbc4056e578874855ad57784f0ea8718a1a50f6b10162a948889ec14e544849b0cfb389e53e26ee53ec,
  0x23bb94ad44443bcc2cca65398707087295ca2964efb286598f24094b21578fb2942ddca791ca7dc84568c382c4d9e1ca3ac149aabb091869399e90bec44cfb42,
  0x2d457db558a1075cb962640cfb42c439464d6663964ed51037db1652ad0a7818b97d85b98e871025298a618f3538f35bcf4809f7051865b8890ecf252c863e21,
  0x89151430ae485528fb40d0b5d8bf52521296908844396e90aeca508b81a227d890d1443b94423acfb3cd7652cf45f9de4f5434f94a40ca550cd5aa29483a062,
  0x47192c529481bcd42142529352fa52ce501175895cb94e31414bdd67db14394a5759de79cdcdb3d0b738881a0eb942e8a9b8bf4bc75c844dc734be7ab6c1c6d1,
  0xfb09f4de6a639c6c518a729462cc2bdcac53ccc9448771950522cc5529221e5
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 125
    (br 144
     (chk 8 4 2 2 5 16 (p512 [
  0x5334ed46979a08af33d2f15e67a3481a7dea524f582a742ee0a3d43955a4e94ab91ca79cdd3da089898a9d20aa0a7256ae462a77374f84e98a792831361a5335,
  0xe6065149eb95a7371114e4e50bbb6a929ca360a226ad176a2a0a8d7aae45148d29472b167aa49722ec3cd8d3951a76d14629533d7aca4729da186e5294a214ec,
  0x46a0b6b1e498a943151a828c13c94a1769c9ca52e7a53b16a68104fc467a82862ab5059c8ad7989ccf505729454f4f32a4ad7a8c5525314bc72c1dd644d511
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0x28f34d53a4d5235cabc9ebb67225ee534cbf33497ade5fa9c27e8224d4ef59888f24cc31ea72952bf2ba48a6a9ebbc62a1635ab642d2f3b54a4e51a61abe5327,
  0x4b3cd2f809da7aa0a56d23a7d14bfa5ead8a7d05497eb54a78b5e66b6525da3cea227e8eb99a8b31a7053f452ad67ea7479a5e49a9c4ebbc53c40b348d314ada,
  0x4f627294c489aef3512f4f53927aa3cd69e9f131a7a1e8703286a29fa2cc48daa529a6f3394538409aa9f3945b059e92f25eaf3bc97a9c1ca57a758652a3c56d,
  0xcd435946418f5a08372ec8eb9186404c530cc12d9061f24b3048b6993d23a0435a964157fa3aa65dcc38fcdc259d66184b4187921c8b6986b23a753e4f49caee,
  0xec31bd4e5acfd25ec38393125ec5414f523f07172568ad608f21d4832b53acf2381b31707698a11298fa5eb925ea50fd3688ead438a520a80c7d111fa569ea88,
  0xb4b37e9f2a19485055e5f8a1274ad4fbf44fa3ea7ce45ca232f9ab4c40982132ad3b8ad399865e552182619d4b6ce53a2b44b418569cc6b10151d9e394c54165,
  0xcb2928e729763e5425ccc4a4b144c6d246ab68aeb11f4c6228287ccc50513d4c62282bae7215a50cf54922739273377e8f927a529465156f52d72fd4c4eb08b3,
  0x2fc7ab0e6a28ec354e52798ac80a6e9e8cf53e5343a5bf47299a41d3d08f23828ad575058888d394ed948ed314ad9a82794ea91113291f83b0ab9186a11da5c9,
  0xaf4151323e5865282a6b4b1464a5398f8af919530a2afd4f80a269ecd46797e33e9e8fca449aa7370e59ca7a4f55a27ccf
     ]) (by decide +kernel))
    )
    (br 145
     (chk 9 4 2 2 4 17 (p512 [
  0xae29aa72274d580abc80a726796f3b9993112244459bcccf3c8b0cd54b019393d4e58124e1aa5cd74cd4d53d3cc045164e94c44998f567a6ea58a9812b5d6ef,
  0xcc593e48748452e425bc1d3757bd44e48d426263d43cbad111ca204e57ac9c75ade06cf04f4f30727a56a72f922283a96424d4ed0aea95297a94566a6a76a1c9,
  0x2a415157c8a32bc549f2829cab727a3f4eda28fd4295782a1e0ebf0516434b40e0e53890d2ce340c1aca383a26bb9c75f37843ccd2710e51a965bc1d7e44de62,
  0xb363e9087928a82a77571724089d4394579b4c62890cf505128b23e4f3a2adc3293d41602204d55098aa528a9eca60e454b0c249ec45d6af26a1e4bb99a12616,
  0xd4e4f46939466d14fd20e80b54242a5dbe0f4f20228a254a67a0d59b1f1aa629417e8b935521728d5a2ab56e6f0a19e85096656b559a2750e0f999cf499aaea4,
  0x64dd4f71a26404698d38fabe4a5314cd816acf48f903242e51faada784f47c315675f43a77451397ea6690c160e15a82c1ce31aa94c7c2ed5789a9ebb8c575d7,
  0xbf3d819a62a6b32b4b9a59033ac598fd89bcd4e38d8e4141a5fb3d1299ed149eb8d1313d7cbcc515fa598833c93d82c0c9c8fd3cc728967aa199b155bc7c7e9e,
  0x41c7ea06ad2cca5a06c314b7e9153e5c6b727aa2876186a92b45612960e
     ]) (by decide +kernel))
     (br 122
      (chk 8 3 2 2 4 15 (p512 [
  0xe57a166789eb3ca0a7a9f2a264cbca389d2953e5399e9789f61cd450e6a97cde0628a9bd1d1d2ec9ba8655d43adb8d07908a787da8ac2538a792d0ba0c0e4f05,
  0xa29fa09339b9574cd161c642e523cd0537778ef6793b5acb7a590b22a98a8e56992b4ad651e6f331472b667292667ec4e0ebf09eced3e43a86b58de2973d51e0,
  0xcf3be961167e859399c7494d55a5452f3942de07132bc81a5e519df4b54ca4545451473398a9652e3a25f034ce524754b5787352ce38a8ef47cdc938b91b4772,
  0x9aa043ccc399a4e49d0314693a7b3147451a7b15a0b8c544af80a164d50b7e94138e2a8f0b7818e393881999030d4a4b0aa518a9114685a09034bc81a9485234,
  0x1faad3945695e8d101
      ]) (by decide +kernel))
      (br 119
       (chk 8 3 2 1 4 15 (p512 [
  0xd52e2a27b0145438d45669ab41212429ab5f998429aa52e7aad216b94c642394af27a71c264e56d294f5151aa8a9098ecce6e5e4891c69bd24c09ca56c066abf,
  0x9d23d8b3d8489eb1622808129c8c25112358a76cf54926f31908e34dd414bc5693b0113ae53b66a41d012129ba0f2f5045b58a83a17218eb24578a1d16964bd1,
  0x3151d4cc4be3aa2be456c2c8aae26695a8ec1c99bcc83a527cce44a494a8ac515d39497a6e
       ]) (by decide +kernel))
       (br 113
        (chk 8 3 2 1 4 16 (p512 [
  0x24c484aa680c154a4f45fcc51a8e89f21c9c91f4ce7a49adc4fb0d8a56be49c9095093d4e63e5f9154f462a627d14a8d4f9058e903568b72e51f75cdc99992f3,
  0xa99a2dcc327661a7e0a3034344e3a0d38acc482a72b7ac333378d509917e7930daa4ea27414142760aa59a82a56e37d045bc14c347c042fc6197ea13e8da4f55,
  0x11d4cc8b22a4f549266a158489829a615b3d84a7c54abe474d34fc7c54e0a8f0b717e5253d99a62d36
        ]) (by decide +kernel))
        (br 131
         (chk 9 4 3 2 5 18 (p512 [
  0x9a171f13d9b93da0abd432926e90a5e6043cbe56b9d894bf616424fd898a594282a2d371729f998792dd6b20a27cc9b89374168f3312f99a131322a82c2ddabf,
  0xdeaf0c951ce54567aa0c7c768729bd1f9ecbc0dd13759f27ec760aa10b37e8fd8a8fd8e9418f91d146fd568a509d8eb15156493714689d3c8ea2a4f5929bcbc6,
  0x3953b3d1fa4be6f458489bcbccd1459799a34c6f6b3f47ea8c648be5465f138e8d51b4a523efd27a519fb1d11d5165e2e4c53b55e3b53f373262a1e45b9675bc,
  0xe0aeb40d8b370e5a7a2a5063e2227ca2b4515a79cf65e53d3757c72c4e3a11d445d6799da9d455933114b8fa822bd1f27ac980a6e768989fa9bcf4ad7c84be6e,
  0xc4151d75a750164b143f63e8e872cf51d908a55196f8989ec251147513978c564ab47294b5860a1acb3698769d697c14829fa76acd721ccaf3f4c9569211022c,
  0xd8ec043acf38f9667e84869e7d2cd1f9c91f9989e91b1547511978c1274af13b7ea2a72a031f1339ca032f2db2127272c760ab90d531e668e9211d45cce5d644,
  0xd326689a0420e0a72a74698d359986d520a3e4c91655e2cc8a9a682ccd398f857ccd153265e3ccf
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 17 (p512 [
  0xb13a4c5ca23d4a5bb25e65fc4c8e8fd28da66394f8292767899bf57e4dc828c39ba7c9bbcc81b3cbf172396829b9315fb4e3e4151f20abf23a9bb3ced3ce270b,
  0x142d8d6e59b8275730513982a522b63aa10b39b92667a9cd31729b9054759e54cb91f32947537978b347adc56856b256e698bb34d4e081bfadca750c25d63ad4,
  0x42e4a511e5ca842da760a30c618de8f0c967d4d29539a614ad36388fbf50e1daa518e4f4b9475fa76c1440b256e16e679a69d2e55a3b43a9930514e76cd49eb,
  0x508a3d644f53eed4745bb95722dcc318e9f62c14bf047a8b3d0df4b26a3993b0333dfa29e378d73d1729897693a1c5791510ea11ae7a57e628fbcca36997e82c,
  0x4ad15b0384b242be228a93d23a90d0439cdc2dce6a78374b121a7aef53819d62dc8ad2c6a8deeb84b4c729f22dcc3549da0cf9aa836153c4fa3a27487729773d,
  0x4cc61c24ed2cc11e7330d6e30d4e568fd4f4ad4fc0c99ade75bcc9b8c558456a4298a3a9d4a6068a9373f62218a59cf
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_4 : ClosedState 218 (0x2000000000000000000080020011020000000800000000000000000, 0x800000e000800008000000000000000000) :=
  (br 87
   (chk 8 3 2 2 4 13 (p512 [
  0xab0d823bce5297193d546236a33cca77c8829ca86984a92ec5b75a3452eb635a165d84b758617a8eb7c927798939d6877f84eb944e5d693a16951d68d3d58683,
  0x2852a17270f597a832d448a17cbcc0cd832b91b49d6b3992779bfc4b45e0c932b949d759fa4049d2563613ab3304798da508f29593b0c6192d72885a3e735284,
  0xa32ec938763c95314e4cacc8f96285a94e63ac672cccd295461e4b37ca1c1d8a94c9921ccb325f4b5
   ]) (by decide +kernel))
   (br 141
    (chk 8 5 3 3 4 15 (p512 [
  0x7c34ca5c89f35cde173053d51a4f4653e5424d5474e4d719a9ccc4f933e4a1827c9949f2066f1528d4a859d4c329221970e1f20727528ef0ae379429f4dd26b1,
  0x78ff28d410a9a0a346f4486f2948d7a8fd50ae47793e334f24bc752ec9c9769ebbcca0bcbb0957eb3c5dbbd22274953be82b320a4b5297aa7a0ccc39a8ff19e7,
  0x28c2359e989ea5188d395f2a93342359e395f23e4fd1fac944a84a5a0a37a06978e51f48d518ff1f54a3f48d1ea3ba8d2a11aa34eb046b8f246b0c3
    ]) (by decide +kernel))
    (br 129
     (chk 8 3 2 2 5 15 (p512 [
  0x1d04509da7aa453e2c487202358c69f30d4f272c2a98a52546b9746d9e8c305232922cf22241a7d3a39488865599829d538d749c7a86f4fd04a74693150d9b19,
  0x794754c9b9ea9a96f1fb1fa899d4b0c64393d12a7262678897594e3350e13ca4a6e6699d86224cf3d57253d2f13b4b59d1417a86415316193128e4bd393f6e6a,
  0xc11ca7aa95af291ea66ada9c8f51f288a7c9e27e83311caa49764dd119895352e3e10a9ab0cb7afe8fd4c059d659cdcbfd0cce0f2254ca17cf49baa232a96f52,
  0x350a5cf535404822454152d131f1059e9114e5019788311c3cafa458dcb9061d862657573a7a86679ab3c2c4672e59e9bb5c9caba51d5db785893af54d4e51ca,
  0x2949ec44f53e50103e2cceb3389f
     ]) (by decide +kernel))
     (chk 9 3 2 2 5 17 (p512 [
  0x3c7d2357627cff2ce4eb154cb444d4b5d93b2763195c27ea6899e613e713d696bb9689c8b9324a92c4c689967530608cb6f2ce722cd933b7589f2b64f33dfa8b,
  0x92ef26e13cc1a594993bfc608eb307065996b0e26bcec0c34b4f9df832cc822ed272cdea835195b2cc51a0a898d542cb39787d1b48da5aec5c8bb8593a59c9c3,
  0x5d9d652ac5820eb59a94bb16652a645da84769aa5290d75ac5221de599d7274e852accff2c59a1777500ae9e9d8dede6f49c8d09fa5a4ea491ad71825986f236,
  0xacca51664a8951bc89275465db054e27a2c6536f67bf47f8b125eb33cd3e1ca2aa0a8d1d4a3a4f0b5089f2c4589421f1667fa27274c8598b35da7c89a943b48d,
  0xd32c34d5405411465da169d8f52eca548a7c4352a6a99a14695608eb28d3aa759c9c5c86490646976a36088d52848a1ac12cc59d2c92a4e3256643aed3e29693,
  0x629ca320a9d0a2c349d519d6950a23ea944a9025d86358863529941cd4e5c8735887d51836c14754a9e45d946326a34f89f77a0c2e60a3bcca2ed4b7fa358209,
  0x4e4f5dee59cbac92a323c9413fe627589f3ccd70a33acf54eaa277d044153aa89eaff5c8a91cc1e49d51a26eb272469d639a95623ac891ca4e89f20512a72c58,
  0x8926e77b88ed49449aed71419416ad1f0caa0bbcb09823564aa7729531423b86e05e9bcf47727892d4d3b33d442567a42919469252e5dac113da5aa64f54b465,
  0x304f9153c9a263048da5aec9ba6a2cdda234ed434cd25e8fa537f13da9a3e51e6d7619a76a0a
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000000080000011020000000800000000000000000, 0x802000e000800008000000000000000000) :=
  (br 140
   (br 129
    (chk 8 3 2 2 4 12 (p512 [
  0xeca4474c554e7b31458eb3fc75a7c60b5d3a8313e1c50b508a5254a30ff38d466f6097230586254f53347730c79588e54e9734dccf20a7298a9b93aeb2954e8d,
  0x733d2742967a89b942e5cb1d33662a12ea849d630a961e4c1414e50ba3692255d826f0e5a19e7099e8850b137a849118a2ccbaa38e9470b1319e7351ca628a18,
  0x3ecd1b436a54729ae3154e9d11d4f5624490b5289ea3ac12cceb4f8b34f51f4a9bc6a99a354bb4e4e516e58c74ae9278ea7dd62ec8e8ba36bacff14e45a759e2,
  0x2c4c51
    ]) (by decide +kernel))
    (chk 9 4 2 2 4 19 (p512 [
  0xd19a9f0f28118266a545394a579da304c32e53e14739514614dca7408c12bd2b0512b4155e778c17f8bb53c4498a764ed2b257574451da28ff3952b96c35d68d,
  0x3a72a26cf14e72a94779ca61b064e27ccd28c50b3c86d6c2857663ae4868c57fb043b58eb11eac3968f33fc2065a4ee725b4ff55dda53a94779ca82986c1578c,
  0x3694a30d3a508b130d0a9f24e2750d3b4c52e5277f87fd1527888c10ea72a7cff2be0a1865d354c12e660a16129575a0c305765398e9894a394869ea7fcc427d,
  0x9893b05cbfe5a4b613570b145abd2727aed52885284509dab11377fae4b30ea318da59a7421d8a5093a21d463b56210e0a5dabc7698a1cc8584a2282a94589da,
  0x42b92d0af278e649b090a85962a584a8417248d2cb13b4c23b4d50e69d779271762849d28dff3b50c5dc2d9e38d2713a9ca4eef425056082c5762c58f2d1ff27,
  0x655d613fc3ace33ccff5389f61c9c4f9ab2d14b0b4492d49c5153975a4e89bfc89c2e6228c2166f72aec8b678af2ec109866292a72875254c34fbac5db3c7fb3,
  0x928e8734eb9484c2e8b0527a3b4c796857a9e4e3946d49cb710a8115e951922dac29f2724e4752ed621bc5b4fbfc629ca3556130e4e6568b0d16f130bb9ebcdd,
  0xff1dad70e260a4ab0b264e3045c982e509bcf4e3474ed7589f255fec99c9572bf271bd39192bfa7695a3a37a6e3258354ede2946f1e67aeb06f57dd6e327a529,
  0x49ceb4f8a385a947293e245766094a850ff758b328cc33b64e3aca5306129512f7598e5bd3d0de64bfcd7a5838e6aa48c91be7a8ebac64bfeae4f49ed042ee7a,
  0xef1ea799d6c53b47f96675a127a8eb3049f1d6a329dca15e7576a4472982578e57585395e8713ea344e4e9d20284a22728b325af51eae52b89d
    ]) (by decide +kernel))
   )
   (br 70
    (chk 9 4 2 2 6 16 (p512 [
  0xc42d327ea1a61876bbe6e46c791ca454f24565ef31e70b28d9282882a9c3701d3b4a3648878296c7694a7ca0c3190e53cddfe224bb2a47f9dec92de5dc15d6af,
  0xf8bb2c4990b18a98a76bfd1340d421767fa3a89cf60a415721f32b12a9f256abbfc4fc745193a27cff82a6e4ae36a186867224728e59591271a6e4e63b0553ba,
  0x7ac14518c9415da4ca85ff1b0a594a2a9892f4dcc10bb35ea28d94a4e8bb44cd760cf44f5458fc5471c445ae5ea0a8e93c747c8c10dac5328ef3982c0c314ed7,
  0xbe4ff173abc55c705176548c543501509464bca31f2809eb05126618ef40512a1858ef294a910d7c8bb295731bd3f051055893261a85c628cc530424c7380946,
  0x2ef22a5893a549465db5c63b8c54962ff39a847e85b21ca75d84096d461772d4542dc9c41889518a349ca539b3e1630444eae3064ebb17662982a3203157f863,
  0xe6b8bb30440a25fea31464aa1a4bca35d9867314b5d8f37294a3987aa8d2a1ad2f54c544a8e545454cb5ae719150b66b112c92c4cd5d8c33b48a94ee35185497,
  0xe333c3e8daa9262a7304112cf8594
    ]) (by decide +kernel))
    (br 65
     (chk 8 3 2 2 4 18 (p512 [
  0x2a3ac918a2be4b05a08829473d4ac33d6f928a177dcc24a9c9ac92d6d2b57b0cf39bbac1caa39773d2d63054b5acb5a2c997a96b71cd51d4e4a8c9e0a80a6303,
  0xe909768c549488b0c7fa7d1d6492b35430e4ecf2ae7f96113d5718288a5a9333e569f1fe33a76b7b8c9c9c63246716d9f252e692a56af82887274142c5849e69,
  0x5e3d54624f0515ca13bcafab867c14a7a8433e0a50e6d770b1766a93a528ff2dc3c90ebb1764fa8d924545896e5d9738a94b5782b8c162d5394e2174e34388b4,
  0x57a8c648f94c58e495014c64e2141babca327a96d5c7693280c9dfe15e952c5dea111f29509579466789f12acf4564e49d3533c8b28c8aceeaf050cf829423cd,
  0x1252944050da5aae653d41a49f3ccec5d95f2b18652c4e9e55e45bcc1a55e5dbfc3498695152
     ]) (by decide +kernel))
     (br 155
      (chk 8 3 2 2 4 14 (p512 [
  0x7b3c1caa119cc19c8f2a78992d424c93fde6eb18230e2657d72629357a9ae23e6ba54c53d52f46d39378e51ab2922535272425d61db6154e2b1f29e7ccc54303,
  0xbcaf64e365bc671e5539285786f5328c8ea570d1263e5ca516724e51b8ec95421664990ac525e8ec15153fd920af828cf2561807d4286b0e3e57c64a5a5b491b,
  0xc99da5654d474e52b7fabcf3113495f244e0aa59130729bdfa96d2d0979b1c6288ea5e65869ea2244e99a935094630c499665196297bbc519862d942cf85c6c5,
  0x2242849eff3bc6b8
      ]) (by decide +kernel))
      (br 80
       (chk 9 3 2 2 4 17 (p512 [
  0x10c73aeb66ba1c8994b7ccbde62c454972226c755d1bcd9466f30e163ac8b33ca930d3a42c8d9df2b19e729171311375c7c75973859fa79c94c3a3a92cc5db2d,
  0xcd86a3f4514ad77f881315093358619a9f12f5d99a6a952ef09f22d31a2bfc51be48496245a95c63fce54745bcbcd73f62614ad738c61b245786b52cfdad9ae7,
  0x316564ee1a04fc0ebe2dcbcb9cec97a37399ebac274a58daaf0120675946ff71c14334bb4c887499461cc2da643257693112a318a43ac297c25d67e88b28c848,
  0xc9512274eb2bc89a2c80a1a8ab548a9ae89a565894a75d04759161c52681a7c4f8b167a2a75ce5fe22667a07738582ed2f4fa569c9473d4751b4349788da7379,
  0x25061313758cf21c5893a43cf425e75a9ccf388eb4e90e52994769f2274bb9e95155d9b57e6b1f818bb30cc51769389d21e071312f3567a8ebad0125e8d8de76,
  0x428e2a4e9ca52bf4779fa89a964bca375c744c5fe7799f0d0eb9795e448ae4fbb463a4e5d895d15490c393a3aa2cf4648f2254ed8d89e9b67325296a09714be7,
  0xe59e857cf54a67c25251c63cc62bfd019ec5
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 19 (p512 [
  0xac6c629aa4a95f1a44eb1525255d60da9d449738a9e45b84faeca31d67c96eb1c38a727d7314a4ed3f870f89da5ab113e95a02a52031563875ac4c5339bdc705,
  0x766bb142a4a5899826b8b15053d4bdea0ea6bcd52f4a85dcbc97a6b1f628c59c9be0605b46ede9386f435276795e4be0773859151527f93eeb18aa32023156e7,
  0x46d1533d2689875314cf455460da9f35512791ea5da2655c77519bc27d2b49946eb7f87596651ae4a09479aa5ef50e54e95f5cc7c5c8cf28ca72e68e6ba543fd,
  0xaa789897cac3a8fa4292ac9929e44e6de27ca74996f33cb92dd2f8996f25a8d99e9344e1a57d1b4ecce519bdd619f454542386340ddd3911652d469f19e8a92a,
  0xcc53fca93cdd69524e1faf9146cf3c8495f36f33cde2ecb70852553e4e55e49c4ace485b089ea5a8edce372509f13e472c526334bb1d566518471dab716c959c,
  0xb1bc851d653982871ad3e11b7aa2b01167093ac579d6f3978379cca344e16a50333fd828595261893c344e98aff3b5462220cf39ace1a4ebbd0b152ff3b6363b,
  0xacb772aa451871a7d225b88abd4fd28d5260a14619fe8ea121f5da395fa24f318083e9cca333cc186a745bc853189622ca32391328cde38c72b044594647a985,
  0x2583cbbd669890ebb23aeb4c837c2d112228abfd12c525e6787f9bd465b8ff579d4719226183cbbc2b21673598e50ff4c92271aed4e176729da793148b4f9f43,
  0x21ab71157aa1aaf23e77a26859ea1b4ff3d62a584ff758eb2cd462cc
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000040080000011020001000000000000000000000, 0x800000e000000008800000000000000000) :=
  (br 121
   (chk 6 2 1 1 3 9 (p512 [
  0x64f9664547dbd469c94fab118e45c4c476621f34b4ddf6648fb3e51191c842c5a63e5421eaa5458449435b3e46994264c955e42cf58a87d8ee64abcef31d672f,
  0x7331c50c954915e1ddf
   ]) (by decide +kernel))
   (br 152
    (chk 7 3 2 2 4 15 (p512 [
  0xd33e46b11aa1fefb7a8f58ec84779f6cd085a42fb569c6729de7f9272463e46d8da6627e4ebb7aafc88867dbd277da428e9cb1310d44ca3485fe5f9c6235eac7,
  0xb9277f90c7a9de6f0d55d986fb1f31f14219250aecb97f8c93bdc63d4ef8594921a991764ecce35ed7751ea779673d7da8c869f24345661a7ca7c3eb3df62dc7,
  0x3fc64bd47799e6
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 16 (p512 [
  0xc5a61fe893e5769f166cf2429b9214e8f933d37274fd17258a953f1b26e35a4266bbd26126a54344fa5e7f95e5f8bf2be52a8bd434d132c54a91a7457ace4efb,
  0x4a2eda65254667a7c2f9ae7793e67a645988d4859e4fabd162bc9f09f30d5f050d792c8430d5e3e53eb115b3e53ea320ab49397ca46ff1465dbbd0634c7cbfc2,
  0x4b24a2250d285f2d315ec34f8ad4e433cbb329a6773bd665bd4b10411a9f529de5f947919674903ebe4a535a169951846afc6704f5f9ae6f17e485762ee92cf1,
  0x4bca32d24bca392a52f93f5424bcaf284354a146c35a6264948417cbd4449f2ad24a7cb3451bf57f0b0a526481678a56993961853cef919fe61c6cd33b8a533d,
  0xdde28b237ec7c2b4f5294af9ae8d2646ba25fe718e30fd6ba951633c52bfce53d4e3498c959c4c4344fb8d1a4187d1ea57a943bdeab31fa24d66ad14715648af,
  0xb0bf45c8c9e9eb153e6ce0d52b5ea69e443257e77c8cacaa69d993152761a45445a2aff3e542e318e4fa663e46bd2cc72bca5cac6493b237f9ca27c2859a90ab,
  0x8d50d78d923b0bd435e7a9bc547ad15fe45622166459cca34cc499465993d2fe763e666bb22a7cca4aca22b09614ce532386bbc7a9fe494f52b5f24151120b5,
  0x1711f33b514a58a364b5c5287ec8c7ccee7aa79f42d992546763d47a992a32c5ae48cf9a287ec8d3b0d2a248cf9869af2b1513d67695cdc2af675f8bb5
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_7 : ClosedState 218 (0x2000000000000000040080000011020000000000000000000000000, 0x800000e000001008800000000000000000) :=
  (br 95
   (br 152
    (chk 8 4 2 2 5 17 (p512 [
  0xdac48d0cf5db54ed7fa221da77aee171509f698e50c169a7c34d3e39a84835d98d324ad5dc3eec2bba7d4613ebb1cd62246ff38d8f2714246e167c9277d9c6cd,
  0xd4ed44d119990d1ca76d1575495423d47a9ca4f964c3aae4ed3e4ed4f61d466f1325c90b2655a61d476119285a8427dea6aac636162d53d4e363aec4f5477788,
  0x1251de718ff69d5c394f289ccc7a9da39a5672b1c6aa4a3bc35676a2a46ff0acae277cedea43c3513ab886b
    ]) (by decide +kernel))
    (chk 9 4 2 2 4 20 (p512 [
  0xc99f47a58add3d8b1cca9e1c87186c3a5ea3d2e3639439a46bb171a5d755e3e54710dbfa8f1b6688ca444f1265da8e34ca32b4af2c4e285b0451d465dc8e4efb,
  0xbc9187941a648a9026998e912a67c9829f7f8d385c7c569f24f80dcf94593f5353c49c4c3fc9f21ce510f51a9a27871aa49582d330e898f53e55bb89caa31257,
  0x843ea461439d52ca312986b04cf7fc4c285aa455da284c17e9259388ac356712569a36f97189328c21d5e51ccdde24e831027c9fa77a8d9f0b09f31d7625643a,
  0x2469d91548dc6ff9e93d12f86a12ef296b5bfcadb366e33449a46ff45471a365dad656be6562b5ca213497684adfe76a12cf8c8a2be46d7e87cc54a348ced92a,
  0xa562c427d6251bd4cd21a919f2ad71a4a2e44c93e4becef5394498ad335463d5154f8875c9154cc348a9f27ac95de7d23a336123e5150ef2fa1c33d5ac9868d3,
  0x37792345511425051334ed238690d56d33b8a575771877146ef17651b8c5167b3b1c72b938bb2b460a46355f2e3699471ae4b67123828a32ec4f6af3b2471b7a,
  0x5937958bb2525dab4af48c99a6456982a377856be4c1718f54a56156460b8e2a8d0c95da8e48dea4a5714ed4f4f6ae2db2915b0921a56eaea58af7ccec99a232,
  0x4d2b3e5230993a90648bbce3126919f2252ff3bc7f9df2308db8cefa4a4af94887fa46bb5accf4cab42b49f489323e646cd0c14895ae5049deb3b31cd3bfa6ea,
  0x1373
    ]) (by decide +kernel))
   )
   (br 125
    (br 147
     (chk 8 2 1 1 4 15 (p512 [
  0x14e676ff25e51879d3d674eed210b519076f0eebb60973ad977698b7ab74f4ecb19192f42c34d3f7125ea5bcc5da0a85d045da1697ce56616279dbd2f42d86af,
  0x1686accad23282a1a43526b16992f1a650acceb56d769f0f30b10ce69e4d26a3b0469946b32333109f5b2b6bb4f8915051b2eddf4f262ae93d525192c287a596,
  0x439660ee932ec87468a32ce5ea0bbc4e8b329452a3459a846aac52246d2f49451bf4f5a0905294a3a
     ]) (by decide +kernel))
     (br 87
      (chk 9 3 2 2 5 24 (p512 [
  0xa12f28d02415d53d3fcb18cce433c6793e9634d1b3f55a0d74b1cc8dbbdae2b74b79882acc58b3d239c8ad75a74446a69191b568769f3453fde648d693e672cd,
  0xe50b2c52f529353154256c1de811cd761cd6fadd2c5b69f2fa29fef31fa415754a4f93967a3f5354455a5648dab53b9281d55a9f2c4a1235722ed0b2db113958,
  0x41aa74b34ca59194f5a6a0a94c3729cc54e966993e528d3cd8a7d2d054f44f4ad434b9698e661cbc5190e61c94b0a533572941b88b8c15254d6235d2966994b3,
  0x2ec51b055b0d34f9332530e9627c99308a53ad6f0574fa8cc397b9454e966994628477966698f5c6a5ea51fe69a35762643d696b7a43715ccd7236a3166d3568,
  0x59e14af96990d46d4691b5c599a6264d3908d39796f3ae4621ca335c59b4c5296b3d6e283a589f0895291a4953321282469ae85a8c6bcbcc2ad0f969a4660d1f,
  0xa27c1e4ef8da52a53b4c12e566295a634c9f468ed23532314b314a4cdbceb918b7a37491a63e54b3d3154116669a228dd2c1e48759d6c47d11b7a3723b8aec29,
  0x4449e9114eca152ad6166a54d6334b14
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0x61fe2ccf289aed3709eeb1d624aad29577210e64e54b8da752613e5bc3d6df215da94a11214f97652deab91231cdea0dd3eb9ac453ede29ebb4e4918dacd16cf,
  0x8e0dd768fe1c8fe7c0d6a306ebb4fdbe96ef04f4e4c64189f1624f890d3d6653e4689dbd76176651762ed4246a7e36274911ac830a1a986b4f8dec1a26bb46e9,
  0xeeff2ee1dce62792f668ad47d474a6720b29f2cc86b344f46b438b366ce63653c4999a97a1641d4cf32cd7627291ab6eb2471b1d73711bb7a474f518bb0b328e,
  0x4c466ce434c836aa1a9f35df246445b54f929ea3246b9142869aa48932242eb5c98a2ed6b2947960a7d0246cb795c6b09e6b962629829306e34ede464ad9ca7c,
  0xc518eb52ec23ad31888a352e36b91768da3e9eb14528a52974721b3d5194b4eab447cf3389113cd1234ceb56849d3d498db0476a0a4c4eb5c8716095b394f8f5,
  0x32d39d8d598a76729f1765c95a98860c15313d51a15a50aeea61b51b1725da2628b538da4ca3a8d4b438611428cbac5bcc275cc4758b1264fa1c542264a144ae,
  0x5f1b23228cb397a3eeb5d8d30ea88a4a7c9424897662b54508c162a4a56c6c3394b46c815188130d83370833ad464994b46cebb694fa0ae4465a68d9193f6da2,
  0x569612b65e30e9f4b8d8a3a937f09e182569736156e5ea3d2dd60372cc4ba7dbd8704fa7d2ca58970d01712e9e34d0e812de43896b90d3a794f61c774393d53e,
  0xe541182ad93dca2ef832cee22d6f9a3875494a519fa5accba90690ab459a6252d3a1276f86ac5a62ccb9164498a3599bc5298248a3451b4c4c916b12ee30e7a,
  0x2e4b12d68da46bb0c62365f519863e50f2f09e5ca1a
      ]) (by decide +kernel))
     )
    )
    (br 127
     (br 87
      (chk 8 3 2 2 5 15 (p512 [
  0xfc8de71f2ee7c856d8547759192969f3e4a9bbe762ce8fbae733715146d11a99e6434a19e83199e50a3f53828a147cf3465621e5051e6b0d2e463ccf948d9b2b,
  0xdf7113246b247599e9d9dc3475946799572ee7599ea11dc609d6c5b9c64a9a462822357656c8c2b55791d4ec23e5fa04095b3d524b943c8d195ee72b584fd5ca,
  0x64d9c79a36a9a46a384458a76b267aef13d234589f371b39de3bc772b4c6d85117587ca2b7129773698b39
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 19 (p512 [
  0x3a84c510d46b063205ca1ca15dc8cd31cc9f8f92346c9192346cf558dd48da472124231632869eb3b1235da73139881bc9f82b057728489cc4832bebbc8e56c7,
  0x244357324ea679a84b4b4c9da96668bb50c64414f334d3a3ad4b518d38aa0e4e9f0b931521a4905b09692c2c148ede948b70ca5da528ad861a5dc38b05ea2e44,
  0x204e334d92324d3416427aaec7ea0b391c66090d6b8e34359252e6e7ac544360a50b3676176f52e6a58f551b2477926a134e364acc3a8a6091b0d296b990d51b,
  0xbae960d35dd3d37075a94c18cd2de624cb0a72445054e5267189d419e6eb958869fab121b05061b78d7464f9a594f5feaea327a8c90d305714c6baeb232698a3,
  0xc3ca1c8b14a8aa4c56962a350be445545698a2b4d37c9898b4d45142ef1a6a29830d16284c65d621a8cb0486c5424d1f35d3927cdcf915a77a3220cd324d428f,
  0x516ea10eb5bb148a3148fb4c9ca74912645dacea30835ba85aa064c3546458c950aec9d2e423a4c7746a043d531434fd46d769c9de6b851c3486cc5a614a56ae,
  0xb1d689a364e59e6b8837792346ceb145699d66ac34ef1a6835b8ad1f48db5ccd106569926bc34ef519dc52919434c55d8a528d722eca54648694a60a334516ef,
  0x28e0a28e2a8d2a71b6b95752c182a57ac8c3e93958a8c37a4d9e0abac54a6ac4d6f24c4e9270d16f989d71927a8a8ad27682c914a4c992790a5244b15da0d6e8,
  0x11552b4c46b2458c14fa0fab126291a8d15325420eaa52741bece869ab052328d22aa12b5722276f113a5a1c7a9763d6d25c8bb34d82988f58ad043b4f5528a5,
  0xf271a42bb1428da1c35d1a50a4c918bb2e5424192326e5d9ae43a465ca84c6a30bb468991c6a324ce2
      ]) (by decide +kernel))
     )
     (br 124
      (chk 8 4 2 2 4 17 (p512 [
  0xd35ce315eef51a84799ae7782bc8b9794718ce351b5479976719ae95cf44fa3e6bcc428ed694c3457a36459623accf2c50bad9ae2ed419795b4bcd751c9542ad,
  0x535793e638af61a2daa25f0b1c442e0aaf0af31d0638d1649ac43bd0d57a1c58cc51a0f25bcbc871f4a7a57414e45d95e3acbb8f9af3d27b31728d54f47d15f0,
  0x2be6f3d4a4525c66bc1494a16fd9ca621de5c539273254367a0f377164814e49995abc9b8e230cb743877abcc331d0691166578c72bcde2bcef4c8af619cc678,
  0x92a1ad315e82871d9cd715e6bc8dea69832c141d69924e0a7eac44f946d586a34589ae27a72a94b169cc43f60a514759ae77d4e4a4149bbcce39e8eb4553d4c8,
  0xe34944fb34718b3b8cc17a9d6a512f38e4a7ea166ba246389f2bd4925f2575a7a7aa640a6c6a567994f1ae9f1e72f3ea94e5
      ]) (by decide +kernel))
      (br 126
       (chk 7 3 2 1 4 15 (p512 [
  0x6b4d1322705858af34d23798872c44f962f318f138fa348f8af27c93a26d72ee58ad289a9616ad893977132c465529529caadcf42958f25798c72bd272ee46a1,
  0xc4a31aec739827daec920a6ba0e4e14648b3c49512325231f10d69a7d76494ad3547695944daea51059295acf9cc2d2313a2b49da0a162c52b495a6f30916788,
  0x14a6f3249d18f1f1665050d3d53e20e3e1aeaf33c67a
       ]) (by decide +kernel))
       (br 103
        (chk 7 4 2 2 4 11 (p512 [
  0xb30450c5465146ad46bbc415762751d18272a8dd67ac4c95aae8a9663552f106c3ab7575192f44d059389924489b94489dc9f5d8b32ee50a8ccda3651c85df0b,
  0x1234aea753713e578c94dd424de1b250bb4355d326328288fa050d2b49d50c24a28d727b2b0b38ccedda8a8a1142d52b43ad42a325e9a9469d8687295ac97a8b,
  0xb
        ]) (by decide +kernel))
        (br 143
         (chk 7 3 2 2 4 13 (p512 [
  0xf7784b21ca599a97bbc759deed50845666af1765095a9e8ad8693aeb11575b8d3f090b35d9571ca732aeacce4cd76c2cb788364cd35799a21c9f5dbcc69a2705,
  0x266ababc5dd42d54bc526662edc69f22a5d95aaba5e8d05293a83758aba828ea0d2
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 18 (p512 [
  0x13942234f79b1e26126378ad3b8ad43bbcaf9a628d6d17691778bb7a8f58aa7c64a2a7acbc32aba5d9230633c8173050e91195de69a16142ef8aabc98b1e1a8d,
  0xccd72322c5ae698ed50a9462992c15794526657b1415b8ca6e8762d2d213362217613ee352aee91bd45cbae0a31c959314addf0b41427aa579a0ae325ef58a91,
  0x5093ebb09bb354256d92af266ab81646f8da1d42a3858eb20ca315c5bb54c944646ef0835d9463b4ef564569772114acd4f8ad09f2ecb64de8aa524276b065e3,
  0x86aa8e37bad15518b710f1998a8498a2a2ecae13a794553e1c656a85aa8313a5d88b334a32ed3e938694b0fa568991f4ad5995798b25157a89f07343a5ea1192,
  0x72645ddfd276289f8e86ba3a5dd6cb351a84a489fab89f97b349bc56122bcad27a56acc9d13a5dcc4718e64587121cad4f8bb2365dab51925f3b598b3584e38a,
  0xe454cd4744658e40a7a94abc639ae21e272f14a2067a93a7c6388920c875785899ac738d3e44d770b50bcc474d70e32744bc79b0a94b3629dac914a1e72fa488,
  0x5ddb0b13252a264ad1d3551317d11a78b335c9d1630b444858ae3993ac924ad3578b335c57c2513116d3978d70f2b33ac9ec44f542c858a5275ae3e91192b4d3,
  0x59cbe0ad70186de8aa8cc74f85be0aaf0c3b9a6f2f6b9474e4e50a54dd67b7a5f254ad130b3245a6224b12649126e3ca4a4c9239f578b356c5dec3514e53b97b,
  0x93a584719e6bf0d31b254f888ccd5d256b3c946b2ed2f5788b296899772f2cd0d15b59937508b12b4bb86abc9e92f8c856b4c9d8690d3e8ed2b50d50a7e12eb0,
  0x17663c152f3243147d2c2a5ad8c986a2a9f21a52942325392ec64c9437b8e5e499671765c93b3d19a4ca8a60
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_8 : ClosedState 218 (0x2000000000000000000080000011020800000000000000000000000, 0x4000800000e000000008800000000000000000) :=
  (br 152
   (chk 9 3 2 2 4 16 (p512 [
  0xfa2a9db8d0b2b249a163ca27413243cc8e0251d5750d0b1c74157d230e61ccc39b937a89e45fd438ca6e4de1680a0f6b1c65195a3be168393738d0b54ca5eb33,
  0x6515404f548433602e344d8e1524a93e404edb4b4c7a9f74185c9c395158399e8984f957c5c65234dc336d639c1d0b2469ba0e85a8c4dd0739a1643a4f29778a,
  0x51a42ff2ec4f8b15dd2609e8ed32029299a7a8a334e8e49577412bea4992589523b4d5584ff44a461a49f2c582a724689850d451b224c1518ed69a65f648c60c,
  0x9a69f2a42b646a0a32957fa2618cff176b59c6d53bc3ca46cd246e58088d9c6ad234b729ca90a721d25719238da86bb07d2b47338d82a89238da8dea28c4395f,
  0xe92d74a9c38ff50c2ec89a8dfe83c6476821dfebb34e8a9ac8eae03993df671957355fe85aee3623737226839a71928e72c8d8f21246544d31826abbd150c18c,
  0xdaae146ff91bd41b9fe4c91a34d3e0f935a649358a1c69c2d76394d310b568f542cc951942bb0c3928de3d6ae33c72a3b575198ea912377b36531b15a7686a89,
  0x82e3394ed1ff37c3b4c176a37f98ea19de71d5c809ea1dea0b94f58a84598f014acb76699f34ce31df3b15aff27a72a6a1dcf9395a63ecff919c47db244f5877,
  0x38d4142cff1767f9c683a022
   ]) (by decide +kernel))
   (br 153
    (chk 9 5 2 2 6 19 (p512 [
  0xa20d5e699414ec7ad4ca9a7c5493e8351d461634128e505de69ae4a1c362a4153720e46e6e82961699fb0d0ca1bd46569f443d0d8244d3b2765da4e831dd9f0b,
  0xdc4595f2326e43a848ac152a5c4f55249ea0ae50a142a968aa56822f6af44c8aa53592a64699e89548c33d47121d3e67c899864f07c2fa7c832bd4751bf44f9e,
  0xa3c1c86b8c779c68eca451e0f153e8e3454cf41686f517934cc728c4f5daa183c4c5392242824696ad414af20a37912a10d234eae4695ea7458ad2c4d316b86c,
  0x2a493c8e02117230de30c6f91a3a8ac3427c15c63b57d5e53d43435a1b811da324b1484d6869e490a8eb3a023250182a6f6b24651ca9cde1a35ca60e0c99ea0a,
  0x44ae96c1225154de12415150e243a47450e75333f0d13ec728e254792652343abc324cf27c9a52d193ca8c8aa8b29839a6ed1619aaba9b860aee92146cf94a2a,
  0xc74b0a9235ab655d4243473a594547683099d850d4c930cd0cc73cfa2d0e434511ac509cc19c8c4352a6a95a8357bbc5c91a5692a5192960abe8aa6e9191928,
  0x4d23238ee2ae8b107a0a6e9354c5da0233ea6839072b4cf49e7ce619f1948c9309372c048ca83099390723263cc948e930d1234061a436333d116808e7354848,
  0x5b454ab47914254cf45098e2848b152cd13dc395293a362a869572ae811dc5baa4c791b8c2
    ]) (by decide +kernel))
    (br 147
     (chk 8 3 2 2 4 17 (p512 [
  0xecc621a631dcfd4fd2418c7751a644a8494fac4af0b1265263184fa5485a286327dfe0d2932c652a76084c8eebb0dd9313c5d8d657a36a30d6318c351a9e46fb,
  0x5a4068ea377c8c86a4621e028494244c4ca4a4a455c6ad8f567c2c24c872bce65187f9aa7328ea24f46ac96364953d245195d88d42c2ed0b51da627a7c49a8c2,
  0x57e1a8abfc7abbd823d6b60a2a54b186b0632e315e29c4092a631766b438a734cee0ee409acbb518c710ebb64ca341887081438ad41aecc7718870874746c579,
  0x46c44abd5b43232b98a99930d6099f2b08720ccf21a9f28e8651480caea62eed633c9f9d895b94af304a38c8ff42484d0c8aa12c1a0bbc5198e549a64a9ea648,
  0x8ac34679494f542305eb1b464aba1a2c2a4c35822937367901ad95b8ccec7a90d67a828c90944905292a0a8ef5193196084a946c1
     ]) (by decide +kernel))
     (br 144
      (chk 9 4 2 1 3 16 (p512 [
  0x3c547fc8da63bd0747d43ab869952a1aec56b25472871d8dabc589aa4299a21552282a5ced0748c8ecbc71cdc20eb12a5eb8b2e4fa27689bfcf98f8a0bd686c7,
  0x26929f5a64a434c53acea39ea4628e527d83869cf4cd32571394ed8fd5cad8c354cc17da2a7f8ef54cfb9da0e59d1150e4612b250ad394fba58ad54a3b0724a8,
  0x3d4ffad94ba993c7f9eb879ec6c424f51eb05465c62ce94ab4c951dfe0ef52e86f929228c89524fa8cbfc7fc4d76494719ff5b48c415ea24af97799f438d838e,
  0x883ab6ce27e3e728df0e4949286f933e4e512556c1df6d30fb82a3a38c4d63a5693dea3fcfb0ef8e99a41cff5693d87a48e51165195b5dab4cd9283bdb4678ef,
  0x67a514ff76a8f871f2849fec78449caad129609f451bbcff222d527aec16b5da8eff6a9ca7688aa0eff3e4859fe9fbd88aa0eff3e476c74e520e2cae6a590735,
  0x1111f23fd3efb1caef227074744d51d7aa92928cf41cb93fc35d0
      ]) (by decide +kernel))
      (br 141
       (chk 9 3 2 2 5 20 (p512 [
  0xa92ef23a8ab8deb371433249313d84d044994737778af41449b3df62b4e51df411fe77ac64615efb9290d2133b21d11718ff38c5d8bb58c8dea48ccf38d8735,
  0xbd0d1077ea14f910dc0a2a394ad779c6730e65790d7c9077eaa6d228f0d31c9f19b0b10966be4e32a6a251ca3be451b3c51bbcc3a58a8abea2a8ea5c345c6b2b,
  0x41d9a6a9f67c92b33cc94ac94839f646d847e9f2b08fb17ccf92ab42a5237ea3b3d50ca43e4fd5fd8ba7ab2868afaf877ab2639f2a1ad8adbbd053f50ba185cb,
  0x1f283b355a524a59f641cc1a4a4ca19f656a569558856b2495123779f660d0d5e1ff433ec6f1de71a0f5709e619f6a331c7f9f6af548cf23a5d5453e5fa66d24,
  0x5508fa89146569eac17195b61e16525114f5f61597c982fb57cbc7799e858f57f98652d4f176b6a7a4f7d98b33efb34c7ebfc77a467c91602d8b398fb7f90ebb,
  0x29eb6192cec38c5dab471ac5262ec66976e3a78e31e4c922a7c850d6d418399e8b618414cd50a4d437f8a3b0cff34d5f2b1462dc95b4d4127a3368269c544151,
  0xa66a9df3d1de85d0c69a555f25066134bb3bcde33d9750cd35196e3d54942c53ed2a0b8cef8e87a9de2c6465d60b592ea5e543b6aaf415242aebb56a0a404f97,
  0x77a1e860d67da86a32dc7ea0283ab4b116e7193e2af47588ad2c71e77a1c589434584f55d4351b0c71d3c7e9455b55b33df6a7a867a152fb3bcd3354a11f67a9,
  0x93c37abc57a8f6151cf4324b1499462ae71a1677de4fb4385192afd0e527bed0b38d8642e9e176509629319ea309e3e5c6c342cab8cd3f6e6afd3cc38f971a16,
  0x1793f5618ac04b95245096e2ec6a986a12dcb12b49e56d431774f51d5e5a55330ca9b06bf
       ]) (by decide +kernel))
       (br 138
        (chk 8 4 2 2 4 15 (p512 [
  0x3202bb31e56505015147aa03254ac80bfd439d90d21ac947d01203359187f99260934332027ab1c948f245982a371d5c3ea12283252e49b941928c75cdeda70b,
  0xf1424a91a2848d809fe13e29d2a4f2027a94192a22c7bdb8c2b30d425ca60c9e92594d1c2795ea3a8e461cca1abc7d95bbc72909a0894a6b417fa0a54d431bcc,
  0xf52f4dc52c92b960252ddb2b28a564f55047aa6e97a8c794045154776abe973b17663811a9f9ea774b699014ed1f9aa523d51f11f59d4f5da536191876abe86f,
  0x80c
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x58a366be456834d5f4b2165666851d2d4555e761faa189c1c8c9572bcc715b672c8d331c76dc4e58fa24718871fea3428ad6692b324a299243c1d13a5c8d2b09,
  0xe877e1d2344c21cbfb05fe89a16404a8a528b1ca8183b4c4dd2f44e0e77871a0f5b4a4c933eae44da655ca0a8b0730e46a34284a61a82bfcef232e32ae4acefa,
  0x8ad9eabd3b28e0e8988328ddf4b12221c9aa4d6b4ec6a9df5d56a0ac09cc4755a3fe0a48ce33be6acdab88fa5271a3b0d1a65d89bd2cef50a2664b9452543053,
  0x15a2569b93ce64384c9ca56b4cb3c8d5e3954666c1d130af396865199aefa595d0f941daa82dece55158e3fce31b471b5486a0a729849aa022b73547daa21c95,
  0x32910794d0450646a8a964499f357fd5c9b8a093c8526ea0e1c2ec9e428bb50485c3d15a70b1c67c95e8384fab4d541f0e1f2a29fad51028ca0335256ad9829f,
  0xc5250d0eb354a5827c895c364661d7b11471145bd959a5cdd290f5a5d060ec728e29c8324c8688a38b1ca4a8eaf32656296d39e91348d29a08af34c50e8ebf99,
  0xca6a9164ac1cfb1259ea829a8a72dc9f2292b388ff9b93c44cff8389abfd373ed1327e1e96214c3b043fc9e4951f839473fdf34b0499cc9ec395f2b1ff23a2b4,
  0xe68b08b29c9f27b041bd6c95850a2c9327c9e22c6eff1291932327b0e14127c9ec17d827b0f3d4753783a8c54df6579f27fa2651d534af0e48c4dd
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_9 : ClosedState 218 (0x2000000000000000000080000011020000000000000000000000000, 0x4000800000e000800008800000000000000000) :=
  (br 70
   (br 140
    (br 99
     (chk 7 3 2 2 2 14 (p512 [
  0x440d7956edaf5121beada8193b22ca1829c64457d42dca13b315a56d7a9474ad394855b41d9b451e699a4e82a067a8a3c0d0744e631d16276891a62ff93a0f0d,
  0x4bd4b49c4aa4e9990a72a22ed315031398392349d6d7f93981c1
     ]) (by decide +kernel))
     (br 129
      (chk 8 5 3 3 4 14 (p512 [
  0x127b079b83c91698aed9a9f25252d37a28fb1f662d15ea5d501668c59e891a737539537176e382888bfc9f3628547c679113253e8fb0d3a2a6aba9f7352e3aa7,
  0x6250a2c7767a3ec3111458c55d9861eaa2a95115c8bb08a2ecc306d5d0210ebb315c60c152a22b928d3a1d4f505bc3916bb14642ab493b05fe29452cf5223053,
  0xff0ff3950e678ff35d16a51ca3fcd745a846a9fe4a8728f2cf21d763fd8220ecf58a8c2c4519
      ]) (by decide +kernel))
      (br 144
       (chk 8 3 2 2 5 14 (p512 [
  0xc7990738cff4cd46214cd5746285698a8b03dbdd6938fb3fc8b1ff231c672cc441672798f2eb5d8eb324791d6c34e88b394f5272799024ebec79d0c43c7d5ea7,
  0x25d61468b21445aec5b2e4c17fa7caea7ab68ff41d431f6859436ad155d286f5be8a2bec40b14b91e67abfd1647c9ebec919d7052b70b9d81c647391aa9f66ab,
  0x106609ca3c8eecf17260a1c3fcfb7784c5059ca0eff55d4367a8cabb0c7da6228c9d0ef5330d9e930b6d2d277d9574ce1618b3d414cd83882a0ea53
       ]) (by decide +kernel))
       (br 156
        (chk 8 3 2 2 5 15 (p512 [
  0xd75b342bd113ee7a4dc7dd15ca2167dabc57bad8a3fcba9caaf768eb42c813fc939164fcf4579caed82852a0eaf3159a3b4fb0c340a9d410cd5791660bfd4695,
  0xb50f0507db94ed3bd3a2bd07304a5186a7245023ad3342e6e3bcfb1f6a720b416a8ad2bcc113a60c9dfea320e829452e51d3bdd693ac448d0777857bbe4e5c55,
  0x4e27b454dcff758bacf5da871721feaf3ad3e5d8d73ec75cf51d508bb49875b14a121462aed4e13ab91d6c51ca1ccff508cfc7aecd64cc93a669f13ae51724eb,
  0x1d71d0ed459d693cf4a48f342eba8ecbc3567a7782f9834b44dca4f4ff44e
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 19 (p512 [
  0x9b060a2ec86a46f53cd050c615f059597679bac65495868ee3ac7782c9c41d5a82c75620c63babc932ec95a66a495e8b1de4c64e30dd69f1fe839f675a559b45,
  0xc19ec9cbf9922bcc11cb3b28696babad2a51c88a7c1cceb5c9463ed1f57a7430caf1cdd6394af93a847597215eabbad114ceba9ea949da6e9587d9d47fcee4e9,
  0x888729f688db451ab5aa3ecef4ae1a21ca34fa3aeba588f9f7493ac5393e9988175b143ad27bfa8f0d20e80c767a52d3d3550b11685bcc85bd4aea22868f361c,
  0xbac3ae7a4acc4245f6ab9d67f8ff60a8c4e95e88b353f2725291a623bd1d998793bd0d0ad72a8e7998a86c1c434a17788729de63bd0d3cd3e294c17dc9c2960e,
  0x1759769330c2c8c130d024aa8caf67813afb3fd0d3babc4155ea31feeb12333cf357a554e0cd2f244875051d5247d9fe9526679887a4a82bb05a798d50c4a1a0,
  0xe7f90e3fc4050d3feba66a0a3ce7b2312a889fe82b043bc613b67a88a0aa50add0d6191905528f360bed5e1f6af618d5434f5474579646ba04a7a5546394a596,
  0xdf2380a8c839e643507758a9a0a83a6267a2c4a5e6af15e3c916eb3089f3ad3728d0a20aeb66905404f522679ab74b5d91f22c9d33caf91a9c274bb52ccd77a5,
  0x1621ccf42ce35d891505317585d9d698a1c5dc150a2bc9d314c366a7c2bcb183a164353d1825daaf31475de19f0d47531504e32830544dea39505475071df3d1,
  0x3d5623ad3d2ed1d42d4982885bbd9aaf080bcccd42d0757b0c21b3156dde75a0e931ea9e9d642c58a0c8b5d8eb6190d4150749b3c438f2828914ad41308a52b5,
  0x8b1013d5aea528479a163b94121b3d20f2f3d50e314a5274f24450720e86cf479cbd0b4a8a5
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 99
     (chk 8 4 3 2 5 18 (p512 [
  0xf4ae464ad3b2567fc8dfa1ca8a9fa8ec1cd744c83951515fb2b9b89795f47c9f99c15c70d266979074acffa2a4e1f283a7cbb9086b35d03a08a941d495063af5,
  0x1ae4225daa093a28c956a9ca3e4ed0d53b4e583a5671d164639476c543793e3cdc640e3f459b8f31cad340ced8ecc47c9fe4bcada933349d2b3fe0a13376c1cf,
  0xff1a61da6723a909bd263f4e64752141a67071fe41d3e5d90f1f23b1338e0a29689a0a698474df8551692fd20e8fbb66e2ec769fe7e976831fa76a2a629c68b9,
  0x47d2b53848cc70757cdc698c51c6f941caea547f9fa3f52a62ce60a0d395bf65241e42415214a5da3f43f60e7198a81c14d38ed2483a3e28b0744d1f7e8fd8e8,
  0x14f032428ea730723ee324295a4eff28a89abaa1915959054552bb0c8c91891a0b07
     ]) (by decide +kernel))
     (br 73
      (chk 9 5 3 3 5 24 (p512 [
  0x7cde42cf06638c81698818295f34d3e1ac951f671ac4869c6a3379052b59e31456a7ccf25293bec4f9c667a0b2119f377592126e7d8676295aeb1467ac9dfea7,
  0x253a41ceb139839d62e4bba3c163a1d63727c77122328373b93f6f9b90720e2e4e3053d4609464fcde2a13983c14a49ea82bec5d94a4f93a830e63b9d61dc9fb,
  0x93c35de4ac94a6f1512a1c60a69a6e9f27542ff139839d62931b3ac869d7314ec7ece5f624f3d394fd5248d977394cc28d0d609427114af58289ed2c83236fb3,
  0x1f634cfb3253eeb3b9bc699764c4c121a76becb9183053892724f057a905304c528cd34e8829dafb20b074c493bd642242d39b93b3f5056b91114a36912ed334,
  0x8fb1b81bc6cbb5c8d37187dae4e375838ede77cecbb5dc5cbae1a34c8ebf5331a64cd2b338bb1bca53715fb7c35ae20ad70376ba3682a2c1b8bb2a53e83b4d13,
  0x99e6e3085a0a2af590a7c258be759ae418d63d46b1e68220244a6286c9c93a7288baca09273acef2127a76a1a2b561164b13bc6df63acc927ca335e6eef16f56,
  0x8c51c1e1a26ea79171b35cd33cc519a6e326ea5c362a475153ec40972718c1829c47da742b4b92ece30d7584ab4ca4c14e51769390ac51d68aa66416af071f26,
  0x365b572294712e53a28c9ca62fb4ac4ab5e164f46b334957985490b1b0215191757838cd3e51d718e3204fb2365da67057a848c9c93cc4f924eab8f9306df0b3,
  0x7e95c1de9ebb8bed3246
      ]) (by decide +kernel))
      (br 134
       (chk 9 3 2 2 6 22 (p512 [
  0x56af12a48b06c20b7abec2ef3f6b3291de7f94e38cef3f6b34591883cc52357497a473d9b8b1284a9146549caaf12b3955e9510757a4ea71424a95260a7da715,
  0x3e4e24eff2467db3c568ff5191657c1c7d8d330caf83ad3490a134e0e7fbe5faa72528388b21c2c495458f94050eaf1d6c315ea7159406c27e9eaa325624e6ba,
  0x91abe565b47da2c6b9d9232ecfb98a6e1a6f948c379a613f3d5160a9bbacd7192728af48cd3548eb5269634c72dbd0b07998a3102bb2c49d0c32b5d69f4bcaf3,
  0x5f6859d671aec45ae53e2e4b1618773bcf525477a67490e630c1ca2848bbcfd3fe4682a16c120e779374be367ebe472a8e5d85d9a7334de8a8dbad5e8724652c,
  0xc3fd455c9469d1226b758af5b42b293a230557cac828ad939faff2168f8ad6b8eed34aa7cab92215c8b395822467dbbc63236d7588a2916ff4bd761fe45ab43e,
  0xb28dfa11182992c11accf938af0e564a0a4e8a3609c47d2367ea66b93c9070a930546914acff9b8792ecad4145195ac16982dde4712567d9a6791821fead38a8,
  0x6ff18630cff60bec67aae3fd06a39392b15b1b1fe47d3372ae2264acd2d5d958a3568775dd14839577c9771d1632975abc52d465d8e341d2b829053ec6b8d8f,
  0x5f3ecaca927d962a91f6bb7e8c33fd07889073bc7e976c1615ca304ef10b54a965d9de51c6ce58e869993572ec2c66eafa4677ccd4b948c107791bbc6099e33d,
  0xd77d9c71b19efd5d895c8cd7325868b3063b976519a6046699cca39b9013e65e3bd4940469be67652e560f25499ef93b5491f2808bba4c2cef9985668a7acdd,
  0xb11ca4cb3c549dc2b9fe0df05101938de75a6e49e0aff67a8cc30ff2b87fac59e3bccf
       ]) (by decide +kernel))
       (br 83
        (br 69
         (chk 7 2 1 1 4 14 (p512 [
  0xe9f0bb2c415a9303b79faff1037fb3c82879b54ff808f37a9ae28cf37dabc91a0640dae83862c1cd36a8af203237f92371c544aa623ed5a41d5e40d9e34d3eeb,
  0x1a681858b4de62b4a92c4319e638da7579797c629033ec7a9e6c52b469b8d4a38c629f6812b5f23ee0
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0xe46b37a0441d5e7f8f279a56950ff7da5677628ed314e534c7fa0e769cb114755a274772542b4c3274ce93bec4fb4c4aac44ab14379fe3b8cf1dc6fb7cde62eb,
  0x4caf25681a0e69942653565248c81dbd052465190e7cabdfe1bc41602d330dc71512121ea23c847ca3509f66f21c775791f3ed9719a7923b29618a9589290611,
  0xdd593297abf469ab67c9073ce8a33ce5267313f43f60e7cb4e5235d0719e83c14d34e89f28caf52e6e1a74f49dc71d1a62bcd38391f243230a957c1daa33ce53,
  0x15244a767a41cfb30c7c92a56c7c7ca0e1f6af4a8ff56ce47ca66958fb3fd5e61c1444a76923ecc92466195e83b5452907a2a76023243e85ddbd272bdf69b854,
  0x8a9294d348cf92221aa0b9115258d8488b22514ff54575b0ab4548ff4dd5e6699256a241f6af34cb11e52a6aa0a7114a7c9373fe0e4cd07828a53e481c1e52a1,
  0xc9ea58986e3998a315e2bc877fc8c7f9f669a947fb3e4e3ed455b5ca544d30ff5d9aef52c461a549c89d9ea84409fe4e94a88a72c581c147f91f5752b9486988,
  0xde6627b232964e1e6abdd49d0ce9795e939e63fd76fb909232be025d527266c92a24ebec5497606a6755c9d918bb30df74598bd43d5763d53e698af28c57bd47,
  0xbb28dca919236a843a8cd3039210d34fccc27dcb033394b355233164e41c839f6771ca6aa1d5e17681bed9a19a819773d1773176c44a0aae52e8a2ee7a3256d4,
  0xbecc5206cda2c0434e522754b504d58087d8fb98c0483a63214a68ae5091396064a84bdf67fa95763955e4c467a544a9f456a24a79fe67c4c9ea6269c7e42ed0,
  0x5d95f212623ee42c5266819037db342c4af919a671881dbcd3355f745081274af13f336aa0649c52
         ]) (by decide +kernel))
        )
        (br 122
         (chk 9 3 1 1 4 15 (p512 [
  0x8db64214a5ca7cd726693cf68222d6917d51485855d541217330c57fc9d5e59c679fe57d0c5495e93bec4ed76a3c844f95f41a2883a06d733c4e97240a7e3b05,
  0x769f14b5d93ecf9086baed41093aedfe67d16620bb67a366749c9ea8aaf7ebec294b18da4e4cd2717658d459e1aebb30d0e2a4c3266bb1fe95c9d3e1feed276b,
  0x5853d628a95cc5441cff62a87215784e946cf2bd872324e14333a4f1b40dae49d6d515073e4e55788b679271868da4e2376f2b84ccf5452a576af1f28da4e49d,
  0x57cdc2635320d4a4c95358840d4a8b394776788ac0dae548e52c4bb28a459de7ea1c98a02d70d733d7662c554635c8728a1f345629276bca4809e650d377f975,
  0x8bb2bd9f290af2a68a9e8ff112af30e831512983a2a678a92be5e8991b2a51544e7b1d09e946bbba8f27287913f1b39533af987311468d95228d8622a8eccd1b,
  0x15e54c9d2f18657ccd1b1fe5d9de5b52f578a930caf83
         ]) (by decide +kernel))
         (br 142
          (chk 7 5 2 2 4 11 (p512 [
  0xf5798641d011767ea048098a9d38c7eae53e1d73d404b967c146b8ed3e4eb0e651a3707578cd4f890abca36487ca16af27da628dfa46d1338c57baca5bf60b37,
  0x1032bc42d5e67c846b91f404fd5d8c5569ac3f60e456022edc6a30cf51c4c3b62a3ad153e55e404e34f89f72b4c3193251847cfda3c1c50a366b9d66
          ]) (by decide +kernel))
          (br 138
           (chk 9 5 3 3 4 18 (p512 [
  0x850eb921695a3e28e0e325fec5578af40c3060683cf48fa0ec5236e30505729eccd1b578b981a847f952609c6c934d3e1ca8733c629729f9889f20eeb38d8737,
  0xb269942875792333d8618abb0f2ae8ceaf28240545506ba8b2b285aa4b6c853eb910519e77cf582588951a62e339246c2a99931f35c4f475c7d2b35d2a7791f2,
  0x6ace60ac51fe2a4c14054a72880a5671aeca9a7627daa72d05a667cc4549791fed7459de06d7fa2d0e20e114ed8f90b3cced39a54ef202314d782a2c48cef448,
  0x5058fbfd5e33c9f41479abd87011079e88b80857bfd29a58a33bc3e49cc05de8f8f9255fe95abc3fd0643b5e4623627c8ba0a42bb1fec108fa029f7f9d6af1d6,
  0xd124ab241931b3946495250b4d3e6b93b3fc48dfecf3bcd74590535ca93bca34188b1a664a7c8db5d0e21d2f334829922ca370735c22e36ef0a5334b22654233,
  0xcc11fea19ae5193e35d867187586a8dabca39189f01d529aeaf69879bfc3535cc358a5410669abcc327d058f81cda66aabcc3838c371a848392b47dfa20eff3a,
  0x9f35d2b3bc20a1ebfe3e6babc82b0
           ]) (by decide +kernel))
           (br 126
            (chk 9 4 3 2 5 17 (p512 [
  0xb5f689a1c27c891dc872be0aba831a292b4ab0464adf5b122959a7239ec449c88b27cc29397d90791a967a3ed0712746df669a0eafa28fb0a591992abcf59f01,
  0x58fb47d0e3042a53748e7a414b3a0a2cd16730710e4a68a82c7c516c2fb5790521d86176aca0641e73053ed3eb9256ba8d314a91ab68a15aaf1e67d9a69f28c2,
  0x134914a679438fa563e4459f29512b4512aa99e8952eca2a8e923ed132d7453e43e4bce154a095838beaf27ccfa2cf42567a41ccfa2d2672ad0d79e962294cf4,
  0x609aa2053a5087dabd52890868292919b39838459cdf222c8327c6b20af95d93941586069a84d7839374163e15ccf7dabc69b052a1533d1fe3ee7ac2aeaa2abd,
  0xf357962c31f6679aea3071608a59ca7c8294a16939ce4cd2a60e3ed0720a838f90729452aecc36b87cabca5438fb324a930c83987054fa84254f9578fb2eca3,
  0x41c67bec41da69989ba04694190f1f
            ]) (by decide +kernel))
            (br 130
             (chk 9 3 2 2 5 17 (p512 [
  0xb8da0640d06404eb40d4646d2b3ad3e405139392b2ed133ae663e4ed3ac1795da2ca344e7aa7a562bca5838fb3b92740d06ff27a49e03579c8bb2da76d2642cf,
  0xac1a5024a886ff6289f42cffa18399da66c1c37bec76abab6c2c48d76ff508fb1f66f3e4e5236636b8bb524b91ca4052bbd9a7338fabc405932842c2455d9868,
  0xb94f8ee1766098c7328ce540dae8b25e7282da6e432151f04651c453ec30a58de75a267a5c949395278593d2c29e939759f70720f01237490ea9c9f73727280c,
  0x202629aa9f0893153eff5d87cb149560830507164ce9f5ca1c1124a972c12a53e5d84fc7c31c9ce56ba0c4057610e3ea4221df2bb1f6c10e32ee36999d63ee06,
  0x16d52833d4490aeb1b6282d9f3799e849eeeadde50b508a17587dd74388a34492b3d6083e913010b635a855220e9d3044487917a4285aec57c6f719f6eb5ca7c,
  0x5f
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 14 (p512 [
  0x1b36ba24283a7caf1cac91333bd074dc8d9d6fb19301579941ce3e7d9312b5014fb4c51862d8501528ef27cfb839829117662a4220eaf668872bda664bfe8b11,
  0xbc9f9989f48e0623e9f21c3c90ed348c91a02af6a89512b757688392b91a6eaf27d9a1f69f3bd2325e919de64b94798892e54a2e52aed101729da615f6af15e9,
  0x778fb41e7aaf4a852a9285bbc4c5f689a2c5f5fe9f39457946329ca146ad52a24ba9f4579de8996222c33df6af1f6b19ea5642ed081615617d8c148c4fc1e422,
  0x242af4c461d5190bec9f0a55090e3bc52abca930df7019eb344390644cd7919a64f52235c835090739435d5a8b2054657441e9345394a48cd52a8450ae55e292,
  0xb291aa62cc68af90af3be46678ad2766221ca92bca333c51a0e35b4c5b65e62cc4c9a28f948cd310e3888769a46bb2e4c3146a1abe7b012622ed317d931808bb,
  0x2b464db4b6b2b3118a1bc9f33e622b45095a5da072924669cc4579fe194ff7d838c8451c0e5235cad98b167a27a329fe4f646c5292524d32a4bb6a9c
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
   (br 125
    (br 147
     (chk 9 5 3 3 5 19 (p512 [
  0xaa52a4ce5251224a506c10f32ed0f235893d2c34f59c28a9ca789d3f50d48d4eb342c33479448e62890b29d668dd6c8691b434834ab043f5668687560ca586af,
  0x353e21c7319a86da4799052b4cd4d6d2a51ae28d432950f5b16979ab6c197890d3cc9d6c92a52a50b330491a7ce427eb69cd24a2d045870ab4ab73b859053f44,
  0xb350d0e1e665404d34c8953cc24576870b348d0ea71ea728e53d55a21d3a66a6682142ed3f4ada82b928650eb6c9bfc34c971b06b56d4a56d669d276245827fc,
  0xad6988f5354c559986a1c3415a63699d63c89514a409e5669d4f8a310e50d613c8cf23243312242c52a408bb4fb0450582759469d7fa9c224ae19346ebf232b6,
  0x95ada6a19e6834fbfc5d98616279cf41c97c619e65d9dd820fc51532c117c6aac66240469a1cf359882ddd5b0e62d97d4a25459a94c51a62a49a569fad529697,
  0x6966a148a7c504b14996b18c8112a3bc52a5562932ed0e5cd3d1262ed4769961c9d2c17279326c2416733b176f356c15cc951d0c414a99ea6a8095a86a62a113,
  0x92a326a2ca322cd31304bbb083ca4cb33bb4e1a3b4510f2fd404d314a589fa69b54325fa629ca769ea9d2a23c89534c69a75661ddd70d0f53b53a3ae1b191528,
  0xad6a8e514ad515ad3147a094113e9eadb3266687053b450d2f20a3ca8e82f50c1a09d642da721075a08979d57d6995b9dc653a0a1ddd938d8bbaccc14ed05fa1,
  0xce43a85461aebb28d060e633a44a359bbc4f5a60aea340c79284368c156d0572102a0c14c505cebed392bb434e02ad3d63634c4094a7d0fa1ea7da09533d152,
  0x1867753c50c52a3290d04d7176b14988728299
     ]) (by decide +kernel))
     (br 87
      (br 102
       (chk 6 4 2 2 4 9 (p512 [
  0x1122648b3fcde3cc83aa6872c45d9be972127a3bd4f26491a43715d837a96873fe024952f61c6c459071be9648cf924658a827c9ac7ca46bb8d9fb39
       ]) (by decide +kernel))
       (br 141
        (chk 8 4 3 2 4 14 (p512 [
  0x2ab576494591daad5243fe0aa120b01528c7a5eed9a94b1832ed0ead30d8b3914654d0e618cf29476ca67233c44a7d5219480a72c319eff20e9c8ae52a1ce69d,
  0x849114b2f2a687568876295f35c438deb391843d4e86bb14aa089ed2d5f145acab6c7abf4392859b14a597c044955a0ce92c14f94a8678ce6bc17022a6ed9489,
  0x6b4f99ea1867acea656d874b29612d4a2646f6b88922d2f52c87569867319e3d4fd27cc9193295687eb5cc952aa44bc73a2a6a698731fa893d47aacd4a0caa0c,
  0x1491291beee27d633d1a60bf3d64cbc82d043e4
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x615a76a94768da871ca56a7c1f33d448e2a4a6456a0e1bc9f8f9078588121cf3539f295698f31cca52a46b8d741b3c41acc5ace61250e4fc1c21e0ed33ad3b21,
  0xb472992316ba4949f1c5113087ca94b19ccf4918c57f972ad0c992aa5d60f57f8f5768baa53945152952952678f54cab47ca3e3d4c57f89f3e68a294a994cf57,
  0x1bce67fa0c418cab927a9aca55a21c7fa525291659a9c5995ca2be5e622424aa1a9ccf2cc5662e14c199ef92e27f9e6618c329d8b5bae89f2949b9538c8a5a4b,
  0xcf44dcb93695ac57590554cb109f4158759858a548754e0ed37e9052948394afd48ccf4ece46b9373fcda1bdea0dca54a5ca254a5768439ae73146ff07cad687,
  0x4f948eba294652b4ed29737297531f2b0ca67a2545c8948acb94a89558bb44f8ca7fab43b4374a95a0ff829da952b66e948329ff052b52924b1939420d76a152,
  0x647d5391aec949054473629654b4d1f30dca66d772f0a52b67a588bb61c9bc1c5db0e27a734958752a0f4569bf491887296324a5f225292a32a9d2cd348dda30,
  0x3951141c4a64a889290a39da836141d6b54cb0a52c372935b8d2c91a964d529888c52b50d92d744f60a56a1aa90874156
        ]) (by decide +kernel))
       )
      )
      (br 141
       (br 73
        (chk 8 4 3 2 5 17 (p512 [
  0x1479428de67096d39b8a92cca5b0ea3bfc4b3ac5c95250b0e6a9f1ea8292a7c8a11bcbb7784f0dc3e4fa42b4cbca0eaf9e4a3bac295769ca853e2536950522b1,
  0x423595ac90f2b328cafbd64a4951115fa5a8e6f18256b4c82a86721bc37ce54b27292b4c7e982854a9995047690aa593a9e9e4a59bc569525db4e4253c508f24,
  0x4e53120b411525d8f2378892e541085446a66743bbc86a5232465a9b3c33cf5568ff66856b3c8786be44e53a4ab0c7aa1a2a7611be7a1e4bb176549
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x2d62549773d14a41e4a59976fd5094b544c530ceb152529d66b28652e7aa8afe97a6ecf01d6b167e0ec2af8eb15ccf4f4cf472fe7f9de25aec1e4c65dd6e6a9f,
  0xa634dfe758d32ec96ad93ca797fa39032ed5b0bede2b857278dc2b9475d8bb5c99ca397617cc6b3379250a644a0aed24a54ab44c54997a8683a6f0d18656881a,
  0x828875464aa48c1395479e92534cc9a0cddfa0d3a992f4f4974f0b350ca334e9e34cee165128717731946ff5d8a30eeeb56c2d91625831d04d6ad8d340e8e071,
  0x8ad869cb83137a2a7b47698b795c52d66279864296250572791621af81a3a969b85fafb4c1b6823d4496495f2b5a6a515a59b3e4a52c6b51c51e8269d7ccf2b2,
  0x577a589d9b8a0acc9d2a7021ca7acf505529374c61a43481cf482d0460c4f5060686cc4a5a7a4156321131186daa59512c67a86cdc51d6261a14f25253d19c9e,
  0x61059ed3f2e1e43a95a650f2913bacc6b8bb2845d9bd464392321d66146bb282670b397e1e6a21ca30a3a1a5ea9966bb9e81e4eea32cc51a1d62ef15a59856ce,
  0xb5f26994628cf940aec9511615a58a1c4c8c5a090e58a8dfe6193721c43aec6f30e5ed72f2909925a4c94854a1c5321626f488299feed50b3ca782b99479a986,
  0x568ee4098a572e42b6a65
        ]) (by decide +kernel))
       )
       (br 144
        (chk 9 3 2 2 5 20 (p512 [
  0x78d740ce53270e339e4183a5a069f21cae85a0d463b476a9e97b5c7596660919829ca9f698671da82b247935c828f29f1ca88bac13e5e33a8c609ca82b4d4e9d,
  0xdc379829a9a67694372ca5473d067569e6176ff2043baa26f45b34549112cd5a729712b4e52a53e2b4c32326498a0a4c53249e4e57d326829f81876ab4c113e7,
  0x995d9190ff5dbd535495623b45d9d7534dc62a9675bfd3e15a769631f35d4f1ca9f1d6ff699370caf554853b15394ed110a52969dbfd3e7cd147a8ef399fe62c,
  0x9e4ad1d65da0dde48d370ed2fe872ec9f2f105b79daff53a8c394ad539de2cd35458d72b4b314e8b818ff5146baa6a08f97fa946490e45a9c679fe2231fa9a82,
  0xe3b70ed74996623ead1da72cdc8ca05292a63799d4e4dd392930529281494e54fb4c252b793e5e41c890dead0ee769f2814f8ad09f76ce456c45fe52c61e9675,
  0xa9796d1af372e60a12b292627aa9dda21c2b59e2b6a6eda2951414c53b4568ce9ba9e6a4e43e9db374d5451523c8fab94fc0c1fe674bdae21d32548ed1534dcc,
  0xce1b5f28599ea51ae778eeb14987ac950554856b3c2b4a97f9de6793d321131f26289c8d2f2a68fbaca29fe3fea697d2d4e314f51eaed0eea79ea7d4faeca0ab,
  0xf96791677a82ad2e4b130cb30c19c9ca394ed379073ca9c3195a418a52cd02394ad5ca7c2b4a545aa41dccfb790e758ff575122834b28a9a9945c9fe830
        ]) (by decide +kernel))
        (br 129
         (chk 9 4 2 2 6 17 (p512 [
  0x1c674eab43ca22a8942255fa1e53aa095ab94f9313f47a9297e9862ecc39e93d56dd4829fa4a8a92567a2a53556d446486713cee15aa73989f418b345a759f45,
  0x698615a8717cc32785f4bc618be6b15a5296673296878f89513552a0efd5747e9da19d6613c6761a04c525e9892f22c3e414c52ccce279529d1168f9523ac4f2,
  0x5117264a869c99c4f1922e4c54f60a7aa032f25e9aa028c8679cc7c8ca2280a7a406a23b673314e859cd460a5e9a9670525ef90a59aa73112225ccc66e9f18a5,
  0x3f49bce54b8f9aea7a1c82a028fa32415011199e8fd9cc7c2c54b7e8953167a07d8b2a55b356a88f907391da7e91950876db50735135ae95b415c92f3b6625f5,
  0x9050e74b0e7478f95d4f452aba9d20a33cb132ac39489c9cb4b504ad4e93e5e0fc2b4e65fcde4f30c1db0691a964e54b319871f9ba9c7c962224f92c45e5d905,
  0x8b0f53f5ae7590525e9ed3d160675bf074f1cc91a968311c1e53a97932329dc338674e9fa915989961b3ca30a8bd4ed32539122ad94895414b32b43ca0ac34e
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 16 (p512 [
  0xf1a6670b358aee14ad521d771f538d32ec434bba59a75f27aa594b59cd44893a27582bb86aa94b93057683c7d3e24648a533d1264fce424ea2608ae4fd2d9efd,
  0x7c52d465753d75bbc6aa82356969b8ad1f49aa05372753e1a65ddbe5e44cd310a3eaec878fa9dcb390d642d4a42c89305762f9292d283d1d3748c182bba5a464,
  0x305763054a812323048b41942b94f8afa52bb17c438872ed4661cbc2ee960a541758ed4dc5d93c3b68a9bdb4d34086d26e22a0a7d0adbc9529b9873d6a8d34ea,
  0x698a3838ed4451924a8c8b37681c6093c2cd4a499fe6798667099608cebb0c17f9a6ad14267a2d4e495114151912a48cf42955a3ea2c4d54676a0aa9bfc599aa,
  0xe5dc350ead10544512838952767a4455a2cdf21ab112cdde2ecc367cbc589762eea246511778415f29330d9e24488bbc873fc6099e7fd4c1bd9e77cdc67cbcee,
  0x74bb8f92a60a7d4a324e527c52aed533d1de314a114e779e576cd19a5192523264a553123292a1b3d4f84452a9348d9e24ca9a82655384c6d264c448fab71930,
  0x48ef519474350a13f07585524d5374a6969d192729314f905a9bb4519f24e8ca0c29f3256609d4fa9ca361860b94c9628a1355764646794e7fd4c94a4a7fbe42,
  0x14e4392b4709f83ac2e526abb1de5390e6
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 140
     (br 74
      (br 129
       (chk 6 3 2 2 2 11 (p512 [
  0x43aaccbe871a9d923cce5698d5315069d1ca699fe3fdc73d10e6484ebd4eaad105538832cc6d2759e8b0c77f864c14e5538b93acc93959e244c71c4854fa84cd,
  0xb12e
       ]) (by decide +kernel))
       (br 102
        (chk 5 3 2 1 3 8 0x1d684a2c95922730eb3fe728730c930ff6a90e42a129f (by decide +kernel))
        (br 134
         (chk 8 3 2 2 4 15 (p512 [
  0x6a724e4ad35758eb38cde42cff41c4e8eebe9821cb4b49c9d9d8b142bac93a7613dd63adfea320ec738d0652d2764842bacc75097d4251f21293bfce342da69f,
  0x71fe212ff38e56489cac7075515caa3916508569b4c1498c1618c951d663fce563a1c839fe24eff3ac7934e7634cc94588292272bac58bb47fc9d4224eff4bdc,
  0x9330c8f99f2b1a6ad1627a90b574eb678ae18256b3cc951875b3d0761856946589dd27331451ff2b2b55e64c246099e204c9519862bd6633d272
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0xabb441bd4ea394ed29d0b212759de3adca33dda8326ac91fef59d8839fea73bcaf4590b28a3cc6ac2d1390acc79d0e4a106f535464c94d3424a1a2284cee4ead,
  0x4532bfd1114ea3a57055790510635a626486b32bfc5193d3b5fe77a859e1ca9ec2459943051d63c92198bfd3f271ea1ff573ad0624c9f698af274d3266849099,
  0xba949b0b14a0a7ae5040bacef27857bb4e539a86ba27cef354ae9da69a9ca342c2451884bcd4e304a2a7a53a4c3c8c1538a7518c5fe2cceb28dde3b53d1821ad,
  0xa0e830ed5993b8fb4c0e6ff42e769d57c8431e6a26b6d14e77946224b3579cd3a31471304e3166ba98276b2429f12e59e92b324a1bfca489d584af45bb43053a,
  0x51f38d253145c98aff9e8589de9333cc317277a8c67acc3fd9269a9d3a42d1305a4eac5da1c69d3b476b1c839c64167692bac59982d34f876a7ce50b1768c59e,
  0xcd5ea1728eb1d6a16297526264ce5da4e45085ca6ec0a8aaf4bccf9c9922cd452853eeb82864ce4f320a7989da95db33888f316250973397fcf43ad9e7793139,
  0xae0a7788fbb60e28698bb4ef858f31e671d0d317accc859fe7a90a2db073d4ffa584f95e59bad393fe0a3ccab9e6eb3d5634514b99ae2a39411731f2bc6b0f31,
  0xc52a654d666497298bb51f082ae4a7325da4153ae526a0a13153a76b
         ]) (by decide +kernel))
        )
       )
      )
      (br 73
       (chk 9 4 2 2 4 17 (p512 [
  0xfd7683568e527c5698ac924e42a0c41b1d3a14a1e6abde5daff10b98a7da7210448cd377f844b150d2ccde38c4164e4253945bfd4f3bc849163ca7c75c9542cd,
  0xf092853117d27a790b304ff28c7fa17311da5895aa11830512775a6218256bad31ab90588c353ed307a9ca892c4da4c5da1d6ed42c5d972833254a0e73710a3,
  0xbb1de6793eeb0e65dc9c7799e45a8d5a212ff19e7fa129d21228c714e98a7509f585d6859dee50ae8593e58ab61aa1116408c75d545416a61830d4c4d79d852a,
  0x3acff628c5528c53ac2ed8b751c44cd3aba90552ce67a29527928514f39ea0a51c747799e9d7295d4dd1d4d4a30b17799e2e53f3320a2ea4b27768ef27c4589e,
  0xd762c50738c2c612ff63a0c898a5759763acbb4390d1cce3518b1215450eb4f99f330d686b9476aae58c260a2c4a5314b31de679febb162c7419bc759fe47501,
  0x73cceba5abe21b0742c8138c6290a5293b051d640a1a71cf53e3ae6e20eeb49cbb77b243fc6b5696629621a74852b53e50453528ef1da9f58843562ef16240bf,
  0x45d04849d6b109d61b3c50545275d64454b41e669b93d84a7c7590
       ]) (by decide +kernel))
       (br 72
        (chk 9 4 2 2 4 17 (p512 [
  0x288756b967a27421d5a42a0c3258283bfcf5a288526a9d314e510e42986a30ba5dcf442d0ead50c3431d1622c2cc8b410f32f42d0e61892a2c851e53e2b53acd,
  0x74ed8598638ce521c793fced4fa84beada3950bae86096675ad34b938c510a628c584a4e8334e9223a9793eef0a7a590a97a87099a864bbcff24e75b14849826,
  0x5799e9d103a1a3e62bfd06ad1ca394c547e7aa28ef9288b49475a0ee51de3967a92916824d4c526a9d31c9ea4b0127292c1e5e2bc89adc750de3ab3e3a515254,
  0x26b1f19267d0e661ff3d939714d44e9c672ed13a1172f1bd625794a22ce62be3e7f8ef206b3162b708a58ca49299e9a88b7a9ca50d1f2ce6e2ccef47e527310e,
  0xce6e525ef514a294529fec530e7a1150b166c34e88b58a0c5290e9786d49d5ed326e4e58a42885518c54e8c519ea34186b6990358c745893a1c67a4d4f526f3d,
  0x9d2233d4944255eeb3fc888ba44e0650e4e36838c25279e8a31a
        ]) (by decide +kernel))
        (br 80
         (br 79
          (chk 8 3 1 1 4 14 (p512 [
  0xa5164aeb21a50d7663845976ef3b6662d29bbfe0638d0d0dea5dedd6cd27a66842a04b9828851b53d2c4b93360640d8e31e1219b454f4a77f8eb29697bbe1b27,
  0x920a2c63a3555b031fe212f33fc7a38cff5d836b94d5314ad81cf4bb9721db610d4d506d9ece54a20cbb224871e4ea1aa58c74ed20a588870d428b14bc7fded5,
  0x21d0520a42d058e901568af2ee1a33d772ed354753176ccc3b54a1da7538852bb51d41d0a4758a4d4e53161a21cff2c55b0
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0x4a92a3c1c3a8ef49dca6497c93acc6abac2cc6e3acc694a4e5153172ab61a8713a21de66697d22651c7483a0651cf475a06c520f0d40857a048738cf335d16c3,
  0xeb57a2c49e929aacd5a3cc3ace56a934839e685ab64a52c9d20a83ccd27109458b259ac498a4b0b768b8bbd033ad7f12777a12819c662c0471a4e75ce59a2c4b,
  0xd54c66a42c9795f5d3fe0a14e80abcb914e57a2c57881b549da3a26e52720af72bac896a94b0515e72916c51e6b39e86f10709f3d26b2f578715190ae50e2294,
  0xbb77b3e661bca7272cf759232cc394ed51457cf4ae22a945d93a5290a56ac4768da4eb3e121bcff1fea71aa75a3a72b3e068b1aabe97d22475ae8849cb232c4,
  0x72ccf33d11d40885a05763c90a8193a3ad670541831cf375214e52bc2ccae6a9925b90273538ef474ed19e7795e639768151a242960279876c1ce33bc91a0ef3,
  0x2b9479ac50aa71d60bb679d5ca09d3a9dacf7798e10363ac50a3fcb31145313a3adab1d0eb2cd3b3d1de7fc342cd3a42bb502a30ae4ccf3394de274ed1764e8b,
  0x74b115e769d6b32027f94381aee7a1b49d38c93a72ff1235dc0c204bb57a0e7fa06eb2cc85962ed82a0c819031d857354e66781cd235b97652a043ad314bd6e5,
  0xcf4e8d5869da2dc1be3a56b545795a6ac352515e59bb5621026a8f2af2
          ]) (by decide +kernel))
         )
         (br 79
          (br 105
           (chk 7 3 1 1 3 11 (p512 [
  0x71f0ed4d5fe81a3a476173113a47ced2751175a06b31823b5663ae3e47cb3bb9534ec8ec0caec46633d4046a8d50a7759fe9d324c1388ff1a4631d685a8d5b0d,
  0x3fc5b95aa523a2b4c1bb8ff584f3445d
           ]) (by decide +kernel))
           (br 66
            (chk 7 3 2 2 6 12 (p512 [
  0xfab6a3569860ad7aa946d1c56218e81a75828323e31ca34c5062959232607072423fcbb9891d16290cc50682bac3068a3d4de1da83a12939d6b12dc58ab5070d,
  0x1da4ea94c123ead9bc609765189d2b54a2b45693ac1438859ff214be62c90f21777
            ]) (by decide +kernel))
            (chk 9 4 2 2 7 20 (p512 [
  0x9267073fc3694aeb0ad90bcc5c8b98297664b8d160dac508336912a514ab1182ad06d52a3a609623555a8b81862a259a2e46d18252a24d51ae86a2ccd2c4f26f,
  0x491692a1a58b343b60e7f8d7798ff3243fe0a35a24b15d85caccc930429d667199281075204b12955e83758e320c89638609ca31461849d46904d5299281518c,
  0x613a62a2420cdaa5648e318a52b25763acff2947fa7277a0e185d683568629053167a6d20220a631c475b04b141a744096e225931d06b51cff41ab6068b09d4,
  0xc0c448b93c94aeb4189c9829d648b918ac95da0452a1a3687aa42b94e431a747a9dec11333a93a76ac4305722c98a1fe7a9029d27258bb49ea514a3b4e530bad,
  0xc718753255a9d0a35fcc13949d41c35d68713d434d55c8ed354c1275ea2c8ed30c4d304c52944e89ca4e22bb453528a5268ef60a8c275825c98ac706136a3a4e,
  0x7286330b31aa4edd50521b07419d490a4e82993255782c66260a0ca5638e31c6c92cd76262418c920eee83a744e9ea60992ad107419673d818ad19282bfc52b8,
  0x7281c1d8e35451a42ad1e49399281a7422ac44e9622e49e95bb44948a76a948fa622e4af8689cd2d2b76bfdd683085a0e8399a86649fe18a9d435c641c79c9d5,
  0x77c25278688fab693a434b7f84e9aaef0b930c0413b0799bb44e676e349c939274c676839c6ff51856c24793043a9c69d8189094671982892c41b4f331242416,
  0x599ae7ab0a9d134551d46d3049389e8192149c5b4dd037fa4a57dc6c91de768769ea9d3560a2e476a74f23cd053d4ed90883b54ed29562604
            ]) (by decide +kernel))
           )
          )
          (br 81
           (chk 8 3 2 2 4 16 (p512 [
  0xaa0c853261a2cc852943b54a83324de8111221ced599ae2bc76a1256b5dfe35cffa78ed2cceb3fcde2ba75a4eff988d72b4408e543abe1a15f0b4c4b7bae5ed3,
  0x7963a0cc91923c9065898e8b7f8b1538ff77a1430cc11acb30c12cd06f50a7579de7fc04714e8871fe835c8b9428678ee438b32284514daa85a0d4a27421d3a6,
  0x590ae2766283b1dfe26eef17c8e8b34e962cf14a5785a0c64860ab4a53b48696705324ea348a53c91d3343fd92ad19a76a9479459bc7694a4386497dae21c6f0,
  0x434e315a578d2a0bfd16c90eb578b14c4ad2cdde2bd8e3bcaf7687195e4f55e1a15c819d6d5072790d5448794e9d4690713d516b1678a39ae7198a870af67a2c,
  0x294c5134314d743a746b91245a7aed13b0d10d4e94a29566295ca2cce22bc568eb3704f29dca9d3fce34486b99e9d
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 16 (p512 [
  0x94b1182809766694a58a1cf2618df05428b31ca59b4cc90af729ab1f1aa829052ccd54e9833d0e564c745b9663cd0552bb43988b5b85ba2d9243ab44eb3512a7,
  0x414af397b4c829e43c94ab145879414cd08b40d92798797288b1e58a414e520ac5809ea9d1da6bac42bd1693a0652ab50e404ad4c4425e72f16f1f1bc97a3e2,
  0x831664516652902428a52dd12ed0c73ad037fa2c7f83b4d6ff5b95e20cb986a1c408c72dd162e50f2f69a7441d8a0736a9da3b9c5a6444d33c8144c132a74712,
  0x1660f3579ff7335d623cd0ec74192b2bc728af5c9ae8730c30d0e57a245c9868514b1ae6280741cd78694ced42c75b0d5e06eaf31c57bad6681a0cf21caaf162,
  0xe61c9ca540d0e434cf50477a272f29681c74c345850ddb0b3544a4738f9aeef16285c348108710731a52815791658b0c3b4c355ceb578733ae4eb323e4a59f03,
  0xda1e16ed1123b916589014953937b34649065c84bcff5b9de8b21d5a2b4848b182a2c58912837688966a143b94a30d024bcef2b42264630e0e75a1aaf21a4355,
  0xef35d5a2e9057fa2c59916792027fabd12394570e56a88a355a682935033d0836993d484d345a26828f311663c1457978b91e56210682abc26eaf699063c8c75,
  0xb3648ef2bc72a4ad332458a26979a675458c921caf15e5048a85c84459932f44ab43298a1951627259c14ef172e5314728ae5898a719fe8b368ef39469ab46b8,
  0x97a426f15c4510664b14b934c64a5e3258a829628b1fe6095e0ea
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 155
      (br 129
       (chk 9 4 2 2 5 15 (p512 [
  0xe9daf52cd151ea35d3a3d502c90ad8fa847f8a198a2ae39a9153047c9ae7a983932cc38cff4886754a867a304424fd8fd24729158f9c73122a455c659cf5a69f,
  0xa88fb1497ada76bd4de2124eb8c99bd5063b4838faaeb148abd4a294a629eaad1da28e5e3d6b331648c52728498b070fa66b8c7f9caae99a7ccc4ae9faad5084,
  0xb3539392f6a7519533cc59946c70de5f4f07d3e460992814383398c5b0ce9ca0ca2aa26993b1f5b8a52dd471154a8a34491348b24589925ba854eff1c635d457,
  0xbf5471525998a5889ea10e689b4e7a18c6f21c73568518e683b957f3cc314d3285057287298efe3244f54aa14167234de64f1e689b1e5ea71ae41c1b3cd23324,
  0xa8cb796f3998e1fa8ab5cc759aee7584199c7331c5ca7aa1c14c920a3097263acc6b9e69c992c343c7cae9da7983ad1f9c9ca875bcbc54d61115b0cc51262872,
  0x1cd0748cc91ea839ae8320e63acca3
       ]) (by decide +kernel))
       (br 99
        (chk 8 3 2 1 4 17 (p512 [
  0x4a7c396dea5cbd42f30a344ce32369995e51a84de698e38fc8c72a3a56d4b5bd2334dfa53caf27d0d769254ad0710e6f799053cdc6830a31e636998a5719aef5,
  0x3e4ace527e8a5bd4b9ca845bb4e0e10f1f89bf4498f224a86a1c93698a727c4fa4ca29e60eed079629091f51d509a6e329625488c953e52d5f4cc4adfa9990e8,
  0x4a86b5c92897c94fa8ea1ad322613e599530b3ea3a4a60e474d386a8499890c9485d74fa66907869e447d2b82886a3f59698932568eacc929e45b91d394de24d,
  0x139474e52
        ]) (by decide +kernel))
        (br 105
         (chk 8 4 2 2 5 18 (p512 [
  0x8c355eff22a839fa718d786a4c7ea3aa2a2a729f210b5992847f0a98a3ad7495e6355c62b450ac51f8693d11f6a9fa445613f6f73b3cc41d2cbfad688c35fe9f,
  0xd4e54390b769d62962194f073b443a0e51c2d5e4952b79cbc3cd6e0f327b5c733ad4e1790b57c7c408d638d068f86aa1a7c962875192365d47153085065bc7c8,
  0x3a86c949284ca54b92b5660dcfd3e5422b489106a15b850b94eb12a40af272ab259bf450a750e246b13244889129adc64a1e1b0735c1ca76d650d43c2c359461,
  0x564285299ea
         ]) (by decide +kernel))
         (br 141
          (chk 8 4 2 2 5 15 (p512 [
  0x2642c97789f21ca38ce4f99e8e9ae6f21a162735c99e3f4993e47951a8428ccf8292297b245099267b0e1632464c544ccc3839f3391618a91d9ca8c3c9ddd6af,
  0x8cef166911da77b34a930d3ea109f4ae1a8e892c351d5084cd43471672b2d31d7e95932464b15ea2c4a11669f475da2c55920eb910ea31595050e4cc9d48e7a4,
  0x52966395d633bbc33b5ca31c630cad38cce9f43b241bc53d3b37926829ca75a8d9e0ad9c91259a8cb9324e5162a5825244ed378eb3be5eb743842dde7ea1dae3,
  0x2f13ed715259925435465b93b4f8b771899439ae6f0795b95252a0a339ea53cf5414ed5dcc34f8c34f50d35d460b350d0d51b3cb735dfa19eb728dd61226f16e,
  0x66c1c719eaa316c7293e95b3c4f9cb
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 18 (p512 [
  0x7832c55094388ac1d1d5384867b07648a1314c32de0a29c7720e1aeb5790932539414f320e779151dec53950e538759df3d4859241e0aaf15e21dde6ba8e4733,
  0x9a3c9fa81355f33d296a88da67c344f915b8a8eed509051ea82b0c7a9de64a8d8b072a254c50a86cf828b0ce54919282d0450ca6b23150566c2c83a1261abe7,
  0x50d859e1f21fa8730d4783a7cd728486a62508bb9bc83859aecf083944894399eef5191d45456a3af943460a1ac915a524a9c1545868b0d15152a69c89ca94ad,
  0xb6a566a95a7fbe5424f51d3b4b98299b0da569463b94f534ae0eaf9cbac15a9c9caef30d1f4391f4250d3cd075383951d84bbd924e60a12b82ce48332424c83,
  0x9849aa82850a0b7330e0e41d1d434b9325058a92b5048697315474c94850592a0d5e2dcc94144154ea9105679dea31134bcc54960a4bdf35119e3fccf829dec1,
  0x93152126143854b24eeb323a64a0a24ac91e6422851d1e4c9a2864cf50d8aa8c648a954e0e7ca0a95a1a4ad1d3250592b0c8aa128290d2b52b3250592c8c4acc,
  0x5f1d256849cb050ff5b99ec98a8519666498679ab682a1c2c45751986cf418ef30c82a2ab70797799282c94f30679595a79a9e462a43262a90a0a873263c815d,
  0x97a52a3508e516620eef1bd6e7f9464bd9ec9908ff38c9e9ca869e4cf10e5392533d1d51853adc877191f33d86a12829798692b247fbce8a16e5cb9453cac83a,
  0x325053d4d720e88a0aff9584f963093d427d929cbfe86af3cc4753d5b94a25eef5687fa1d2a1ca8e9935d52e0a41476a1a829ca8733c3fccf95a3a3fde6a70cf,
  0x4452113e509fe53c1c2b9217fa9e33d2183c4c193297fd0cef22a7c935485fe6b8a9b25de106ef
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 160
       (br 130
        (chk 9 5 3 3 5 19 (p512 [
  0x511535c9d9e8af7ea844f4fda591fababa90d25fe9513b50eba8e852e86abcd52f819134ac60aef3d04e98e9f819fe839392ba28355c683a7c9ecbc4eabe66f5,
  0xbc9f35459c942293b492669ca1dfa0d75793e2bd8e49692fd858a529cf9818d53e62629dc64ac9f23eaf35c2bcba5b55d3e93ab92a26095e4f47d3c93a2e506c,
  0x7d27463b14fd418959f4ad98ec5406924ac23f018a9354aeb6cd274adbf4eb41d42585134045dd5b5a636286132b4ec2a62a81c7c52c9c378da50b167aff27a2,
  0x40da627b070af99a4f0147c8fc0d0638c57bad0315eb35092b44c57aeeada85fa9d2869c8cd8aa4e5b49d52921574aea75724851f4ac52982791dd8a2ba5b572,
  0x9ae4cc6acf45393eeb8192544c54e4abf946256d59ec1c63c0dfa2e42e67a8ec1cb0bac5cc0dcaa11078d8b6a59ae93871ae513315d63ac89818af224c69c701,
  0x3be45b8b72e54a62a7cc771a0c57a5e29e263e48b18f4f26a5bcbd1f19a5294975a7a7ca7dc64f4628b39ebacf98393d3344f513a3a7266bad0743854be50785,
  0x7b0735c4c94e57bac99c04dec5043adb073e8b727aa534dc615e4facc3786f4f9f5d644ce534e06b91722a499514b6ae60e1cab9172af758f93f58e2e60629e3,
  0x512c4a90a583a25fa6aa02614a93e5217192b1394bcfa9f474af75c942260e81a0217701718e305d5baa4b16a8d572cf45b92b83897cf4cd759ae35e0227abb2,
  0x2cca93349995171939669aea51
        ]) (by decide +kernel))
        (br 126
         (chk 8 3 2 2 4 15 (p512 [
  0xad2441d5e4f92981cf44aa969ea0f2b16f13698d349c5bc1ca918f031075b9bc9c895334b179a56af91a8489855e528ac1c69c4e7a44cc9a4881a4ea54a5eaff,
  0x5cc715aa4abc2b55e15f0b3cd8f251ae599e64993e85cac5258f134ab4ca790315a4293b075192922a529cb079e8874fa2628c579e685c9492a02ad146579074,
  0x25568b315c9d20ea7c2d4616325406562024e95a6ad3e2644c89d74f90b345602bca4b354488932483a26ad22651c969215f07162d54a48190344e6a94a767a3,
  0x2bc9187313e579e46b95ea324a72a66878398785c6c57a0e5292b44c855155a2dca4a6a9f2bd129d29e4cd0b40d46274ad2af079eca460a023944ec0696589
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 20 (p512 [
  0x6a7cb71f51d8189392b154ad030fa49e7b3124ead7f903a2899a4e591f4a4c7456abce54f652f514a1bc8715e53cf62a98a52aea12425033bd319aa8a3ce4acd,
  0xe34a60e81bad01518eb8985391f5095a2b61289bac899464fc042fb799ea9690bcc27ab74d4c1485e641dc647dd69d69c74898a52b51399a2a85856a7d4625e3,
  0x579673d4c44f90f3529e8f89f47d2381a16e5699921ff35062bac95304a53fe7aa2a6a80b24d584875ae50990a743160e425de808a9568eb15a44cf54990846c,
  0xc958a8c5254ad7fb2438df280a0640479a6a54c555d6aa523cd1b9287fc552a1257cc558b230fa40d015c89f4be3615ed546e4664b95433d1869e96eae88193e,
  0x3b562a56bfc166ad174b96a88724e91c0dca2b4e59a84f95f8735e4b0169822c9f2ce0294a4ad508b2ec9f7fa12819f2928af0fa9f404f36ac543ad8a18aeb3c,
  0xac55fe29472993152b472c2513115264954c48912a3eccdaa39652f90b9728e57c95a84bcc46cb9728f96a88a9c6d546d3f032424c4e346c6ba37072e4799c68,
  0x24d3109b692ad5091b5602ad9a88098b2b4c68a2b480a16d3325cb5d0eb41d8a3cd018a907585014548aa0eeb0ef83b96362c248b1507949611b4951064498a4,
  0x54a548490b24519aa94a8a38c72c05314a5211394050b72c95a6648e334d131ab2324662ccd030e3648b36ac25210d380a42e59aab43160277852b4cfa3bc62b,
  0x839e6989d6e52
         ]) (by decide +kernel))
        )
       )
       (br 145
        (br 80
         (chk 9 4 3 2 5 18 (p512 [
  0x7c35390af334bb8fa573d8a8f94e49cbbcbc95ea399a56a56599e6fd1de86c564ab121a8d8af15f3355dfa47cb78188721a95abcb775886c1503679296b9c6c3,
  0xe50d1f286a5486b54514955752b7e92786ca49c8ed5d9ae93a07059e895a3e2bd2a2b5164e626ff14ee31fb03252ef2533121a899c6958ed6bcf66a5647c9fe7,
  0x67b5499902f915e62a65dea31da1473b2ff5d075b08e35d88b568fd42657458695d0bb4aeb64ac3545948aebf4f92568993b499c8759f24a9df0d30aed356623,
  0x61b3da2be4408eb5790743509455fe4f4cd435322b4ed21280a1a8abfcaf2b88909d8095aff19f036a8af2cc3798e598eb41d5e870eb868fa997c886a1c81081,
  0xabb3ac3ca9cd31fe8b1fe3fd160ca71a94e525522870eb5296e4e494bcceb1fa95408ae1159c9fb1f41d017fabe7a15925c34e507eb4c53c0d33838ff7188724,
  0x91fa31dfe719d681c14295fa928a922cb382a5506d514a4582fa074f116ef3e9012cc4050e4ca264b8687584b2161a72a1d5a54c54e9729113b0ce5fa2dc911c,
  0x795c6387928a814149521a6695a99578489e7512bc8a9faa39e68b22a6b15e62a6294a4a3f505a2ce46795f01538af3ad031fa4e95e8690325679d45293ae7a7,
  0xaf669ca56ce42723389e8fdd4d3538ff4386721d063fc53bad5f3d23683a024350177c941af3d5d8ef4385dbfd1606b5d98eff33d4e0da77a3e95a72ff34cd75,
  0x2cd0733e1b4520e6b95e435de4250375ca433ebaa2cc43bc
         ]) (by decide +kernel))
         (br 81
          (chk 8 5 2 2 4 14 (p512 [
  0xfa94d52c4a756b4c52952589721626ace53b19f3d3e890a37075993d1dc7cc1cff868638ee43a64a5628af0b959cb37ec1cb78d6ff4347e9ff0115ead699bcef,
  0x394c60e75c942bcad35966898569aeff4cca7b0cf41aec245a130d67b242636f1153b4aed7101868b1c1a1dfe43480bfc99a5239525166fd9cc1cd753d5e3fc7,
  0xae438bb2c4877f8d781927495d68320e2a663114c33ad5e35c9ca04a19139c9454366220eaf15e4398a6bd2c8d9d7619ed4dfe4a47ec1d432731340490a8b311,
  0xa720e5390d99b3c3094e75abd1527645535809135dbfcc1a
          ]) (by decide +kernel))
          (br 83
           (chk 8 4 3 2 4 15 (p512 [
  0x938c404bbb789f5f0b64f5333ad4f7c96305378f320aa9c0ceb8f8b117645b25fe34c6489569c1c82bac649627cbfd5e0ff47d93033acd30f26992a86abd3a87,
  0x596aa547595e3d5255d8f9356026ba260a6f0a3aaefd485a62be6641d25325e64cdc64ac4cabdd613b0541cd34060640c3264e81c15fe7714a58a4e8182452b2,
  0x9e404fd3ac1ab3d434ca28be4898a52667b7708532ac6be214a522452a54f20ca28a05211e4b15790d3d46a9f46395e7cb5c9ea1b01092a1a7ea156219cd77c8,
  0x7996ed320e1fb1f49caf698f375861c7d532a6ff81a745296e1e45bd037f9c7536496269a2c255aa58875b56fa4ed294f46a8d244ca37d22aa2a527688928da6,
  0x2ecaf3fc950a93e8c3488a94ab2476953578549031f
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 16 (p512 [
  0x90b12cd8e951fe0b171bfd6e9d43a3e20444a6429e6b2cdaa2b49da9cf444c84b10d692a562c61a951d680a4a495e6a789293952ece869ad47838fd59a1d5ed3,
  0xe7aabcd761b242dcde1e74f1326940ccf907406dec18ad264a55dbfd330ed2cd0d379077fb1d164c492a62890fd495155ca62b120e98d4c9291224ab1769ca9,
  0x6910620c8090e98a06a5106a97f8ff1a63ebb20e77acc408779fea543906548ff2052221c793490948477a1a0ee5334a1c7f8c63aa0d3a3d4eb45abea647c84a,
  0xcac8db5d5e10345b3c87236af598589323f4ff459bc6ba0671a1d8e9515e1e472cf4a944d22568ef4a877a028fa1a872053a2428b52d131ca62916869524195a,
  0x88b274eb13a7f94a75d14695789d6391b21a349662c59e4aceb5ba068b08b83a067fa64c737aa443892d9c8f9213f51b378f219c8fa0c7931c1cff21a629fe8f,
  0x3c0c8b41d66354669c4b31761de1a8f9666b9bd5e9924e59a0630caf3fc7535d0e1aeaf2cc57966c328a40d664cb549ea864cceb869032bdeab141a743953245,
  0x59a7e8e39e9bc7195ea2a0c3c8ed4f5ea3f64a38c428fa3cae43ea8e95bd516b10834f47722d8a47d8624eff47c318b745bd5255891b53d1f35cc7528c71766,
  0xc710e449d6af27b1f0fa4
           ]) (by decide +kernel))
          )
         )
        )
        (br 80
         (br 67
          (chk 9 3 2 2 4 18 (p512 [
  0xa28c9d809014565e40483c94c3af90727c599c689c9c89a932f15f352be59cc43e4fd404f3a5c95a6334809466baccc52dc4f52f839feaf16e57a0e9d3960a89,
  0x1480a729ec5457acceb1670d133458f230d0a33c1d3e524fd51480a0e1347d63cb797a3f3d089d266697c35f24f463c4c2be72eb28697c2c4fc9e4b0513e76a2,
  0x9f12f83d7e4ad325e7f8a724eb325eeb3fe2645430d7263cd4e34cd3d2be3e4f5272ce1a4e53d17cd739485a94b3808cd27454e97331d699cbc99c7e0e38d012,
  0x6bf3d27ab91f30d978fd203151da80acc71c366a0ba3fcfa76c547f93f0d1aa7293f0127a9a880cf507868b9729db5f988f9039935f280a1a76abc79a0f2f1d6,
  0xc5b1c69119d3f5f14e89a4e49e023548a9c689a1b2921a80c9dfe998a5ab251cf54927472c352721a3293b015793d1fe85c3486b8d3e3b42bdca6aa52768e53b,
  0x47caf3bc2562a59b0c3e9038a8af839663fdd648a7c8fa0292a2a8692583cbc56a3e7795e20efd619d63bceb4949ab94ed97823a2c75ab
          ]) (by decide +kernel))
          (br 130
           (chk 9 4 2 2 6 22 (p512 [
  0x45460e4ed757c91f2a30b2769e89dc6d574f49ea8e92a8c1dfa42cfd93895b3d3b28e4f6a32729caf75857a262bec752c53a8e0efd09f0db5d4aa3a66bae7325,
  0x7e9d6af39440a968a4ea37072a27ca5ea7c4c9385bb960f0129e67c0c99a36296027cb8e7a54c932bf012266a9c680cac66cd4406367ea6a0d59a9f19f277fce,
  0xd44560e89a06758a28af99b0afd3ac52a8ecd19e5d5f2a79fb1350c3ae66719f32ba495d06f838da9794ae33e60229caf23af94058a08357966548b72bcfd5c8,
  0x63a9f04ecf758718a91cc9d9ec7e0613eeb4050b40cd793a0c2a2acc0e3e80901718e38684f46581c7d0d2c23199f1338d620e5bba2b034044eb8e5e226fd61c,
  0x6cd21acf19e9d8ea4c8e9018a839bf47eb1e562bc9f33c86ebe662668aabc99b3cd78589f31c4f98f01719094545dcf47ecadfe4cd152670d2aeaf9092be5639,
  0x5696af94b57dfb0713e6a9095165693bfd133d0bb22683b3cff9e8868cf83d2e8a4250daf95f44c33e7a86c1d0b998cf44d0b202ff9386f27c7ca12e53f427dd,
  0x4b1518bb354a91c481bf4394e241dfa6a98a8b24e8a9ca954f8a5a368ac1c8e8a580b8c5b93e6ba3f0322a52bfd322ec9d14e5b8816bc4c5bbad0115213f454,
  0x8de844fbe68a13e679674593c3489a06718a719c52c060e4bcf9624fd6b909515fe618b10deb330c35e5641dcaaf2a52a0eb41d4e4599e812c53a2267fa0e71a,
  0x1d58438e56264fd8ea2709112759575765646e7641ce3a8a2ac526641caf5454b16c5d65e99c6e92ac8a727475a8c31a044add6809fe8b19e4ad617589dbaced,
  0xcec048395da29f211667c6c39a747e9d6af1fb5d11b759f32f145a5a373b1f303a48a2a76aed2573
           ]) (by decide +kernel))
           (chk 9 5 3 3 4 20 (p512 [
  0x2a84d2e3e3e515809073e4eb86abc4c5014367a45464c348b35d01a5a7dfe162b711538a16418758bce342cf29f28c951fa76875454953887ea1ab14ebfd26d3,
  0x6227b0138e6a52ceb42e4a3e50b38e1a791356a9c6495693391f35c3ca050d38d06954f845a0e79ac4a908aa6a575188b5db5c9e8c7589014e5aa4c5f2b72522,
  0x7996ea705f57df27685f7984a912f33b50b579cc528b12aef35398e8b97898a96851aa1b5c6832beb999c8ea2ca5c945b9c685c348a9012051b38e7a27ae53b6,
  0xe83589460f399a3a92a7aa78b7b7a0ca327246f3e73a5c1c519630b5791d2c4af29d1310199a56f30a74060e8998e8185bcc77ec1c81c556f4b8f82babc8185f,
  0x6fd16f849fb0706b7ec0484a02ff9e851c1cd749cf39290725eb72ccef27caf86d7c418769ac8b79a2681a161e48911592a02832565b9e6eb0f21aa994a82e96,
  0xa950c57789f81a4a496022bca779a1a2952583cbc29e122071d898a952480a13352075d12a5b94f4512ae59791d7e8f3578fd3fc979fed72bd461c65ba26eb1e,
  0x70d6a705544d9e8f9de57883b3d1f2be7a570eb838eb19ea7c1d464a54f898eb44e3f1d1e675a3e89b0c44a024597675a7c539ca4e55d8a93d76915928ff27e1,
  0xc68322cb
           ]) (by decide +kernel))
          )
         )
         (br 175
          (br 87
           (chk 7 3 2 1 3 12 (p512 [
  0x146cd3436e627b53ad9354a6863255341460a97438f86910637c14f32e656ff14a698f963972d721a8d84bcdaee4a52b4e460ab6449d659cf6a6908eb4863aef,
  0x8fa949798a304a53991f4eb2476819ad661d2cbb849f22b43cbe4b0a362674b3cc161aeb20279aa67a90
           ]) (by decide +kernel))
           (br 65
            (chk 8 4 2 1 4 18 (p512 [
  0x9d5cd320292bcd3f27066499de324699c66aab5051c664905a495a69a5483ae47c99331096498e36050782c34718e3829a72b4fbac8288389b0575a9e8fa4ec3,
  0xcd927784e51fa5b4d037fc84a1aee5b98e305013d5921fa8eb5cc97991f5dc43a3eb70a331cd343a7dc627cbb77ccc63a0a54d5b4c46494a82adc82b1dfe6b8b,
  0x7fbf6564d53971c1427cc16984f5d90d294434ef60b25059a8258e6d3414ff958d741ca50a59e95ad331653090819e707378f24fa623b4f38f98547d07828ed3,
  0x5a4f97e83cc7d1d8191f71a7c8192b0d72ddfb1f3bea626b0328c41dfa72a750d1eae34f827aae9f4f63ac91853e5570a8e6d3ebb9855de3f354e606272fd838,
  0x49454d699c93547dfe495e74b16f2b27a47d019a88fac63a41d1f54cad94c0c2074b3cd2b378bb8fb94
            ]) (by decide +kernel))
            (br 127
             (chk 7 3 1 1 4 16 (p512 [
  0x7698bb35c2a6d74e4ae4e5c6d32629c90d2b4bb27b2460be50e24471ce4ad27253ad705324dea324e908e344c99172869e5624f501252fd3b441e9675c35a693,
  0x6aec4162698a024c95a488fd415ae7799226490a5244d015db4c43262c920b5b5b843521a5a62a9b4d8e8b039aeea61c675dbd278298ea71532d93920e89b5c7,
  0x49c6b8d74e93251505435c6d315ac9112359f264869836a54098e5
             ]) (by decide +kernel))
             (br 119
              (chk 6 3 1 1 2 11 (p512 [
  0x242849cd4f1398e8b758462a3b3d84a22eb2124392aa5b36435452ce5ebb88b1769f8e859a1c93a9c6c21d3e2263a2a64fa1e365d92b5844bd8a8ecf5d733
              ]) (by decide +kernel))
              (br 143
               (chk 7 3 2 2 3 10 (p512 [
  0xb4f94e6f16e809d65d8eb54d0714a8384330dd69d434e34f94ec930680a564cde66b8678982c4f3915f488bcdd61d6d54acb3434e32ec3cd036aaa66399d3ed3,
  0x2c21f29f9e98b0341c9eb8c35d764a8d538cb
               ]) (by decide +kernel))
               (br 151
                (chk 8 4 2 1 3 17 (p512 [
  0x659bcc4e8c34ae0a2570532498c75c613c4356c9e9021bd3ee30d64cd17135bbac81a0279844b8ced3cda6495011dc1dc964c9623ad3e45adca78298e49daebb,
  0x984e96f03838a749c539867340dc613e5394ae335d0780b24425037686aa3a72a430740c1cb139ea6292a1a877c93e4152b475c6d30d74584754f074c47cc95a,
  0x63a3695b8d0740c12c8d91681a945b94e897196638e0e14ae341d4622ca741e266b9bc49d038
                ]) (by decide +kernel))
                (chk 9 3 2 1 4 19 (p512 [
  0x189cc1ce327ef2107a5a073d4a7160f2f998b4c9e3f52540480cd459ca4a49c72b0e38dcc4808a58daa695a8a9aa070563880b4d4b2c50510140da682a7e4f4f,
  0x4b21a629669382871a7d92eb1fa808c738cd546e0a4157764ce6566f2d6a2a0e8984ea0a69a7e06193078d89cd2cf338c7ea6b030f941e3638e0705093839c68,
  0x718a57598e938d81cd4e49976652c49ea529a9e42d871499770916b31daf330abd260e84c1483a52c946c2de268daeee302c6130d4c54e598794f91b41c53966,
  0xdd66b9930d0f2354e5809578690d44d7764cc45ac4f719e663d6e66146871252e54a59adc1d64bbfae69f0d34f9465b8b741dd6399394cc9705098bad774fb24,
  0x48188e94a4f6430726b016999339053dae26b393d649eb29a58fd3e505324eb0bb0fadc6a9ea8093971853b8c9f1c7676989f5dd926bcf460a0a544b09579eb4,
  0xa6a89b4cc90d75855aa4992629eb298199f35cc97989f31dc644c89b4cc91929f75ab634d033ac8721ad71a6c728a167215b93e6b8eb868b94960a3ad0d64cf,
  0xac809d7311d67acf5922670d4052526675cc5a6e3286a5a4a838eb2ee7a939ae0f28b3cd2508b7592ae30f2d76983ae0a7a92ae341d932b0a3ab8d36b93d44c9,
  0xaf4713d0d4052535d072722043050293a66f5274a4c1e06103394c5d686b247c8b3ccd352b61a98a4ad31119889d80bcc438ee3593d51c80cd525238f5495073,
  0x2
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 65
           (br 127
            (chk 8 4 3 2 4 15 (p512 [
  0x34a63e456024a5f223e86d9ccf3e4ef41c8fa0f0524f699d89aa73673bd1f1924360ab4ced5b758c95a5e627c1b49d80a1a4554b8fc16863d42964e75c1656af,
  0xe531454c90ad69c04ef3d50393a7c649398283d53f3b40c9de5c67d0c86a02d39a95316263b4c5d99f05086c14d33be8e35a7e4e3265254d273ae62a320e4e55,
  0xd345976c706bcf67622a7cc3507a584860e5da2a75ac60a9320e9594b5dc5295b35484f94c5a613d82c7cc94c4f581883a43055a434d0da5ab44eae5d620ab12,
  0x105262589322960ad71314154a56992872624ed279e89da731f21b2949e9622c99434d58294b64adc4153210d5896e
            ]) (by decide +kernel))
            (chk 9 4 2 1 5 17 (p512 [
  0x247cca6972516f4ce964d5335ce0b0d05e5d9332ef3e67cac56a0e12a4e98c9f699f31f75abc86880a0e9d0f245c344acad3e9493315e5b93e7925457a1ea6ef,
  0xc52b145528a9a1a812e4c54f92b4951f424c30deed1b4f54352a5cc99a1b0750d0e172fd434f516683bb462c253b058584312a6495a6b192591aa1acb9173053,
  0x59c8fe5e0a699869d9999f47c5292a4e8f586a7259c144e89d3c9cac9958ed11fa5a8e13f1f434b799aaf059d9011da294ed6b8c34a49d64d2d1f7985cd3d492,
  0x992cf13a2c4c169c7dd621cb116e589e4a7a3f4b0f97a862be5c61fa8acec9dcce0e47ce395c158e9f1397c8d33d4c90f2649a70d23efd07ad2e0aed1a6ad1da,
  0x70534d3124a6bbccaba67071f218d5382986e3458d315b4ee0b251473947782c353121a79849e7a27485a2c348926652a4295d24608f25893ab982dfc869723b,
  0x326695a3e92a024ccb1405c70524a80d2da61e51f1ea90a730541c41546295825b952810ad83a02405a6254c53d60a9d04f609cab926227299be60ae38189aa6,
  0x14c31dab30f263a5433d7638df2a524a30d2a2554ab108194a995baa4679869d82c7c9d8c543486c1ccf107bf99f332674b82a4e1670d4041e662f30b17ca2ae,
  0x334d44ec1d01819d62ee61ccc295122cd2a28e670b24c4354652bac518a38587775a74769339ea3a28d1d4ea6b0382b3ca9848bf4ed2a681acda6619767583cb,
  0x40495b8d07105818d35b9e6c710758946206839ae961c67aced354ad0382863c1d0126280da4a5a1681c14c96b8e30877992b71b4cbb5b9bc4e9
            ]) (by decide +kernel))
           )
           (br 105
            (br 152
             (chk 6 4 2 1 3 10 (p512 [
  0x4e54450d3ac63c0c6a90d769ca75dbc76a2a3b50dab901456761e4b1a9bfcb08e53567a206e535602948649633d28e3a3fddb4f1133b606869c675864c1de72f,
  0x40
             ]) (by decide +kernel))
             (br 143
              (chk 7 3 2 1 4 12 (p512 [
  0xe7f860c0c852cd154fa547e93f33089205fe54c1cd4f1be0efd3b43f692808ed3951d4567b033069dbad4e2724a9d6ff40c3098218e067293d394ff759bd3f4b,
  0x25ea99aaa714a14b152ccc1448a54550a9f1ca529aa4760292a645c89f81a429d2160c70341d4
              ]) (by decide +kernel))
              (chk 9 3 2 2 4 17 (p512 [
  0x38fd304de97a145398e768a5354b157a5e4843c94aaf38cc629c6bcbc3b672af43a546bace93044accd74050d8d98e71889166992c5aa354d731ce34aa7e0b25,
  0x246aab28ec1c9ec4e9e4344d4f2a2bccc94f8f91d62b60f9132457c450d978fd1d72f3b44e4fa42caf38d462954e871217c9d68095e9908b528d55395e76a24b,
  0x7f95e8726a56a4c828f997a4e3acff3e4b3a2895a4eeb3fe7a2ceb9a56eb2ce6a325698aa7d2b0d14e3a8a554d122ccf94352a0b39ec1cbb3cd0e29cb39ae873,
  0xac4f928b534989d1f493a6a770acc16ff2b28a80a6aff35c274a94ce0a7ca2ae32d26496658ab456905599f28ac2d3e1f2a731c41562af18e57bfca5a0a649ca,
  0xc8e9923c9655f2b079589072ccb1324c143858953351f32f4583eb0475b942eb54ad0651e5d649d357fa5f4b48854bad0b2cc45a0e75bfc60cbd3a26a9392256,
  0x33e96655cbb1e68396771a16951ae769d6ad1e6b99791322a8ebccf94042727d718b96bc142e5496bd2e9e4749e8a4c2e0afd10244be48594742df2a58a775ac,
  0x296635d49145526de21c3567a8ac1e963960aaf998e50e53ec54f9292564f94555f332cd279c89938c8eacc57a368ebe6763f53d395052ce6b010ad40480c157,
  0x6653d035ad57948a2b949d252d5133475d705979293f50323a849ae7c8d52e46a9729daaf6182cbc909f25ba52ff89887254ad1aa8e9f22e4ff829f5c73d1caa,
  0x4a692ad1fa4a453966ad31c9aae4de4d49a9666bab4b91392e6930597835572568fd52583354a5ff130b1829ca53e3a35c6a95a6bbfcc89934f90889254b4b5e,
  0x12f4e54526694bf4b487e9ff0529692276c22c36d9489d9988eb2282db54997ae4a58fd4745ad398e9fb69
              ]) (by decide +kernel))
             )
            )
            (br 130
             (br 55
              (chk 9 5 3 3 4 17 (p512 [
  0xe0b16399f7335e9e0fabb46cb399c179ae7acadfe85961237014349d91b485fe3f4bf0720e4aee6d72e64757253b8c2e4bb3e9669293d4ac7fd2d3386bad3e93,
  0x9652d9e4fa9e5bd4b97c1d6638d0721671ccceb3fc4be0e7fd2c83dce1a31ceb38cff0c729cfa86a546393e33a2c5395e7fa1d8aa311b54a1a394c1434b98e9a,
  0xcd80877255ea2567a3251d2ed01928c72bcff5c8cf11da4a972f4945ca4a71a03391725d8c727e0e41ca62edeb3b0f52c53e6790f3d3e8a744d033d489c2ca3a,
  0x52ca73ac3aa1c4ad871ae0e85ccd5e3acaf3b8c52367588eb3166768e6999c6c71d6899c6549670d4584bd5e75c1c63b8c1194e8aacc4bd877a98a9ec0d3e950,
  0xc6344c5ce1aeb3fd03458bc9eb3d484b344c92ae689bac4fc2c4f5ea89c0c89bfd12a907319dae162d7324d539481cbc9e97730509639d6425aa729c7735391b,
  0xac8b83d2e66304cd2ec42d5e315825da24449763ea65661c71f18245cf44bd1d51d3d7adcc9ed2e069f0fd83a06354af2cc3ae667fa06599f43b95ef54c8b92c,
  0xe458d7075794f4851507757bac75c4c41d0e3bc2d6622c97a3a99bd51f0b7459833d81a648d92146e8ebbace224ff29ee615e5322c45676e31c695bad0b0c73,
  0x41d038d9c6897c87d2e45c8ce7a95e631da7e93d7aa2d6218eb32bc4395e2bee68921616a51c65da66758c92ec63a968fccc42d7675c4d0e44cd73fcc7458449,
  0x2e6d65ec62ced162e73d495121b4cd428d729caf47c9eb0e8fa5e4b13d598ee8b202
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0x7dca8713262907162ff1fe6b9769f13e67bae96939e85b61ca79519ea574b0b9b8eba76c84a5c9c4c8a716d8752cabcbd2b4f92157bac13d4fa3f07a5bf64a79,
  0x97a8e5da9c71a3ea5a7cb781862a0315295fe991fe5793e27cee3fc83d45093e48399289bad03a586926a9f4bee62ec9d4bdae24ea585d331ff35809094d47cc,
  0xa053a44d0d60875accb72c49d204da4050d3ad5e2bcff2dc30a068162dcc20e60816631457317d3e2e8f9528f91ea7f9aa75a7cb68922622a8dc1e962dcb629e,
  0xea2ac92f89bac6493e86a02e39a89d1f46ba546295ea30eb4a9169f2c45296e53962204af294e54a8a99aa80a047d4e8eb4051f35d0323e99947074fd2c4a85b,
  0xe7fb8ceb0ed3f60e27515809072cc4053a5cda4c13e61a1d67cc34fd4aa062b30d7ad2e8a3147699ba3976f547c544b9435628095113b0147d0d4fbfc4f8bb27,
  0x918a86a029d97a1ca586734a1620ea761c59dce5e2044ea1ac129ca54f8c58f8a321ac12a5fe950b6b149dbd4214ed6bada5d96d62d4450dae5dd7642256ff16,
  0x61a9d2429c8eb16d5ea7a3e20eaf47eee40ceb2068f95e5b11d861ea86c9d393ac4f533a5c1d0338d3e52c7d3949e8e34fa947aa028528a8d8eb27cd72d9c68,
  0x247aa02224930ee3ea3e9f20ed74c982851fa22d1122410b532d88e517f9c646ce38591b38e5ea51070f9132da3e2bc40a9290bfd8a15ea541d33808ff41d4b3,
  0x8b3948586ba1a8b629ca4989f2cc7aaa4fa991074f94e1f4e5314bb8d8afa2835b146287dfe2bcff33c36a7ca72da
              ]) (by decide +kernel))
             )
             (chk 9 4 2 2 4 18 (p512 [
  0xf41d2575894abcd71ca9d28aa7798779eb452931b1ea56c366b2f2023d5011437acbca2d3c9f0d64fc7e064bc51a42a7c6ca4c346295e86a760e47d0941dd71d,
  0xed1b28d1108fceeb32515e8dd260f0d1292755e276066b93e7587ea2b032be3ec308da2c8759839aee8633d5b9991514394bd501819252930d40c9d838ed454e,
  0x3a8c12da1dde2666b21c454fd7faec35a53038fd4c7f9de15eff0ff3bcba8724ea6146ad29c954f84ee6a0e65dcd53b54d29848af21e4eef5984acf5298a92b4,
  0x93f0710e4f85dcaece53bfc4f8872789f1b843a8c8de143ed79e8568c53967b071fef51ead724a1db3d3d525838f56b87c7f96c6293b2b5787912a4945735a7c,
  0x64a2b5073fdd647d2120f3350d014d6069f1297a9073d6923d5079591580820547073ae4a242b0bb5153d5fe1fa83c950127cff10727e4a496424ce5349b7851,
  0xc88aa29cc6c57cd56b2cea79de7f8c53bcf5b88eb40e6b450c5899de808e5315012da7427ac5394958493324299a8e0e25656514ff8f89ab14fd808ed394fd51,
  0x49
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 75
   (br 74
    (br 121
     (chk 8 3 2 2 5 19 (p512 [
  0x36691f1a6899f7391f7117ea348f8b94c51f698e32e477a3f8540e47150b3938769eac9294a92854e639275789d3d46d3b4a503f52986af8c9192e4c946a2a8f,
  0xcfb4c476c65423ec57c7c7da3e5369a7c2b493bec9ec8dea3ec7195ab694a3ee97455753d8c8fb2a47dab4c17c82329e220eaad2e46497263a2dda1f688abcc,
  0xf514e85bec539eb194ce86af27a908da569f2484485f28ccf5ca888508eb2f42dda445213ad9a143233ec5295a61a9dfb1f13a1094a30dc652ca58d6753e5f63,
  0x204b3324c13c8a541c3b572a122e3231d373ae272f0e64ccd53360e89b0c89bf424293d2d5b7d89ea92b3294fb918fb4bc7718652a2e323b50942d073e4fd508,
  0x1a68c9d6a532513227411025286b23208f0657438d5204a0919859f39f23285a126498250a1e66504a5354fb93bbc729ea3d4e56499a6a832becc92854a
     ]) (by decide +kernel))
     (br 70
      (chk 8 3 2 2 4 16 (p512 [
  0x9698d329669bec1bc875695972c1c8f8469f7ec34394753249f818eb315053b4759a6b913f3d1674f8eafd839237789f718a53f4717a8a5b24d31932327e1b15,
  0x590733d722eb473b4ea728d31f68fc15114f92310b8fca511252fb569eafd20e2b5f276a16252ad7793e0ca51bbd0b29c53bee4e2b444d5a6527dd62b456a7cc,
  0x754f4e322e07191197590e41ccf464fb9e8c12a5393a981294528f3471f683ce53e272b91b5da5b4ed72c1440dca40c669ca76a062960a65438fb38cef4fc448,
  0x5d133b6a7a2b44fcf662129a2ab45694a9f90bd4272fb15a64cf4f59489cbed1342cf590bb428dde3b60e42d07718c32734575921283273ac61a9df6394eb182,
  0x3150b15e608cd38d314f975568af3045b58ae5262549d462a629fa2be5
      ]) (by decide +kernel))
      c0_sub_0
     )
    )
    (br 150
     (br 121
      (chk 8 5 3 3 4 16 (p512 [
  0xfb4ceb9b93789cbc2dc793b67a3e509212a11f59a31ced898bba2a61bd53d14257deaaf97830d6f131aa790c95796652cbc52a3442489a5a7a8989e85a76328f,
  0xf9aa2baf9234509ce966998e4ccc734d3e47d8675cdc8ea3f130f547c892ec7aa3f512531da49292527d8fb3d6969ca051d8c91f464f5544fb9e8598e661d2c4,
  0x27779694251130d3ee31de5787795efb424f256d47445099e9575ad3351e43191fa8a8d54a43551227c8d56bf4fb9e9194c46abe4fb909293ed0b66c7cc496e8,
  0x62c9eab693a7c3babc7c92917691a4f3d5989d49cd59883e6534950bbc4a4f502babede56ddf3da5a8efb21262d312ed
      ]) (by decide +kernel))
      c0_sub_1
     )
     (br 134
      c0_sub_2
      c0_sub_3
     )
    )
   )
   (br 71
    (br 95
     (chk 8 5 3 3 4 16 (p512 [
  0x7e1e362eca927c518e6548e52a6628904a8fa46d25461cd62c1938c33fca308730e36f93055efb0f92a5ea808a7c6d9340527518a320d05678a3305f628d5f0b,
  0x162a21d2b1530108d96a022c60a53e2af522a153057ca5448a6254b3636e30276099e1cca3126395464f968ff1fea330c499fe731267fa243990e2973d1b8ff2,
  0x39a4c98a8e031b1f280850952f91ea66cc4c12023254709ab9194b41f4bb7aa124cb045b9423351260cc64e28484a6a54b349509564bd42a4c17a99b2d14680c,
  0x33d2a4b552153151ac87578931cd77272964c6ae24ec97a9098c9194d4cf454498f52bd5ca495f279da8c3049eab845952bb96c4c50ce6a78c1455469e92d988,
  0x52c399075342427cac54d4330495a868495c87318e6116193418aa1343ababc28443
     ]) (by decide +kernel))
     (br 125
      c0_sub_4
      c0_sub_5
     )
    )
    (br 150
     (br 84
      c0_sub_6
      c0_sub_7
     )
     (br 95
      c0_sub_8
      c0_sub_9
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro r hr108_hyp hr112_hyp hmid_hyp hr101_hyp hor h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  obtain ⟨hc0_b135, hc0_r139⟩ := hor
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr108 | xr112 | xr101 | xr139 | xr217
    · dsimp only at xr108; subst xr108; exact hr108_hyp
    · dsimp only at xr112; subst xr112; exact hr112_hyp
    · dsimp only at xr101; subst xr101; exact hr101_hyp
    · dsimp only at xr139; subst xr139; exact hc0_r139
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb135
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at xb135; subst xb135; exact hc0_b135

end OMA.W315_112_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := OMA.W315_112_H1_R1_H2.solve_goal
