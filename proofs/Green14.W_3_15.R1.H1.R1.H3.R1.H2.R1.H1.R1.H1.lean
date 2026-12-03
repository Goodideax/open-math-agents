import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H1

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


private def rootR_0 : Nat := 0x2000000000000000000000001800400000000000000000000000000
private def rootB_0 : Nat := 0x7ff000000000000000000000000000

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

private lemma init_r_0 : ∀ x : Fin 218, Bit rootR_0 x.val → x.val = 119 ∨ x.val = 106 ∨ x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_b_0 : ∀ x : Fin 218, Bit rootB_0 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 108 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem c0_sub_0 : ClosedState 218 (0x2000000000000002000000001800600000000000000000000000000, 0x2000800007ff000000000000000000000000000) :=
  (br 143
   (chk 8 5 3 3 5 17 (p512 [
  0x5bdc80a0b2755c94cd8abcf9111ea8ece6de3dd1d56c2ac9b7b98e65d2ca2a3a4753259e4b399183db1d272ac2cd2144d564995d1b9f8ab58480d2d2f46e6341,
  0x7c9b0b318e9b3d86d5a584f549c8eb3c515ee7fc8d312632124f1b528a2d1cc70574da4ca2a2290b3d1b9f89eb1ab3a6e639fea2c8d5e2267a8af2bd1c4798a6,
  0x46242c72759e33d3d4864e51d2724e59936cf3dcc714532d3e638f726e7d265372324d621827aa7ccf19ea5a4e98bec609266789191a65522cc3fcf7a287f9ca,
  0x2228ed8cf728aad2267be4c8ecc6723fc94cdd3d3dc4bdfb31a592926a8e9354767294d6e4e25c8f11e9899acf9fbec415114f98e4851b0ce9f9889f1fec74de,
  0x64a43054d53f4c51d27e3ca4258a3a82bf451cf74a60339147919fe639473dcc747c4cada3a89cbd1b2267ea528888f7b91d404954bcc7c98c7
   ]) (by decide +kernel))
   (br 158
    (chk 9 4 2 2 4 19 (p512 [
  0xe2fc919f2b0a6a93b15ee4a5231f291c447ca47192f6b5a4e532467ca4acbb3c8431495bdd4789891a7ca3ca6325754f9094f8e94f2f4ab0ee5fa2666a663731,
  0x6448d5b4451d9b92e40e8eb110e5585f95d332914f81a464466eaba3acf59843c4c44df3251173725d5729a7ca2229a91d2c7ccd53a7d6285733c81c95413164,
  0xcf19e2ff03abace4e33d232d3712a45c4b3b4ab6a9bee8b1d1018ea4a9a87d26489d7535b48fd48d012d31d4466e5244f062bfed248c94aa9229adae4f1b1252,
  0x559f633e5a2d896a9e7ead6ff4bc26652bdc4eae4945689f6b16732e4b57938b1df4cf3e529404b3aa6fba2c644ba8250525a699e33cb3a7841522a0a9a9748c,
  0x97baae563152b97c4c549fa7f99abaa264ad37c991165889a5a8f32d3223cc532e16295c4e8a96d1c3def6b4d9d37928c53dd13a0881d1d13a7c8d2714f9ba8e,
  0xe19e54bfdf32524a959627bd044b4917cab697bec55d4bc6a069683155256c452d7b89d514f70b356e8e7baae523254716956e8f29588c13e55b3dc7ba1ca38f,
  0xf559cf707ade4a94a59
    ]) (by decide +kernel))
    (br 163
     (chk 9 4 3 2 5 17 (p512 [
  0xc13ca6658cf9687f31dfe0b9c94f594a328ec4c7fa4662cb6de1f467a2c2ce43050ee1eaa12736930663e4d9e55c7425b7f59c8e0644c1ee2695996ab2fdef4f,
  0x5a6692b3d4ad2f5324594b5fbdc3fd66b38a159c5fc14afbfe4a57d6b53505a48ff3f6aab125295a462568d92b16ba31d4b27eb13dca2a731d4c4b4a63297dc4,
  0x324a5053fd629893913a8e8c74a95a6697ef72969ca46568a5a47454c53f1f339b68ff2bc69a6b146695741457b351d9f91da68c751646b19293948c25582549,
  0xa2eba3dc49d9ea6a47011233d93f059285997e58b3cada44a2a06163918ca95f62c4b331c829615ae029946432cc77b87b2ce0b255587dcad2398c743d5eeaaa,
  0x44453fa4a6f6152dea4453752895c15321eaf72c43def64898f0512aaec047b9634592c8c40cf6528b33f53e555052569aaab014dc67a464f92b2cd55809239b,
  0x1911b0921c6daef20c16695a9fc949fd14fd052da5f6a29fa9395f11588953053532656ac49aad2fb2f6a5a7290a6602404fd4944195afb94c649595a1ef113f,
  0xfe4a52c4ca4ab14c498a9ac514d3347d92c9c3e4faaea632b8287aa021664f99c7b45d7607211fe1063abfdf608759952ff3364a3ecff528c74e52b2defb40c8,
  0x4dc96a0a9f89fd756d58c944dcaacb5f619eb397e96bfe4aa53d4928b12fd2552cac95a7e58a52af2aa55ae25995a5565b2725652496abaf94
     ]) (by decide +kernel))
     (br 128
      (chk 8 3 2 1 4 16 (p512 [
  0x498a3a52c2bdfe7d24c1b9de4a474b113659cfc5652122927314c848a732555e4e2df4f2b2a6a649192653592b4c766e475312ff534a460e3b272463fcde831b,
  0x84f7818f795921989372ae9b9f69717b312563b92f3f498bd2424de333567850ac4bd4de460ae971f62c5669f48c9ab3e4e32cbd32460cf792923a0a432755c7,
  0xa2c9d357d96d5549fc94fb2f690b3c679f6934c937554909212f542cfa7859ed69ac94266af2b49cfb94c643d84599af7828c52c5674de4a24337a7a83231834,
  0x5a429e589f6ae4b8aba5d31958b39393f25c594c4b34cc14679215956f5c6d24869a10e4de0d979f9214fccf498
      ]) (by decide +kernel))
      (br 73
       (chk 8 4 3 2 4 15 (p512 [
  0xf2c4873fd8afb24a634c77a99a1ef2b819fe5044bccb7b98a94bd4678c9949ee2255aa53fe221925f8cf4fe2298bdd5b2624c653058e8bf16b93ace63ca6328b,
  0x3cbf1694fe528312e3d9674a6430511995bf44dc6d324ac534f959cfa47c954916949d332956cc5a0dac568f75f99e7f897b3d278c82964a67a62f756d198e8b,
  0x9e4a4f70f667a8494c151b3e4ff4c87b14ab12b4fa62c94528b12a48f92a92988a520682a6652ad89731d8b410f995a36197577ba9a2fd9e24f0540cfa23b2f2,
  0x1294dcff4149bc6c4fcf995a362c4ad535057b9
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 19 (p512 [
  0x9bfd113ec7dd9d279c8979034bd07551666097a9793291ce6ca307253f443bec21df6ad93548d32b120620757514cd958fd3ee3acf2ae638ad7a9f22990e5319,
  0xf72989a4e13e5354192bdc97ca63afb226244854d4fa2acb3abf255048e91d53557a0a4a48cc99cc4cfb7b99e8d8aac4d2b3ecfd48c89c6e53311f63ee3a9581,
  0xb49f32508b3de0689ab6c91163f5627ba9453e268dc8e83292069b9ee31462bdc7d928f7245429582fd3e64bdc59ca52b4487b9129f569fe10e64a72f713a7c8,
  0xa568da1c2ba4ec8d359c992958b3c8d3f568a53263aab206959932f12b515558e92b3d6227cb3e4a0867ba568da1c7ba461ec3f2cef756e26ab33e9e314f7474,
  0xe4ca4b21044952b8a7d1d92c44f97b9fe59cb31849953eca1397fc9636cf23a8991311eab33ece44dee9b9032b5051569fab667bd53231d372067cabe9fa6e7b,
  0x22a56287b63a2c89b1e82d3d560534f8fb250cb64a728b1ea638f55596213f113254b211829f992273254ac88a3df31343bdc20d2b18e2ad425491e5fc946297,
  0xf95fa2d3e284478c98e9f31311e629234c8cb308c53054b25226608c527c89b1cc1928b3abeceadb1312b7ad244c9826294b25a09f42575d568959ea7d1cc47a,
  0x8ea42829232d689a4f2b505377aa641f8ee2d8f52958223a82ac59a2447d26ca15f9354747d4e4f7252ba48d256288517ca120c50a6d62122c55484499cb89ec,
  0x226c755d371972f15790a5e91d3c5be6e82a268b08f2727d14d362be8b2652e20ac53d4a4a6ca49ec
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_1 : ClosedState 218 (0x2000000000000002000200001800400000000000000000000000000, 0x8000007ff200000000000000000000000000) :=
  (br 153
   (chk 7 4 2 1 4 16 (p512 [
  0xf157838b798ca45bcbc989574993e85c757e3171d3357f5bc9eb5e1e2cabca4227eff4f19b6f91843e62b733d233e4fd1f39755d7fafb2c4a4c9838937b96f13,
  0x1b3c5316a8b9eebf1075fd2f1fcf75fa4d0f2028591d5e99e42ccf4d90a334cf35c43a6c4da156a33d5216acd4bc4c485809fb1d5b850d5cf727cc59a87f5bd4,
  0x6d16f53c868b284b
   ]) (by decide +kernel))
   (br 73
    (chk 9 5 3 3 4 17 (p512 [
  0x5459252722fd215a952ff1ee7ec75962d45a94a4dd9a4324a9ca3b35215665fc25d4a669ac4fa223e90e9caced61527b94d361371d4e45f85f4590a4da4556cf,
  0x4a9c96a9f598b10b33ded25655f83a2c9f936d11373124a5a4d14fe524c54d4dd3f8096f4de7b1d2272f5bdac25cbfa18d62fc7bd766a24e83d0c6b24b351a28,
  0xb4ca42af1350c81a26b3a6c767b251ee5790e1ac7ba95074fd4d8193d4452714a83abd564dd27262a4aaa5d513324bf4caba41e4b291575699244e3a88cf43e6,
  0x3dcd1579135a929202b53348641c669ef293fe6a4053717e89c1d3616ebf33452bdc2a6aada60e32cb3ab8b341d6f291669fbfd621625bca58a49c58936bf107,
  0xe5229b1d445072aeaeaaaa4a7f293dd6243d2d094abd11599962dd1145cf4d1628cd31e5bcf45ba732f1699ea72ff15798a6e4de9a60e7f1d80d046596680901,
  0x4af28523a7fcd43fa6d9650d1341ccb29a83abe8b15ebca149b5bb444a9a2a18cb2ca8b4291141d3641cf916e59a5ccd0cd2bcfa9c94a688d14f54945a1452a6,
  0x7a98931af97397bdd16534f92273150ca640cb996a554a545c2c42c9b8ec0498a02c525f3d9bd743de165592e41caf2d45a93e854d5160d89d11d4b96a4316a5,
  0x1694c47fc851110b8ca734d27a42e622b4b142d55a6c7464c0480996579664f53144caf7b9014f480962cb2cd6a5353f2aa89a7b974c47aa
    ]) (by decide +kernel))
    (br 158
     (chk 9 5 3 3 4 17 (p512 [
  0x140ca7a0e93c8d0b445562a4b712229b2c5ba6c8ca622d602b31ae85a22abaa9033dd074dd27166cd2072f1165ac453e444aba2298de492a9f6920692ca63acf,
  0x16c529f0b0c5b7a16b759cc4808809ff313152717a3f52e26cd75bc8c939af436584b9ac589525ba034381894bf5031ff2316b1109b4596b0159880b5cf741c9,
  0x85adc39afc6b9925bc4c2d5573456e9a8b75fc755616e4b97f5360d2148c94aa6859ee9b29e83d2c4492e91d0c2af43ae93f356586baac5b6823fed70113e649,
  0xabb234466a5fd5711681abe161ee48d965fd34b326a91a9a57123345ae65897405669f12e4069a919257bade3aab0f789ac6919524f9ae4a4d1314fd0d75a9a2,
  0xc2c2b25b95a64dbcac98f6496e973dc2fcc512ed61ac876496f0721e62966aa8bf344c557a4ec19494f0afa7adc59c9cf724ecb9eed79195d49492c1cc1344d1,
  0xd809374a5072a7412464a6de8b07d64ac72562acc4de9e16eb32f3552429495759d748cad6d24044a6d35d43cb56089b688b34bd2165ca195ad121f792f31da6,
  0x27b7a2cbda269913a548ff40cc12274d48edf255885323a91889b4a536f296b48a4dbe9a27caf1fc7f90e972d483412e664d07949698edac3fd4348d37b7b2f5,
  0xa63fc9f111495212d4b7d75637909d4f89f41d274590792b164614f91adc87123b79ef4da1b2c8795a4956e3049f24624667669834f1fe8e95a87aba43d034dd,
  0x3f9febf226b71ef431828986b5f96e9f2c68e96e48cb726ea5a474f2de9ba2dae2b24bd6f01aa841cb7589eebf89a6c314874b8bf839573dc80a0e7ed36
     ]) (by decide +kernel))
     (br 133
      (chk 8 4 2 1 4 14 (p512 [
  0xbb24b197f59a6e620b74d92e5a99e7340caf48898acc5325290c052d1173f92e57b2440d6e5f8a6912b54a17e80d3d4307bade9eabd353f22e5fb2e7bcc63aab,
  0x2d21654a6887565825792e58de467962a94cacc1424d9a2735b99645c99344269a296b0494aa4306d24060e8b1534d29e4ca2e58a5dea3dc50d1668add351824,
  0x972e28eaab3741cb7af69f896a3a7b9bd75164746699f5741c98cd56a1fcad2dd0f08ccb92da599a5899421e1e3faf4349352957e43ad4a4c8487aa7578b9175,
  0xb768c6b16f5b92e57cdc5e8cd12f8baaf635b9630dc8b1922dd4a9f90e4dcf709afe069b057c3c26e9e97a6a4ca5ce6cb2629ca4255dea888bf4863a5cd
      ]) (by decide +kernel))
      (br 85
       (chk 9 3 2 2 4 18 (p512 [
  0x497f216792516fa79ea87b5c88d5d1729e9ac1d63430bf8388b5b84595f07116b7628ac99307589ae4a52d4951d16a45adcd71eb4d045adcc98ecc492be5ef13,
  0x3dee4d49b116870b36b96e35d0f4b32ea4a0e87bdc2b3073dea6bf94cc453ede6bb46c1a4a3f5392b47eb5d8a21c475ae94a2f2180823b295fa44d74048b9579,
  0x973f517444f76b8fd1214947294a2f0155d4a284aa97e50a949b1eed7488f71223dc063acf0f553c60afcd1d646bd2e0245d0120e5bd6e6bc8c4072e83d4cd1d,
  0xa84d71aeb1a06c5928bfca6ab8313a609169292927294d2d2180843c1d2705781bdc7ba4e4862e45caf8ec057e48c872cc91966b115ec511d93c04a7bdd967f0,
  0x4fd9189ca9ea9aaa15f4ba0c94fd8b86d4e5212f4495ee3dd6290c8e9a29af72d26ba0691d3d558ec043f6527ba9a9a8a135d6b2d6321033ed5c40cb732d2290,
  0x729eb11ae324fcf9a4a4b6f04c9cdea8189496f0341e4a0fa8b96ef55349aa2e81b142be4aa1246d7a4bdc4c9ea359eea7aaa137032ce4a53d973dc35cf7a5c9,
  0x1f2bf3f54b35c43cd
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 18 (p512 [
  0x9a139cd6e970ff67a52bf16e4babc405115b95e4ba1e863fc49cb133d0e918fd43d6f5ba4b2924222d191fc8929a431164eac4a0a14abd2ede8e92167c0566cb,
  0x6f210972dd9e95046adcb7a7e02cd1ae21ed749c6bade02116b794817e434f265295752550ac45793e67941575293e880d2e4ac591891c04cf1cc87bdc8e9ae1,
  0x4c3ff06345ee1febf40480a5d9e33c974387c8f97babc671fc7b8af494b5439fe604fd4a4f712f010ff5bce47ec759e73a98cf2bb0119e87868c0529202635ba,
  0xacf5299235d5d91a6429666a1d217ea3b410cf5be9235d0f3c95ab719e669012025bd5cf9a5c9652b30c5599166b9835b84dade5e20ebf171344b75fa6cd77bc,
  0x190a9645d4b21923193212fcff97121929fa4e5972fcffae88524b232f4ff5ab3c3f99e27498a87579086b66866e45131d808cf10e7a99e8e8cf41d174f19e13,
  0x8a7cff05794a1c949fd7e9b16e93a0e7e89f26df25cdfe1414e69690c5c9f3f5653fc5893650d7f358a6a7e5bbfc8bd5e422433749eb25cd494dd23a5dbc314b,
  0xb50cd0f274dcfe4749f2ddeebf29eaf95f7b8feb7a6e20f29474ff5fd0c27f8327cf791a227fa524fca7a5d37438d726e4bc04689176f24af75b868a848b25e8,
  0x7ba7c9f96b9394f7b90735d653dd3ecf18a6bade7bb46b723a948b1a932741d9e0
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_2 : ClosedState 218 (0x2000000000000006000000001800400000000000000000000000000, 0x2000007ff200000000000000000000000000) :=
  (br 153
   (chk 9 4 2 2 5 16 (p512 [
  0x12d254d363a87c2c22d715550648d715551935d9625e7eb5df63ee3e2af218587dacf0342cb749c928d72de0685a2cb49ae4194f55d3585bdc262b7b3d8e3acf,
  0xc93dc7b65d6d130f7a08895c521b48d1485934d1f687a27318eafc96aae988aaa6cad44d3119a8995abf262cb8c8f94c4abd36420b724f1f57514bf3ed4f16f3,
  0x7dd8c464c980a2632e0a35cad8792381a763ab70c955626878cb938b4c0d077fa327d8cb314838b632537133ec93a2719979039a8abe04b0a07555ac979263ec,
  0xe4b131f66ba271947e5e878aac0ccb43e0a40c11f01459f68fb35312424b59a87b2cafa1ed79184ba6d1335c48c4dda512648851d49332d52f712e91a1e4954d,
  0x647ebf050d77dc650f8e89726ca6a0e3d51d589526ba7c20ea94f92e8b2d421eaea2d624b8b1274d1568975ed8e46247074665acb09781a5a7da4a83a3e13a40,
  0x8ea5cf712d45a3c8ec0d230978ca467f88f2c4c181a6c495ea35c5ebdcc57ca6a1f71941e5e2045a95ac913
   ]) (by decide +kernel))
   (br 147
    (chk 8 3 2 2 6 16 (p512 [
  0xface864850f554fb0fb4fc7444a0e7c982ab95afc232ff4064a68a428f8978e86896a6b50c90a325993ebf122ab31ea3a6b1d818ff1698ec0e562328f50e46cf,
  0x32c62c292e65637d91d818fb6092f3fc83acc8ea1efb28acb5896b3448ebec4bb2e52344fb628b3a4c7b7b9032251d1ecfb3e4b31eac155894c752541c81c847,
  0x9640d6a8f91d3250514b43e468ea0b011522a6c66088741cff27a0ab120ac547e820f93f59aa6c650f02543d271d7d90547480a0a4169a83b2c8ea3efb3e64ab,
  0x9ba3287a5f0723250cfd4a5a23ed015be823ed8b2320a43c978cb2ad03b4a5c3160665d3487be52616254b2c971f64baacf94be863ec43e827daae46d717a485,
  0x23cc52027ea1e9721e8c893ad90547d1943c8290e979cd2f6321e43d215aeb647521a6d0c
    ]) (by decide +kernel))
    (br 135
     (chk 9 4 2 2 5 18 (p512 [
  0xe2dd4b1325bacd039198f106af13c5abdc8f91fa58d12693182a525ac4ca1a2645cac135164b96afb286a7a225b9a22bd013dd6b2328209a46899167dc7556d7,
  0x1498ab7435a49b96e578af859217bd363a8b0ad2151f2c5968184455a6295258b2c45c0eba7d88b40ccd4394f574cd2bc3ed16c10937d89e4049345a2494acd6,
  0x962433741ccb48d66194b124e321075992140cb35b85bb2d3e40cc52cd567bc8c54cacbf7a855c8d2b167310b791ac47cbdc53d6e6097ea2ca62657d5b4dcf75,
  0x50c5bc8c7f21691bd447e871d65b4459a52256a1c2d9a103b4b34a3d0d454463afb1264de0648d2910b6898a7baac90a0e4aa4d6e41c5764694adc62a029f3dd,
  0x881a46b360857aac4a51d81a3eb348c7ba022bd628f8b3a5a46cb4c90119a57a46cb1eeacafd6a19acb2b5015bd0498a021e5134498a40d4742cb75f8f725d73,
  0x559889acc25c918ea265793569c9f4c8b35ad5c599232fd5e6097b40d324856b47226f7558a1b2d6f4f11f7a87b2ae9b9eecb15695a0665afd5e193293dd2366,
  0x33f48c99a89a3e8e8a922646908f747d4b216b32fe622dcb331a589535b22731aead4a18aea0f231cc85d0cfa5a84e92f0b48c25a7c42cce43ac421cf585a64b,
  0x10332c57a26b3166b19ee47c37658cbcfa074
     ]) (by decide +kernel))
     (br 165
      (chk 8 4 2 2 4 16 (p512 [
  0x7d36628cdda4cd0ee8f030c951dee3de3e6295aab2cd6e4c46085bacd9a7fc0d9e2dcb38f623cb753d5eab2cdae415072ba9095d7cd1cd716a8ca0e59c059723,
  0x1d0158e62f719659d532a6b1a82c5404a3c4e4a166a942e5a18aa9b2e6a2272542dee49458a5a62abe0651e63072065a8ce58d4714f51d3eaf8380b50ddef675,
  0xc52c62614755ebaa7acca3ade163150b2fcd72de0651c4d61658a4b191f285c869aaf21644c5b99f29c9a5a58d1312589aaccb7c844596f93ee3ea6894c4d0b5,
  0x59d8cc144c60c9460ca43ed6ea39829add459dfe9a9f682a6e89a4b4d2427f8d72cc7c8f9599fe
      ]) (by decide +kernel))
      (br 144
       (chk 8 3 2 2 5 15 (p512 [
  0x4d6d315ccabace94da6ba1fecf16798bdcaf689132cd7b40c5a607195ce9f0b23e8592942d5d4d485a6489c96ae2268598aaf10b65aae3da46ab11348ab5eef9,
  0xd59e3da4648ccf4756e48e9a5345496acf1ed2644596898b52dccb4a51133c44d6f234d92312367c0c6bc05130cf2fcc581a27692474d07b89cc556f72d29889,
  0xa3a33791fe8ed3c54a53431662acb35bc8c49523476c6476ea17e8b68da59e4a42dd16a7c8c57653692d291aa58a2a4a799e50563234d48c9a2ff246c5a6c0c2,
  0xa0ababc9ae62c8c405fe8facc1fb13598ffa6d5c2535d2d4d15b8b35859a19ab325ca18c25aadc8cc045b9415756691ca6d25fc45b5d2b2ae
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0x1ec2254d1429252d5755895e41d8b23818889f7294b47cb44b519b2f12944494c4ccb838d1305f32547c558cdb1a8eb48c13359f230b55c6d263e5264c75ef45,
  0x751f85894accab18ad12d4ad9f2cb2268ecacaec2eae23a8cd9d3724a54ac6ba8b54963ab317e5499a5b9114056b07256969ea24c9f42d9a244d18eb3c689474,
  0xf729ead9822ad039194f88ca489c649ba8e3054768c2d5e1fecf4a45bb5ca09f6b32465054f4594194abdfb2d03160eb4c95194751f65907156b1919074ae024,
  0x99e5f97a48d2526d13559fc85a2642d13226d154d5c64a8eab913495235689f5eb35ee55c81aaf0756c1fca9819a3231364b926ad895559f248d133faae44596,
  0xa11eb328eb7588b32be59a9ed788c8ebb0321622d2933e465f94153e0e51c88a8292c1c3fcd76299a5ec8cfe19f2342c2a622d720f310ab6b97ea7c4c32dae4d,
  0x8a03410b58ea6f4f14d4e8e65498244529248fe35d654056b25599292d4fd49494a924acd744c4494c2c554ff88b3c9495e2af2960a5e55e176929e2dcb3b09f,
  0x3513d188ed3488b3ed6838b5304970c125da2b726a2dcb5608ff4bafc4fc1d3647495314a6ad6a793560afc184d18ea26b755929304ff16b8ea6eb511358a0e8,
  0x2cd130b72fcb14d69a2d4ff16a43223614d59e33c8ed
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_3 : ClosedState 218 (0x2000000000000002000000001800400000000000000000000000000, 0x40002000007ff200000000000000000000000000) :=
  (br 85
   (br 142
    (br 148
     (chk 7 3 2 2 4 12 (p512 [
  0xe55519294c911945add014bda48c8d181a3e40e562dcbf4ae4b3f162b49212df5b5a58e938a2c95017b903206a551c92cae7ecf2165ecbddad3f8794159dfb31,
  0x12d23e89a336f64c2af55466eb0f196a3c9c858a1c2d4a7ea02af24a506ea43d27549552ab274e8f5575454049d7b88c97f0342d5
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 18 (p512 [
  0x3d63a35ae3e25cc7262f72fc85a067b96a14d7e3da752120650a326bac59e0f75b96633d625fc0caea825a54192c8c95a0640cf74ad2e4ad5f4d14a5bc2e033f,
  0x89638c94b91f397ba03312ba5a82b6235546425e3268919449634f85a4a0f6c7206a3addee31c8b0d144c2e622f4d11255ba24b120a7ba262dd7f3453a15c532,
  0x44d1e168f8bf063b448fa1a445fa9482c7e1eab95b54d5f53c89d5c31cbf325134d09a2d55d53d4d4ec84899212f2c7a6a9f0f1ad44d6eab99e658b6a64a12a6,
  0x5a448ac453d6ef71ee599367b6396940d19404d145e4e58c269ea91a2e93d0c51d01819ef4f2167a9628096b2b90844ad2f746481c9d7ecf067aba3acb4bdac6,
  0xf9323e112cebde4a68a32b71f6cb1fb436387ba3e68a82f5878a0c04f7938f5465254069f232d25987751d62528a15153928ab524aa79259c8f254addee28723,
  0x9858f72fc598bfb4c9c95a06b4c86021cd2b42d138fa942c521809394850124a327134968e4e4c9a6a82b77b89b284d123ea3b2cd75782bf0392bdd1f4643de8,
  0x4ea38f7257b82c68a972743dcf72180d344b84c917037a81f96e5a97f575152728a54a4f4d928345212a4fe3ed2631cb730de4299665ba329d16e5f9926895a8,
  0x59a861621e63c4d6313a274c77aac66bace8e0d759c9d030d764a323dd26275fa97232af80da45fa4258d1335caf1ea579135bc2e8e35c7315253d2ef50f55ba,
  0x47153576eab19391a2aaa461658d174868f0f216af404b591f404d77d96b95c9c488c72a5ea809572dec632c634bbdc7aac653d2e9291353d1709d5995e4bc64,
  0x3eec71f55c96ac7
     ]) (by decide +kernel))
    )
    (br 143
     (chk 9 4 2 1 4 18 (p512 [
  0x37d9ea2c489cfd21828639ec50602889f689adc7da268f1836bb2dee3ee4e304638c565be47b8cb5aa8a347472357c9410552e46b7579634e5013ed137ba8717,
  0x5d274c497143a393e98e8cada569fdae0a48d312d7053d5ee991436393f6b90f514f5a584dbdcaf515965ed45958d13dc2ddee4c582f5918c749df7412468991,
  0x235aabc599633ed97270f66596e52482c85014d5315a9eaf71ea1eb0b52c87af27dc8d622d6c723231cf257bf4f54a885a1f5d5acfd3d64213b31555213d6263,
  0x1a321528b74adae43e273f0a6898c7b591e3f99632c5bdacb59963fa8a39c3d6b4b1f24a50589935858b751cd71342549ba39187cb2ca53053f2731313580a33,
  0x5ec42cc1ac96289ce42ccd142ec72112a7aa26345ae58cd77c9054846b9a2899f69d988a544d82304c73468993489962b591c3cb5ace5b8c72dc7d8c54ba1e95,
  0x68d6f
     ]) (by decide +kernel))
     (br 133
      (chk 9 3 2 2 5 20 (p512 [
  0x510f65a06af9a8a6d0d032ba20e9a5ba94ad44e4214b0f25ca3d0d533de634f10a95a6a2fd4a55c54e6296adcbf7b9014852da5845ade2641c31642b723d5f17,
  0x5e32cb326d065895a878c882b1cf74ae265e434596599f4ad90ad4689326785ba86d1578f789d5c7b8f9a5a7e8788195e89d5d479594b2fd032cc81c6483ab6f,
  0x211479ac3da2af2521367aca41d55f19689f641cfb18f19574a1c3d4a4a5312cc41d2b45a96c72727ba4626404a5a1f3111363a8e578c750d4ad190a6463a221,
  0x958f731c66484a38a5c1e7ea1adec7688f710e48cb498d35f71317e2fd0fa191e5b8cb98f3f2274729631e329ae8c8ca5231c9183a2c13a9a94b4d56cf69f96f,
  0xe523450312ead8c8a1a0ec7206bf3de5623295a9afb50cd1878d150d5d15b1927ea397f2b1294658e5f9ecfa585494c52b2c22b69a31c8b2466ad190a944fe72,
  0x24cfb3dc9590743da28cbd450df650d0352cf74fc9fc1
      ]) (by decide +kernel))
      (br 139
       (chk 7 3 2 1 4 13 (p512 [
  0xf1665f94c8f93bec41e971316d4acfb20e46b5aae15b51d97a49f65296752e27230af22d5b48e272d1164e59d40547918a57dc943d49b50646a993989cc56ef7,
  0x50d5b2421ad8aa5add5e5044891ecf2bcadb5e4e404d715ca19fe1f2307f5f8b
       ]) (by decide +kernel))
       (br 103
        (chk 7 3 2 1 5 13 (p512 [
  0x1a0e79528a541d0114ac723280a5d363dd196bc8ca1ad253e22a688c8f54596ab750e466584a6863dc0d193e4cb95c8435e327ca2219696bdcf9928cb41e4727,
  0x4c4a2925202a58c89d2d44f12a50a46230303d6db195760658d032fe227c9972b13281a32588fa2baf74653a40d2e1430710680a5441922a
        ]) (by decide +kernel))
        (br 63
         (chk 8 4 2 1 4 17 (p512 [
  0x72870f6588795a48c4c732ccf643d271ee639ed0332df6bf33e265297aa0a4d90754dee50ca5c8d5e1f54113aa52469b4856624a5697a82a8f074847b3ed7f01,
  0x7292450f1665ad1c2ce8e9f91ac462a468390ea387b1f96b7d973127a99267dc452143d96f721e43d1681a4e2bcc73dca590ea384fedb4745c4e0e15324e4b0,
  0xcb18e49d967da1e2a6269320e9d4394720c45a4c509a262b2d5f2920ea38839832948626445f651c9f89d3065290c4d275992515e1bc9cfb15e5ac3d9613683a,
  0x2bc81a267b828a7c4cf51167b3ecbd91d1c3e91348cfb5690641c8b0fd2615d253049d2274f20e324ad5289d7aa2c8998463bed6648491a4ef52469b65887c4c,
  0x10745c4ccb49ca0a2631d1668c849288b3ed133daae5e87d31ccb
         ]) (by decide +kernel))
         (br 128
          (chk 8 3 2 2 4 15 (p512 [
  0xf5bc8c43d3149cb52cc95a4e97658fd2d42b93e9709a6b93635d272dd5e1ad274b9ee7b4ae464d5034acae9faaf28681b067ea56979482d4fd5bc8c91b2d2321,
  0x524e87936315ae43d27658d71af0f49d3f828d71662ba5c8b244af4a89f21ed721ecba58c943cb57b90f1ac87a064e50f2b8d69512543e7283a06f720ab39ef3,
  0xfb16b4e50787cd4f52f6b7c9487bdc9ac9c2fcfd52b0432dae528b141d4f8ca5c2f4b39eeb781a86af0d11322152e5a94357c3d970
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 2 1 4 15 (p512 [
  0xf40e9e4850314592a43294d656495297d97b445135144796efb41d035746bad64622c91a7f2524281d3460cd45a8b7819970541e920b591c954f3ed354a662f7,
  0x113f3f58e29ec52c61e938b735cd1294863586b98ec520f2521f4f578b314a6395e35b149395eb1818d74956b23252838a5a5b074fd4d49e4a1124cc956a41d0,
  0x93a1e93286489cc5654a89c0df729129899353f55d24e9090335c15320870f20b03a78895a863a9a839119fc4d27928af04c4598f1329b0395893ca4d758df6b,
  0x9294b3e895a2ca91a292b1caf49c144eada7e85bc65210b231d16a5c4c83a1ecb6885b555b4ab71332eba2270fa7883a63139295718b033f5214fe564fd2743c,
  0x13f256929ae89bec96a1f4f2261ccc7
           ]) (by decide +kernel))
           (chk 9 3 2 2 4 16 (p512 [
  0x4d822be7f29929790fb53cae4d10c35d398894b89a0e8789d26d5a56d6fafca43d9925a8d741d1363bde46514a2a7f2b3f489c3c4ea4e4d92ead07d63b5e32b1,
  0x1ebda9755113a7a0ea09f74928aa5a22f594929264b53ee4e5844a566f52529f98a2cd2ead29a829ea2cd4d3e96b4990907197113ed130ababcfa4e9660ae7bc,
  0x83c8e4a282a79f30f494529526496a63c4c5a98a4ac839ec4f63925505632d56f233ec9aaba92ca662f720a459ee2bcabd74ad35c578a0d16276d2262d6a12b6,
  0xd064615a9395e4fc444f93f6b982136bf52cc77c96e9cc4c53e5658e4ecb0a7c4e569c91335c65a755b2916930460ca626a6a6afb1056387a95f1112982ce56e,
  0x9494b4fb1eb0f9a9492d64e0c5ab9ea9fc150f1ae3e58a7aa531322625dea5cd0356d3c40d2e5aa7f499090318e9904d89bec82a42b529241d493d56e18a8f6b,
  0x1b149fa627d9524e95e5ac81adc59a0707459054ca4c4c4d7b7aaa574fb1327dafd21498af52d2162cd61f2907e13f45a0683c465a1eb130f589a2c993ed0f94,
  0x790540c40cc789892ce646c5a589c97e1669315d4b03206fb25631d5e6bc8e7e464a4a32466d6d129291d046bbee4e3ed0555448cb789a4e5b54a7e8b7c15212,
  0xc1346ae3d6f622695d5d7b498590c5969162fd2d4ec1c2fc52b14d6b7b04326de35c8e0641cc71264593b1316b8392e26b253458a4ec0c5bd0320cd76393b235,
  0x1f28555cc789cac359630af0f26c8c48e0f351f241445c4ccb20b2b639052ce7f311f72725622e262275758d5e53cb39fa4e35d1313aaebd5315361f210b6918,
  0x31d171321e
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 87
    (br 133
     (chk 8 3 2 1 4 14 (p512 [
  0xb2c2ab8b340e8e22d4a26d6f212af37a683da6c438f652e52464b548622b307b8790ecb9a9a755cb7206809157d16645a275b1033d94a5b8b39cd345bcfe3b4f,
  0x3dd1d3f80d742fcf65bb444fd6368c1d268b0c141c89a2cd15b81fcb519b26486af4b50c878c532ade8759c5c90a8e89a564e5211f295d1d7d4391332d6e232c,
  0xbdaccb2b1c3da0f1949a645fd6fa18b13057f25d063057e1ac23c5f9ecfe2df214a58b5d59a0e15c524adae9a2b741d362dc3da725b8a6da4ad0f28d628a54a8,
  0x808bd192b3294f9aad747ca0e41ec63985bd2d371ee5ba0c9b97e5b87d418dc5ba6fa34d87b23e40e6e9fb1cb741d26d12067f8ae399965745fa75661ee7b41c,
  0x5ec647cc8490c14204b18cd34205393252e52c749ca1e90a4c488cb2cd4232464accc1
     ]) (by decide +kernel))
     (br 73
      (chk 8 4 3 2 4 15 (p512 [
  0xb0c781aaf259490f3f4a29fb1d4ae028fc64218c718e4bd9d471068798e4957f6b21e564ad3f6d252a2c5f92a4fe52a3c46060fa9bc94992070116781bdd3707,
  0x7e68ca6020977bc850f2cc92a56a38bf51e0268c75353fe9a1a32944c8ec04a3cacbf9fc0c265662ce0623c7b40dee3e4b38f89fc752b80a6c52859a2640da36,
  0xae3396c87a2c4a6863dafc9fd8435cbf92a926895a15a54ca566444569a3294752e484569
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 19 (p512 [
  0x1a826509d5aa2f195987f69d7f059e0b4b31cfd516467cb2cf708b8f75a9a32356d6e59c4d36414d131c2668e6bacc879f9231ae3ddf2add8d7b1cc7ba1e571f,
  0xbca431492d4df2a18c726a3fd1134672a2d8c4064a2032556a8a68d2e4626b233e6323e4a2a972349c2b67d6293a13e3db162631d0f4141ec9f92d2d4591ab4b,
  0xb32a64596719045d2d0743d671343887a46cb40c8384bb150191a86163011a2c5818c589881c8ca529e87c1dee8b14a10548a2ca5b2d13918718382ba2e7f255,
  0x9ba5689a0656cfd4c88b18e87acd1352e9e40549a08ae95b05334a5a069d196b13dd131668999663a6e4a31c82b2d136886b20e20f25a9a86cb20640e4288a1e,
  0x64854b3f52791c65963f45fe4283a6c3f8ae909074fa8eb3818259363598d0727e2e1eeb713e3dd6e9b2fc5cd3e5bb2c9fa4e909212472755d3e8bace3b01292,
  0xc0b49b43eba3fd0792907a0927143166ff9090f16707939073dc9795c143fec6b7a4e7e8adadf5d34672a0a4a51d6fa5c8c52d0f91cd4afac6a58f641d632cd0,
  0xd8b1c8d2d41d6e909234ae3a139918a141adcbf899969b1fe58e4687a4e485138b9161ec7faae938ad2fcff8990791c94a5a47170f620abcc84fa92a2f4fa3ac,
  0x3ed0525628ff4ac7b20e95ac403d5096f2583a1e3dbdd0624e5bbdea64750f1272ddee97a18a2c942df4145aba14b3dc949f53e8ec59187b48e32cb09badf233,
  0x20c5762913090946465292e48ede837badcbf24a43a3a7c8
      ]) (by decide +kernel))
     )
    )
    (br 135
     (br 73
      (chk 9 4 2 1 4 17 (p512 [
  0xeaddae0b142e66f5242d78c85aa166293a6b98eb325c9f5289f2fc94becb33dc99a527b98a4faa42fcb3a39eeb518a94b1e26222f54c4a544c89a025aace0e8b,
  0xf27bb2c7b44cfb5f94d5552946617331f22baa0b2d334c52b166c72b659a4e95c450b7a9474cc99c2d030bf2dcc798a7e918e854856a5ca9af9eecb21cc70874,
  0x8fcfc991664cb2d03639290fb7ba3f3131552202405eecb40d6b410b1ab4f73d5311eb07306ccc6596474913353e2d4fb2528ea9aad41c4ea3b195b8b723a948,
  0x2c64acbfae9f70b98848b2cfb7b85999705464f749ca580ad43ecb320b013d50a32c8ebec998f96b19729264fb475621327bb2c8f96639bec9f966b1203034b8,
  0x8b331c4165303899432c653166fb8587c9ee80a8f631664dd95b1ad22a49139d7466bed969910b95a4e8e91d5691d1f2599f71f23a7dc2c8994a85a76323ed2b,
  0x20217e9d3de3a2cdf2cd1f289a1c988b750d115fa44d706bcfe528ea9b030ad669535fc592157e5493e7323a6691920ebf3ee066b8aaad2295f70359
      ]) (by decide +kernel))
      (chk 9 3 2 2 4 19 (p512 [
  0x3cfba38bfa8efb53d374393a5b8b52762eb35293140c4656e4c48c9ec8ca1d66f516e23c62aa56699a06242b340cc74ad1da183d90e9bacc3e5f6c788a95170b,
  0xad0e67b4cbd414c734b91d3d512474833da443dc7ad363a8cccd964c4cd3ec52df64c9ed6612a4b9311c501448973ed6211ec14fd5d47deab32450e534f74c45,
  0x58d229707d66aae83a4e334a5c8c8ea0eea7f127cf97e25cfa48ca948a2d3e335114a4a79eb1d7bb2c7ba8aa68b717e5ba86830a62fc7d92ab741d8c4b8b7688,
  0x458b147eea484b10894b9f64752399b347da663b8f6d73d4588d1664809cc62a02917a894a669d405ae8b5b8f529e324bf4e9f4fb2a44e98a4d4853e91f4059a,
  0xab745c8ea7df63d5171823d50e8baccd727cfe1624158ab7252d716e6093a4f8bf3fbec52ab63d8fe10a7ab150eb3899354748bd3543445ee8b0fe4b9a231cb3,
  0xf10e335f7351f6c71622d90c4748ea27397da865ac7e8e27c1da2e2dafe47bec2a50e7b3facc6384dd5594a0a7a9198eadd231069f20e5bafe06958b10a594a3,
  0x1ee8f1ae669013dd474ced21ef1d45e624769ab727c94a02304c727e7e99a3d6268726294a2243adc52a2691a7c8893eb58f88f2dc7b202629cc4
      ]) (by decide +kernel))
     )
     (br 95
      (br 147
       (chk 8 3 2 2 5 15 (p512 [
  0x65556badcac5fcf73587bda4c1535073327b919609ac83e8d162fe9314a43c65f6404b127c48a3a44a744ba8e2450e4fd8cf7122cf658cb28433d96f7304f733,
  0xac45c944b9cd9e22492a83113ecadbfe86cb24a50ad655525a994721ccf2c4ffa1824e32b35cd437d9ec8ea0251cf740ca3a321fa4df65acd15554318e39d1d9,
  0x634a632818b30add9e5e9314a9f8e88ec5e86fb2524f87ba2cc74a4568854d507809ee972026392e5ee5251dee89498a10a149d8c2b5272928ef73991d464b1d,
  0x9f20e33e86f72c4c511d495a397c044f92128b1d8096b41dee33d65a1a2c80acc83a7e4651d689672913e476525984fc76034107f59859a4d
       ]) (by decide +kernel))
       (br 153
        (chk 9 5 3 3 6 16 (p512 [
  0x7bd63a33c639694d52954d9b073ee4a474f51434d56ccf90842e0e31c97b1b3467bd63231c5a9424051264c746490b68c856b23a8591d42d43291f683c6662cb,
  0x7c226b731e9ea3c769a31d47167b4a62b716e638b731e629fca463bfe4a2329740c9fa8a9284b93b694b63b6797bec5260e53c2152f4d49b4b8cda6c042b52e6,
  0x838f72de3a41d3e8b81b3c1a89731cf71ee458f72de9a3fca526d8e5bd2e93859ec28b199fad280a6a9896356ca798f9315d2f6d2ad94ab729ea9a33318e9fe2,
  0xb5ba6c938eda6c24b49b1264dc85170b4add534d9271da68b71194a6aa6492140519b4a6c89a325b92144d1930a4e5f0b0f71fc5556f311f52f4183e8771d27c,
  0xc4fbdc4fcb262adc92843dae530745c0c8c8fe7ba5a8b844c5d2d46506899291fc2fea594a2661498b7117476a69b2262857b22632476a6931455f6329aa4208,
  0x953d717b97145c2fae2f731c7f1ada421e5e5b91d23297c1d69358b70b78ea8452962334c750a64909fe82a268c849cfcf78ead47f89d474f71a93e7d4d8b4a1,
  0x9d1fc4e8fe6392
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0xde06cf25289cbe3a33c89a070b20f0109341e175b10720e49a84c581ca483d1e5644c5b1cc2ce1640ece29889a2c73a3dfc89ab6193117be4c81dac81cbdf73f,
  0x1c264d18ca928591142d922c54b56ca606465831293164a88c0c26c5badc4e5e1192527ba2c2cb4606b717fa794f3469b0b0a6a9e8b346167b29a444a524a68a,
  0x2f858b699298bdc4c56eabca45ad0b59d1e274b16e22e32c1aa694929ae89754e9e2aa68a9f0b049a2e16648fe7bb1490888c9567478988cc2c8724a82a16b74,
  0x8f5524f994895bde629b89c848098a639f23fc92bdd2f2067aca62215b2940460dad4d41c529fec78c82dcb367a53039088b8b890a224de9b0331ca3e4c9b98f,
  0x4a7c045698f19126a198e59cc6164a53712e9890b52bdc85aae7ba0640d4ac718e8590b32dee98a6e5606759a161ee9321e86c70f785962b52069d15727d1d7b,
  0x1ccd28268d5eea33c89a235d60da653031ee2ccb1d5c8ebdc5299e66a024063b690a57b91d808ff62d344d6872981a2e334a5206278f67bde464ae6b4a0a7bd2,
  0x292d08324d4b1d89816f63abc06325152d28b192aa33a867ba9f1d8582764a933447bd148ccb44968a96d04d392e5bd5757488a3acf42c4baddee3454128268b,
  0x94a228bbec1264fdbd4f7d907131ea9497344e564fa6def2d25a19e4b9064d99c459423cade3a4960e1123eca50a55aa56a7a26d26356f256a793af7a6c7602b,
  0x2c42231350ace3581ed1294da5f69b226c792bdc24c7f90e8b1662ddec8ed8e165ecf92ae7ca0e931667db165211650d670b4a68e4a4d10f992a2222e3acb294,
  0x23a4aeba7d919b1c2c689f621ca560ca489926b18b51fd62628b1928c194d1c44d0b14afb9484dcd62e1f76953432e569bc063a294cd3e4c1
        ]) (by decide +kernel))
       )
      )
      (br 89
       (br 147
        (chk 7 4 2 1 5 14 (p512 [
  0x69491f59cb1203233e5298c94709718dab66a4c9f8ebec5266a51d434059e33d0152c67a2c97588b1a974950c8b6296b10acd28e60d2ca5b144289747ac5f717,
  0x4dc971215d4ff45ac69ba648099e96a6e8fc944b90794a3ea6a6f411296699e6b8d74fd2c48501a0a4b03292809fe4fc8c4e6b
        ]) (by decide +kernel))
        (br 159
         (chk 8 5 3 3 5 16 (p512 [
  0xaaea064050333852ac4c5639ae1ea5298e8b29294a028c88cca50192a9e5747d6e16e977f90323cb731c3d51fb697a4d9ff3924a8fc7424ab766c045bb5d9f23,
  0x6a4bc05264c45bb374f85a26495af17581d7d73a384a4f592a9f0367c740f71142df642cfb1f644e4a8f2dd6ba58fb20cb724e82446e63350b23cb74bc7c80a3,
  0x4b85a227d95741c8c99a85c0d4a908cd414abadf5f52cfb9289924b116bca48094720685c04c72023ee1739252d78ca4213a63a527aa0c5ab5e22cf2be4944e9,
  0x22c47acefb3265a41c5b90739326630b1f70109752e1721207250ff41483b164ab5a0285867113889fe7f2fe8723289aca4b58a49562c725b037dd1c33445d3d,
  0x3ec53e72
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0xba4713a3889524f520aa6a0ead11f7daaf39858b3c05472025aa9ea3c64a4c848c98a89c449bc14929523ed13ba9016085bc954191ca490921536baa7c2e074b,
  0x6f5d26f4f85c0c91862ac67dbe44c6d6c1262b7106cf1826796f238f860ac4a0b1444ed298adc9cb3c9c9ae6299f23948988d765c7c6ba23230b15b4ca2796ea,
  0x669635d16e6796a4b890b34979190f631394864683a749ca0ec180848dea8b3fc48511a3a4a89d3c94bec419f644d3a4a58ea56288f304b4929a4aaa3d4ff4ba,
  0x82de4296d1c5bb5c3f6333991d959e44d1d484568ada4d746089d306ba22cc19ca8b250aada539baa5a4b93a608b191becb4a4a968a4916f549563419483dc84,
  0xcb7d1d9f231235259a608cd3053909d90a727da78c73044869f234c9397d92d47455549aee6c8ea325ac63d3f2683d7c5a4a18ebec666327aa0ea7c8c575af41,
  0xe19cb9a6e8ea2c459739ca8b7b16b57ae896c74c923a85285f70b1fe899130f6959c9254a5470ff44df688a533925321588a3a26ad4e58a47c7ea227fce54341,
  0xd91d3e5311fe88a26bddd45be268cb06731f13283aae21e267dca4458b14650613141d8e3e899114756f44c7f4a4c52268fd15f63ee5b4714a7fa32cf0c14ba6,
  0x11323a8298289856a336344e42b
         ]) (by decide +kernel))
        )
       )
       (br 101
        (br 145
         (chk 7 5 3 3 5 15 (p512 [
  0x50c533ec69ac1e5a137051ed2d41d8f331ea6b846a74cf968b14c4d73144dbfd8f4b1623ed3a506ea9688b7f868a2c536791912e2a516b1ccc80d0456b453f27,
  0x9ca0c9b8f98ab72c63ecff5898b6f0bd4f936678bd2d4b74b858bd45ba8f1d459072be465012759a48a0eb733c98a9a48a3a20a9d3153e67a5ec6494c
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0xe9cd9e4751f283012831123e8ea227324aa094d8288b7f94d31cdca0a4a82dccfba194520a8c9013eec67b8acc65213dd05b4a5d4d33d0709f8399e7bd2e6727,
  0x414966e8ca4c24e029f838915acfb1018e9418895358e33691eb070d1244b53ed2641cf5439cd2e21c83a4c7bd4e9a3dc7f264a923a8890e7fad4c51214956a5,
  0xf59998e334f758d53266c797a6a7c820d5383bde229484c5073e6668b58cff8ca421ef634cc325ee99a028ccc4cf8fd2c4653758d26a983de4a0fb2522291459,
  0xadc839214ba3a7d95b12f078cab4264c78c88cbee3a2171d98af65a0b72f6621eeb71d2627c847262978e898a6cb1b363f051fa665169698f19afccc5b8a4b34,
  0x4aab4f8ec2c7bc1c9791625f0b41ec7194b92f58cb08f72c531809fa2c5673ddaf1d080e048f8ea4a1694e5195bc748fbe6c6cd7d90b3ecc535c83a16335f66b,
  0xaf720e8f90b5350541c8399a4756a6295a3d49b35d536923e3d90f417b8cf4589b21d2f2c2a6a822dc9382c7466a5e19ab1d6d313f60b1f1ee336422ae66d549,
  0x8185c85079890515aada62d716292ce5458f94755c9ba5e8b1cc6788fa68971397ad373eaddcc33d064ba825a4c9a292547e73631392529755cb739ac6a2d4e3,
  0x859cc8b3ee532d10788a1644521588aec4497c855a25721548ad2d42b563979625aa7311405ae668a2aaf0716ecf2c67da0aa6a02d72c6cd92835e9a548a9959,
  0x1f70b12f1fa288598afb18a466b6a69e672286f942c92b14b19087320c7da173126e62a16f9a3d8c3fe8e2e74558ef63fede8b08f7d8a94990729afb2a58a132,
  0x1535bc62a9e264a2c1d4dbd8d1b79e4
         ]) (by decide +kernel))
        )
        (br 133
         (chk 9 5 3 3 4 17 (p512 [
  0x996a8fab4c54b8acdbd9325d0729b032628392ef718b3f4587a94d5a6f67b96c10368aa65aa2cdc4ca5c16a5b91c96cdee63152e8b1214b4d68c9928eccd8e93,
  0xced187bb3d1d23a88a96d7cfc4d9213c9634d419a7073529eb674b896b455d9badd17030ced7a6e44d9b50d0720f733ec5ab3654df7317b8e64cd21474f50fb9,
  0xb3aae9f87aac4a567897101b495554e636126289a33395b8b4a247d99e4b6ba7aa969b1d99a6c8c860ad52e192c15366e292891458ca225563ab55b839907672,
  0x894ac4c72a517aa8831feb131e72cf25e59d2fb4a62a68a5b1da290847a5cd18b889c1555515014656a324d1464ad29256a034513942c146895a80a434d45adc,
  0x389b1d1633557295071ccbd2e6a59a221c4389b1c7b1318b89cbee2629afb102a1121b1cc50620d638eaddee15c3da5cfb2ceb79f713182909164496a4346490,
  0x3b1d2e8b15aa799e7d91d2224c9f6678a15b9a2750866796e8919aa5ae64b91d2959e5bd4c7d88f41e9621c4d8e11316ad153d6e83cfc7d92e8399e5b88f41c4,
  0xbd4d23a66bdd6e970a15a98a2fea191f634cd5a5bcb8dfc43d0c8f8996f0a3a9e439a4a67b33c831133348729906f7326c75b8b128473266c52664a90a62adcb,
  0xcd142a6a926295a671ee4aa669798a3da8659d4f4
         ]) (by decide +kernel))
         (br 137
          (chk 8 4 2 2 4 16 (p512 [
  0xd89e20e7e83adc83b1e062dcc74cc5bebc5bd7c29b335bbec988b5418bd4ad1d63a6cf97b8fb2662da06c73f854b148390e1ec4f2bea6bdd037dae6b731d1693,
  0xfb4ecccc704360ab69fa3b1f1a20e243da48bd34afcc5f62b49cca5172425a9eb1d41bdc1069fa976747d932d2c9a7f1d7b85a696b9bde53235ba6c9996bb987,
  0x9a2a5274875b9ae2dcd14f843922b754bdc4389d31c77192955b93eb10d75b89113f568ca87638b72153a54b1516fb060b24a52a41fd5a95bdd0e15f3ed16206,
  0x62dbc7b9ec6495a0c74b4e94b2758a4a45a99a83475eeb716206b48ecec1bdc3de6260a46c75b87ba676f4f96b31cfe0575b95a3fccc40ca6
          ]) (by decide +kernel))
          (br 125
           (chk 9 4 2 2 5 16 (p512 [
  0x66322cf194c64a9cca4a2a3e60a4a2b76709756ece8b8c99381a9b2f3fe664a52f3fc6657541894c0d335893b1924b1726697a228b9ef9325e8bd349ccc696b7,
  0x164da8b1714781c6430523819ef29969252ce5264aa2c645354744992818a0a9f232335b2ba1363f576d2ada9412a9d3352d8cb3ece4044e55acd2973f1d0b15,
  0x98c9416791ac52f406328bd36722067b93656c44b4c5c63c6426e2e63a06cd19aff0cf81867c0d1f66a5e2c2b1da57348d1f56def1da28f70a1bdd4f91ab7111,
  0xe7e2ce97c651f3de66bd103254bd88b159e932522b54a224c92ab472cf294bcb4bde3a335032862c48fb358e7b8f798c74819ee31d9a45d1931ed2169b1c5cc7,
  0xc88bdc8eccc43982972d6a98889227ecfe460259ae534bc6666cf58a6c16c9f25d624fe228c98a3fd1d12e8187bc0d018e96188a3ea122219a7bc760640d1147,
  0xf9ff01474f744517192669eec75a88723a608a691b3cb507b2d4c1526228bbdc465ae9d3255212e20d2f508e64fb3d7a10e5ec449f45c4cd929d4055a13c09a3,
  0x39030b18c912a1344978ff5a95a3de228bb5d3e464335063987b92c66ac47b4bb3c589a226681ad5ae9f15a4b962a98ea2c0da99b5cc78c9293dc9d8894b8b84,
  0x973dc7f0823eac41e4fe4ba947b8a55897b1d67a7c81a6a25f3340ece40c831ae95a94b13fe2212e2e3fca50c641ac491858c8e5213f2c4f7237b9ae20dff116,
  0x247471af1114258c646b911b1aa62c4b514b67819032931114b177b83391d978b16bc64ff3de663344fcc15899e7b63a5c475ee5496b3f8f70d67b4b8
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x3a8f45add6221c91a3a4cac4b52665a8d10ee22d9a3c9af238c9239092f484f78e91d48d42b78090123a91933405828f0fe7b2027b8f546501554d745add3e9b,
  0x56a79af1d7b8b727e8397a5bca48ea0e5291d3456e6bbdd263fcd190623d26919fe24448982833d9f449929919194cd82992326093a475ee4ccf70867bac69ca,
  0x41d06cf2de7b8b52a55514ac535d06b74fa2c43919475052deaf91a8b5b8c11929795ab79489badec729a5a8c78891e83a1c688cd2755a34672b711123ca15ba,
  0xea198aa51fe9767a0c91a222955fa18a519b6f418838ebdd6e202c13147b9ec33a0e2952762862c8cbe6b92728e939ef2b2325887bc4507476da9c9ad1e1ee8f,
  0xe12aa558c752e2461dd9e48d37b78c541cd719e4ba6e931de2c4b947a69828399f4312e244a3a664bab56229497629434ccc535c2c9af01448486968896f4a51,
  0x716eb14852f1912b4cd2992a32444a949cf56787b5bc1c3f92e1fc97a687bad4a52a4c5678972d56e9f12f41d6a49c872d4ff35ca914a59d625ac6494c44979e,
  0x4acf0b5678fa5297c5b91267b5c344b52d8ce2d4f72dd9faf4185e9ae63b3d331433d602b74bc74b185ed6521334a52d59e5b85094acf19e8090eb74194d9b8b,
  0x1c4b552309325a8a92d4da142b51faa9b4b3c678a4bfd2f4d26e4ba9a2d48367a94678cf4e8ff294b72b56a2f4fb11095da53f12bb4e8d33678c7528c713f509,
  0x3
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

set_option maxHeartbeats 0 in
private theorem c0_sub_4 : ClosedState 218 (0x2000000000000000200400001800400080000000000000000000000, 0x20000000007ff000000000000000000000000000) :=
  (br 140
   (chk 8 5 3 3 5 14 (p512 [
  0xd32e5e4b4a7a2d0f40e264c43c91fb897a898de7b23e89206cf9ea747d912588cb0814e6167e9cc7d997292be91c0d3607381a5b2957c1ce5a8fa06cf45d4a97,
  0x2d1626e3f3f20644d0b40d5255d2f638a2a06cf1f71f19e9351cb4ac8aca6d474e606273034b51624ccf1b481d64a533442d0351cb0cb51f27ece89518a755cb,
  0x19e4dc0cbd19eb8a1e948fb19acf81a2c658c74d89b56cc33c9176310bb199981a3ea5085a4c336167ea4a9b8184da27576396b4
   ]) (by decide +kernel))
   (br 158
    (chk 8 5 3 3 5 14 (p512 [
  0xd9c89154af440cde4590322cfb46c7e0f291334b68a73935e8628c8b5390b40cd72068f89565aa4b7ab3396890b32c6b9fe7dc0c9fc7d1235d393fd0546e4acf,
  0xb282d9e46216ff26d2e56491c04974e8aba9b5929b692d36b9fc0c8290598891334b0a72fbb193a5ae7f1f068a4480902cd126669e6b22db311e52321653b44a,
  0xb6b5848d630faf842aa45aa6e0a25ccd12e66a2c56bdcaaa86989aea9a683a9534d8d85495a9c9d454937054eb2c568c35496116ab8da5391aea9448fb54cd72,
  0x11330e9bc2d5b25c98c6c85a0261a2630d1382abe852
    ]) (by decide +kernel))
    (br 143
     (chk 7 3 1 1 4 12 (p512 [
  0xdcdd435087da067bd855556cb4a99fe4c5154da721366799b592a4c94e597632c226cb617afb26e5a9b8ff556c6a31968794644ccb9c8ad58503a1a7444d373f,
  0xfb08f39d6d23294ac903564b69b18e1929b3ee8232cd72942f2894ba6da23447
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 17 (p512 [
  0x980827602aaa444eb34689e481ce5692a6c2274cf34480a2a89a6c48866d65138da7f290534ea361954268ce432aa66212691345132c3391e4a91f64dbfd5abd,
  0x955b226528fb54cea31ab64bd5f8aa2e91d844bb455b2d17e4a5367f8a70a34d9138da7f291e451a5e89ce5a224453a6c4d922951969d1366689f9ee913352f2,
  0x85ab665d5c53eb2a09ef1b27eaea82aaa9f43b69034555929a8bc2c3686a4a89d456b242cff44d5250461aa62f310f21d49d54d544a9a2c9b09591214d98f4d2,
  0x6383462e4d5742553a8ad645348957465b1e9e565a2a9054bdd134113a26ccb4ab2662216c7184859fea189389a853115240d292a5429daa84db449d28529113,
  0xb372468d9ee29af71a31b94cc47ba624155391c953623625516d1041aaaced3d3785a2b3113b251168db5c5088b4ea6d9ecb1264dd9e2a4b24dd134d84b4dd4f,
  0x4a75863dc7b9875b13b2322b71488c31864b8532fe62f719a455229d25ea79164c59b1b9492343c4bd1236a2c4fc6dae0de5aa8497b0e91abe8f112d721668a0,
  0x9aa2a7e4ec8d36216d1494c59ae7d8fb1e4ad27525ccd34b5929bf99f3fa1c0c1d50549428b5b53d2582da5124c5619c8bf3345a9528b29a98bdc5697e10b054,
  0x9d29ecfc6e6f0b14d8994d33d1316792bdc2268951a75f615f3de26c5d34974fca694151daefb458838594125c85a4a49962495ee459134ed34979fe85cfc3de,
  0xad96b56dee7b2b656d362429b3458b56d4663c4c25894c04a79fe899eea11fe93345471b2c26884bd34a54fe9e30d7f28c68b3e864553f8991518f3f0938095a,
  0x6abf4dc2857f4c517215ee1128aa2ea151a6c216e2
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_5 : ClosedState 218 (0x2000000000000000200000001800400080000000000000000000000, 0x20004000007ff000000000000000000000000000) :=
  (br 137
   (br 141
    (chk 6 3 2 2 4 10 (p512 [
  0x64e5e3da1ea1abe85129af95f97a4caba3eaf94d29a89465f229b0f4e4d763e5255d3935e5ea31fe97896a2c936482d4ce45d54c9488fb24cf722d5a3ee729b
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 18 (p512 [
  0x13dc979f67b8ce45a0a9d818ab9f70b20d152d693638f916253a0cc70f27b93a3fe0620d7a5355b5093159d2f37ce5463ecb5a5ec73dd172424e94b9ca8e3e9b,
  0xe43d916c7abe304f7a68a1144a6a153b2987a8c33441dfd5a55e7221690ce4ad2729d2b8b51bcfb478aa9f69d2965f8bf8c9a27d9153dc60a765a854587d8ceb,
  0x42dee47c1f3c9fe42e5a8314a68a0a66a7cf63fd173ec98ab60f7874193eabd54a697a58692ab931305154a717475f8cd61c9d2068b28e2249310ea720cf645b,
  0xde51df691036d7508c73fc7b9823057a61c5fa3aaa96c2c4b70ec9a2c96a7245922a3bed0610b62e96a79fe7da3f390a2438fb414ea12c8953d234706e6694a,
  0xc5a8f24bcff49a8efb12c4b5032293a8b449391f6245a28910a968915ea56162746f3dc4ed5c7d9ee931226b8971f28ebd5386f3ec1bd862f90e4654f224eb39,
  0x1d7c56992978fba393ebf14748986979fe7dc2d16638819ee4a5f67b56c4e9223e4ae63a2e1e930474997a1d50a2f48547c930d645e3c7b927211223ca752a27,
  0x8f40e8e7fd2cafd6d863fc6898a274c53ecf747c0c96a0661a151611623859ec274fb3d8bf1932d0bf858ce7d94d51e63293e5ee4bd673fc2393fad95b7da5a8,
  0x7fa0f4b16794bee068b29aa290e2a4a54598e21cf720d4211e48a74a9284ad968b3a2cc77d97b0b18251d4914d19d3a7bc0c4a505379065fd5cab90520729af9,
  0x673dc57ca6a529ca8e51d8e2bd2deec313a6495264df63dc9d2fcc519397a8efb1ee4e97e628ff7dcb50a4a419d3a62b042b46394a0b4d08fafa1ea528e5360a,
  0x4b4c11fea38d6
    ]) (by decide +kernel))
   )
   (br 107
    (chk 8 3 2 2 4 15 (p512 [
  0xea841a4912c8fb4dd0a275372d47d4648c73658a31fe3fd2f51cb497b2d171b1968ca3e3ec9322d1b14dacc0c98ab25899a8db2e5246cc3187418a6cb91a2f0f,
  0x95598195713665db4565fa978fda7bed3129f2394c642251652d42274c50d650936a396c5c1ff4f16c91cdc2034f91bec91cbc7fd5c92a9a48dfe17d5b7d9217,
  0x877da5e48490d052f1f294a03231491e93aad92352d479680398d0a3fc6749bed47151410c120ca333a7f2381c7c19aac9263d2952d1935665e8b7da3e24a572,
  0x294a6c8d4116241bfc9ea964868212c7fabf3d1fe6789e
    ]) (by decide +kernel))
    (br 82
     (chk 8 4 2 2 3 12 (p512 [
  0x448a6eaf93e878ff1fead3e49f2ba609fa879ee831fe91a8ca29ff2f7dc7c4a841a2ca3a287b11e8b7f897a3cbf618ff4a480a249d4d92d30c91a1661d163303,
  0x5cc721e4b89f4d98f317da8420545808d115229b4798bdcc743d861ac2246b98b449b1022fd1268c05464c49f51ccd24448cb49793ea114d8aa1e8ca52837da1,
  0xa311e4aa2c518c68dbec7b0c3a38c530cbf379633fc864da0c4195a26c6b24a56a5af72170f61841a
     ]) (by decide +kernel))
     (br 167
      (chk 8 6 3 3 5 15 (p512 [
  0x9594bd4544e44fa1692c30bf5e94990a5f1b5188a89731f1ebd27aa5a5e404f3497d92111b518cd85d342aa9b4899b2fab8610852853a62b0c9eafeaabee5aff,
  0x46cb262ab965253315ea8cab97a7ca53434b59b1b23242d55594c9949197ca5a325014664663cf946cb291ba4c8c4067a9ccbc97cb59afb17e4b9164048b6187,
  0x62b2c22cc55759965c3c80b1c56c80d2542a36187ecc48a98a4154663b0e5b232027c901272b4af33d45616af8aac2cfd519559490b7b85aaf49e90b4a6a697a,
  0x49142a8c94a2d86455313342d59a51a5c8b8cc2ca1894c9519af8a1c2c82a52a3a16cb09d94b34bdb2c3c58d964a4a692e58d016598e9b28e6226d313148aa02,
  0x96a5ec319e2527b9f35348547668f7337474147b98f2f61c1ca68cb286428a89722ccb4c4ad0a34e9169fc859a1bc57292a2a63290d12a6524564245
      ]) (by decide +kernel))
      (br 127
       (chk 8 3 2 1 4 14 (p512 [
  0xd808bf19489254233ec534f896a2c96943214544565a4b5164f52f52cf2fb41a8c47c9d344c342c5a523c0c85360f2a33449b2d50626d252168f4594b4968703,
  0x268b06ec6143211364852f41542c33ec8fa6290942495371b9c8b1bec55d7e53a3e4aa4c485312453a46a8491a6e8ba86aba3e2fe97a83497da148aa7a46e72b,
  0x4fa24ad968ad1a256c55254986780b0c5151585915418284ea35a6c7b6188ac2c9b20d262970b22afb96885a4d2548cfb15b2d45b1c4d8f27c92a42c5d48cfb1,
  0x52e2a832c6c79154da421aca12d4fb498972fc9128683b178d2c41cc9333a6e36554fb454649f63251256cb4909012b473a693d27b1b4550e9345c2c8a93a136,
  0x1872fd2f23e56d2f8d9013c856c565a19c2b62a534da5c4f69a91abe978b125aafcf54b8aa2c2baa19173d
       ]) (by decide +kernel))
       (br 97
        (chk 9 5 3 3 5 18 (p512 [
  0x194894a46afd665f191ee27256f1e89989458c88aa758a2969ca8cad13731508adcc6ae23c8cada569ee48d8b4521683aae5351542ec228cf942cf74dcc65b17,
  0xc8c14c4cb22a60d9507c1887a7f3723c8a8bf449836141d3943883a1e65a1df2af90310165aca759194b2fccd19aad25a7e8fd5499a4053a3355b592aeb2aab3,
  0x98e6116545da553839835511a31a469ca9a96997372475b27e60a4265a2b43ac95521f6532c629522a4da6590f2bb154e9fa69147555653f542c156d5798ca4a,
  0xd154b9296720e4fd6382abe62d1429e9a83d66472f13665a2a6089199aad406924b4c1496aa456b630e5f9470b456864550b52c51d3fbda9651aa7230569474e,
  0xbaca8ac50cd649795fe8e56cb451a9628c51c84ea82a869a2c7314dd254e496c55012bb0f28b03115ceace32e629bafc8c10f59839434f483a8e80abf598a88a,
  0xe4fc7b98e32e8680901a4d646492d4554280cc61641e072127a1e9824c64a0cb3d4fdfa4f54940e721ef6343d393f68a334a48f266a4282a1ecb2029ca8b030c,
  0x197054f5075242c2adb2a8f0b21eaf9f250d072caa4a4ccb85d6450912af8acc3d4785cc483a627ca8a8ac9428e41eb30b8acb4a1a9298831e0b594c4b4d1e0
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0xa5964a4bd4b5270b12d8ba5248d297e93d2fe1e4b496a56162fd3d1f29ca529565c6cc0a3e87a4a32cfd3e636fb13e3aa7243d3a5a8bd2175917b2960c6662cd,
  0xec46505255f22559e9f8cb4be8a56ec6931234d9634b49d7d9192c72f8da8e3e4e44ea4a8951c4163ef9101b1a5a4ec8c87ca47ca7291891a2e95968892549d4,
  0x4dc8cfb46c7b99632e46519f632e5f45929234fc7bad4829f2414f756ec6a285260258a1f6327646cb1639199e7c9254b4f963891982a09f29b0c18ca1e834bb,
  0x3632375910cf99195723c5eaaf5997cf6322468d837b2c93859238191b7dab448e167da0642e433d05b40c935698255d2f514b39f763a39034fc665a25f07167,
  0xb91c045361691c844bcfb5044a8fb59d7a65c8e03595167a1e4b12536d196919f7632467ca523ec795e9233ee929f9675552381d14659670866b3ec7ebe6a630,
  0x72b31b9c885c0549292cb0cb2aa9191e9b21687afca2a56023568db2d5b59948418e28729c9fa92518d69b0c2ad2543f5965f94e49aae0d55a4ad8e4225e524c,
  0x53e0d30b3ed9226f0b466731b2168ca3614d9bc2d5348c82af437916cb197578090b32d93290a18097a96a2a1ee8aa8a299673dd834929b2d63e171714917b1,
  0xaaa4496a7ac953539909214fd372f6028ac2c9ba3e928f942e328abec246aa5566e809ee2832357d157da8c65a925bd3d8593d505493e5552929eac680c2d223,
  0x33d1919e3dccf90a4a8ac148caba20e9d4598e41603231964e5a24e5424a9398c896a7a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_6 : ClosedState 218 (0x2000000000000000200000001800400000020000000000000000000, 0x20000000007ff000080000000000000000000000) :=
  (br 139
   (chk 9 4 2 2 4 18 (p512 [
  0xe2044b294fe29d0b519ee214ab9f51f2f44ad0e305ee8f8bd58a845ea54555f283c647ba0e53ab5a65ad5f34c6993a7b95cff29b570f77ada40ee3a41a8d7f13,
  0xdc7f618c314b2d1498dbdc1aad61654cd342c5e8ff50b0c631eeb49325a885cc5374490b34e331d2d63dd01989ea7fa0c448e68591b7ba4546bf081439064493,
  0x97a3b8f1469c87f5a9ef351313e4fec907f419eea561c2ca4a324ac96d4ec6809573de3a2aaa1405fe0f767d24a9cb4295127bd5e6227ca511297d5c4f06e8b3,
  0x7bb0c5385b439fe4bcc13fcb16783fd7a9188ecc59b83163214bda67bc6c40a5a25c73489ee3de568e87d256f72c68e94a89588f725d8223b574c5499c98720c,
  0x6406b6415211a64b33d5c29701344ad5e8d142860c049d0a58094e657aa8c404f559d464059a48cc982a3c808f5a59a68ecbcfe4d44c4f54694d8297f2b99ca3,
  0xca972f698a51b47505acd4ff2db5c278be4050513cf514b8099f8f9190519e6e8f101b78c6278fd9aa1d461fe2048946a746517a43b048ca0ad3538243013ff1,
  0x552f4e5053dd7a64c748f942405158e8b5aaabd7fab419e024e99e67d0519e4fc8c4fa0e0e41d5fbf9674755b15a3b23e5e12241a0b0717a8a99e9f08983a1c8,
  0x1f50a5a5e92a146fd405078cd14be88547d826485e94a549634b4854228cb14abfc4052d6691f829fe15dee254a341482c04b3c54378e22ba757b31232809974,
  0x17b4943a3f0120e7ba02a125a9ac648f9
   ]) (by decide +kernel))
   (br 137
    (chk 8 4 2 2 4 15 (p512 [
  0x399cfe839160fd073dd0e03e7f9787f47847a3569066b387c3fc874e4a6fb24d8e294a72d49fc752b25f4f09363b257e52c87182a73dc7db1c9798e7bafd470b,
  0xb757106a76184fb050720e4f96b5b1271b10317aa73e9431d20645b24cbbed7e1fc7aa2ac321c619269f95724ed68311524ed251afd8f2f041875a58b3995ee5,
  0x5f90a7ad060e3ed1d1525a8fe49c7d8e3d4bd29e19cc151a7ec306b7a93f5eb1c63a4d1f53bfc8386647c8da9d3e454a746cb120ebd4393f11e8a927071828aa,
  0xf720a4151a4a6fe21d4620e3b6717e4391d4a47b07dee8a833bdc8749967554b8bdd053e54f5f0fe23d3a49858c7da6454a32068da757e1a64392b5fa74931fc,
  0xa7698fe28c7f13a2ba9d073793f575fc476ae
    ]) (by decide +kernel))
    (br 133
     (br 95
      (chk 8 4 2 2 4 19 (p512 [
  0xa3ddf69319a7fa2a94aa631d6b9b8c34b5031ee7e40d4961c8192e58937a6b2e9f2b132538b48df6b948a753ccb9084eabb293ed3d4b65e3d44ca94a724e36c9,
  0x126ec0b1e5151b534a5968cb0a365a84fb809152d69ac74ff2368ec05222c280c751981a245148da5f3f455224fd378088713c0f9fc5b46d03a98b516a7f40e7,
  0x2eb493125ed64c50713acb53c65c051d94898a8cc725d0729ca492eb519ea1908974762a26abd2c45396a2b87e5326ea316aff8d8d11ee4ba2a67a8d072c4f69,
  0x536d6a785aa64799ebdc9f91d65aca9693d0a33794b6165458acb2123b1b23b2d4553228c66a8a7ac04b3c7453b1e3227ea7c069210658b2cf73cd8c4d4ff4c9,
  0x9731c04e6e4be02a12c4978cec75016594d4bd1d8188dcde934f02ea966253d9468866c66024663a01f954cad4
      ]) (by decide +kernel))
      (br 83
       (chk 7 3 2 2 4 12 (p512 [
  0xe48cff4bcf73347da471d5e81f0a6977a88b3fc7b3ec9751b1c48cce4e49cca521475ee3dcc10fa4499c871826f518379ef1d4bd2145451be4913fb0c5498e93,
  0x1571579c8ff8ea56bd1828391d18395244faf50fa46aa
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 19 (p512 [
  0x10f725c6fabafe9fade7b0695ac8b4e60a41532c94784bbd4cb0ae7b9194e66abd29a7fa6a48c973ed52c71423a9fe15cf754b0c2c5462c51e8d8a341a959f1d,
  0xfc975ad5712e7baae7b246ff4dc9ca4d8e2af8f3fc571a248c6b555319e97f4f45f5555a454895a8994854a26296cdc37a46f7519fd8632cc7105a6a7e9e9ef3,
  0x99d46c37f881b1ca32c4935283f91e63c1c639ecca9969729452a8c3e88f41d87232aa96c6c9199663c65eaad1ee0f644cdd4fa69378aa4617a7d192b54b9674,
  0x58c9ba46b0a427f638831166f15266a048a90395a7481a4c22b4550a06c71f291a2a252f9515153e9fc4987f244c952e8a8f619553ec7d1f67f22a908a13c821,
  0xccb13961997232066598f19a28c94044cb0d4a20e8712148e7e45b1ccb3dc4bc6d9a4e567334ab92121e72c33dc9751ad44dd232c92e21d2a1fd231f50240cfb,
  0xf958bd23244a46a32529d07f8391291b3596b12562b2aaa8491a5701103aca2a63c658630d212571515565cf43f98e566428cdac9ece51b0f731e428dd366258,
  0x8eb1ace67906c145a8c3fe027aac6959ee325522421bc8f94b248307f23d2f53e521f53301619075559ea529e9089492ef5489fe284ff9c8a107925c8b94bd4f,
  0x92a918e46e72245521234558667a74aacb49bc6c7abdc6390e19c6b31c8333e72c12aa41aa47a2a7372ce9ea9f2f12e9193960a5e54ca52119660c6f1e139339,
  0x30d2338c1446d19aa8979c8c780cbc20af55267295bdc22d86121619eb2d4f4bd46c5e8c7619ea8dd8d2231d4f32cbd18ef520663b0cff958d106a7ab1c9d32d,
  0x9d20c63c043e98646cc3488c730e727db3441e46
       ]) (by decide +kernel))
      )
     )
     (br 141
      (chk 8 4 2 1 4 15 (p512 [
  0xa7bc8c101659bd2e5388f91d9bbf59e19e808cf8755e5e48dee455ae1825ea5c5895ad719cb514e1eccebf7f87e8f580a2b2f3e416a973edae69bfc65ab50ea3,
  0x2d7f2f0a11ff2d6b8f54052d2853969866a3a6bb2c25d3767bed623fc7eb2ca75a84bb2c6696aa135c96beca75689713f3112e97a848e8959892f50b2cfb29d7,
  0x373dca732c3f596b11374b94e7baf59f1d0a14fe929694f2c4bd4759eaf91f19aa70ff53eab5714e33e5c9e9eb1d698454934393f016589f27b1d09353bec4bb,
  0x35e9f3d29a9f88093ebf324ad9090725d352a45ea7c5eab67ad30336624a9eebd679fef92d66babe7ea427b92b66ca4539ae7d8fb9e8324bd4b8aed329cd77f9,
  0x57c54d4168d97b7a3e
      ]) (by decide +kernel))
      (br 129
       (chk 8 3 2 1 5 18 (p512 [
  0xdd17874b5961975f54d4f6b8d71ee32d525ad34478f761a963a484b1474f75fa7c47858a96676494b6084ba3b5721d375f9214dd2b242d7242576194b24d8eff,
  0x7e61c850547e5e8711e4059a8e921202cd6387b91eaab1c31cf7919fd86439ec8ca3abd88f0deb497f2baf8c72fc63ad37b3ee5e9320e53d37918a5c8d077b84,
  0xae296f729e7b8be9ba744ea0229f231bd7b8ea94a7cfcfe3dc32e7aa7a5e35e0255d234fd3a63c749788f91c1c5194a48d3b1944b0c1be3290a0a32cbf1eaa79,
  0x6b85f63891e1cea4dcd71bc9fa0e2f8de752fdee29497c1cf7095d7c6f33b5d3a48cafa5e839ac339ae48d074bd05474d69d4782fda49d4f45a93d4e9ee63c8c,
  0x5891e35c94a133441c9745a5acb2f43386f
       ]) (by decide +kernel))
       (br 125
        (chk 7 4 2 2 4 14 (p512 [
  0xa6bb3ec1abe25c53b1cf61175f478bf9aecf1ee461ed6735d3e5251f31d1d9cc6429dae5f8b4a1c9f2fe9e1a6bd8ea3e14ed727caa85334ea6afc741fd3d9f2f,
  0x4667a15ae2b32950663150ff6388aac59e5a85fb3c4cbfd7a33cff3f65b1d14e5e8b12d4bf7f9ee930a76988f11ed729cbf7fabe4764629cd71fc7b4c59e9f23,
  0xa5bfc5e91a9e949a6a4a2c53d568872c4679ff490ff6095b2d2
        ]) (by decide +kernel))
        (br 145
         (chk 9 5 3 3 5 17 (p512 [
  0x3ab442a5ac983b0c1ee0a30d1e1a6a94f88ec54ae19a285312d49f809fc9d33e0e116408ff012245491f569ec4ea5a7ab3d2e4a44b93a5893f016b87f2a58ecb,
  0x24fe0af529233e0a8ea84829ef2d1ea968a763d46509ee42494699166394f013f63263ca4d6ca71ee9f14e4787ba9c8f27d7a31c8d27d43012ce3ea524793a5,
  0x4953f59d2f7a97a9cc154e28d2f14e96a4a97c7497a9aad15a49653392fe7b7b8f57e84c95aa357c9d0ad7b94f052725262a8eaf42258e7b93e6ba860241451a,
  0x5e85e8fa7b22d42ad1ea1b94a4292f23c3c91ea5c05ee334f72b66e9f1392a51d828bd414c727a979297cb5e2a455050ae7f33c97a3ad759d3a147491471d334,
  0xd422c54f012022a4b13db24538f67f8bd25cc729cb182a423f5318cce433c9729d62968f71f4a92647fa857a2c5931d18e4c94e3799a1edea2d8379fcff2c51d,
  0xc72c45498e58c14b0a9a7f8f74dcc7609791fa92c7d621e
         ]) (by decide +kernel))
         (br 127
          (chk 8 5 2 2 5 17 (p512 [
  0xd509392941f66e4bac4abaa49c849ce4fa54af42c5123067256c7b15d3e998f9152c49c952beaf4518fe2bbd43e91661a842b9929d26e8391547d7a58a4d5ad3,
  0xa864a951524c9f192a92c6422fca90a92959e25d3b571865fcb4b113d9caf63a2a44fc545ec751e4bc5892280c842a69ad260297c553918e273574b6429792f1,
  0xf60f282cdd1e17a5ae3b8731d4b49521979fc5095a2834b4bdae2f54e52d8e25b371fc8f25ed75ecc729e3a0d75099cc723b2d29e42a3192549620bd2c693018,
  0x24ca733cd7c150611680a5b21a58419265399c4f97b1c5295a5a97d4f5251d62a2b98e8284747d31cba96a4a90c145e94a176d66b15a529e4ce2965687c539bc,
  0x6b0de8f1eb1d0f55acce19d1f372025248f4e9212bc1c
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 18 (p512 [
  0x9a569f0659267aa247a942a5125b4cc4bd61c063af711d8aab623a9727482ac59e4bd3e4748a87d31d2529d9e182a73dd3f050b16789f4e51d97c6453c05a71f,
  0x8e679424f94920f012029cbd54f618679969cd7e630590853f16d31975f15fad8fe1fd5b4e66229b6b57e4ac32ba7acbcb3a62679572f53997cf44f65e62c8f6,
  0x65b1c73142489ea32e5e7f498809972f33c45b3296a2a7f1cd3f07145949f2b1a6a3e4b193f6b678ad19acb15ac3978659632f1493e6d64954d4058b97b0d311,
  0x4bd53b0ca5a9e7a986658c3494b59976348b3e5e23c892fda721c829052fe4a3e6335312295912cf09e3390aa291230eb665cbc3da5e49467c844196b2f22586,
  0x7b5ca48ca4ac332c66a5ab18c1d56428aa449b98e20a44b4e4a9091665cad9e5ac7ab248f202568ad7ab2c294ad4790ea789120d162fc838098e31cd344844bd,
  0xe54f0563b0c22d86474c30cb4bd5c30d5253a72c782b3c53a529097e4844eaf4de1750e2020715c94a1d1655d8e41482c94f92ce7cc644171ec7a99054d45955,
  0x7524ca733c746089898256c0446486a7454ce438f94766e415011975f1fad745853e431d096649151ed264
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_7 : ClosedState 218 (0x2000000000000000200000001800400000000000000000000000000, 0x20000000007ff000080020000000000000000000) :=
  (br 95
   (br 139
    (chk 8 4 2 2 5 14 (p512 [
  0x64bd6120e5e8b6555495869ad322a25e6e8ca8c51c6d5b2d08b42c4485e8642e5e50d478381da0eb5caca5a928b25645c9da63048314218e5a7aa2c45c2d4713,
  0x5a3a0da6b18d4a7b88dcad4b22d3e3dc4594b071a63fcbd862b6aaa4456e3669a7d4728e5290258d47a496351c5346e31e2533310c3a5ab685a373718669c654,
  0x528dc8b16aff2a6733783ca6eadd249ba64894f9572d6a9d24a6cc44cc75a71b106458f53794965d3726f6119e529495a93144d0c7a96b071ea3fcbd870b1229,
  0x4b15a518f7ada963dd051a47f12f509eb4ba4a2ca1867a4ea145a1f2b2aebda4e7b82fbdcfd0ed4b0832f942bdc1e563fcc3162349224fa84f745b4c7e9227b8,
  0x10508951a0af708e4fc9c112812ca5e7f10f939ea0ff5bd59437b8a30bd939ea9d3dcd7
    ]) (by decide +kernel))
    (br 151
     (chk 9 3 2 2 5 19 (p512 [
  0xaa8c3fd26a7b1ed312651a9a27af53ec9eb3513b28cf24d7a5acd344ca9bee92a7c394953d1329e4999a379795243799dfe538ff89a8eae064a160285a5d971b,
  0xca714ecd304a387c53a8c80b1cac9ea978c832b2d6514628d871513f7a983618c751c66c70b0fe9f93f5ac7fcd8ce2167aac69313e678f54a4cf42b461ea939,
  0x9a41cc18996b28a955759a44ccd528a720e8b40ca3618a73fc5a5ff9912f054fe425249499689d54619fec91fea4d1e5a334ff9a9494b67a584596c3474f62a6,
  0x24e4fa8df613e21c9f4b8d355d12cd65834ccfaca2c8a94a08924e02839a66b22eb641d5565c9d8632dea21c839eac31eaa30876997a53bee27191012b50ea7a,
  0xe6094e93a535525b1dadaf640d931324ea394757ec22955b306529e9fa968ff56c96a945a4ad498ae2653e9733ca78ebec93869901a4a5a56b342b51d698e6a5,
  0xf98707081ac4a14e8c35ab3e4a14744a6a0f30150eb294c9e2acb1457a8cb938cf196a399e818d331c1e4230e5e996a3b0cd38ad2ca4926818899489f60a3a20,
  0x9ea1a4ea092f2127f1d23aff81a2c4f856bd5265058651d41b184064e934b85ac1c3d503036789f31c40543534cf4998630d123453f278e8a2a4e2f235bd5264,
  0x8eaab2741c93d8d2d23a8ab4c92a922b5793377b0a124ed7258392d8a8ff5ae3a28690a9327115495014e9a61752d24c50a927aa4a6f56892a25495ac1d861
     ]) (by decide +kernel))
     (br 140
      (chk 9 4 3 2 4 15 (p512 [
  0xb948cb53ccf20680a8f297a93f0892fa9f0b56c8194a7aa16cf8e8cf4fc51d845ac1c8193f33e8e43d4f1d10fa39265394a43d4696ca5865a50f56d013ed3f35,
  0x2633d1285cb54b1d0fd3ed9e29c879ea9d4f4fb9890f3f5133ec7d40c6187d2ca1ea325d12146fb1fa819f72b1ed4a9f2c6438b52250695a9e51ca3c3c81a172,
  0x343d4742c61a16cf4484999efd3d50b0a3898e67a90f4ad863d6168531cab9ea3ee9e9bd866212658b3d6b2052e4ac409a2c33ed032070b2167db3c9599e7d9,
  0x25c4ba1cad25267a8c51bed4a28cbfa4c51dac63c1e26294cf0cfc3d1498cf53f1474597a818adb2d84b293a9499b0761c2c61a16106459270356c53bed0b679,
  0x52643d0151831b4d3f1ed4e1494e94e519bc2c889a497a93568891074925ad152b0c1e57a818ad28d1b96a9e4b4cb24d079e94f162cb13125d0e930cfa7a8dea,
  0x4fc69906a53d5132d665a8e33656cf1a2239320ea9d378fd256d333
      ]) (by decide +kernel))
      (br 133
       (chk 9 5 3 3 5 16 (p512 [
  0x3a8e6f142877d829ad65b05b7b90e8396a7f03ec71435adee7b14d839ee15a53984fb524f5a392d95a2d261323dd265e863dbe928ed1c2194763cf637d3d4713,
  0x345286d4dcdea3948a1a2c7524c83a94308fead4f4988894f55a5e94acd26ea3a8e5ac314e20e692b4f74582d916673f87ba2ca529c7f668a12f4875a8a73dc6,
  0xa4cfc4994281a96422b34328d4952c524994ea9ca496a51cdc4ec1e2a28b4932d0395881a2ca710f53cd49332415cc23fab483a944590e16c7f538894fd5a52b,
  0xa9e7b0c737ca44190a510f53463acf52a8c98a9ab58a52d67a97af74fe6ea194d2f44cd9d59a387f324895390120e6790ea10cf7ba8cad20e678fea7067a753d,
  0xe53cb57fa64de3d44725c5398eff498cd087bddea668c7bd4cd9b8f5334bf4f14990a3a3d4cd25a990d26099e393149a31c973cbfcf63d42fc049319524cff2f,
  0x519afb438c3acb214f481ad5fe2b49727aff06b66a1c7f90ea544a4c29f358e8374b967538ff3de6e1e4489ea1f4cf304d233cf2814a4a7853dea63c74cd11cb,
  0xf9fe8715a1b8219f48eac4b541907284b546c58a3641bd50ecb2948e92d45bec5849d7ba0e4b82d886a4bdc8b25ec632d012b456c6d0f1313085f9eb344c876a,
  0x25d7f26eff19a1
       ]) (by decide +kernel))
       (br 148
        (chk 8 4 2 2 4 18 (p512 [
  0x974b2ba8e9d11565a8e1ec3131294459f68951a563dcd328c8715a7b9468b1435569a98d2cabaff2b29224a7aa9645dad497ba9f470a33da5645a067bd7d8713,
  0xaa9e4c54d29a82dacabcac95c0e3a2f6adb4c911fca38a865c744dcce8eaff6b60c8ad1e4e20b7955467946658cf839bd3552d159293f4accb3dca9d1c45a561,
  0x619641c1cfba39311f6fd3d5053dcc5c0e3a20a81c7443a36a7b365651d152b71d93b3c82a0652464d955b32cce41a5655d4d50ebe2aa96b3d69a38afd55477,
  0x10729afb34c32e0e8aa1e7da1ca6a2aa4a6287c9c57e428d88754d
        ]) (by decide +kernel))
        (br 154
         (chk 7 3 2 2 5 11 (p512 [
  0x71b2423feb633e7e56d2b8a87ba4e5eb0c81a2acf2bea99034559e40d5b4553e4565a991a6b214259dea991f681a249eaa634c96d230c9f186b4a7ea3d7d931d,
  0x34d25292a19499e8a11170151e96524a69325ea7c5ea46b7152d3031574f95527d467da5
         ]) (by decide +kernel))
         (br 163
          (chk 8 3 2 1 4 13 (p512 [
  0x3609ee4c4a49eaff30d1d45861a0ad395890a2ad331c5097aa3a5c4ca496560ca5b06a350e2a49c9f33cbc95550ccfacad29889f254cf1a71ebd2627fcb63afb,
  0x5cc71feb6cb6562d6c31869f19e69c15ee5a48a99ecb1a72b93c7445849c9d1514db4c75970f0a77fad665a1e49d3731cf713165aaf6b8e969a5a8c3fd1d698a,
  0x8a96a8b0419134b2428b83b4c66898a0e9333e428a9492c44396253d5a5664f21455a7051a61a6cb5
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 17 (p512 [
  0x45fe2856a4f9967b8a73ddf6126fb32cff818fb52a6455d4328e067aa2a4846f294fb3dc9f4c9e440cfb7f89ed5cfb32ed23fcd1196951fd891ff6998a259f1d,
  0xffad901535314ad2743d963dd272953f81b0c56d4633493a1ec36588b1013dd867fd36069f1fec499254da254cff56cb51232c7a9a24ae7b031a31b13d4acfd3,
  0x29dfe29c9d428ffb0cc4509133e92d32d23151467da0640a5c1a29d528f632d2ec91fe879715287d30c4e92ec962559a68abd4c48a5a998a9e53e46c4ec0cfb0,
  0x20c8b5a8a7a64c92b69e9314fca54c87b2b592f714d26250a14809ef614c866da53d64cdc56d0f9894b67132648a5454df272be7fad6958f564a9d863fc659f6,
  0xb490c50fba493290dc47dd8d3e18f4f4de56207492752156d344ae9a98d7c45b24526269099227b632b62b4196bfc12e9969a064184ea65465387db24e628d03,
  0x9e2a81a26539492658e8b0a0d24bd2662afb1499e86727cada6849a249919e831b14b8a9575248da2663c943ee933d073a4c869a4851530682795191b0fb46e2,
  0x938a8953d642d324303a094967c24c5b21d3e3d55b4d15b49d063625cd331c5699224c795e98331d2744e934d127a4d05f644cc12821acb8a74c18aa074b24e1,
  0x8b1ed0e29ebf130d65a8691493264e9bd94f545abe535152be5262a899272ca4fd5ed67b2428aaa74b20224cf556abe8b69867c846384599e434d54e062d4730,
  0x5550f4c992851622c512284f51ea6f0cd48d7c988c3d5563acd26424ae2acf192132c343cc921f25a9b064559e40c9365cd132c66bf55f33d129f0f645841d3a,
  0x12112650a24628d6c91124555f4999224d5f456425919250d494fc509474d5042759251d7e428a88ad4d5f449bc24d1290a4e8792b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 101
    (br 133
     (chk 8 6 3 3 4 15 (p512 [
  0x35a833d237ad8d628f10724c97668c32347f518891ec51bd4c31211ed2b4652966be44e92f0714715569633dc4852e25e367bb356a41c13b3746e528cbd56287,
  0xfecd0e663ac64ba463a15c671f4b51c496a52a2be49b8cf1561a4c619ee7d93112661bd53dc7858505518aec33dd422f482a524a58a5e932f55486b21e2ba6ec,
  0x2b8e24e9460ae9956b349a8f62d4e2918ea5c4b91912f8da3297b18bda5f1623237d8c7d95a0b525d8cad2b8e29712939a1e7f6684bd8d8b2c658cad1c52e62c,
  0x5e85f1b4f9569124dd3119e2fa463d7a99a7f1ea66b1c5681ac89b19eeb5274ad2b82b8e2733d8c52641cc839486f15e4619a574be9aad28dea534a928c710b5,
  0x7a9bc671ee1d2329e41cdc
     ]) (by decide +kernel))
     (br 151
      (chk 8 3 2 1 4 16 (p512 [
  0x252c67c8d278a89f10e4fa860e13e43c9c6696ab1a4f07618c3a4f237ac6453dae55c25cbd669af4d2aa162d7b4cf6027c835d2e43c062a63491ac491af5eb1b,
  0x7ac77a845c8d2949d256688748d861e48b274458ad4b89154bd4488ca20d5a5eb3493b0d3f0711f246b1669ae21ccd5a87ca46d712e87568b528e92a7acd21e0,
  0x327aa491cd761c8c2473d618bc8ab63099ac8c327cb191a2c4c962348f2104792b6b29d8096348df3151214b98ea5a46678d32a4699532115a4993a43a5c589,
  0x17493d1c9eab29ccd63a8f92753ca3a4e4bc751f82b3c8fbe44154f638b38c3013152e0cda7ac6416ce9711e688f58290553643274f8b151c93a459e27dae2a5,
  0x135b0a0a49cd720a9306e6b9a29fa6c7450946568f7828fb4fa0653482a4d5b0de9f126a923a81ad64216382b34d78fa5c4952d489ea
      ]) (by decide +kernel))
      (br 145
       (chk 9 6 4 3 5 16 (p512 [
  0x5e3a465154164e8f58840d46c31f4f51032f8fe51c284f5255469d58ccf272c7075e8c30a381b5c6bcdc4eac682c9d075a85ac0d1511d5e96a912c64ebd52ecf,
  0x5448ae5497a4158756a7462a2a8297b2d20b373fb0c9ea9a92927829fa51e0e3ec839aec3107459af2762883254a90d749e068da2a82a8c8198b58deaa29373,
  0xc54fb5c3c881a6f5f53441af4914e9052862a41d8a0a31e4834dd3a671464e8cd2bad51e53433d7c4f51c9f1bc831468f6b882a8c913345a95a4c8ad2d64e8b1,
  0x3d54d59cfb095284fb5888f1a28392e6b4e89d3faf45e91e48b1459d9a7d9a2ad4fc9c43ec6968c711eb52844cab52e23d6346c4ca36455033d69aaf9e451ab4,
  0xe44b34c56388cb1c971463152e4658e4b17a374782b86e244cd9b8cd83ac47a99a25c66c1cbe1ba744bb153f632c2a484e2b91d3ec48a5cc75489125d4225d5a,
  0x73c9a22a4c90dea6ac2ad4b95b4dd4613e568f69715cc709f459a651ac45693e9d6689d26eb12b42c53e4b89f68a444b8977e93acd8ed3c668a92f4f21b84592,
  0x9925a8392e8f8974f8c73db342a60e2b83ede56
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 16 (p512 [
  0xd47b808cd8ca6226f278ad844f9122524b7a8a13d54610343dae899e8679268b3dd6a5e9298ca163a3348aa8d2d3dc7ea2b1d29292a3223cfd4555b8ead66ac3,
  0x297ba57311033dd4248b3c829fa94c544144b4f46b5496a89082a25525a8a1a7b053f51920a8caf4b5678d727b37464fdad8606d6a3a2d2d8ae34678f7536be2,
  0x838cf35d3a3dd2140c37915a39fc83a2acf45aa42428b56b34274a39aef7878ad90a8c8390756a2b2d9498743ca354c52ccda3866c1e5a4956bccca63224c8f1,
  0x3250f22a879fc68af43e8f750ad50a16a9b8d151e1f1541c3160e3f9472120a98a7af715a8acb48aa0e4f8fe574a2da5535a947257c89320e32696ad21487a4a,
  0x3458d13ee2a12efd8da463acf26e4dd0f57e4a9690712b678cf3faa45095240e96b5908a5c850f54e4e4056d2d64312b43c7fb5aa6519bc54e4e87d2e2a22a9f,
  0xa9153ed2b98c753f471150f76ba8d455897a2f53752cf7939218296a565f222d1b454f748492a328aac44ca0a22c81a0a9d58d62f51625a8a98e4b12d53a9698,
  0x5c638ad6ba0b1d8a8f92c420357949f3594863223a89465153e43d51f271fe1e15a878393120ea934c4492d22e0e9897acd4542b62af94d4668fa2b5122c4ad8,
  0x2b71f4549b8975e8d17a8fd6689758cd3938b16bc74939ea2d52b3ec7aac6939af4d8e9f225256a6a58b
       ]) (by decide +kernel))
      )
     )
    )
    (br 105
     (br 86
      (chk 9 3 2 2 5 18 (p512 [
  0xb4588f28ca722a7f94a83a84939fec792731d46839ed1fa585329f370f637c1ca78dc8c2f431a5d1f29e562469f18a97458828c550a2d2b23e9796851bfe3717,
  0x8ea193ca46393e5192e7b85ea2b3731e9abf901465059c87a8fe4e31cc3839051fe83919b0bd427cffc5a8429b0562992b08fa1634d57c83ca54241d1d4565b5,
  0x5251e5e9264949353cad8641cc73dd4b24e5e11e90b0c61aaa9308f61cb45192ea1668539ee92a3a8cb0c61a2a933ec23d864ba854a07bad9f6931222faf44b9,
  0xdfe97ab94f53a6f1b0a7126458965edad8656c8aa5cc752c63947509268b0671fc771b7f8ff08323d8e4ba8461a4e5f070285ea894545ad1e53c1c83942f70f5,
  0xafb30e5f1924e7f9053fc8b4784798eff508a124d4b9788cacebd08f7fa5e8ea4c2f5fe97a84fa03f5092630d32ff52c541d8a63d4bda7b16112528be9f0378e,
  0xa1f6ff4be3e971623ecb147c7da5b2f23f1d89a9431cf76194e31cbd0bd2cb0c619fe9318e61a84accbe3a12e7b0f6c312661d1c92cbe428fcfc4c92e4067e17,
  0x31496c14459f6969133feba3ddeb1d0c5238fa50c841ee0a1f72f5acff89830d4f052847bcb69a890f69584c9922f5622c53aff16282cbe3
      ]) (by decide +kernel))
      (br 73
       (chk 8 3 2 2 3 15 (p512 [
  0xc54a24552a118e9518e62a9d1618a67bfe37070594d495a9d86638a329480b34b117a58a5461a4ea7948b1a4ecd116c3236f5978a3d8cc32027da7c7dce63b19,
  0xac9593ea547d1d53c543e92b3d4c55083167affab91d9b8b153c6cb29864a94e8a912112c30cf449ee30e8e4b20a3b9588f51c8318667a2a44d6cf6112a92c42,
  0x743ec9531cb1163017fa0a2feafa7e571f03eb14a782a2445986969212c505958b12a57b9e8b12a47fcb452c7d121869f1d4b0ad647e432b127589868950854c,
  0x959fec5186668c7315eaa72c45e8fa66992588b15284ebd49f13258c054224e4bcac8b1870153c
       ]) (by decide +kernel))
       (br 61
        (chk 8 3 2 2 4 15 (p512 [
  0x28bd7a97c215627a8875ea0ca54a8c53dc7f91944d1d6699eb10ba8eaa4a5962899232faf4209127f9ea8350893c8ccf0eaa13144890e3d48750aa450a951e9f,
  0x1915242ff12233a7225a4e8fc8d2ea11ea899622a4b11625490e857f8a97c8f95e94a3e66a0fa973dd272964610ab13d421d4f5e94c58848d6d133ed7a224a34,
  0x9e2d87d8f86b264fb44d4720d7a3fc6f22d623d4b152862b1c8cc7c63a145b28e63bd552950cf21c67ac460aa5fe3fccd91883d6c830ba870f2279228f122a56,
  0x48986184fb4491b4547a98244b1c7da1cfa15244bfd1341a8c449136098e58a2c7aa3c215fe1629121d464e9529714663861b249148d477aa3ea507d359062f9,
  0x52c1d5fe
        ]) (by decide +kernel))
        (br 80
         (chk 9 5 3 3 4 16 (p512 [
  0x31d1fe43a2e1d42743b9aa3ebd294a94b90719e52a1d2345d4e25c5390ecd2951322f2b12e53c75621fc60a9ccd10166a26b112e9baf443887589525e96d3f1b,
  0x53d254b1794883d2cf70fb8ca2e8aca4618f753be66b2b0a711ea5619621eef5464b14585394ac322a4c4978c9329f33e5609f47a5e51af5f6116ff3dc48bed5,
  0x862042d91622d1f474f8c133c0fdaba9d2d2c62651d27a599c29e264b962a5c1c18b133394b839ee58a962e10f0745414e458e68e1faa9d24f552b0c6790e2e8,
  0x4650720e4494633c3f574fa41d3b4958a2c29b4b47d135194744cbd479130b62963244a728f226a37ca5217a62a1ccf08789ce51f3fe5efb04eb045910e90a9d,
  0xa4bd214bbfeb66b089464f580906092cf1127c8f29f112328f2910fe3c8c533d06c15284fc4d172030710e3f53e8bb054e15c893d4871fe61a0c6798a91548ff,
  0x619fe8b8a53e522182219d49116b6190797a1c596c27aa0effa38c331ca721d2918643a524308f51a26021293fe268fb04899c85ea530718f0122680ce4b094
         ]) (by decide +kernel))
         (br 71
          (chk 7 3 2 1 4 15 (p512 [
  0x3359f6bd0896091d26a8b03b22d8261a142dc7d4e5e92a4bcc17da7c4555762a324a845b3c9d2267fb165a28c4153e7fa2cc74adea3ec7fc8c5f8f86b16d7aa9,
  0x9a46aaa3244c9529d1630e56a5040b3c8d075414d6c344c2d9f687538832251d2454a851064a883519074552b61cb42d98348c7d94aff60c7c0f79392f230cec,
  0x4aa2c30d079190e0768ca3ac3958b620516a71258
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 18 (p512 [
  0xc495a0d5240af58b2d06f4b94e19a97474a72c231a8c7fcbdf622e91a8d2f31c97bee961fb5349c8b93156d3e2becf45ca533d5e562aaa495b2b6c5abbfe371f,
  0x7d7a1eaaa8d22268ea34a452a267a8ff116f54f8fb6386f4baa41ac8945a563d4358b68733d52c30ff52497a8e918f594de45193e63d0552850a64f88725c4f9,
  0x6798a8b90635a0e97958c518d4d58a4aa7c89858b04c92a52a51889a9ca9202a362a1498a02a7a2625d2abd8dd5c678f513aa92958233cf719a4f5191c53a7ba,
  0x9198ba8c19d2f5397a44831c75ff5b359531132951d354748ea0ecf07d0cf3953d864759e8511353a3a29c8bb150a2557a30531294419eaa70ea92a6ac51fa7c,
  0xa7ca7e564043ebd53144e364a46946449c63c8cde8b95b46cfe67a8c2d9f63fccdb291b7a85b28d2b2fa7c28df69589745d3e834aaf43dc8545d070a73fe268c,
  0x1d3a4ae7a8db1459d0e7fa549493a8d8c74a90753a2552f50c3245461229730eb644df60b69f388ad8b6455f6a32269f3e83fe2afb3d5174184b906872c4b58e,
  0x4241d21618c39493e5ae3b2b10e4fc6d4e19f2321d1341482a2680a8c9f13e26a9491a6a4e65f1b4a883a266b4ac2760e4951989b0436946c7226a6a0e4c5294,
  0x1744e36c52c621d1b4e891253134ad1b528c11823260a2663283b0c4be2691a0a4151920a9f44c82a1d828b146246a36190e30cc141d19978aaa329cb3d174b2,
  0xc331c489827d2ce305f6839fa63c643e9f6608c38ccf421c9f28ec166c048a98229c53a8c94cbe264a4fd48865455863fd29549
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 125
      (chk 9 5 3 3 4 15 (p512 [
  0xa9fea5087315164f519254c58da9d2614e58c642f4d751e320bdaac667acd2174512a3dc734648bc59626bc74429428185e88d0b40d06206a535d1b4fd3e5ecf,
  0x4312a8ca3d623fd9f14c675ea5c3f9ee1161f3dd1e7ca7c7f86bc646b9feb1478ce43a9c284f731cc53052e25d4e4f9ed0619a7fa849f087669eeb5314d70f75,
  0x14c892b489a3d0ea385b1c4b5fe2854e4f8c52852d13e792c62a29539244cd8586b99a631532d8ca3a1631d3360619c39ac643a3c94a1628429a1cf75a98a47d,
  0x69b4f183273d8b114ec1c4d23474538a63da0c969494756218d1fa591f35e26a37f8cd3fc08e9a9492950d2456cb45895a96a1c116a1316c25696f3fcf6464d1,
  0x45193e49ac633492524f96148d4b1529f5692f1f24c4a5a69329f6099b2d1ee3dc63d03a3a7e83478a620696c75193348c9ee8b5185ea6266c051960c5899a45,
  0x5518a32753e87a2a8ca4c47462a4c8751c0c2c54653983284a36096a3fc1f53e43a8c28dfe9193ea18da0629c53583b7a7eff13d92cbc68ca62627c21f06b8ad,
  0x22b6146446d157fa8c4591397a369f1ee13ac
      ]) (by decide +kernel))
      (br 133
       (br 73
        (chk 8 4 2 1 5 13 (p512 [
  0x38ce8353955534cd20e52d64aaa025ecc4aca62a3142569454494b1d23a98a7b152ca1bc85586ce9ec666e1b45f4acc52d64199c438f22d4968f22a7aa8e1ec3,
  0xcc3c28d525a94e4b49fa5a3bcdc4c5a88f7a99a1d92d22cd73714616c3786f41ab48f3f83f0e252e1c756381d91e22d46309bc834389f9ee4386bc39bc979528,
  0x2a4b522c2647590bfc51a1c3ca5a3590e518b545e6c298571c67e3fd1625e4b3fc389d4a350871294f56283b146c543a5c39a562072b4550e8
        ]) (by decide +kernel))
        (br 129
         (chk 7 3 2 1 4 16 (p512 [
  0x74ad9e8b14f9ca5611ea7a5ec3252a36088b4b91228cf633c54946c36892a112c35689495aa3528c77fa1ca79fe31e52e1cc123af71577a91d52a5caaa1d4683,
  0xa5a5e4156aa1252a514a2d496ad10f6399e4b420b048912960b1c7f25cd625c359fec7a187b9bd0f06c31e524c9ac3fd8e7bd0d4aa30ae9592b9b8fe4e4f
         ]) (by decide +kernel))
         (br 81
          (chk 9 4 2 2 5 17 (p512 [
  0x32f4d122450d9b4dd1d8a9f291b0d5a30d832d0c3549128e9066084cb0cc72a48922e4399e8d20c33e2e2a50e30e52c519e95252b10f244a46ad7a8c730d0aa5,
  0xad1626387025ce582438de51d174b89b1c7a986206aa418a13448919e68b0c8f8e862a86c33fe8e30c61b459719e6892a63c644751348a7a4bb2e63e3d7a3d45,
  0x7e4848ab04679825e8438de3cbd4cd2594c4608123489619fec1252909fe8e9e430e6ea4bdcd633cf963c8ed8c94b0490bde861fe43bd4cda2a87a428ed0c619,
  0x14e6b0be1fcd6242948f686f711e439e4478d68b42860d2c509ea6f0de6708e3d4de7f29637a1c55d6f21d171825e90a45d1e968f89b0c25843bd48e8f26092c,
  0xaa722ca58c7c8c6f53a2e9ba3cd62aa873dc2fa6e7bd25571ac3598216deea710e8b89e37a1e8ea3c688f73295a0b6a71e71ebd31e549126095af5a188e8eaa7,
  0x322dfe910d21e9fe6694e369523d51b50d574d4b4a467fe3d7a4f4cd5a8a745c743dcbe47898d94f523339879150dcf71bcc59b86094f08c48d1a2d8f57a305e,
  0x17a53a848b17b192631714e45b34b53fc97a6e106bd9492f8c8439629d22c2352a449d59a1432146dff392624e652918832c48b6683d2374
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 15 (p512 [
  0xeab4de29cb508b1185b20d9ea10fe1e8c78ca02bd2028ba323099ef5408f7076358f53dd8a68906a9106469432f67aad9690f3dc830b67b8fea710630ad66a87,
  0x4c30942284895fd8ead12b33cad4658ebd47cb43dc456caa4d1c3888eb550949234bd4f55a52c878be9bd95521c46d0231c5424adeaa90e22395230ad43d51a9,
  0x608f9192329f2c135a9cb513aad478cf2645d2a4c109d336da7fab5167f182688a154848a3aa1142ad3058e50c5498256b44fe4ac83628c53047f31d4b1163fc,
  0xa5d13c6b50ad5161bc56bd4bd45c2f55a609e61e8f0652345b688fa234a7cc53da49554c45496c3dece6691a3353a6b7a8ad20c9fa34359ee2626b7aa757a113,
  0x92345c7aab446912c902e1f86fc9a47392e2a2c75ee18af545c41bdcb2d0e1ea70c19ba465665e898538bd2943e399ad43a58c528462c4c63929515197aab413,
  0x2aa9b9ee8327e409522f94a4acc54e50b49182f51352250533c4054a56d25420a12b446c7a95eac7039cfcc11ac89e6d233786ba5
          ]) (by decide +kernel))
         )
        )
       )
       (br 129
        (chk 9 4 2 2 5 17 (p512 [
  0xfa972b14b6b9ee8367883464d71fe9496a50d5f8e91d8ccad2e4ac83a469d3dc3596b7b926a114b97a46c514a7f92e60b5ca5a5623c831074b5ad426bb3d3e8b,
  0x1348d8a8f29acd8a3a6f4d1ed23226f7a5a7e7f09d4152f6095a1f45d3da1c21d0f304a94bed70761850d39256428c9bc4a5aea39874b1fe8e8c30be479af47a,
  0x1ed4a9d2325292151e4657c92ac32148e9b2d51d2c498529835f3fc534c13fc949fe5f4fed6a599c1be265188e338b52b8a32b54d4bd2319952a471d80882a5f,
  0x9236b98630e26415fe27c6f30cd6252cf3fd2327cf6c10d1923a4a5e3d63d9e4486189ccf47c6bc8d822323054791912c3358ff30d1321d373d84a5239299ac3,
  0x5ab239a3d4a0e29d4fd5a274cf4fc3da1d532961cac899feb5882a9a6b11d0e13b1343c21e26919ec5295a294b51ee47194792121c8f97862a8f23246679ec33,
  0x913f3dd1e83ad47f84b54a959e14a27a66a7f1d24e9fa6f054793e9d2423d93f8290535d52c52421ec3da4ebe4fb3c5a63b3516b4ea1c39a721cc893346389e3,
  0x20e9d3dcc115a2ea1c23cde6b0c17f986c727c8f9fe2f4c141a322a52661b3c9488f1278ea0a899fec7a6a7e8392d4fd393dc9f1fe31ebe4b8ff4a51d68932a
        ]) (by decide +kernel))
        (br 81
         (br 141
          (chk 7 5 2 2 4 12 (p512 [
  0x7371fe7b856bfc5894f16dfe9f7a8ff5085495aff96c8c96a3e14c8723aa735f0e12a62c858308b6ba3ad18d7a1cf5fe3fdf22f5233e66e292d13e4ff8b9eecf,
  0x4294a16cf510a2dcbd534fa5207d9e96c1f58a5a9832f4a50e973070f1ea96ad
          ]) (by decide +kernel))
          (chk 9 5 3 2 6 19 (p512 [
  0xf4ada594b1824d475fa7bcb5ae28e14ec318dff4b24c8314701ed60df4b7fa5e41a2d8e21e892b424c81556be0894ebe68e2bef761e3a3d4c17fa9c82a1cf713,
  0x59653d4414f5b5abe8b8783dcb687a928b0f961843b0d17608204d2c3334b53fc3fe9641d2516a1292418c5c38c3294b14e915274b13c95b7ba1452e2e97c7c4,
  0x1711c6f59c8ea9c8faf88723d7b2b645cf796ad75f459594a494c5ca6bfc1125b2153e29d5a27cad7fdc45390e3f62e1ac8b7fce410a9d7c9fe29c472d91747a,
  0xdfe918d15ec045092d91a4ead8a8f50be7f2b6a1344ad96b495017ba9e3a31c7ca3b5b2b663c8e3214e7a8f52b4569eaa71fed6231653d47aabaadb5d0e1e7b1,
  0x71d938f52b5ee4dc4794e49f363fdae225eb4b8b844a4cf547457c0729d0e379174b87d0c808f949c7f3fd5a6887ea02a731c912b6ad16e463448929e449d424,
  0x731c1af0126aa0db5ea4068b171427ca0a29cb64586bc8d174dd8327ad8ad9f3174144553d3d52162d4f414d6ff96d2c35e968ea0a2b6304852f69658e6f152b,
  0x6a2c7a94e4588b7f90151c8522c22602a112fa7a6e48672aa93f0519961c7cd9e929bc5c93a2e285f2284f529602404853d4a5448c14054f193596f35d014656,
  0x7b9057f9593de1ea108f6b98a50a1e85b28ff272f72148731c569531d4649ba9a5352f414fdadc5c8ec3dea35cc723cc5284919ef8b1ee584ad8b8f98aa335b9,
  0x5bec27eabe5866f1711d93a2e22e8f346027cc648aa32b5ab6455191ff6b56c358c733eb723508a10d650aa46ba950a45519232893150f2b615a6f205193f646,
  0x50a0a53c74689016b8d79b942b3905539fb23080af5491ae4f96e4618a6f27e6f272026b921
          ]) (by decide +kernel))
         )
         (br 150
          (chk 8 5 2 2 5 15 (p512 [
  0x53fd230c24694af53e491a267c96c91a268c9ec2da0a3e4fe63c5696314f535cbfa7a52cce9d334c795ab41fd3e4993731cf73d84190e479fca3bde9645656bd,
  0x19455aea3aab2fa58232932262a4ea847120c82b14d708ac14ff49b1e56a912611a435848388c8aa0e23d15afc4c83142c7089bdebe41cc74751591a2f5b4590,
  0x1544c4f9269bb447b12f45c83c8c6bbdd1663a841bcfe509261ee8bd7d2f20f234588b3db16b63dc89c9468942a999f4d087239067b0ff89a0b430c50fcb7571,
  0x276324a48323c345069d7a8cf10a6ba7440a527bb35128b0fe479427b1214e99a3fd8f2b1ee1a4c92251623cf695b1444883a7c4b33d423dd070f73d33d8a6b9,
  0x44c7f27cf718e4fd2c3391e3dd1524e0e44cc113a89a0c8f6895b3e4fd
          ]) (by decide +kernel))
          (br 61
           (chk 8 5 2 2 5 15 (p512 [
  0x356cbd19a7aa9ca515a3fdea49c4cfe8f16522d2b52542568ad22aa1ac8ad2847b8bd5b71aaf98f591ea4196e0a10ca92b483ca485648f729695a9cc93e66a87,
  0x98cd04a4499a8524644d5b55e96f55386523a850ce64a3af5359fc56922608f227f0f21e2b4a74e9830512731cbd569e4e619aa4a74a519a6394af5305161eb4,
  0x5f1ea325399193189d6c89a1e44d23afb1f4b13d1ea8a31cbd55eb71d7ba9c314a15487f982c7538829262faca6f16d16cf2b618aad2248e046ad8ff15cbead4,
  0x3dc44aa48b2b49598ead93a9387331d823053f8985af2ec11cd3f49c4291239ab6c7668d64952149c1421f89a87
           ]) (by decide +kernel))
           (br 149
            (chk 8 4 2 2 5 15 (p512 [
  0xe31d522a6a7259165a5194c5058bc3c9ea0a1e414e9d0f9ae9610ebfabe8b99c39a2e9abd61e10725b3c6b23a3a927012264793253c739fac6a720a80ab58ebd,
  0x26608f2a52864f88124d0ea97aa2c9f99a89921226f58e90744c665ea83a2c83b053f9489f8a6b3d0154e9224d52609eaa128aad0e6a798235a9e0ac730a19d4,
  0xe828bfc1d174d5060ff93a3d4fa58890d737906a919e44da26ba94c54296b19d072429e9ff9b4993d414470794154234a3c90a8e8bc1e6e13aa5a7e6d1244ca,
  0x24c4b27b870a712eae0f28f0a74ead2cbd5d434b2427f98f0ff
            ]) (by decide +kernel))
            (br 165
             (chk 9 5 2 2 5 15 (p512 [
  0xbd6b7b882e4e1ea72d8c999c94a3d2f465163fd5b13a7bc8ca51234e96d5a45d1331cf70b28d6674bd823696c3252f45d82871828b0d741a9435d1643a2552f5,
  0x318aa262631548cf744d3ad1113afa5e91d3c194fe7b91591cf422b013e4c793c64d6bd1ee45d13232c72529c9928ba26f75392945d1952897912304894e9174,
  0x1744c1d4cd304fe63867aa516ff13a5abe47cbdc35aaa325555496b0507ea953a53c66928515b33a2604ec11b686344ad4665e18a5399c29cad1f8ce7f419311,
  0x2714e27d825681f90d2345c3c979458ba4a50c5b87835a8f2945e26f708b3dcce4790f45686455219b89d5b63229482a9e9e8ca8ca9c2a5064d5475396eae1a3,
  0x8cf26e898291748ccf7c9fa48d354bdfe51cafa8f131aea3a6effb2a2c7ca5e7e9437fa2618afd41482bfeca50c55e02a38c54f9ac7c96ce64048099e8b29d8f,
  0x1053fc8b
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 16 (p512 [
  0x5c6489af63feb74915a4dd7b0cef78ea328996b87bd48a913bd913af9eaadcbc4f95a2b4f9cd89095b294f44f50e67c166e2d49f31cf58789fcdc47adc1d268b,
  0x839ae891a2c527af713e64c1692284c54a4f77aaa4679071a29d1fe7c99a89a492144dea226879526b93af57ba950a49d1343c9bd0d7b13750d598aa275b135b,
  0x9b9128799e465136088d0d244b1447b5d3aa52b235ca121d1a828899e89f21cd70d644a85ee4c5174852962aa5ea19a7b8cf22692a126294a4253e0a8c89f20c,
  0x99e608ac9bd2354ca4a6a0a0ce97c4d2343d5252b14b5a5e918f9a297182a6a11394dae1ef7b2963112c70c23fb0663bdcc506f4488f4be465ad5b83a74b5947,
  0xb5b918b5224652b52f0cf83a5f7b56c67b1e0a26433e0f2121c33e424494789bfc2b72167a2b2319e5693a7f8a97ecbc33e0e5686944856a7515c698f051234e,
  0x34793749b1c1832f9196733491a6e68af53e2f537479fc838cf7f88733e5e41d834be5233c9888cc3c4c5b26ef724289a5effb58ffad867a53074549aa2e8ca2,
  0xfa3cd718245ca75e8b69f13a2758a378b63157a6b883d155720e80d25395092335c33a0ea116cbd9b883c8c98c4c2a5ea50c749199b1753bdc9333660ac64dd6,
  0xb51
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
private theorem c0_sub_8 : ClosedState 218 (0x2000000000000000100002001800400000000000000000000000000, 0x22000000007ff000000000000000000000000000) :=
  (br 141
   (br 73
    (chk 7 3 2 1 4 12 (p512 [
  0xfd9549a6ad497a1e43a7e4d8c51ed073e48926d7747d6ea717e5b8b717d6326da2539532951d5aaac4f50ebb8872f48ed356a21c9712e33de4a94c8ff25d4eb3,
  0x1292dc41eaaa1a3a4dd39a689ba8d7ad109713a7aa5aa5097b19fea35f9529922a152813e57a20365142cb4c85
    ]) (by decide +kernel))
    (chk 9 3 2 2 5 20 (p512 [
  0xa8f953a2ecd27a44bfe722dc7b2f49916d8ba7a4c96b014d894a2c990cd11a3ea745cff64855a52b745c35946a716ecb4dc4c8228aa52bd2f6909538bcb63ab3,
  0x8499aa917564a7264bd90e909fe3f32e9a3d55d2d4ff9e8a7e5d1717552f475526aaccfc8b87a5a8f953b344e94e6288b33a961e22c990cea729e971165e94d5,
  0x2859e913254a254b514e5ba2e2434d4569f6319e29eb732ec7234d8951eca108e9126ca702fd3d46bf2863dc949a2f5a7b2c8bcb42fd6e9aaf63aab1324feba2,
  0xeee68b2654a9ebd3248fad5321329ba8cb714248a02b543b2c36901518a329e8f9cc5fad851b4529a1883b44996583dc7d17d474f5f9432fccb43922202bf085,
  0x74aa456e2ba53932f5534a7a6f1d0ea3e9fe4b93a7b91d44a457e9b25ea99469b89b06f51cdd072dda22f49b9374d96ed114628ec755a783452943dee4ba8c4d,
  0x745c2f5025a9a2345427524248d4e10244a8d211cd165ac049ca5245cbdb4a425ac745aa2ea9a52c91a23452991aa63d48925c7a9129d28497b44bd518cd3fc9,
  0x52529fe8eadd5229ec59fef54c8a7b3cb716ef52c68a9431d3fd7a9114e29c896694a25252d0d6e8712ea590e9b8a5a8d69398a75a59f9191f5a58226e3f2f48,
  0xf67fa5a0a7549434d1a3291538b8d145cb56e344a12fc67d8d155e96b1d0b75391d22c9690a3eafca4a9c68c7d9e4f4c1d550f476521555756ef5314cf4b62e2,
  0x2fd0c1ec97aaa522f85f878fabf16e3d60287901132bd4b57e5ec992254e1eb0143d42cd14d5b862d360267a945e93219e9a9e94b48d439cbfc528be5754362c,
  0x8b5392c16da94a4bd53a2e7322e5f252
    ]) (by decide +kernel))
   )
   (br 165
    (chk 9 4 3 2 4 17 (p512 [
  0x9a48bda8ea2b0c9ca6dea94bdc8ca8a8f85eb0cb747c8b7a83dcc761a9f234868627af52b65f57791ad6bd9c92916757586b181467522582ccde632f54869b0f,
  0x388cd647dd3507aa8619d4c741e8e51d53534304c52856e5e8c755b44a39595362653632c39c9131125654750d8650ebac764cb4bba262ad4763a8a8a9432473,
  0x4d8c90153d6724646aea2c18b052528f91f48d8ebd5148fdb47ad760210589a3f6b27e47d2951cbeaa4fcacd0c91c1ec63e448d1f97aa77d5b673492a6aca868,
  0xc993153a912d62f644dacb56793a55c0418ecf2dd75c2a423fd194e95960ce420b6b3ee8e3049d8094756672b38fa8c5198e53a9e4beaa3359251d3918eaaa8f,
  0x847c05670cec751c82c4cb1c5497ca71e2dcad9ff3940480d9c406eb2912f2b68927673197a8b5314b72ac63a7a55d1c9e882add122958a2cf6351cbdba87dad,
  0xcbea5248d1382c7ca9a3294bd4809223351346515c793f465eac32c25860a28e673255d47deab309b53986465ea574b58faacba8991a29ec653a1d5828092394,
  0x1015551324689e3
    ]) (by decide +kernel))
    (br 150
     (chk 8 4 3 2 5 16 (p512 [
  0x30c368d1c89ce448515a3bdd474303ad1e9a6444156e5e9574754e724e65648d7f838d161d5d123215952b41e86304c718eb0a868ad74a9a72a1a8efb9fa2f63,
  0x13370b79ca57537bd34475167d91548dee224c4dfcc4cfc45b56c3d1c3fe267bce4a3a7f2b0d130d56116d157532c9638cb0a5a3a56f74fe4230e8a5dd532cf2,
  0xc75e8c319a2ac9a62b1d1759ce4b3923464b3a383a9131d9b977a9833d465ba33375fd55082c76f74754ede4ac68a567a8b74ae47470c32968ec516fadce430d,
  0x4666e4ac7ba4747246274c7acd2463d55a28bc1cba9162df234fd9e829538b9172f64bcfc619a2648fe4fd5324532c714647d1963d1d562ac51956c760846586,
  0x19bbdab6a9aba3ee573f4dc7bc75451a29592ea984d3148ecdd2b5158f5515965491bd8bca8b477b9554ad8e
     ]) (by decide +kernel))
     (br 135
      (chk 9 5 3 3 5 15 (p512 [
  0x59f2334f54653259d53631ea548a3336c659672c15e8a125250912c316357532575522a51222d42f528691a439d8e8cd0a98ca6e94a8693332ba959aebd54b4d,
  0xea8928665a565959a4adea9949851a2e4cd8d5d2353d1557a99695b0d5258c6092146d95811f4108fa60aaaf509d596aac098259652cd5087aa6466b3a9d22e9,
  0x50eb2ada3c619f6a7965a195d53eb73f23e7aa328bd5567390fb4e94628d3216e4f4ad862042ad0ac133432d462fd569912e66a2e8caaab37a866d94f518a669,
  0x638ab1cd4f19cf716a559eea36592b0ab2dd3a7bb2c0da409f5197aa9c5594e32d46c50cd7a996828f58ea845dc85595194e9659f94f60af58656c51eca9b93d,
  0xe52a7ef51f2bd32d664f4bf294565eac797b2b1ea618a95757a1cd571d20a55c85274311fada6e63d65a188f3457d9187b98233646a30f52f4e7430d17aa3e87,
  0xd49554a6596565055147d29448d355aede90d74bc9214cb344e9597aa7f1d508853353f31c5090a63aa448d863453f428c363a64b2abaa7cd57a4fca50458fd1,
  0x1d3c51d525297e45d1d12a62adcacafcc75191751c3990e8badcc71172169eb2afd56575450fa2dd376199b051061dd3a47aac4e906618c34056a2fcab1bd463,
  0x4657a5d50565db6c6add1c197694e91f1eac3a3ac755306b18fb6586568e9fd94cb4ad864a54a4fd474ad177ad146585b94e43d8d7b23a8b619ab17f1732d475,
  0x30c49986cd4551d3d4499a30dd86c1d755b0c366ada3345e997695d4232cdb4de482a3e344f9
      ]) (by decide +kernel))
      (br 156
       (chk 8 4 3 2 4 16 (p512 [
  0xe13d2492f6547e7e3dc8f18f1f8eaacb09ea8ca3a28e91a6e8b0f53ea268291ac1b7861c84f532663c7c4b98e8fc747a8b5c7cc38ea84c9af4899eb499fa2eb3,
  0x3946b518e8c8b730d194fdea28ab6b1e3e4bcf54fe92c129e53aa649823ec723126c3cfc2d9495150591b049f99b3763af4899ea8f95b187474aca3aa71753de,
  0x1911e9f9eea1618a6bdc8ea46c37aa3e21c7bb0cf51471f6288b1873f2dc919f64bbde92a713d25eca8f93725c44a84264cf33c7cb19476656345a7f492c6cb6,
  0x9b32ec39f68fd8c6299a525368b242344c3475ea658f532d3a1ea9d3269221d0545d42f7116332c3829a23459f3f14d7b8d1485
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 17 (p512 [
  0xb13661c75ee56519b291d11d9f98295b1d7a1137ba7f6d2d25a6ba28f3f5ecae921d4525a29165c6056597a928ba6c50a9447c74aeb12646924ad1d5ecfec715,
  0x987d4745596a4d1224ad36a3b44b1a027b943595a223af74cb1d962b76b0b0cfd2e55abac728e3e28e8b15da6d8c345653169a6497da2bdc61acb3fa4c843452,
  0x8096b8fa32972268cd1c5a5162fd8e10e3e5e8f5a1c75673f2aa80945aea9a669056544bd7ec71614ca0aa6a5ef713f53a0eab13fb19fe7ba5c19ac7a3a02a34,
  0x87330deb438e9494052b192a497b432867b93d2930545c4c4bc64416fe4b96e89c7d1d558a73ec0d23ca28f551686c944d1915d526528faaa524f547e02c70fb,
  0x73eec62dd2618e49d8cb7b0a5e3e53cfb28b2b51c4beaaa3a2e325541524d90f0f0520aa3afe2daaeafcfba4a2d193de2616e930b74dac661b1c499868b26e61,
  0xdcab7aa3ca56062e51e2629b5d5a4f594bdc83a865748d508937a95d53cfb5e863b0c9b08ecd15253a8a2dd9af56493d1875b5154f95857603376469216cfb0b,
  0x4bd6751c809eac7e1c56e569baa65356ba3b048f88baa8bd20b234668f6f11e7c94a294c948d613ee3e8cd8c7a847bd549b18f5a382
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_9 : ClosedState 218 (0x2000000000000000100000001800400000000000000000000000000, 0x22000020007ff000000000000000000000000000) :=
  (br 137
   (br 94
    (chk 8 4 2 2 5 15 (p512 [
  0x228ed331c699f4ff2444192296b0e56c511d7f88abfcab314f9146afca57e2a6ff4750f598873149b07f53a4ebf9783353d94c3cff0eb3919a9f15294c756f1b,
  0xe8b71fc51e1e674d15196e9d142d30ba7d8a8ab1a2619fc1de4e4396ea349ca44e88327c20d3b0f508834094b186519a52231cd310f534ff61cf55227ed12467,
  0xb2c64d14f5fea0a5e30d592a61e28ca1564a98e90f21e8eb1c97b04d33e88cb1c50b4e571516e43d2b0cc9b9192b48d4720a4a9a22ddf6a4d2c34495bab03274,
  0xf6852a4b32fcbe9fc879063a90543d82a30d16199a414ab60a7f2707b3f93a4d87c94268d5d0f5b8ab24d2d638fb2a49969c7c688
    ]) (by decide +kernel))
    (br 77
     (chk 8 3 2 2 5 14 (p512 [
  0xea375795a3b29186599052ac59cfd21638ab98e9fa25295b85bc7d4e2da3465aabc14aba0f2920b2f95c542acc12dc8fc752b9195b17f2b8b85bc7d1b4febef7,
  0xfcd34bc49a72b78d8b30ab64966d34fd3a24448a747f1578b8b329d333918e9ca7b1d51c7c2fc834e862b2848c6cc752caa955a5c1449c1d9234d4b46c429264,
  0x24c968872ae722ae3a19cc94753f5398756d6b49867294ab66c8b9573909ca258255a9da63
     ]) (by decide +kernel))
     (br 141
      (chk 8 3 2 2 5 12 (p512 [
  0x51228f9ae66b26521ee7fa8c245eeab1155f9a32d8eadc94b363e4a924e43b05a628d4914e27d4645a157e4f48ea8d2627a8fa4c43a9a4a4deaf97e8ea8d6f2f,
  0xf8a9bdcc92ce5b1d19249d8f21d7e5990f32434eae51d35151ef1dafca48a8ce8f88757cbf5188798b4d49462d54a6ce5f2051d769652e9a9ec3c59925519175,
  0x15f7b91f54d6669aac5997e4f5154c8a3af8bf1ae64acc265ae5fa8c21d92d3a089ea56c5a6bfc59864bdd3d558bf7
      ]) (by decide +kernel))
      (br 73
       (chk 8 3 2 1 4 14 (p512 [
  0xba9c969ee8eafc7b8f7a1adc7bc7c94b3494a0a2d74750eae8fc3caf97ead8bf35e4ec53d9053e449c62e46522449982a744a716f74b455dee458f796c7556a3,
  0xf3494b516ab2be5ed5f1870f4589d4552d23af743df63dc9d5a94750cc755ca1af6f75b9154b4f74750f129a4905aa8b5d1cff639ee8ea1e8b5f82a652771fc7,
  0x2927eb335cb74b5f64153d20aa3accfb4a61e8b28e949475ed1d459f295bdc4b58e4893a3f48fc752524a5aa768e476be4745323dee13aa6d1d5f3e482ad6af9,
  0x12d43c7b2cc5f92947c35d865f9ed2b87894a5f2735c43d665f9ecc73f96c82a0e7c92f3fd1d8a8a52d462a52bf4b64e6397b23abf282bdd7d664f5
       ]) (by decide +kernel))
       (br 150
        (chk 8 3 2 2 5 15 (p512 [
  0x9a46f79592b839fec52f29c9921a7234153a49c59956344d3053fc82a8d8a30cb72adef3d32e304a4ace0a55859aa7612fca1a84549f6d18e82b35b61c165715,
  0x1755854a8ca15bbdc82a728ba7e9db08c716e63a3a891fc9d18e7da4e3f93aab68c7c55946244a3829fa15644c14a945c54a0ac91568bce5a24157e2f28bc146,
  0x2363aacab8a0d5d4d8eafc4e51d45a9652d5654df6b70c715739918afc8e3a5fa8c9c8b72ad2a6b8fd55d27599395187fb244e69669a8d3f49cc1932c7064c75,
  0x22e8e8894f8d713a6bb450754b0c8ea2e8388ba559254d
        ]) (by decide +kernel))
        (br 164
         (chk 8 3 2 2 5 14 (p512 [
  0x53f428cab7cb458a45d472a6b2d147cd35ef39142948a13f505121a6bdc6268b29698d331c7ca14a5ca49ca424a523a2bdd563276d11aa9a8463a8aaeca62b2b,
  0xf71f5356b4a59b4703fe2a94d2c7751a7e5bd211f2534cd5194d69c9cad8b73fa383be150764e6c23aca49d074e8fd29a4ea858a8fd5448d473364a7e9455350,
  0x2ca94b44c51126298e94c1494c54829fe5052f63a4e3bbf4829572ad69506ea25291bec2b7177bad7213f69a4553f1fe9fbec7edaeda1
         ]) (by decide +kernel))
         (br 69
          (chk 5 3 1 1 3 9 0x4e47b98b6d674aaa72456da9d11b4d28643e9aaaca4a6a52cba5e5fd7455652cd (by decide +kernel))
          (br 178
           (chk 7 3 2 2 4 12 (p512 [
  0xe5ed3f29a94a2aa118f1f69d6c415236ae1e51d5331c50a3ef99f9234a4abb1c912d5ee28e938fea116f1f23e629425fbdd46284c92951f0958f8c750a45a6ab,
  0xbd4631da24e45496f6d25268d749facc7ba2a94a7497b3487d3542fb091bdd422fc7b9054e89da699aa116e3dec263c7d4655d1f12950a3e9d59863966a147e7,
  0x11f24e47d4da3a877514750b4c4498e4399a112b35a96e2d7474
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 16 (p512 [
  0xec3c29b1caba46b5b5c6ba1c912b65990f35cf621e7bb58609fd1e21c775bd2c29a7a63aa66b8ceadd3a41468942b760a8c528c918e91449853b87d9eb4d571f,
  0xfb1126690e3ea8d279eb0440952938594e47fd5c1ee96ad93f0f49d129d4fd660f693d1d3f0b3918919ecff828919ff47af8c994d2c48cc9448996098f5b6989,
  0x4a696639ee3dcc148c4a9429d7dadc3fd5b4a4adc8d825e46286e7ba1c7fc84cea756e7b5184fa2e8931c37a2e53adc2db14505294142cbf4fb1f6cd2535d448,
  0xbdd4649c6691a52a4ea58f927cab9ea9c1f4c37cada29cab7eb14a6a8a5394a4ae524e63af769a144a57b23ca7639231fe48cff2dd2c3ed0ec70f93fc66c1521,
  0x695947192b59ae5b55c3d3a2726ba74c11865b9f30f4fc7f8f955b1d8a18e51e528ad2c7c96a4a4f923cb68baadee4bcaaa3b291f2c5454ff2b6a99f2a1a2ebd,
  0xe2ad176290751c45e8b2b949474e5298e95b7f95b4a65ed327e55a4e97863a245296ec12ae5231c22b053f13f8e9feb3182ab8a9154a4bf16e1f23e4f74b0ed8,
  0x6b51c7f87a7494bde96ab1822334b19b2717cb74bd3a2ea87a8a48a0ad10babf6290f3fc4ec755d8a890aad1750d7b7ba8c9fab2274afa8f0f1570794acc4ae2,
  0x115a59ec0ce8a97f293e6965b0a723e2a9fb1c1ae66ca696f70fa51c7f4e8c79f87b304c77b9051
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 149
    (br 95
     (chk 9 4 2 2 6 18 (p512 [
  0xbbfe4e34c69cbcff2acfb638672868dc5e1ebd13f34e0a34cd14fe8e41ca545cfb14a9faadee5748ba3a45d576d2b26523aa58a868c14ff9e882b4d1b3fd8b2d,
  0xcd9498a732b64fb4cacad33d8d87ed5d07a5947a288da743f4cdb4a8b298c84b9a7290fb94c646992e998a8d31154dd24c39f89d22ed32ac5562f4932c32ce64,
  0x5d4c88ea0acfa789320b1d215196184dca4f751d273265094a858b8284a58dca4f74848da035b1423f66a2254b152428a9174854b47a4843d3c3ea3a9965b4c0,
  0xbdd9661a6c1ce02939ee4a54724e638b95350caec5e2a61bec295f28c87c99a4da4e522c6a121482c9ed63f6ba19ea3a4ca158c49c9d285264f90a33d376b203,
  0xe4f49192c12527e9ee3dc8096b2f1ec9f669479389316b2731dfecb11945d3a56d1522a8bd251645c6722e1e5dc509574949e7ec31824985ac1c9730649b1c49,
  0x49c42a9445
     ]) (by decide +kernel))
     (br 90
      (chk 8 3 2 2 4 15 (p512 [
  0x75ee93d1d97150ab4b91b6b81a31597aa6a1bdc68a0e7ec6c7fa8ea0a3e9ac9c6191f56e469ac3d964e49cb3b01196d15e89b21ec31ee61cbc3dd9661c76af3d,
  0x3c82a9a9ac9d3a33c4999e8f2ad537b88b242f723e7fc9e8ecb23a4852743c45a2f496191d4be3621e63937054bd7a24ea9b0cd72427bc753514547a36b5cbc4,
  0xae2b6a3982c72753f43d875710515eb6c2897dad1d46cfd498c1a3c49b34874494552d2743c3fdfb1b2a66721e2aec7238f95525c5ea9a9ac9d9e23e80c6c8fc,
  0xfb46c24a4ec31236399a6bbdc7c9fa8093f45d875b14d9398e9fd1c8d887639ee3dd2323d1b55c7c8d8876398f33d86414c355af47b9
      ]) (by decide +kernel))
      (br 94
       (chk 8 3 2 2 4 19 (p512 [
  0x2d8e9f92e8dcbc97a0e829594bd57415432925e8dc5d3634c69cf425da663c163b150a724d6b1054a54e21eee7331d86274f50d14071e94b0e464a50560e2f0f,
  0x187da8b293e48c9eaa969929558cf3fd2f6185099ad319ac33fe3b3f19e286cb7f95934e0a618c310169b362f2722e1a70545d2f0874b542c7618971a25f2843,
  0x4e8b6a2a329eb4c83b1d9e22ec362cb4498cd25d9656da62667a18c3ee521f6b68fb4c25da24cb2d4226cada3ed34f4c532d523f5073e51d282d345d5653c6ca,
  0xb3e8a41d1f45d8ad32826985395775808539870541c94a0f45918c329e3a3eccf14e7dca632c72ae8ea2f5d0ab25cd38f863a9e0a55d1f8bce445d193f5a6638,
  0x2328fa0228483a327da3e9d23ecfa59190a5ca5424f
       ]) (by decide +kernel))
       (br 84
        (chk 8 3 1 1 4 17 (p512 [
  0x55ad4149d1641586cb282829a27d883996f535c979a71b62891a0e8da2ad335d82484cb61893b0dff3d28614355b5cc7919268d853c144fb2cf5618c38b9f70f,
  0x4d8a4551934cf913a54d0e91a2f4913f7e84982bd652455475252115382a8e8bd5e4ec310794a3e11f4a5a2414954a53293136aea823d956f76391f6291541d0,
  0x82d1e2e505178f92f4a5054762ad30ff5647ecbcf760959455493dd8efb0ff639a629296a847fb1d3fa3869c151722e5654396921ab925198a90545482a2e8ab,
  0x3dcc523a52b3cf535c45dae649831b0f55156b51d4e4b68225ac52532313b1d5060a8c87cca4
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 16 (p512 [
  0x86be87a4d8e4a4ab30c96becf925a909235ad414d4f93de8e93a53072b68f9568398264c6c41d4e116a1a49ee969293de8e8fc5cbca2e45e92968c38ec55a6a5,
  0x2c64a5d564050f4544a61e93b34a4cbd8625cc1092fb3349fb0d9e07b39aac47d2380a2b49119474d6f511580a0f5711941d9e7ba2a62cb494880b351511539c,
  0x22da655e5ac725ac12ae839578a94d93d642448730da73d064c7523698fd93c8461a2aa08d1504c3638d393d2c6990755e52f723a475867dcfe8eab22a9687da,
  0x2c582a0e5e47121e2b2d638f547c67a5231cc34a646d123f851fa83a2e45dea96a3e87061c15a2aea6a47e533d11f6998e4a48fc8c69c5d36f76085152764b4c,
  0xf55e528a890bd67a18acf2851596b4d864544593264b0d1f22acb20e62aae65a1e55d6b8f8958cca48291f9f8937e8f532e431d107a487b8fc8c33c3dc9b7914,
  0x3a428bc1da6246678c941da653d3a8ba24d112969a84539a28aa3621f2332d3a45a2ed76288760ccb1f29aa2f2720a439213f507969ea8b292ab9fa49e0252d3,
  0x319a7f84a68a63c04fd51d15a488ba5ed331d86fb0b1c3e4646c7bd4c9948d9621f233ec82a9e68a527bb2d174e94f54d6b17b8da428fa470123e7bc5c94a469,
  0x7455572022349394b344893b2121d4227f571ff1948c83d247fa8e246032127e60a931563890c151722e8ad264e0f69d19ab5a2e670cd339059e98af531e1ec,
  0x4bd154650e20b1f46d1911f82a368cbd4415fab5a6d3e4049921c4fafa45a6e2ec1121275197a843ca53d4291d46526404c54f482a2f49be91945c4493b497c9,
  0x45c6793e4163e43a4e909298dbd4be979405053359e
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 161
     (br 142
      (chk 7 4 2 2 5 15 (p512 [
  0x7a8c808f5afa6e87acc5fa1eab8dd5c7ab1ca38274a78ac3df63f490ab257e9f0117e5e94ac8ab3154f6376318e8d91b1f6bf4162b2d10fab95f2f4f5599ff3f,
  0x2ba5eadf1514f57d9e8089bc5501aea729484856e64c05ea45c91a64a7dbd5d3fc7aaa467ce57b1b21e2dc80a1e7f99a93126a0a6e57dfe8
      ]) (by decide +kernel))
      (chk 9 4 3 2 4 18 (p512 [
  0x58ab879ef5b2ba2ccab4a6b640529c18bf7bc6dea604cd3d4a698229f755154d7dc9c5190f455a2536531b5e867c045fc3c87aacc915d7aa6a4061e8aaceaf17,
  0x246b93d688b5a9ce462afdff1b17e53535314cd484bf51901202d7558a3484bf599631924a5f6bf28eadb464e0aed14b57db1645b0d1b0a12fdf6cd7b90f51c5,
  0xa32ad49292cb17aa49827d89294e7dd4c96b71eab313d4aa922a6cf7ea2ad715648ad2659f6c9948a7a8d3d26abaa9691923c1a9a2d4cb2cd32d719660d4d9eb,
  0x49cc533c605878796a7da9ed71016ba955622d3d53c6ba9e53ca7b2cbdbec3d075b8cf4b4b798a64ab6f505d80b5c524f580ab6a5598c93f50f2949a992c57c8,
  0xeaec565e196adc9d013dc7a8ea2a4cb628a53453a539ef0f91c84316020cf7a97a63859c9cc7a5c0556a3b370706bb3d961214dd9f0143c7b5185959ea4a8d4e,
  0xf67a4f66ac11eaaea6a29f3d56d8a5395b4f54f2deadb14be2f48a9d085404c7658cb2b76755d1c5bbde467dc3c3d6d6a39a253cbf4f5f2534baa9b479384f17,
  0x896ba034b1febf9787fd1c97a4ed79b8615fb472caa0bfc949eeb0cddf71518655a4e8a94b1af1549f0a7c87731cb71669541428c977a8c7b2b14a70f580855a,
  0x41ee9e688b52fa2fd3d5631f8719294a034f618809978f3d46bd3d6727192949465abdc615ae51cbd949fe1fa913fd635f88330254b5c415012f52f273fc2ba,
  0xff1a294982d74
      ]) (by decide +kernel))
     )
     (br 141
      (br 73
       (chk 9 4 2 1 4 18 (p512 [
  0xdd360269812ecf146a79e9675334dfe4851f7c853cf63b3919653921274972d56e54d2f4f9a65754d2747ac75561f2b496b5357e0ec90b38e8c1ca4addad6f0f,
  0x7aa95e88abdca72ae429ea9f936b705f9b49794af556404cd3fc7eaac5189922522668f74db2c54af56a1ea671645387aff0ce9b27d671d13632c5b97a67cf47,
  0x4f99a7a9f2cb97d8c8a9fa4f53726d96968d332cfb9793e7f84a942cb4b51256c57eb6cbd4cb1e4c7d8fb53a147da6d6e244d11426894e5909b3347b50a647aa,
  0x9372f3fc3dc975092ab708197ad44b96ab3449575749d26cfd0ff50af47fad467acc4e966ab4cc043359e2f4b756d073dd22314bd19ab7089809f2bf13690a32,
  0xa0e17b1f7f87f99b1941e7a9f17e5e8bf559492f56e2af4d2cca4946a6aac4dadd42534f516e65943291697d9965ad4caca5393979412ba697f953164ab0a542,
  0x574a926cfb174b53e49aaa6a08f92646928d216798a9ebfc9ec1ca99565bca4a692f7e
       ]) (by decide +kernel))
       (br 94
        (chk 9 4 2 2 5 19 (p512 [
  0x33d53d54c74ae89b534b716acb9796514f51d34adacacf0cf3a8d15bcf469c7dfe1658f8bce4399014a8bf8ba6a8f9290b394c5c4e8b753c8d9a27aa72463b0f,
  0x2b72b28c9f2bf09980b2e5f633063e9029e87da84d14d915405220fe4b96a66a85321d4cd4bc25d575599a97d64086953d4a129cd1a9966b79492f7f8cf1fea,
  0x4d8f57fa85330112d4898a3f47ea924cc0467a7ca49324facc4f5eac591834e24cd5f569292a6d6c5f537158b87514e99314a93e682244fd9a9592a4f91157ea,
  0xcfd3d6469b29aff508ff3352f3f5231463ebd48a9693f4f5a49a5020d27fb2cab12965956630fd50b4c284b794a932313747df6a09498ba8d22624978a32d47f,
  0x5ff3d0ffb29a69e9179488f9a28bd248bca4994e8ff34ccb62a442dd4614e8b8fa429a4cd0e3294d8ac9a5295992a1fb2912f94bd40ab7ebee521f7539796a28,
  0x1d49d0fd97c7cc509d594c58fbfc26
        ]) (by decide +kernel))
        (br 89
         (chk 9 5 3 3 5 18 (p512 [
  0x5e0ec93ee5213255bd61f3d0c9266028a915404992254245501658a31ff3f225ea21e9f947591eabf196cd948a9dad3f1967a932ff16efb43e7a3f451c565b1d,
  0xd2ea6b8506026bdd62e94c545496a196b555eca35e6a19254932ade56823d50155cc5a686060262bfccd0ab53aba29d32f51ae62cb64654cc2aba65c047a9965,
  0xfb2470fa585917580d246795d228fda4a84aca46c16695921f4d0b7aba1ecd6489f899aca969391719da70143d7f291fea09234e4d723eff6791f22d8a3ee2f2,
  0x1719280aca5d596565393248ba46908a3bba975b4d5ea5652152d355294b3d63ec511734eae938d3a4a82af9532dc5192b0114b0fac9a90c9bf55722a93013e4,
  0xd7495352fdfe28ccd4d52526a92d2646404909f29c92355e034d30e7dcd50a10190bfd96cf2aaa0aa65ad217fc7c6b8ff19aba969485eb4905f90e9aa0d5e03,
  0x125242ab3f466a9683a434d0a13d69a2d556a51257a8ab50a6c325ea65a642af4d909535057eff
         ]) (by decide +kernel))
         (br 105
          (chk 7 4 2 2 4 16 (p512 [
  0x73919e28453bd4cb4ca2a4bd179491596c7448d0747d4ec913e8b862bfd1764a3aa9121256029e89eb26524f491a42c94e49f3e5174d917528a745d223d63aab,
  0x5cfd6788fbf5173fd8256d8a9f1277d9320f667bfc9f06e4b949918cd9490ec1519591363d58b23538bf2ea90d342fcc5a6d5e2f0122e3fc9f45c45e02a76099,
  0xfd04cbfd2f67a7a94a2ebf32c4
          ]) (by decide +kernel))
          (br 85
           (chk 9 5 3 3 5 17 (p512 [
  0x3035a55ea68a8d6e32cf54f53f53cab9eb6360c7aaae55cb7b1915c1a8d7e48439aa4359f69ca8c3494f60d4d51afd420d151c54f53f41634ca1546bf3265b1d,
  0x217aa5b2322b575b8911ea44adea610aa53d52754c55deec11ea2950a14b159a885a9a8d7f170f71fb57658a924680b2d576487bd5d594f44b8f739d4c7e9972,
  0xcb2fdf24b45198acb196a4ade47410d787a2a32c6ba93235a9824a52343cd76487ba949b0c9a9ca57f3514a519222d46269f216b89692d51d8c90a4a29b5f53d,
  0x35d4f192a52d64249c56d6e65bd47d0de42a95461ee43c055543c808fd43cfb5b982a32a687afc91a1ec9948a99cdf34d16e2dc809934b09b65a3f3da990f324,
  0x8359cc9132c5f0cb87a327db5d6e4952d1ae969434b2034952c8c0bf2de026b992730bf39be6a60d77aa7a65c047ac64fd91853afc67c8cfe9b1ea43c7f2d5ee,
  0x21f5f4f47e8fd52a4e314fd3edae4f4a53d6aa575920a57ea45f353177404856b8c2cf5254b592679823f5495a
           ]) (by decide +kernel))
           (br 101
            (chk 8 3 2 2 4 14 (p512 [
  0xdd1f536a67312e4fc8d6e2dcbf14951e0c3e96a998a84badca348e52a10974a646a993e48cff26c7fa3a91bf438947555aaa49186bb3d2f548ff2a4a3928fac5,
  0x7536438960714eb3c4ba7aa09a31f3dc57ccf4d98c9fa9866e0444bf45a92ecf27a4aca646b719e20912689073f4d14b8994d852499aa9fb013dd7e52cf725e3,
  0xfd4048a92e9b19e3ee5e7ca7cc1a4eff0912663a55c4f54628d7f537f8a31655a6a6476c755978a340646b50cd2
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 19 (p512 [
  0x594a204409656e13d809293d5fb531ed2219f5b2027dc5d3e60e1e076331ed531323d96e4fbd63a29b01474b5e0c9f7fa143e6b69e8f9b189be0d538ecb57ea3,
  0x849498a678cfb18f54f89e942992263a87cd47aa2a7f8ff4a56354e024053e87d2c534fd9788b949fe22d22404f78e853692286524cc04979ff3d3ddea9b07bb,
  0x43d170b71edea50c8dae11f7e9f2cf93a9c7aa7a92a2e448f9aa867d2e02ff629013dc29b494a4a7a6eb1a647f808994a67a7bbd41edea4bd220f6f58e9837fa,
  0x84d8b6d727d397fc7d6a40422c8797a6a91a1e8bb5c8aa4687a5225f8348d164a64a43df23d52d22e2eb70a57e90e94a468b9f287aa480a2e8795312f2f45535,
  0x135ea6185525ea609430143e4655e3b295b8891f46799aa716e9b202879f28b99a7f9013dcb74554db2a847b9fa80a2b4924a6789f1ae8094acf14e8aa7ab797,
  0x5d424b63b1522e4594e48e1e2254a7c9571ea3465f63203233e53629af54b491a6ca18ebdc4babe43e9615b97c04f7a68a4c047dd550f4e84bc05ea22e9294f0,
  0xa3d51d3ed255097522c225ea7ed254153c043ee5e7f92f3e54e3fe4a4b6831f29e968f547cfb97953464891f6a97f8cf8ecf410b836b87524536203635392f4,
  0xa73362e45d2f94853cbc9f296ff438188b292a2a4ac0494a729ac7d2d2028fbfc8fa7d9e11d3e65afd29a92aab650de2de8b1bca4a72449adea14a7d9229b255,
  0x4fa7219a7ea5f491fb2d6b91f23e97149b489696c667ec8d6e3347ba2b4915f8f92e4053d91add6a22e4bd4d7e9b17727e02878f75251f9791f23ec1d2d157f8,
  0x296cf35ca49a2294cd27d8253d4929d6f232c69194248d17
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 135
       (chk 9 5 3 3 5 16 (p512 [
  0xa37a9422fa2cff0104e9167f658a33f5075eca4cf94b5146595725b18fe1af4b2ad822d55d2dab2a73254ec7c4e512648ab54890a758628d1f5287d60b156723,
  0x47a74a9658cb3dd42c307720cd755a8d6e5ed4758c60aac8b139a5956bd1824e8f50f655a0e41d7a51d2d651fa52a2d4e16b471ea1151250a7456cf655b04304,
  0x152c5405962acc350830d430129cc55ed354613a2e92e7313ad714e5a5221ba9e6bc742a5ea8f9aea50913369e58c5b6b9293144b93acdae8c590b2c16e96118,
  0xd6b396b8cb18665a5231d123fc0460b1427cab65a74a70cbad859d755eb2c65aae8e32cc3a28c3156d71ea6be5697390b52759631cd732d561ec65dbd4325186,
  0x2404cf6311e41d8634642488f54a89f66a742549162a2c4f497669164ea42b56586194f4b11fa5a9eab04f415566695b2d4a96584f335434d0a59ec8f5599632,
  0xd5ea9f1d0cd2fd4e4ec5c8f97a1567ea9c2ad4e1f4f69d3344f8f753aa4a78fda599abd14a304cd8098a18eab53d63b287b13aab51d7aa161ab62849099a5ea0,
  0xbd2c2a4d7a5a3ea3ab61671f52adc6395d9493fa296316b52c8b5190f29a691f9cbe4b5981b1a7258cd19b827cb3b1d1c2aec6b78f849ab69b99c5bd69a3a6e9,
  0x2ccbf28c6397a608c35d53fac89d60d7f6b1815190e7
       ]) (by decide +kernel))
       (br 139
        (chk 8 4 2 1 5 12 (p512 [
  0xe47c8fa5a51eeacd4be723244a4c9a2add3524a8ad24a7aa65368f2d14792a9a8ea5a4b6a7397b83de9b5b58c80b34456b6b1cb4488bf8aa02bd28aa6dae4efb,
  0xd91f2c283cb4a3c8496e2d562ac639cb4c549922adea7f96314696d6d470f962af6c225ac5aae732719a0cd80dae924a57a163a4a3ea38a94f4dccf54e5a47e5,
  0x12da6d6d013e54929280a729b14a4d94e50a9240448d6d9ec595b0dc9ca6d6eab28e58cf74a5014
        ]) (by decide +kernel))
        (br 145
         (br 140
          (chk 6 4 2 1 4 12 (p512 [
  0xcbfda693bd4aca0e7d97d5967234e3abd1ae595479392ecb2c69c9fe514b198339638c169c7c51d399392765a3e53ccb47da73d0a71872718e8334dfa839af29,
  0x35cfb41c56cc12cc9
          ]) (by decide +kernel))
          (br 142
           (chk 5 2 1 1 2 11 0x28f0161a64a93dd3d166cb31c24ad330cff3f5ea65a3f390ea7f91228ecf699ef2d (by decide +kernel))
           (br 144
            (chk 8 3 2 2 6 14 (p512 [
  0x32dd9632c69cf547a58cf3dc63996a59a70127c639a653b253618e53a965256b012969f29f475994d4f4bcd2d4f0c57ba97472923465a9eb24a3a7a80a555707,
  0x24a9192c5688a5cb69eab07ba647d65579c08cd5356a18e9e7e8c71aef727cc96897d33466bd54e04dc09fac32d434e92a74ea6c24ea1315861325492e4fc9cd,
  0x3d44e6b6c31424059668ad47a87ed8d8669aa4638adbdd0161adc7a9494e542548f530d8a80acc6b84d3f5861f56a5
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 20 (p512 [
  0x70cb679ef2d2d2a497b32ecacd928b751d6f24e314a17e9eec319723e5b25558b32fe55a4a4d0cb2f64e33d8e8f17afd5a9673d4fd32ebaab34b575498f9a339,
  0x273d6c6a92fa0869b492f6c9628ac96762cf41568b61a8a23cab69d1c558d130c7f6298ec983cb4628d335cc75997a1a693da467d14678fe53b1c3e942fd6199,
  0x7d64dfb5d0bfa9b6335d9e7b8d719ec12dcf72c6a3b1e4a56465d9cadd269e24450b5d7f3dd8634c68bdd9234cf71ea9e91ec33f47ed3d3a51cfd58c3aa247a9,
  0x5959e3157a3dd3e2ac61956d332e8e1972f535271ef8f17a196d153dea7c87cd3d9b470f5bd97a65a3e3d4cb1fb7bbca9f63091b1d260b4517932536669ea4a5,
  0x2d72daa4b34b196166ada2ada253a6c678d729c9b519eeb52dac90994a7322db797e92597c063e47cc714d6196aa78b534e0e8fc0434e7a31e9ac97fd2c7b98a,
  0xf58e9251d0128e314912f4c918a5e92264b2eab6996e5ec692243db2480c9d66f50b54da9e9394f19f279ea8ecb055996bcad4f553c97d0603498394713a9e9a,
  0x856b051ae304c90dac35393d534a3558c930d52146ab5b8a349d6629ed714f3d9472728e93b4ca398ac76585aa44cd1523e4a962d8d015e8f71ae35d96649a72,
  0x2e33d3ecb09527b4f80aacada52535a23f4b49fac33459653cd1132619a2cb202a3aad7a2cb5b28ea7aac20a0e639a2cb13e80acd424043ea02bd2b2566027ba,
  0x292c3066ace02649
            ]) (by decide +kernel))
           )
          )
         )
         (chk 8 4 2 2 5 14 (p512 [
  0x32aa7eb1d1d13d52e8f3914b7fa9a94869cf4cd0f94f9af4b29b63c28f92cd63c7c9c539fa596b6554c7d3535a588fb4d4b9ccbc14b1fa3a7251e5e6bcfe32fb,
  0x270a5acff4bc7fa5f4b4d88fcf4d727a5196d4f68ebf9af6b4942d6914ddfab68cb3dd276bca62a163a3a7a57def1527b391532862a9ccdd2f8e89f3fc94b4d6,
  0x32d3f2582a2a13f2513715979fe49cff252ab9ff014bc7fb26831f2aa41d157f94eb18ff4fa728fc64bea4e669fe3f52f1fe97d2d632d63f6beb2aba3dd9ab1a,
  0x17b979574719f0114e4dd2d678cb3fe7a809272aaa693253d1d7956ca3bfe0b2120241d0558e92968ffa3c54aea4a6490151c54afa51d295589b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_10 : ClosedState 218 (0x2000000000000000000200001800400000000000000000000000000, 0x23000000007ff000000000000000000000000000) :=
  (br 73
   (br 133
    (chk 8 3 2 2 5 14 (p512 [
  0x8c5468a02890bfaaa7eb3156a55ac7421d07bf91d3d67e4fe5e2a73f13f7a9367f9ec66be442a86a6942894549ca7e285128a8db1d5b90f0ffa1a2c9719d66a7,
  0x747ca42948895ab344f60e43bfd9643d0710e4bbfd6699286224aa9424571a4dadcbf688b3286b597e973dd325dc43d6665a64536b29eb466e135aa8bf9fa5c6,
  0x2e3e49a5283a9f371232568ea9ed36b24fd074544b9665f90729af44855b4d0b747f0e83a1dfeb50d1839434ddee3dd372aa7ad7490ad59a22c974bdfe22496d,
  0xb32233f2949e93f7aac6cd05b5b97eff1125297a5599626ccb4e8949568fadd521167b2955e2f4b72fcaf7fb445ad
    ]) (by decide +kernel))
    (br 151
     (chk 9 3 2 2 5 19 (p512 [
  0x74fdfe2eefb1f6ff58cf529d362b480ad48b3445548548936cf0b5cf5377d90150a249ecfe3a19c1466b9498b4d1faf927b3f1f29fa2e2623eadbfc9b44e2ab7,
  0x9ea6b8727b575f9a6a38e89722ca37fa9c538a3224f9949793167a28e2b1311f29e02819777d8a7b184499681b453f29dea47c54df681a5c29cc5a6a24449f28,
  0x3dd125299acf1012b53244a6ebf2aa4059a52a8e3ab51971fb3f5ae4e4645f92e5495af50ad88c9d15698fd2443d58ad310166911405eabf518bf27a94a2ad30,
  0x9555ad1550a64286b29c9fe4db457b1d0a16790165850b3ccbb18a140cb193d5060258a2abf13d80a224059acb939014542267a8aafd1f7f889345551a28093d,
  0x90129480b366ebf12e939274fe524062a4066e405159e888a2a44b2c93a6ebf56869aaa65bec5f99644a65624f494a2a58b2d52136d13ed9e1cc80a5c5f99e66,
  0xea028aab4c907da09427db341a480cfd6b7da8228da2a5939361f69ed552b27a4bc044b94ab127a8cc55fe49ccd2ae93c0c669014ba8ec62ab2712e9fb455d7a,
  0xdfe4d9ea27e7cd552b26c2b52e7ca6541698a12659e204991f6a127d9abd0cd21d2e1ae4e9b9273fe823fccd4c9273fc93c55967aac455d2e2c4a114251c049,
  0x34cf53fcd133c47dfe1f6cd4b9ea44a2a196974dcc93347fab3412067fa2a9969ab421cfb4b8fb1
     ]) (by decide +kernel))
     (br 142
      (chk 9 3 2 2 5 20 (p512 [
  0xf33c674dd324855743c9ece49f53864c044cab480aad6a26ecd3d4a92d254cf50f1fe5293689ad51227b272ad2921eabadd3716a5495ea719a949039eb3e4ab3,
  0xdd9e29c6b284fb1ea92b2c92b3cd154880afc80a2ab73dc4e56eab13d4fed29ca22cf5aa240b787d4cff9e9427a84dadc4baacff8083cc062a26efb678ff2fca,
  0x97658b4cf51519a58b2dfe335014953715f3fdf62cd0c4aad28a92e6b13751a4aa15b93d2c42fc97af96ea35590126a42a8c51942972ea7b93db78ff2c90a4da,
  0xcf59e33cd12d5362a52d4a62ab71fe2a49ad7c9ea6aa316aab6790149439b3da67b8cf3253e5786699254a7e7b27a9fb3d155b8669ec88b3caf34e72a71464b8,
  0xeaf9eacb2bc48b3d2eab0cd5f8fb5694211cb110a58afc50c6bafb2c7d9a2a14b8949634344c4baae7e19a7fd0d370d1519ee6592a66ddc850cb2fdfe668cd4a,
  0x512781a2a7d8a97fb467a11cf73ec7d9a2bd2a52a29480ad5294e4a99287ba84a52a536cf1257ba02699352865aa449b6793d14a3bc9c579f95327af715e2a2a,
  0x80a5d272944ba4f15192f720212efb5e856ad4795f8a92fc6765bfc2ae93d0d3f4dda24dca3808d11f7294e450a657a548acb4450c05395a8b
      ]) (by decide +kernel))
      (br 137
       (chk 7 4 2 2 3 13 (p512 [
  0xe57b777c86b19a59936a734496a7ac3bfc66922f9ab8a0d6c3ed3eaabfc8abe47fce63e2eeff2ae8f92d0fa195720645accf9889394455d505253e51547e7eb7,
  0x5dfe95c543fa1e7b89e63d5e1bd46294af28ebf2908b2bcb58395f5588b648ce878fb2a653bfd5f4f9072a4c922e52b30ce43d073095f6890f5dd4e4b5777f84,
  0xf71eef94f4222ad4ae7aff1077fa4e7b9f29f1075
       ]) (by decide +kernel))
       (chk 9 5 2 2 4 19 (p512 [
  0x697156d034892547ccfa0f4343d0429d5b3eea6444a0a2ca73ee87392864b89ccf6073f7f9194a440cfb5abfd633d490b4536143568ec4a9a2a326c4baad5eb7,
  0x8d4e344a71b4a39291628c8b8891f254ad3dc2cd4e45859a9eb3296695315229d467e96a1a3252d553446aeadcf492a5a29c9ec452249603430aa2e280a24f96,
  0x2b9f90133cb12828099e61d6a7db353d0b5508bd6995e2f49959a5c4fd66698cf2c48096667a9acd4f64e8708ca8d6a534af18c9727d66a79cbfc8092e839522,
  0x56acd31487254939274b94345afca6aa64facc48a6a19e8aa45015f95ea3538c545462a2ad328233466d35419286734643012ca9ea022b41326da657a444f69b,
  0x6244ad5893d80a668233c4b99e83aa68fcf4b498a3192732e3e25c5ac1e2aad2de958f913d3164a88b3ca9c564e2becb83a44a4a7a2d33d3368225e9b0143853,
  0x8a4454cfb93aae56d3daaab492a7aa6c0507a18b52cc9ec549ec0466ad244d7cada2a4b45f96b3d484cdb89d49683ec556d4ad019e99a4f6434d15a32cb38fa5,
  0x23ec689f7194052e1fc911e4b583d4c33eae7d917119e9210f2689f73d17e9e8a3b193d56c54adabecf1253ee7b01a689ec9c2bf5525eae5a52755ea6574fb8,
  0x4e64f2958d9acf16a5294e29d9e34dea524cd5349b7ca7cb291f58eea27d9a19a689f7530cf3ecbd93aae56da3351259ac1e92554adcac9f1a27dd251915aa4a,
  0x53097afc4453a7204da265a8245443afdf229cb58891f7b9672717781a0e80853a1c66da29db5851b45f2888f95a93592888d552b4054a4644c89fc057e59901,
  0x12ed12872523ea707f494a1da60e7b94e599fb
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 142
    (br 84
     (chk 8 3 2 2 5 18 (p512 [
  0xda9e7a454a0a7e978ab25e7b296893d5a90b32c2096a4a4e64dcf566891969b99929c6795a65867bfd0f4e8cf32d6b699e917344cb33ca195333e7a9fade5325,
  0x4f3d09d59ab4d185a5467a2a49d0b0fb5bca51325285a9d15a190b3dd159b8acb430b1a3294567ea10d7459296594e2c529222cf0731ad964a55622d46b71367,
  0xde5627ba167a35d5a2870327a6f6890f2b467b441c67a2ccbe398cf4a5368b2531726ef74e91328c7ab4c3d67ab32bd4e2b3434dc1fe85274659fe64a669e26d,
  0xbd4fb5b95e69a9c2ad9613d32c6b4b52f3ba2c7b28ca725d6ecf1172de520b220d3ca79e8999f89e9470b4555a67acc7b9111fe88b3cf719e251fe0d72de0689,
  0x3fda2cb1965b8cb2ddeaf70cb4555a68868b2c69996ad948cb454f72f5369d196b115a4dc68a2a9492f43555970b1366889e
     ]) (by decide +kernel))
     (br 158
      (br 89
       (chk 8 4 2 2 4 16 (p512 [
  0x925dea58d570cf2c69f39326228922a26602678a69328133d352ad13448af33ccb92ad43357a57866af4af22e0248e4a1a5014a4997a8f5449593d48932622a7,
  0x965f24e91a2cd664e1687a643f8459e4fb1a4994869ecf24655866964b4c045bca6de2659f2526a4c92735ccd25c49e4a45a8cb7818ff3359632d0b87851adcc,
  0x8897a59324b897a950f264bd464879325f701035d04fb5bca4404f31521ebe9031fd1145c2c898b1918649
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 18 (p512 [
  0x8af442cb73fe062d4b165a222d4d15ed0c68a4b3551b3ca6aa6192ff2ac5692ab10fa90a752e2b5278a8c9919794943fbed9e33d15405239b897554cf3ed4ed3,
  0x2291558892559a2f4b11625ec8c1c4895b97e5ea743ed7acd4d9211a2b52dc5b858d3c6b21522668951625a9f6168a95332dff790d14c985344735512b1116a6,
  0x2e2f4d117b2f113378aadc1a24fa452e5896e22a9d25c5b92e6b93e35cf75ac0c53e72acc4516222b52755720658a2a32d5729d6a254b71747d4b89c9129d2d6,
  0x70f2d53a890d21125fd347da866bc8edaa3559551594a97e568b18899681bec405377daaa58a53411037d8d68b2ae7d8fbb7a162fd6b432869499244929aab45,
  0x5622bd3a40d0b50e7e3d4cb55cb5a26b5344b4a524d99632df6a1d6c4dcfd12196d73ecb51ae7da8c65d0e461e5294e53f5e8494f2a6992579ecb50cb14e929f,
  0x496a9b5f844993810c97dc04b493315555969f1ea658d74b8c932e9a35e7e4d62a15eb9a22c91ae0fefb50e4e87b2e4619329554992d4d12fca785aac8189f4e,
  0x649540466996891e465ce5fe25d153fc4a69e9bafe16a30d740d15658cb12e6b8571fd6a35d5a9b136a707f6597ea37fcbc28d9a649034d9032d23ee2a7ba8c4,
  0x40dfebf11522aff5791515e3596b0b4bb2c5351589a063de1619b036b85ac2cff455550b59195e5692e8ab5d969b1376587a9
       ]) (by decide +kernel))
      )
      (br 146
       (chk 7 3 2 2 4 13 (p512 [
  0x29f0d749e028789cb3dee404f714aaf2869aa8d7e2bc52d0cf74e53f89aac16b7966a7e44ccd33e52b327e5e59a4fc6460665a1ecd44c5199aa79487dd05eeb7,
  0x9fbfc7b45c81912cd26e7fafc51a46f728644ca49fa6abc937143bc9965ac05329c93f94b3c35d9a5f996247832fccf9b851afccf7ba7
       ]) (by decide +kernel))
       (br 161
        (chk 8 3 2 1 5 16 (p512 [
  0x7344346ab5711568a2e9117580d04fb0c3c2d5b8b91668a2a7da8e52b710f3fc80accfb42c5baac9aa1e5995757508d12dccf29eb32ad7a2cd0135d5e32622a7,
  0x262a242ad44c3d4af8b956c92ab5994acc90ab642d5b3ee6e2b73f15b51967373c85aa43016482bca385b4672344cf4051210b56eb264cdc81cfd39589598a91,
  0x6bc4cfd948cf0997aa5cbf859298a8cb4fcaf2b62c59ea0c9ca9a9e2867ed78091522450b3c67b5e2eab064d754f45cacbd6165053f4dc908c9224fe57ab6022,
  0x8b09cc5c1a2cfbbcdc569ea44a5e166b89bb3ccb42c2c4ee5ea6489809172829bc062a2af0b3ec33d62a594a8c818cb7f8f66b8ff35e463fe2eaf1f63ecc9294,
  0x14290a445e96a53e070b12a5e99b23081c04d132d9e56850b3d1742d7e
        ]) (by decide +kernel))
        (chk 9 6 4 3 5 18 (p512 [
  0x8eb25656b48d3245d930117af5698564995095e5e89f2d57e099a6dcd4155cbd568cd44c056622a56a6caf16e519ea658a368c8c53eb26695a2f55780ace1737,
  0x2cf4bc4059e97b4cff4565689cfc8aa02b69ea2fc2259a27c7b5fc04cb0bf80c5429a5ed648980adc2f6b217a991e48913244a86028894f7ba72cf5181f6a14,
  0xa9bde262252912f67bec5bc4da3391394a593599a612ecf35cb729e53e069b56c8a89726dfe26ca791b4caea8293aaa90acc5dd21aa9ae2f4d32bd42ab8082ae,
  0xaac5d6022f54eb7948659123c97f4f25aba896c4eb6d18a8bd129a7a4eab35c9f56cb748def410f55654195cd4658a15ba06978565676b1e61628cb394897a9c,
  0x4ac9ae948bd3dca75bc054669bd46693a8ac4c448c292a5ec8ccbcaeea2072bc194f57c93a56ad9e493a565ea66b2598b3aa8af1bd2d10a96a9422d83808bd53,
  0x2bd16a539295f946294b55bb44948fb32c5eb34196694ba2a44a745e47da6cff5b94f5897aa380921565a2a12563ecff2fcb71965ba860240eaaad19580a524a,
  0x55d172ae52a06b729c81a2eb11369493
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 137
     (chk 9 5 3 3 5 17 (p512 [
  0x13146b29c29a637db5c2b6a798df67c8df3911f274b54f4ce2d637ce5468aa6c2b87d9833d3d54e2749114ea340d8a197ade0ca326cd65553f4e5628aa2d6f2f,
  0x2583938fe27a7f455271ad0e3d460cf5152724e6328aa7d4e25295a9c7f20653a2c94a2a305194a4fb4554e9b1554fa8d7e444ff21d291fa29d5b7da8c6f6b8b,
  0x5394f56def394d8026c943e535f41c8abfccb95ea492d5550faf877215397c94d455ff4f1fe4e546598966ba1f431fe8acfc2cd419ea5a949ef1145adc8f98a5,
  0x90f7b90f17ef71adf257e22a3558cd2bc7d8914e95ead2225388740caf5693f47cf948d544a444ad44a51256a74ce2755ec90addae3e3ecff588379646b2acfb,
  0xe4fa232d14d68a4a3594e2b74f52d1f29eb31f681b06d6888fb53dfe494ff7cce5462447a94a3d4a5444f94e8c9548fb1eca948bdc6b9a25aa22af1ae294c18f,
  0x315a5f94e87acebf290a7948a73ed113e53a3ec8714f113e552818a6a9491334a699a6b8ea48a2b290a7becbf7f91f246521be1f3d1f23edae87d0c1f6ff6bab,
  0x3d5193661d5f59a9dfe3dd2b4b42854a9fb5c4394eb325696d7d571110ec7850de4fb1466f7b8c1538a32bdae0b70f598a761d073dc7bcb429491326821be5ad,
  0xaf0a38f95eb353d0462895c551914e7bd7d560ab95a4f494f8ff257156988fbfcab15b4349c8fce566f90f75185a9f77d29ca1598fb6b8b147cb8b5c4fe7a871,
  0x9e835e7f718a8b8d265a2ce734d0b39292d494ad060dc63e969fe2a125b8cf55f3f447e7b1527aad9fa2b62a995890710e9f2fc4960eb329a43a8d8a4ac7747c,
  0x56c555b35c2be7a4565a35ca78f8af9facc5dcd759ce4485554ac839666ba56a7
     ]) (by decide +kernel))
     (br 105
      (chk 9 3 2 2 4 18 (p512 [
  0x52b233559489014455b53d47279c8c508547d9acf19a3f439a4eb3315ea57c8c4fa47119e8a7942fd45c9493d4fa465f89ea1e22f53e49c850d25f67ac9e5ea7,
  0x66f59f92745cab3d493a4a91a2ec90fb939ea8fa2a9f1154a511678952c5568bcae6a2472947c4f9154a62e4d64645525a6c9e823e55913f4a5199188727e22f,
  0xb8a03154d5fe444ff4042fdfe5b2024a5011ac35d2d2fa4880b3d835be4a13b01a7a8caaa02912035793c5c64ab24a5ea45d154464e2024a523acb3c48c9caf1,
  0x5588fa425aca6d5d279ebfcaba0833eaa9cbfc83ca66a5043f9eac91ea3b95657ab42bccf66cde472514d9c9979083794a59a46cf12da5dbe52153a4ce4504ad,
  0xc265ff278f80e2ff3aab4c58a8a5cf4b2ce51f1fe3fd279ea732324f29122ab80d04a9867cfd392fc33eaeb8cf453ee264883a6e7e96d35fe41e52324f933d5f,
  0x5294f52528a9f66796c33cff4bcf9b5d5c7f92333e024fa8c808ae67a451f93a6429b3d90a6a7da4e948655357fa5e88cf52713d5564f29588ad9114b4c54bbf,
  0x4a8c8de7ca46cfa79391224e4912b5633d7f9234bdea2a6ff4dc9c87fa5c7acde5e94d763e2ee56dc62a0a1c5966bcc8d6b2460a15ea3e979c93948e7eff8095,
  0x547f99e3f67a8a91593cbc679f24f5354bd1f3064b53548947770da5191923f87979f2cd4b8ff1839790f6912252d5b7f9ad1f93867cbe6efb0819facf97a461,
  0x80a5c80c8490a0229a9ec066e1fb194867f232429cbe47f9f29593657c
      ]) (by decide +kernel))
      (br 89
       (br 133
        (chk 8 3 2 1 4 13 (p512 [
  0xb0f2068897a5788121cb13fe9a8a9114a5ea21e81add774dca692921dea4859a55d3d1610743bfd6a3270725c2c6f2f52a532155ab8b6d265a5ebd5374e62ead,
  0x5e5a3d48ba9e448f547d4f29669237fb242ab391e48b536ba29c8b14e3c917398894f8ca6a8b83d8b758d3cb5142254a13d69e57a9c58a1c6594221d177aa259,
  0x45a3ea31fcc7ab27ab35170a314f1f9c9939f8a71939fa86f527effa6833bd4ff22c99089265feb59ec049aa52445293f911368994
        ]) (by decide +kernel))
        (br 83
         (chk 9 5 2 2 5 14 (p512 [
  0xfabe4619cd733c6697a6f21f350ab91b2435d572bd27808cf35dfb493ee520fa54c8625d56d71824a6f235cc955c7fa473fa4867304c944bd46b9fe5aa7e233d,
  0xa8a34843169666c5c316967fc8d5f25127a688547e821bc5b25ca9a3ec921925628b53353e2c462bfc6724a90a0233bd458d5b93a9e3fe7f491534fef6628c57,
  0x2313cb1252876ba1e556224450f0d633ad67da7e6a54c90a474d0ff809f6cf47c67a97119cc646b93e2972345d078094b948d78a889484f94a63e4fd1f203297,
  0xc848ac8e924d4b748c94d24b5a47217acfc62a9219a7f9f28fd2512a795b0ff8f98a2ae52450babfd214d6aaada9f6312152e03497ace494a42524b5919ea4a5,
  0x292808acc05352035566ca44b95e4a855d25ae50c44c56024446698aa0d25014fc9c19329a4a3eaebd45a891c05ae578a97f9019091f5559a202cf57d271fea7,
  0x11540441c6b99b495098b35
         ]) (by decide +kernel))
         (br 139
          (chk 8 3 2 2 4 13 (p512 [
  0xca487aab5396293a33c274cfa4c9cd718af54deb72d24e14b27a0a6e52cb126ea0c05256b8c54052d2fc5294292a032714180a4ad74f92d2fca094b2735d5b15,
  0xab7529aa0a729a8fba4ac45ea729d93ca492a6a56c64a53357a84592eab2727ea02872b69f93b1483a6e1357fa84a4c45ae339014d53e5241fea380d35359cb3,
  0x504fe9bc94a09632df494de9b3956cad9aea0a7243cada6af522287a82d72da7a952a5589212025ea6af535d3a15ba4a
          ]) (by decide +kernel))
          (br 145
           (chk 8 5 3 3 4 15 (p512 [
  0xb94b274fc546695d3ed6e9b866cf64e2ca5bd3d3716a92af6969fcab6b845b343fb5c6bcdd279c92d4fc6690a5ec05074d86bd3d5f16a4cc9c6b99b3726d3ecf,
  0x7b3d29b217f8ff25c579fe55d0455b1ab1d3c52a7e4ec514650d592925e8d74d95f3d24f4b1322adae4d94ab18087f8ffbfac76f35d5a0fe6bbfc3e94d2655e6,
  0x397d97aa094b9284b9ae6b4c8992f4a09f6879767a3d42b8fed71ea19d2e43daf6b9bc099ae19cd735ade5217d2712ed712e6ba6d56b12fa2b50f12f5d459351,
  0x4e4cd35c336726b8fe609ecbd43c5ba6e2247f9fdf606b5ecf56a35d3727ab53ed320668d64e9b9fe2acaf2f4833d13d7fac74da08ab27a15d6e9bdbe4b011
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 18 (p512 [
  0x3bfd5e4e42fd0ea6c949c93d9aa9a99273117a85e9f45aa4a202aadd68219b253ee5a5d4adc0672ff16a7c93292b3c7aaacaaa925aa3e2654dab935adcf64e9f,
  0x9b2d0bbc06a68fce42645ea5c878f8a0d5d538a8bd62cd5fe2f48712e7d0974dcfad7888b5182ff19ecd4d90316a81bfcf90ff35e3e3f99e80a154a16a4caee8,
  0x7b25c4ca82fd45464c3dae53c3fa9e4c92554d4c977a92553ebe1ea6b9275a9f7532dd5f889f2ab0b5679211494563e53d57a095754e9a32eb73d27a454c5a0a,
  0x4a5f60fda78a7b3daf29444a1880b3d5b3dad6525039fbfd164a5117a94d294a122436a1c5f9aea32d645501a0a2cfb10f53dae4051f41deb2915af992adc568,
  0x8d7aef0319b37bfd3229a94a6a6f4dd4b4564a4fd274f45093f90d342648b6ba4f298084053292a9e4fe2253dfed7202669ff27223379cb3c53dae7c8cf146ff,
  0x3e550e4948b22b2d4c8433366a35c50487011254855ac5a6856becb52657b3d25288843c64a150c2dcfc8c943115a8fd0b7113fc22a923c9424de9e7b0de3345,
  0xa8879292d282afa1d352f63ecd2b66492580afc18b41524878f8a12653980a9f212028a84ea2281b18a0c0451ad247d6a890de5fac48aa0e35d07a98649fe7e9,
  0xff152748aa9b0135c6597a9a9929cac47
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 77
        (br 145
         (chk 9 4 2 2 6 16 (p512 [
  0xbbfcaf3d5623fcfb146cf2ad7a4e48aa02d75a8a7c04969015abfcd1658573dc28e928ca42cf1624eb2c80a9e8bca59a28cd1101a59eed73fc5a8d751b364aa1,
  0x4a5596efb182852025bb2c2ddfe8a9ef2d14f255197dc45ae3ec405f6bd42c7dcb59acf067a8c265467f6b867bec28e9a96bfcfd3d435d3996a6f175b89d25c5,
  0x2918356ca7445465588157c55ae0666bbed3eb727a4ba6e45485a030725f163fc9726e978f53feb69495c53d373a90122532949fdaecb15356e720668c94a54a,
  0xa8cce7fa9e4e48197a5894f3d3dc3f6065197a674b451a5eff7d8538ee7a94f57a8d032acad937448f69f8a732e53ac55ba684fc7739c05573d15e7da0653d47,
  0xe9e819039f93f3dd5b9bd347a9fe7d8d18ac5c3fc6bc19737b8fe16b013dcff519973ddf696a64b683055f01a787d95ca79fca4578a7a2f013ed92ab27a9789c,
  0xcd3249bbeca31f6304ff3e
         ]) (by decide +kernel))
         (br 81
          (chk 9 4 2 2 4 18 (p512 [
  0x567b0122a7cc9447e9280a4a85a85fe45ca72c453963697a8a11173725cfb0d27aa06658cf88ac480afc45a826597eff44a4421dfe4b9ea19a8ba1c7b3fdaead,
  0x4a33cbd32f2a7d0b785a3f037f8ff1012858222d12b732c53a5deb3907322d114547b3ed6e6592e504a745cfd24a8b8539173d28616525facf264f9668242cf4,
  0x9ea4affa0c0453d4b4be023ecb7888b6c062e22f013ec97a2f6bb1897566a68194f52d3719e538deaccbc97cf4b1c9433c672be964baa6a7c2c35a3efb3e59a2,
  0x1aecf3ec669ea196d7678f543cbc4565e90bfc7a9fe9792f0b9e9592b2a11a2f511f5b99ecd306928a12be2b1713d7aa9f0b9b852adccb094cbd531ed1744b34,
  0xdf72f129a5868c566e14e630cc871fdf616dea53dff1714a3d69260ca73fccd3d69a112b732c2dd59a693ad729e2254ecd948cd3f46bb3c45e9a5aa5e428a8d7,
  0xaff1ee19e53e2ab1182b57f85aa5aa0d2cfb5b96b9ba1c7e8a77f85acffb996cb519c97438c1282539ff4b5b8a6a969ac64d18a88aa828704593dfab79b8f760,
  0x2d6a98b64b95efd40cfb0c112ef767c44a6a222dd1f968b12d66a2c460c7e824d5414b52553e2
          ]) (by decide +kernel))
          (chk 8 3 1 1 4 16 (p512 [
  0xbe3e9d07b6093585a7a42e7eb17f868bd4808a132deaa797f2f0de588c6ff1ff110d15b97e3356a4a5230b1a265aad1220e4b9f4ff11f7fb5c8095e4bafcff03,
  0xcf2acf52bd2b0b39d4c246166596e2fc5bcfcf715665a74859ada22dca52bca9928489ef0b27c9296a4bd41305258f9f6b732d9a1bc43445ae25c7b0a15b9961,
  0x1acb56b9fc53c7c548b78f8fe1fccf6b99acb0f2569f629e228baac125294d14ea3f294445f9aea755bd47a8d13d51753d593c8a745c5b97a29a445bad59a17a,
  0x15e4e9121f96ecb66c2c14f3d6695652b3c19ecd8babe5fbec7f9ae2dd1f29d2e22257b5d563e5156585ba44fd2ad9e14a5e99acf17e45d2f566926b8d788a9c,
  0x4bcf906bc05158baac32da2aea2e233554bd1f
          ]) (by decide +kernel))
         )
        )
        (br 85
         (br 82
          (chk 8 3 2 1 4 13 (p512 [
  0xe3dd1548a022238f1bdae35c246d7114ad0167854a5268a8c2860248b3c398af2552250602bf8b85f5f4a10fd80922cf91c9c3c8895f9226895948cf74b96ead,
  0x2d462bca390c5cc18d61dd2d2bd1143d46278cf1bd2e7bc8c6b8b72fd3a7e88bb5cbfa692947e4a4451748c858af64922bf9a8c9314f72dcd79691145e56f510,
  0xa5d3c890892547751adc95a9ec90a7635354b58a508878cc444d52d53c8095e96d
          ]) (by decide +kernel))
          (br 67
           (chk 6 3 2 2 3 10 (p512 [
  0xd0311739a06af29e5a92292b2c88a2e45c6f5b9962f28fc954f8186f45c62afccb217031828394e865cc8924acb51bd41ee87d3439cfc9fc46a64a4b7c562ed7,
  0x239c
           ]) (by decide +kernel))
           (br 72
            (chk 8 3 2 2 5 16 (p512 [
  0xaac44b5fa5095e87d2c80a53218bb5d0b1524b94f4d52520e7e94380a7b234444ba0f0b6587ba17232170705d689438ba24a1a4a9d1ae8b29d6e206af49d7ef5,
  0xf5926795318ca35b96b8a84b95b154950f1964aa1e7babc18d3f9ea146599ea116f2d9182089196d6d44cf457a845bab62243ccf0cb879f7230cf9e943119a88,
  0x5dccf5ac3f8a3a199e57c8cf912b325554d6a6c1afca4c443f562274af203555fc5c30ab5a069d3793e2fab592d4ea8e2e0ff23445960fe9d67a843
            ]) (by decide +kernel))
            (chk 9 4 2 1 5 17 (p512 [
  0x642c94b44c54947b94e4a851b0507878f74f53ebf7a8fd43cd131428cb14ba7a9fc443d67a949963de2a8cc8cada2a43e9690c5dae4fc9ea5291bdcacbf59f35,
  0x5a4a4cf50dfb4b08522d4ea0c84518fd5b5734b697158b9111425b95e88d4c29cfb43d112d4e6484b54551157880b3d2f232222930145647419fb5c9297e8ba4,
  0x88d4c2ff3d3454f87a4e17d2543c3ed2735b2cb75187543c87a2b771bc90a1f854b98132d11455520fb975ac8e8250c411f4a495e7aa22b113e4e95e5a8f587a,
  0xc3c8a94e2be9e888d187ad4ad9eaa68ad996a5cf61f391f62b2ade0e1ebb8a14469e525112d54f4327a50ca787a727bc947baf688cb6461275b69aad8f732569,
  0xeaf398cf0fd67d6487a4a7e9f6b7518fd3ec369fb53a19438a95312e4859e8acf52d0f55a6a73927a25ea68ad0e223ec7da223d6434f3dca794e5b996344a7c2,
  0xba7c4b97e518c5217432fab65a50d534465621668a2291a5c91c9d251465792e1dd160e6c148d4e50d2992ade72f50cf154694b94d33cfd18a64a5c7da1ea912,
  0xa872314328e2ebf20e91a4a87a424f9296285b99329aa92148cc188a3e1922fe9e8b9175bca441e9e93a3e91cf42b6aa9ec8491a2f25a1899116b72fcaca548,
  0x63c4bc445
            ]) (by decide +kernel))
           )
          )
         )
         (br 81
          (br 67
           (chk 9 4 2 2 4 20 (p512 [
  0x59ec495ff1528267a26024448ba5247d9ab73e61e35c7bc54f93fd224bd172e68fa4a97adc8092f5098a3f4ff43daf4d7a94d3355a2025b11c62912919395ea7,
  0xae67b14cd0f2ad52a245b8ff3d686459173fd8a3e4ff3d596334a53fd12224f94555b0b119669433fd73112fb61c7f25e473ddae3dd4b11c6f05b1bb3ca59f68,
  0xf71023de2ab1658cd35c494fa4cac59e3eccf548d72b421934505af6b0cf234a91fdae87bf56a2d4fb16a3d9f624682ff0c2f516a7db356e22e7dadcb103f1dd,
  0x117308de8faddea23e9d2c4972df1519f392730f0f51de5e94c0632a125e669ea7f8a6bfc8fcbc25dfe7d96b1514b176bab418a60d05fe47cc19787f8b87f9fc,
  0x515ac9229395e33dfe404c52c458b3527244af45cb72924ca3e7cbfc444c52c59e5ba2e45501245fe9395e66d3cca03fd2fc2c7dae579eec13e4ee47d171832f,
  0x7a3e17c754f50f58b5c4d53d32ccfa49f2ff6287fcf54f1fea7d242d5fe7cb2c6599e1dd82c59284e606cf1823a962533ee3245d2f18a66ac4cb7a8ff579f453,
  0xa9bdd1f1ea16d1fb7adcaf32c67a2a81a3e5a8ff4a4972d59622e9
           ]) (by decide +kernel))
           (br 79
            (chk 9 4 2 2 6 19 (p512 [
  0xa73d457066b0b1314fa529fdfe8913d4d4bd3ec4f4b690d046ba65fe2b6994547a94a669aeb71ae7fb2e5e2b4fb0915ba4e7a95ebd57e223343f5af2f4459f1f,
  0x88bf18af519e97c0c5fa154a35cc52332f45c455036bb0497afe6a294cd7c8b8d3d413eca4a5f1718a8cc9c7b9969ebd6221163eb2c530b79e99a809015f81d8,
  0x6bb7854b146ba2a7cb2cfeff0328ea8bac4fa48d17104918615b9965f202629f5ea4bc5be04c0a063727afd668cf314b71625bb341fab191c9c45dae57d96f54,
  0x45d5a222d73025494a7cb1462abc4bcfa8897ecb0f76b94aad93c54929162af7f62c764bd272987ca46cb1ae65a464594c197539c923162979e8cb444af2f62a,
  0x2cf0c591a2297659173e4fd15baac45194057e2025799f17928f732c16dfa80b3c7a99a7db045899660a32968b12a5227a99a57c8e7b271524651132c793e92f,
  0xd1eefb9783e96acf2e2f588cf4d59014666e8894f56e2e20295272c5149464d6b732dea48d3d66abc48e02ada224062e0fa9b94ac54649ba5501678c51fa809a,
  0xa4ad2f4b77b89129a60ce47b996a9628a9304cd2dccb58bd4589a240d199baee162cb29254adcbd7a99a1974f3f5833dc2a5034b8d72fc7360bd46b99e7ea06c,
  0x1370a0d3e032f3f511095678fbadcb4a7c94314ee68a33351528099e7ec5cad92f5246595a4e50260d349cc9602cd26e09735d6c7f97a2e48e4a2652522ebf2
            ]) (by decide +kernel))
            (br 86
             (chk 6 3 2 1 4 8 (p512 [
  0x2c491bd4632be1dcdeff22a8fc9c60eee29d1547c629edfe16253b14cd3fe2ed70cd3fc5ec543fa94de22ca7013a6bfcbd57cf6bf
             ]) (by decide +kernel))
             (br 135
              (chk 7 4 2 2 4 12 (p512 [
  0x8a52889cc68abcf95b9ec4661645d2914e4b1cd9a25d966f08929ca12bd6e29cd13049a9ed3d29a1ec5b53addae286226830114f2514ea1ab33d0a76ba859b23,
  0x94d6c629827f202ada9ca9911465415366e17b1165c6b9eb4d9c8c1294f729f29928d74a46092f0b9eadc3dc7e57c54daf29143a7c2c6
              ]) (by decide +kernel))
              (br 72
               (chk 9 3 2 2 5 19 (p512 [
  0xe65867a4f1116f1519f2503297c793e8da66b5cbe96e939fe66a4b395885bbfccd10aa55f829cd7678f7230953a93a7badc5bafc5f9eea524a3d96e5fbfe0289,
  0xf55b97ea70bd5fa8458b2d9a0c55392b3d14e2eafc29e7a5fd0c532bc3bb2c53addff0b1ae369234e46735c8b085abb2d275ea7fa847f9f666a5c7d9167f9e56,
  0x4919e8acd439a47410ee5fd0c33d8a7a86b5c4b24c88d54cf47e96b54a864ca5f4f0f95bce5fe3fd5ea714b948bd9192e538990f6975f897658f522e45a5447c,
  0x4944d469a4a4aff12d495295b952d724b018aa84919fa688fd3ec8b5b8a12c47dc462e5252511f67a46fd2b6fb3e59a0b12fdfa7cb3c9298c62a764e16f237a9,
  0x52581a2e7f83599f5b1af2917a5bbde460ff5f9a2cf4a5f225a7e9aed10f67f96efb18a3d5ef174b867b44f93fc7cc963e35cff2bcbd0fa525fa9733e0222f49,
  0x70f75b95e9591835e7acf13923efd3152a294eeb727b15978ad9eeb72d24ba2abf22acf2529ca2a8516eaf8b93d50c8b99f39292795046797e5797a997fc044d,
  0x5297b4495528b73dccb35cb14bbd4948d749d37918b12dd2e1eab733e22334d78b86b8cf4ac94f57fce46ba4e52867a54775b8679f4971dc6f19a7a8eebd2bcb,
  0xd14f63e22d170af6bc8cd13e53a950ff4a8ca669a219e8ba467d588c53fcb15487bb5ccb5792913d5adfe7d9ef635fc946296e0f66b3ddae163172dc629eebf2,
  0x234be3a9f457a4e5496e7fc5c2fd9e3196e8b1171ac7d2a58a1f29198b494f481a2f5535e4ed11f2949032a4bd444ff9e8432bca925c67c9cff62857b5dee24e,
  0xff2dd1f07b
               ]) (by decide +kernel))
               (br 156
                (chk 8 3 2 2 5 15 (p512 [
  0x944b3424e7fa22c1314f612ebd658c54052115e28485254972fa5f29206809ae891a2408f744a2c91c956e3fc458bd346469487f9ecc1a68a147d12b72bd4ef5,
  0xf6d725acf35a94c8e4a1ec3fd0b20d3c2f34d80a167dc643d9dd4233c1932cb72751f3e44f6027da3e32e164d16a9a9354963e45d2f4d50b35d436b0b780a172,
  0x4d8094319553ac4950a71a6dab714ebaa4e5baf44496293b2e7aff132609f60cbaaaf458ca412eb15389765d3602264fb0b1a495e8fa6aa732c4ca02958c87f9,
  0xbb9594d445c449bc8c40e5288ac4b5252a76794f3ed1154d4148d6e4444f60288ade5e53d6d16da6c062ed70d21f432f0e67858cf5b48ccb5258f8a4996b28d3,
  0x2825366e
                ]) (by decide +kernel))
                (br 128
                 (chk 9 5 3 3 5 17 (p512 [
  0xbcbca6a4a7ac5c7ac2cbf9ba242dd5e6587b2dc56e52cd0cd91abcb62dab716f1722f2f053daf292bccb58902cda68a6a7b492d28917e997f963565273366f41,
  0xde528a94f14d16e4632e5ecf2dcff162a583fe5f4d4a50a81996fb9e8ff2529eac49ead44a9a27d86bb4adc345ea7e9f74929265c5686306cf2d43aadc525695,
  0x996b8b733d4a16ebb8fd5e565492859a3345099a971fc339ea66adc6f978cf1e5492f4a4c562e2dc66c5caf49d7e345492b33d85cdc3f47aade92294bf0977aa,
  0xbed551ae6587da9ccba4ac41dd965f92a792aec0a65fe08166b3c7aa5e165a45b8b79294e689f729129a7a430b3fe873d03ed34950facf24292a32a10976096a,
  0xe3ca9a7dca569928d1133258ad0ca6a4214f7329f555b9f62c69094d3d8955bab22dccf454a71e4ea53ccf93b5e4619648cfb5bb5c409ae7db365e52491a5e3f,
  0x499660b3c23529539167daddae45c94a42a73ed9a29d4f2a74916e5fc85ff4d302ac94b150a6b3c534beb2a932308b6b99aa5246534be3cadc3f62efb948771e,
  0x3056512767835eb7755a56efd0cf669ae182bf32deb4b16e658a4d3e321629
                 ]) (by decide +kernel))
                 (chk 8 5 3 2 5 18 (p512 [
  0xdadd1594cbc3f6923ecfd306c1344cd948b125efd8a811267adbf43068a9eb496289d2c47da26526b22aa0a86a75b92d4d54329296cdd9e4d496a6ac5495ff17,
  0x367a2c45052f1f4cbfc205159e9a2a48688d15a98a4ad64524ea52c4462a1460cb5fa2d4c17f9373ec7ac8d1513d7e9fe3f62b4d26e2db3d6e2a6fd05b29dfa7,
  0x21adc88b3e6f231498aa3e232a5a92cf5366a1dcf51f692da511a194b24b1fa08a912322d9e8aadcb8844a9d2567ac4538fa44a4ab51195a56a628f24852554d,
  0x4a94316c978185b25dee2848b52ca949515444a7629961329752d6250d3d24a53d4ca0a9e8ab0f6b5b9f7290fbc7888e1d9e40d11222b72cacfa7813b04cd222,
  0x12e938892856a29f374585b4d54ecf27a
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (chk 9 4 2 2 4 17 (p512 [
  0x36468896317ecf978b293d4e69a91b3dfe296a1bd4bf7bc0d6e4dc5ba5ca92bcae97e911fc4b56e1d8d6ff25e325015a867afd22cd048cdd213fd7e57d3e168b,
  0x5e3de2253dae7fa7e06274129a7b14ff7a99b2335c53d8356e46679ae454cf246b1e9cd77fd0c92a6e94a5a294b50b59e98c4059696b3646fb06bdae7eaf8af3,
  0x909213fe56a9088cf5656bad46bc0460d9e91b2c7a8fe06c88ad44a542cd67895b3dfebf1feaf2724dd833367a2d4cd6786599b3d05265a9cd3cb593b3c93bde,
  0xceff0e618dfea727e462467c883c044895b1528bfc33e86bf1ea678e643a5ca6907808fd62862d364e29b278a99e9f0cf4dc66a5cb591cbd961feb10954f5fa,
  0xa3ec63509a292c9c9191227b234be0262bd4fe9f09f25d9e65cd63346798d4e1ae68ad48899afd1fe678f733ce6bf11157ca5679fe3fc4ad6a88b3cc6a7a1895,
  0x287dd3462af6de35cc52c49b99a6babf073d152588b16bb3c49d2216c265226b578d11e4fd4bc564653c91aa71124a6297a40d235784154bfc298c63ec4aa64e,
  0x437fc555e132f52bcd72c666a4e46501678b55ba167a9cc5a97a2d6166794d2e870af1ae2a8399e4f52f60d1f3fe060a6d6d259cb0660e5f0115e5b97a3ed626,
  0x2857a36943284b5858b74eb36469706727297bfd420e681ad4fb0b539b5d3a1acf95359a41dea3fc16e4ecf41cc98ae3f99e7315a535f8b1bfd0b1fe85be41cd,
  0x2ae1acaba0e6731bfcfeaf0b62d5ae0b6998596e25eb504d5a8fa2bc2c3796ef535c4bd215ab3ca79a32739837d8ccf298a7ab4af344b71522b4ded716a54c9c,
  0x1fe818a92645f12a7f98d0712c5b8ff2dca26b9190b335f215ca65cd5f0f9a597e838a6ff42ce6
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem c0_sub_11 : ClosedState 218 (0x2000000000000000000000001800400000000000000000000000000, 0x23002000007ff000000000000000000000000000) :=
  (br 133
   (br 73
    (br 69
     (br 135
      (chk 7 2 1 1 4 13 (p512 [
  0xd4aca32fe8a25cb37aa1c7a98a30cc54e9033d8be3162a5bcf5449557ca44518bf29cf662856b15198a87b4b87b1fc8759abc9fab228d562b4b3255322bd0ea5,
  0x9bd74a714f1914f2b27e2756e1f8b79b83aa8f1da18c79585bacc5f54946c325694a42b796
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 24 (p512 [
  0xbaa51216cf62c4ab2dcd1314518a32d63a8ca247ba683b2d43d4ff5a6861dafd2e4dd4a2dd471eca28972de3a96a534359805e86b30f268a245790e4ba94d703,
  0xae5f0c72648e55a962a29c3f81f5ee3f0b94ebf2dcf6314439febf4b8c90bf3ddec61aba5a87b41c992d66e50d2e1fcfd66af16a2b4b12acfa62850ad44dcb73,
  0x1d7ba8c244e24a937518be2ac344b15f92a4f0e24b1fc056c868e95bdd3f5f97e0e32435a8ca741c4cb0d4a18a589f5190765fab431cbf689c47b8518b6c31f8,
  0x19dfe3254a5a52d444259fec726ef78ea5c28522628ea34495528ff3d85388ebf2ad374491d19c758a9134d4a51475f9f61d58f4316e61cbc4a51561cdc9ba27,
  0xcfb9693d4ad37b993f31e231d23ab188744e8e95a0e41cb750c2de231d9f82d6e7474fdeeab1924bd3f2cd4eae8f5285190c7b59f65aa433f16ef7668bf16ead,
  0xdd3aad15a7aac49599ab55f85b30e7d91c61806bf15a54a24ae99a7da556e256f544d4ef714a4ded64a6863a93a2cd52166c73de7250cd1574529665bb1c61bd,
  0xcc82a5252932c319a7a94a879b861404898e624519669131cc7f291d49699a9944b1c238de0ee88ab539438238bf4344cfe264b52569ca858e4a92b2520bf6f4,
  0x3a9922d4da59c4c809663aa1c9096689a8696bfd7e51d6361c538f64c99a5096abf958a10d2bdacc6b2f6b18b32c5637aa5b8716658afc528a15a9623d9dcde2,
  0x484475bb344885b2450e3f85b5b8a2a42ad599f6a90bf61e428aada5655d28e7dc4ca5a48564ffb8a1e22b511358c873d57e59a9c10d151eca191ee611c8cb34,
  0xae33a0ead2dc5b95b370fe1f473368f6f5186ff17eb129421d4341d7e528c35bc4c1f4f556a02b30c31f6bfa38c3574fb438b34666e
      ]) (by decide +kernel))
     )
     (br 81
      (chk 8 3 2 2 4 15 (p512 [
  0x6c868625a2752257c74873fe6e4649b9fe9144cabab65f1521e30d5a30cfb80880b1ca1becb5558d11865f9eb1d43c2fe5a87c643b92b0123a80a25323150ea5,
  0xbcd13ec63a26997c90f31c7b8fb96d34899fef90e6794487fafcfb29d1f2dd2e7b27a10e4ccb535618bf3edfe4d63a899591228ea272d4a496ab50f1a29ea525,
  0x8725ec614343eeb29475ee56d87157ad9f2d13ec999691d44c2b69aadcb57e21eb72523aafc534ab1c9f2d11eefb3ca24475ea898bf4c91350cf75390f7d8f72,
  0x40890a52c33fcfa4159a54ab4908abcf6262b5fe66a8a9112f5f952589563dd4e5d4b74b4c7668671e4fb7f8f518f1f4dc9bd35698ea5c43cf98fa5e81865cd5,
  0x10f192872125a9490f8cd1443862b1cf73ac4c4a902cd1a24b5374e4ea4f61eaf12a264b5142c73a95eff12d50921
      ]) (by decide +kernel))
      (br 135
       (chk 9 3 2 2 5 17 (p512 [
  0x9eec71e495a3a910b663aa586186b1a02cd3dc3ed524c9565aa14e63d4c343a243ecc314e8a2ccfb206399ec534c95631cf72ad1e23c7d29c5311eab3ed0ea5,
  0x643391e5389121be55e4e535465ea0fb5f942cd3d52e54c30c8681cfc619f67911e264a725abd66870b51d4993dd9a7a8489eacb2dec625c8ebecbe1eeb51325,
  0x8f5a9ea2527b8f2cb18e61a84bb9dc3c9ee8f1f2954c86d15e4a9ee8f19c8c96e7b25d4e730958cf557ca2ab782a8ec4feca36aa4c7a28c72fcb715a8cbe59a5,
  0x3dcbf2ad6a25cb30b67b9ed4e19a7a9ecf925c55ef6b31f2951861f8aecf9ee8f4cabca19054d5294ac4863262c548098a6d0c782a3d8646482956ad19a82a84,
  0xea9481fcc78eded43599f227aad314a1c06423162a18f7b2529abe45fc549aa729fc863229c36b1d0395b0c638ce0b6677c9192cd594762a166794791920aad,
  0x2e659b343d99659a642c4a12cc6396e599f73f3dd9a32cb37a92c25cf96687d1227a9d54e474f507d2ba5d3232c65dacbf63
       ]) (by decide +kernel))
       (br 75
        (chk 7 5 2 2 4 13 (p512 [
  0xa22a4485b5aafdfe0be29ddcff26ecb20244a32c718eab2be3a1ea7fc0d669913d4fc736694a7fbec52a423fcaead6cd4167e4fc0ba0f632eeaf15eff5f966a7,
  0x404ad202828ad2864231caf2c632cd20e4fca6378bf2dbfc50a9454869326aa448c98087d284579d4ab8c94b1d13faaa7a8c8a1232c73dcafb191932de
        ]) (by decide +kernel))
        (br 63
         (chk 8 4 3 2 4 16 (p512 [
  0x54563a89856a031d44d6aab27a9095e09e489fea530e063e4af21cab40cb60af2857e5b32d033d8a520e5a8f631d578718e6f39a64a49a21b47b297462550afb,
  0xa9030b661439bc50986658a125e90bdcaf7c85fcfc9fb1cf909b32d5a4a9eaf7368af3dcc39ce0e10e57ca4b5528af26ca50b561a3a57ab468a862a7d23e17ea,
  0xd127f1397889b441dacccb8f955454d10c7689b4a58e8abc14619fe8e96602b50a16397e152cb2069b6185909a6899a39a27055a8a10cd44df2838da4dbdd033,
  0x63c4c63a061b5039f854b1e2a52c744b5295689ba6d66106a9206b33682f96cb38a8af40c834789b8084752b0c21e7a3e69a8295550da244ccd50863d553d454,
  0x2fc63cfc57c7d3932c54996ff139
         ]) (by decide +kernel))
         (br 129
          (chk 8 5 3 3 4 14 (p512 [
  0x554937638af3fe7e2cd6b20d327b13f7aa8a3448f558730bf8e9fed12b4f518f010e7192028cad435a44a3a865a94368a028cc853206f9592255b1ca1afd0ea5,
  0xbcceb31861631d4669a284ad17e63a659a47d110af1d3fcab0bf9f89597f3f8e9ef4d2cd6a23a2bad4ab1c5220ec5b26cab119619fe2d63b4d0ceb354a243fcf,
  0x11d2929bb0cbf23ab530e61bfc8fb345faac31e6e23ed628447992af202c75a87f9eb430be8f15e27a1d321
          ]) (by decide +kernel))
          (br 57
           (chk 7 4 2 1 5 17 (p512 [
  0x56ba6892f154af6196ea72ddcc5a889294f55158e7b8f73d54eab0b619d6a5591e2145a95387468c730c2b4cba193695e6c53aadee6f19a8e8a5474cb48a8afb,
  0x124b512d864ad3950c3db346194e8a8f66691252d148f986ff11fabaa6b3a5f7b638c73346399a4492dee24294d0c5798f1510e891ee578f65
           ]) (by decide +kernel))
           (br 87
            (chk 8 4 2 1 5 18 (p512 [
  0xfcd195919909058f90df211925a056623c688d12fcfaa188c8b2813455a432ce2a464ab52ad4a1a0e07e5b125076185f8fa2fa3e4796cf607d5fd8d4a55d6699,
  0xc481538639d4f94f463ce5a21d4639865396e2a0fd071ac8296238902a70619d4c747cc29eb464211cf703e62b1c1fb0ca7489f48ca567fa26414c9244d11a22,
  0xbd2cca54a4d61f25b086098f92d97cea16c2d97f3f4ac8e9eaa2cdc698296310c7c96c6b43b0c17e5b3dcf6839635287b59a9c35af62198e2d8f92cca541466a,
  0x8f87cb1cb7132c623262a3e432970eff24263939a697e52a2b1d20e598f24acf904783a73550b74323c3cacd7a27b3750c3897e2d85b3c8c4218b7393de520b6,
  0x2d98f3f17eaa98ea6e1c5bc7c3da86
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 20 (p512 [
  0x595a50b350e0857aa9c993444fc894f4ad94b343d56227e8aafc8f2da748a8a1908346434d2f62666a3ab53e93f3d4872ae5fc4d5644c2fcc321ac6f52b54af7,
  0xa59a26ea2a7aad18653a5623e7b3f0a94f55a2a4a77a89d2d4c747d363a4bc359f6508be5b25297a7b7b18f450892dbd45096a6393653c4c31e26379816190c3,
  0x9d7a8569b53d2844305f4467ef50b71348967085245eaa7a28bd2224f642c35a89f9f6ad4e53725e63a73450ad5ce5296bd52b0bf95c4d3610c3e4ad2d94221c,
  0x90b3f1129694b6327e29489b1a444c9e57e225112945bd4cb30f544c4d571d2de839435264288821ab62a1bc9d10e264fc88a529c853c1c2da2586c708f41cda,
  0xc219667c9e43e486919094930ca4a33478a9f44e521132ff44c3594a264a11ac7527e95985fe89e1cde54c4c97a3e96a59a6d432722cc7782b0e6e06890ca63d,
  0xd17b12c862dcfe6ec30b69b919669394d52d0b7212c71f455fe3448989a6430ccd19b1f44e7e133293444c9a339253453c8688d13c9452ac063210c2d85542cf,
  0x484715404e7ebf61d4ecd16a3d4b619a757f8b5086099dd0e6f12d2864e4794b51236a2a5bb98bdca44796a509d459a1c3c8b3968d787378b790c25850ce4b72,
  0x2613d2b455573fc339feb523e33a9cb64fd07b1a6c8394e448bd7f882a52d189a449f85b898bf7f8670b6ff5aa1c2ac86b196a19d0143a94648a550919329194,
  0x2a4ab226b1a9c54ae2ff27e7fa
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 69
     (br 135
      (chk 9 4 2 2 6 18 (p512 [
  0xd13c2cd6e0ecdf2916ec0c5c276e659c64b5a864dcc588a072b618b5a86c340c5b98651c65172568ba5c8cacdea0c58a98140cdac33d522232ad23295bd54a87,
  0xa29bbdc62a423f9ee7923c91a8d864ac9a92b4de9b19445ea2654d4fcb348d432aa7aa3258abc30e6a94c0c449568ba52a12aa8cc463aa5206598c71dd4628b3,
  0xbf2565faac5b986a31467b5794b53d2b13d4dd555b98695cfe0640c6945cb2a0688aac61a347b5093f0ab47a7f234dd17146c72fdea911464656e5991713cb71,
  0xb1c4a9ea8eadc314bec32cd462b4ab31cbf14eb3030afc7e3f966539473b96ea33dabc50dea81863a3cbf5fd4317f1761cac2dcab9e869224ab6183a96ef9144,
  0x891bd51151b0c628a23a982b596e414a12651e286ad264fe2fcd13d44a58a3f85bb04f9144476d1a25b91e8cc55562dc5b986c10652d56e978187f45d663dc68,
  0x3191524e89d25d173dd6e4658e7310619515449113d5194e96b284f52434345455c4481a22b55f85d2ac991d58e1574340d6b157113f8c72848b937819430547,
  0x4469eb315650d8e5655523d6e27e88aaa3cd3d671d1699ac5ca6ad6639039b85bd3e7
      ]) (by decide +kernel))
      (br 129
       (br 72
        (chk 8 5 3 3 4 16 (p512 [
  0x1986a32be5233d32439112b4a155a94b28c33360a9a9358095d2a4f5948a7bdd472867a936b78e8b74745496a754a45baae22203454744051d5b946cf2ad4a89,
  0xff5b9ee80e8e7e47567a78ab9584eafc4a9a2b728d0ecf17e679563d4c35b93f48d9a21c4d8d723519b4254ad246549fed15b9467b06898ab728cd23c8d130ca,
  0x13aad058abcb530cff47adc5f27a1fe0386eb73de8612a7a8e6b759e5e4f5493fc4a56e7bd0c58c
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 18 (p512 [
  0x4a6b4b2962ce32a1a23372ac3a95aff51a1c64896808ce15ecd3fe6e2b4c143855bdc5098a47a5d9e5145b28659aef47242f70ceff253370ff908da51b456e7b,
  0xaca196e658094312e6512e2396a36adc3f304ea2d4a196eb316e9716ea5568c3484162c11192e3296c2b52b6694a3711a95966329b408d7e5bbfc329fe7f3389,
  0xba5752b9fa9e4a51953d2b0b695d15ea2ac5753c5b91e9b256a7bd63a3d45aadd4a2dc6f0cea7b3c5b8cf2dcce33d1e7525e47a65fe971820dcaf0b93507ea1c,
  0x2cd92166671dcf716e7bb3c95a87298e848d37338b550b0cb319e59a3c47966af4c92b051c74f7516da95a0cc9559192242dac34ae8a1be3b290fe992ad5aa52,
  0xd4752c60afca299a7f8c161adc94acd464e5014d4a3a569cc65115a9234bd2b4469f3705ab3d6e2de6ea394d0ee8d13f94a6b6d0cfa5a42658092933e5659cf7,
  0x30afa3c8ceea31798ea42b384869a3fcbd6b28cc1a38b599d674f0b730d82548c33d47aa32cd3688f16c6d2327bde55da28af6345b4ff61c8d2d444fe48d395d,
  0x4291adcee16f0516eb147a5628b2344490bfc80a7acd979591125799f3d345eeb5055abc27adac3a38cd2bc57bde862dc8f11e27d6480d165e1552c966b77f8c,
  0x474ad524a523296918dd2116e59abebb450b74a932265622928cadd824ac5bbfc9b4e9b46199e5896651c6197e59c853a2cd5e0d6aab0cb3549fc1f92148d6e2,
  0x1867fadc4c929476bacd19e61a3a32696a927af7306958c34ad438e850b3c2c566678dd9a16f232cdff2115a2b5422dcb3578b31dd
        ]) (by decide +kernel))
       )
       (br 142
        (chk 9 4 2 2 6 18 (p512 [
  0xd6bab5cfcea244a5574c327a7a942f74645683fab522555867ab1c8c95a7bad4588f57baa47a9ee3aa5c2b4569667a7a94763a8c2c519509ea4792a5babd5711,
  0xfca3a7f434dca3a7f192c761226acb46732d0a92d67e638b31673f3dd621eab33d986554f51452cd6290cfcf7528953d49bb1d635186797e7abdc8a9eac72fe3,
  0x91decaea873f59895a6ec74fcaaa32fb45d2e50d231ea7526e6893294a32a3a249bbdd464fcf71d4972dc7b256a188f50d8668dfc94a33950f57bac68ca8d5e4,
  0xb752b1cf711363844d42c73dd865c5174dab49f98ebfa68d15fc5bafec351d632aa7acfe863dcc304aa24c95283eccfb3a8f4348986c71eea95594748c8ca26,
  0xc2fbd5465ed193d47a94f3f59abc30cb304ca2b3f3f93f538bf5888ccfe527be055e30cb31ec419676b50c917a8f7137638b39f94f7bbd672a1061b1d17a28c3,
  0xf61dad432444ba8650d194dd8e53d477bce42195223c3f3f9ee0a27526ea39fda25f9150fc63a3c7d11f554d8b72c4f70ea8a97f813d556455354848a94b633d,
  0x4dd872fcb125ca9023598c72cc8
        ]) (by decide +kernel))
        (br 81
         (chk 9 5 3 3 5 20 (p512 [
  0x7bd6fe0ab488ad3a89bc569e56e8ac32b647c4e8e29aa3d6d6b1ea91a8f4911e56c0323e8f3d22615e5895b2320cfbb7a2f431ea2458667cdc33d86a1d3e72f7,
  0x8c3b94b3d96f4d18e990b6872228a90f377f88729c9ca6e96be448a8e4a95aa529f151813d4a59a93996d8cb38babc9493d4a6861eb2d9b93d14396a5ea7b0c9,
  0x52a86770785285f1dd8e23d1d56344b7a861dcb326aa7a5d1d4f3d82167a468a2cde5ac51ea8982a8ca54aaa6d6e15ab32dcab44c62966c714f634394750d834,
  0x98653912ad979011228095b4525acd272569a2aebd66e30c5699a4a5f64c9872d11294a6ef518a4ca15152ba9695a4dc44eac718e3154312219d2c3ab1c47a38,
  0x83374b56ca4102bba255b2da1896d8e461ac96b34a4a2313a392d07e4c90f470d743096d36964cc8dfe58c4c90ea38ffa4a26910cd29cbdca5eaa4c0421d6268,
  0x49f264ccebfa3943246b729a679ed2f53bfc1dc9bbb89b5b8f6203294b566404919a99e454cdd0c3b92268adccf2ce6e1dcb75589b14eb71f4772b5fe8712d56,
  0x2f1396851c773795646b0c2258655c4d4208d618f7292accf88847a9c9494a89936b7252bf7aa440f6674451533e6e0ce834e47da7250eaa7525a5fd356e2b44,
  0x6626ebf294f64a54ead1361dd86056cdedeb68fe33ace3916d5297e679947b0f6a77a8cf2cc4d4655b62e9bb0e930122e89a6e1f2528d211c969ad142fd5acd2,
  0xab16e3e8b7445371d586668cd44e5a1299ba5eb729deb391865144e6329eb34a59687588d1c45c8b9127ce0c721d4889fcca23ca18a91333489454f55f8cd295,
  0x19cb30964da943294ecd16719d6e47a7b13226
         ]) (by decide +kernel))
         (br 72
          (chk 8 4 2 2 5 19 (p512 [
  0xf16e574d8f6af19e2dcbfb496b669522dcbf7b883add5e2fd8e164c931ce6f502be272d6895a30cc7508af80894a56c72fdea18f0723c63bd4a9678892bd6aab,
  0x1e2e2d42fe0e7c99f3f31d0e21d1733df6414cf1dc9cbdcc723536a1052b15010ee755b83bb15011d46b26e5fa1e0e1a3812b45d0eaff478314ea8f41cfa2c4f,
  0x438871dcb556912f710ec76187f986949ef3d186ad4dc4448479528672fc8f9f9ee2fc6915c8d06b44c4915479639eea52a6522d4a91073b9397b98e6f2360a5,
  0x5158a478ad0d252a7462a2656aa5ee174b72b58e069639064eadccf2a444cff56afdf63448918663ab461aa5372d0ad638bf25aa3b1d3f898bf4a4568ca38a1c,
  0xbf21c5a95a9b53c56aa4a515590a6aff15a529f6345371315a688a9
          ]) (by decide +kernel))
          (br 87
           (chk 8 5 2 2 4 17 (p512 [
  0x52fd924b51116f2131c54932d109abf16e63a54ea164f718e5ba864717ce60e49187921d867d0a5b0d8a4aa360216ec52545b8dc1f88d5bc84b11fcbf2d506ab,
  0x7991906b15b88f08f4fd553aaddfe9b18a26e41a94c1a18528feb496a82d2d1e4b60e226a7a6eb74d8b68ca8ad0c3fa3c43a9d0759c5c618c730c9a5a84796ec,
  0xc75690641483538c74847b3067f9ac9193f948f541c873e8a2cfd1aa7808870c27a8fd6b20a948d28f1825fc1caea9e9b97ea59ecfeb311e23c326469b9ac0bb,
  0x18506144f99cbdc838ff204d64a54a4cc04aa98a3146b0a262d0e421a30730532750a296a82ab4ea62a3c3ca0a0b87e23c3f484a3c55a25f9fca28949299fd14,
  0x4568aad20c2d90e40aa441e8aa50fa5f98a4845165296a426156864c1529
           ]) (by decide +kernel))
           (br 75
            (chk 6 3 1 1 4 11 (p512 [
  0xa123d4f246b729cbf1624b59a5fbec7f99a5aacc2255a224a14665a264873247d9d5fe2cd6b50deac710623d6e5397e7dbdca19eeab
            ]) (by decide +kernel))
            (br 123
             (chk 8 4 2 1 5 14 (p512 [
  0xa9b28a337432f29b19afb252829f58e4e891bd44d93a96d344d9256e31ccd588cd31d4f3910e5487d524876387b41d7e29c1cd9e5ba74a97a896a2aad1d586ab,
  0x651362aa4112c725eb54855aa112d48c7d56a8e2b4875b97e2b2ad66bec6698e8994e44d7e186b9d2490c4c5bd3cb391f3d1867ca0e31cc39693d90dc42bcad5,
  0x63d0cb51ea5b4969eb43569a29d03d686c99692d444cd1f55aa5121569063254ac507f358b20aa7ad0d5a5
             ]) (by decide +kernel))
             (br 159
              (br 102
               (chk 6 4 2 2 5 10 (p512 [
  0x5ad5d2ba958eaa79864c9b48089ab0e52899fc3d55a0fd9568d6628ab32b5f63d6bb2d17e56a5a22491a0294d7494dac96bed8e405235a9013d4fb4b4fea1
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 19 (p512 [
  0x291a5093d889f4b728e274b55690795a1c90a8e959922247f4455aa55592f53d2b344a19f67725ea3a3291890a5ebf2ce7b112724da568cbd482a5641a854f13,
  0x6d522aa9ca6cfb2cc43c44aa8874ad054e69288a856a28f4930ea11194eaca64a9a419832d115555474e9f6639372f0da5a93663cad7e0ea3b97f070ee8f14f4,
  0x214ae9e12356cb5114e451d3991a96c12723ba229dae89c8296fe479fe4dab65ac7275f6224c526cb316e598dcfb10e3b9366889b2cc93211471dd867f0cea19,
  0x90130d824e90e6d25a94a227f7aa945696e0ea3fc8c4156e418b63f90e9d1664d9325094a1fd062db04a69328290e2dd2d30f4323d8e4149ccb5834b61888a93,
  0x42b5862b5671128a3698f197a8c726e9aa5a7dacc37b369b7fa1c3c85ba0c676795d4c8ad19d0e192958ab2e95b210fe60952649e58615ac329caec451918a53,
  0xe273054f4bf222516529aa32b37ad3ca29423b9158896b2fea7a8a6f2b32d0c74deb3110c28195833a5f2b2ccb6a5745a39214447d2b2b6d3e7216ec32cc95aa,
  0x863bb0ca72accf3faa4286924f6221432844995ae34955519a28cf16250ceb117fad4315115b942446ce16d3bab60e28acf0ad618cf599f74907b67a224ca85f,
  0x3a912ad2cc97b04f226c598b353b3c7aa652a575355ac4d9d49958bfc88a8a4492b16c52657453b99e2c45b99ea6d1467932539a3217f8b72d6aed15ea3fc33a,
  0x8aa7b1103fd256d5555a8c8b32851960d1422294d2c50c1586ae8a3a6e2dd8668c8d2b1871960888a0d014a52b06d1fd877b4e9552bab353bd45145993e42608,
  0xb4a842d942c71a26292b20d422dcee691427d2c28c949
               ]) (by decide +kernel))
              )
              (chk 8 4 2 2 4 16 (p512 [
  0x512333cd4b7d0c4dcacae891d0edea3cb5fe1ff2344cb19feaab0cc597ce4b6a2a2870e96a56445292da32a476f4aeb21952b2332d6682255a2bb2f52b0deb37,
  0x686d1ec953d47a9a23d4d1a49fca1a264bcff2acee30e22896488398b77145838c3a3dee572d2429a91948d132acc3b98c388a927a8cd3d65a51d2330e91d34f,
  0x4450d7151d2325311568ada8ec395c546193250d1348c3dca43911148c9b4710e6194b152221553238902751eac525eb7ac61fec33b889a94737d9133fe22895,
  0x7f8ca514a48ad8c98d94d2d372f28e97ac6524ff90cac48cfaae992949293ed5d4bcc948c97cae8a1f6433512b7a92f12f94d152b568a1a5eb1d15474d52b46c,
  0x12328aa5d0ca2a865ee9228499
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
     (br 75
      (br 142
       (chk 9 5 3 3 5 17 (p512 [
  0x927f5329a9fa3f0316a539f6478c74fccf95c8c8baae47acd3616e6594e950f76596ead0f27ba5a53e72f50f3014887f29c48adc39b3d4a2a4952d4b745d5eab,
  0x7ac95a92d43df6161a186f479cca35390f5b8b72bc5e9427a95f0f8b89097e57206399bc7fa8d32b30aa9684d4495231cf232ccf4c90f1929918e5e9f4be1d4c,
  0x5b9ef171175f9529996a8c1cd024a85708a8a86691a64f65b9354dd232d44b45cb729d36af081afcfa638de19c5348d4e2856e2bd1f3f20a9497a0d2bd12c6f2,
  0xb3cb74f45bc3ec65f833d362fcdcb71eb177b8bd3269ca6eb73ec7d22e3ba067dafc3d8dec717e9ca7a993c89ca1e5fc5c508defb14299a187b284893dc2731f,
  0x34f15a80a6522cb1ee2dccf18e7320df63245fa74673dd6a3dd4e3d62e9b15a5f8f71ee7331c9b7d87b8fa488f554942cb4c863a6d4e7b0cf8f8b7878998189c,
  0x3dd2350ccf0992f55a5b8ad284339eeb50892590237a659a2aa80d8c73067399067bbec556c67ba5
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 21 (p512 [
  0xa8d6cb1ec3586e48a6cae2cd0f438f7334770b18c8ee9b13ab319a59a1d6a0e67facd4e2042a4ae43bd47f90eb34c866acc8321e2e2d4b745c15d325bbd556af,
  0x862d8e640d0651ad4598f640d0631d467d7f8b340d0f2aca37a8449eecb142a30acde4a9598b35194af5083598b351bfd325cc53632f525a66bde2e871962523,
  0xb74d5391425e9ea55c3e2e3d49f99a33906fb3251796acc2dc5b3dccb41a86598ad243012433d16663a7f193dd6a17e65a0cb33e8b731d461cd7b58ca30b781a,
  0x8b8ad29e7333d32ab192414572f56a27ebd7d881af4b71bdfe4a51915aab7a8730e6f507311acd9f95cab27eff5387328ccb0da5715aab06b39a06324deff4c8,
  0xd669ef1717a7a9fe5f92299968cd43cbf2868798e7ba9c4087519c834550343cbf609ee7d039bd59e6394a284bf7fa64f6a315595a464ad292f9235382fa8d0f,
  0xf2fec614e63a54aec0c31eea56ca131cb77a8b59025bd6d9b3911f5bc3d821330331c7326c4898e6f246639325fbfcb73c84ca2ecf2ddee0df4347d373dc5b8a,
  0xc523142b72dea9b1d36ff08ca42b75a8f6638de7a81bd5a5fa65970317a7faa690a2a6587aadca52fe1e3d499818bd19a3594a4792cff15b9ca7ab732c91a6b0,
  0x4ca9f0f91b2c538fa5f89e899b4a465bc3d962dc97a8633cfcf77da0cbd886a793629e7db2ccf2dce67b0da5e8f627296ab53215d63a325fa2f6348d36f50b62,
  0xcf2dca79f6a98de5bcfcf715a1e52d638b79fc8c2b45a95a570ceb7398fb2d4
       ]) (by decide +kernel))
      )
      (br 142
       (br 82
        (chk 9 3 2 2 5 16 (p512 [
  0x5558615e430d3ad10b3345034b53b1945419c9520e3268a2459e43014c8bdaa6c1ab35715f0f454f715790a9a8a8b75ae07430c1c662ea19894655aa7d1652a3,
  0x6cf750e6f2925a4b458a6e96c5c81a8acf8c9174b4cf20634d64f23dc45d2a7acb5155492d26e4dd87172067b8ce488d141b3d122323cab4a92445f8f2b4a333,
  0x7e1f661d0c61cfe5a5d52d40c61d0c80cfd9a3451927eb59870328b0f54868c0cf550d3a53dee214c70c33fa7e4e87353acc40e862fe7e3dd2aab5791719ac32,
  0x43d0114c7b2dd3a405133dd6a40444d21688e26920285061224d2951f6a14892144c50e5af5465521ec24602406572144c4ebdc7ba555eab1433c9432cd5d30e,
  0xcc75ec668cd339ee299cc8f61831ca94a9cd6623c2a52a5face0633d4f3dc44ad67ba2b3f4dd369921ea3a429fa9a1a2c94043988653a192d5b880c84bf3dcf6,
  0x57b9f65994f5ad43879454d9439bc5ca78af7ab0220357909172e681b3447942a2a2e9b3ee565144493a57c652128b599687f23c8b99eb326e6f4d091a9d0f3d,
  0x48455d3f39886b325691a6c61937370f55e54f59c0c61bdc5f93
        ]) (by decide +kernel))
        (br 159
         (chk 8 5 3 3 4 16 (p512 [
  0xe5e8434088cb1d565ec30e1e9d0e6a9242af4c885555192bb0f1024cabd035a815d375ed5f5740cb7a783dabd155ac4e4c32be0a53cc3668af1eb5d4a9cd4eb3,
  0x27550e65b99f1f24258a2661d0d6a22481b44952ba4f5231f2aa8c96e3da855231cb72864f4b55b987231431557858c0cf716a61abc68aa51eab041a74a126cd,
  0x862b49b03cab4b53a9925e9371ea9d2d4de4e5422d5124cc151347b0c5399e5f96e7b91f14f5544c5092b48d3689b4496aaac314e61c658e2065e8533ed9c58a,
  0x5f867a753daa8b52321b51556a6cfa5789d106cf4542dcf731c2d4da25422aabd1dc8c89d7a97a7d0ce87a2a7ba85112bd4e2dc9e84b91abc5e8c72beae88a9e,
  0x8c8b136aaa8f95eb50754047f91a6ec70b55b98ebf0bf48d8ea709591b3c4c96b9e942f70f531c91c0d362d5031fcad
         ]) (by decide +kernel))
         (br 68
          (chk 9 4 3 2 5 15 (p512 [
  0x507f61a8cf222e7317c9920a27546c3478b320440a8c1d2d45fc64c719648ccb4e98ef53e95b4a5a20eacb0f2688d14a6b68aaac9491e4e5a2a31159eb0d230f,
  0x34669e419e8e9d1872d28eb759c0c6189cb0d354eac620cb34a4a32ae81a3255cf74670255e5288b0e7a5a53927b5b2874d302b37a888b0d193d42ce32a11f69,
  0x68a6ca15ac8f11e9d3dd6a16a3dd3ac32469b07bad67a57256bf3e8ab30ca6a6c3dd6a639628f18e558be5fa8d3212255d525aaac6892350eea5fa8c7ba6e9e3,
  0x30d172a645c7db1eb7192321d4ffb0855b1df68bab40c56e665394a58ed19693d4b47f9ee8887d55b1d7ea32565368e17e4eaacb727a82aa4a6a8e9197ea3688,
  0xad18ab1cb1ab623f756383e91ef54f47a89a47a85ee344619f62aec668d6d753c9572d76311f4d6ea56ec60eac3639e432d1156bde8a31cabcf511137b0ab62a,
  0xe918b19eea723d8644c914047bce47ba265fcb556203453dcabaa7390b7374d86755c398872d59865cad3758489a469bce444e327a9a32d166bfa68732442fe5,
  0x2dca71973d1aca111e2fd4e2737d558f527a4aa456e3d5429d0cb4467a969eaa9222b511
          ]) (by decide +kernel))
          (br 138
           (chk 6 3 2 1 4 10 (p512 [
  0xf245862be2e53aa457a5a4b66e9929ea697ea18c755d794b457af3214a532256a3d8529146b0cdd52d10ceabd0f2ae87a66f206e90891bdd0f4ca23795655b3d,
  0x12d17a26e7
           ]) (by decide +kernel))
           (br 166
            (chk 8 4 3 2 5 15 (p512 [
  0x94c8a340c5f9f6ff0af689f67b1a323508cf50c679ee19ec345ceb792b32954903344f72aa7d9ed234e8d13eca30f750ef24ec8d5a50c4ca52c726ea3d5d672d,
  0x2cb72f5af2cc9196e6be6ea326ec7142b197a63a9c5198e59ab5ea45c4f54751a42899ec4f56331e8e9bc8da3392324286197ef53448195e5e956639a38d2bb2,
  0x81caeea48cb357ac6102335637558c5393759abe023dccb40c579ef37b0d142c4bd28d03599f620657accfb0ea59a1e539f4336aeb1a06a1166baa4681ab6323,
  0x55c2d6ba15ecb3dc0c958a7ab3238799e4ad995a64248c56c85673d0aed1d3d4a606b792187d0c2d651aa6993ecf6aecdc3dae608f
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 14 (p512 [
  0x6c3c4f68ea193d8795743cad51c853a28e9ba0a811ecab83d99c574e98e9907f87c5c5090f7a8c70f70f8ca9d5e33ca14a426ecf48d8e81b0c94bec57c5e5ab3,
  0x6a999c87db1c87a2e54a06951f6a7a2e9b0b163a644c94f8199b2655baba1ea33c9372339913955e8e5bc0c29cb7a78be8b9052738548d864dd434e4539f73d6,
  0x63dd42469bd654690b4454d8e65d9b19246f715916a5194f43ab9ee3de6f3d9cb3cb58abb3cbd15751a1e999e89923ca320663a6e6a12a519630f29f03146429,
  0xcf2a33de8a18e7bcac8198e31e57430acc05554cad33513a6698691a567bcf6425842a5a27aa534311931c7f40cfb50d142237b63cdc9bbde5a2dc2dd424cd64,
  0x4c991932d1f63cde72404d10ae273476198f0fa1a64958b79e89d3dd6a6192ba78c707aae757acad3354a6ba156772dc26c66b0cf24accec727a94854b0c9ac5,
  0x9cbec316efb9e84e9870fa1847b4501272a19ee6d5a8f72c661a870f538a1cf56729cb7a7aac64ccb31e42969613d47bc4c89c6431e335306196b793ee8eadcf,
  0xaa26204a116ed116eb51131fef258d02c32a7355ece49cb06344bd14e4e57ac360c828f53467254a8e1f431f64465a68919232fb13ad19c8c75166a4e4b3a1e5,
  0x82c852d0f730d7a828cbd8cf753d149b98e1ee9ed157a96c4461a6e5
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 68
        (br 135
         (chk 9 4 3 2 4 17 (p512 [
  0xa8710355894b2d9a1533d1299e96a54d3ccd29f0161923215172468bb0c4e96ecd51a44445199a92b1532945e8a2530166859a755d7a91919a7ac05815a69aa5,
  0x4e63b0d7927a88a32f553c94c5ca789612deb5b598571173fa32c35f9f45beda40d155bca1a29192acb316e598a32cccb6f7a89929c53acc59bec26a8c2ba859,
  0x949f68b9ea7f23d8624694b0d9a274514cd4a6eac30f2f5398fb2643cbd4bf3da8c569466687f334f728a48d293f8813d54f7561861a8c8f2aca6a6a8cbd58e1,
  0xaa4415667b9969d2ac47a2e6693a797a85e4f6b32dc4e9325098e274cd7b8cd3c8d182b0c5996e0f34f345174e95263bd410d9a3d4cd7b9b50a730be14cf532c,
  0xaac30cbf419235387aadc435987a9868329c61aadee4a5231867aa474b19650a237b3f83baac8cace074f0f25a87931cf7a2861a9c539422869eb36684cb3482,
  0x4ca3c509ea1e4c7478b52227aa9cfec30a67a858d86675b8a1b357e830a9284a72eaf52fd86b31a2638539fd1920c8f14b50e468cbd52b61
         ]) (by decide +kernel))
         (br 72
          (chk 8 5 3 3 4 15 (p512 [
  0x722ef71e431cbe23d86cf558d13d434a7501334ad52a8c28ca996a7a4e9fe2a4ab27aa2a730515643a571127e96ca58620a9d4d51127ead5a8ab25266afcfb03,
  0xce36bd56e7f9862269b1a24b6266692c2e8da1dd7e66b0c7bac4d22a4950f25f9b4a727a7a8dacd1ee7d3a8ff3347a93ad133c5f98e7d3d8cf1eaf722ac74395,
  0x5310d5622629aaccb35833501a29fe35b0c55b2c5699a79398559cd13115568ab8999ac34387d3fccd3d9453fcf51eacd196349b4508ea659ea3d9f536c70cd0,
  0x7f19653bd42d25b1ad8655c4c3ba94828ad29e7a509eacd25232dea528c32ae26a90faa792b8994a66ad4b18bf2dd1589a8a668d129dea9b29229cea8899616a,
  0x658da689cc
          ]) (by decide +kernel))
          (br 129
           (chk 9 3 2 2 5 15 (p512 [
  0x3888509dc9bafc9b1963da1c5fa8e334f09aad4a3146b688d275866699c66a0e022cc3daac99274b53359226c83187013248cb36560fe4795651b0c66a655aa5,
  0xcc9eabab17a93d7f866b2b4d1472d1397fcf63213a519668c8c917c75284cd2bbd4bf3fcfa17ecd31cb50cd8c9ea9cbfc7a9fe7d56a64a6a029a92b27264a56c,
  0x6c519052929e851ab4c5a2ca5111399fa5719618c1688b308f61aac6896a9d0c721ccb1348f619a27fa6cae26cc32ac4db245196aad5f9f4186ab324326ce50a,
  0x4ad47689fe15ab7c6451b34c31fe66cad6a8709250a8a7f8ea648c1274a2a86022a4ab9589c92ab7204c93fda23fd450da4ee543360a23cff3a88f4390cab5aa,
  0xd3a669527f0fe51cce478ee5d4bf35a8c4e4da13aab2a6524e5013263e16e40dd5467fb44464cd3de8a1dc8f28dfe3249ebfe22b51465ad4795a221945bce481,
  0x9589d65aac2b58e19d3a8f3345587fd9
           ]) (by decide +kernel))
           (br 86
            (chk 8 6 4 3 5 15 (p512 [
  0x748d4d22f15408f918ec18c3a387732cc72fe22390c761c55562fdfe142cd3d46693a7d3d83d9757d204a74384a6ba2e9dc810613b862fb0ee7d0728ac5d4aa3,
  0x9556274cb3d85396cab41c9d2a429d8e4ebd453996cd399131b4c52845499a53d5c539f745292b541bdc5388f29e4623c7748cba3dccb4b4f546a2244ca29f31,
  0xf6154cd4ccb466a263fccd5a8b34c92f33471619133fc2aada61cb5758aa1c3d5112dca288653a1d861bc94a8e918fec72d49188f52e267a9f44ea565aa1c83a,
  0x5fe9b290ea94894b0deb112e24a4fb3c894a3297b0dea14ecd2c69b390ab899fe3fe22bac548c86d2a68a7f8a9898739799a2cc8f3f8ab2fc029571931455c4d,
  0x599ea65d34558bb490b39f89799ac329e8a4ad13
            ]) (by decide +kernel))
            (chk 9 5 3 3 6 15 (p512 [
  0x867d8eec32fe9f4b0ff30cf5268ff478b347e5214253b0cb312950afcad949baac7571425397ec733d1450996162528e46514a589ac68a15ea52d397f9e602a3,
  0x8a17530e9719668c333489987753e9fe18a445564a56e53d6dea759c8ad8242adea7fb1c8f891b0453956c32cc94a32c7295ea524a53052347dfe19ca1246286,
  0x55e7acd3fc1675b2524b5a2b721c35ade8fb1ca7a58a72d80f2c331d835b9bbd4659ee5896f2ac9b334f50b77a936f7baa0c5353d63e2629a43adcab14e36b0e,
  0xd8ea79cbdc464bf669fe334ffab9ee12d25d1452cbf8cb3466a1c3365e9b9f54f0c3a5bfcea1f6b71f4870fac598a3375bab8c4a84771b54e32b0c969968faea,
  0x33d4fe29cf536a7432dea52a56a905fcf5864d94a66ad5062c6fb23c60a849d2261f2c33d592304c33a8c141aaca4ac47a99a4e94d0cdba9f5864bcab3ec7b26,
  0x33e4628c17a8c3314f53e8f552b24439ea619114a53d6092d4ad525a9d5563d45253d12ef3131ea659cd3629c2e8daab192fb1ea9b0c9948a79eb345f93d3351,
  0x364c94ec325acb978509624c92a4fd4e670a761bd4756694d2c52f23294a9a7a94ecd8092d2ba3eaac1f5eb2926593390889eaa7648f5325294accd658c721d1,
  0xaeca5350cd8ca524a6ba7d19a7da523aa474da5c0429c6b2d9662d4a72ac993a8ab10c6730e5626c61acc43ad49929c96afa194992d6de75a58a6c4d622dcb51,
  0xc6475668a52ac99334bf96cac2adea7c853b35493455d9492912a2276794b449996b249a9ea26ef53fd365584a8a794b345592a2cd4e619b45991966a5e7da28,
  0x1eb2d585111ea4558665264cd1eaa299648d625fa2a1acaba6cabaae261eaa2
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 74
         (br 137
          (chk 8 4 2 1 4 14 (p512 [
  0x92948d3fd5a3fc5f96f470ff9ca9c538de20d675717ef71fead3da8c45c33578f725a3126507638af3dd2d5f8c72bd232d9212646392256c8c7ba954629d66ab,
  0xb0fb2fd367b14b48c928c8b32dd19379327f8bf16e7f8a5abb149d272f7419233dc62b1caf3e4978c7919f347554ea27af7274a5afc94a0a3158f2328ea5488f,
  0x3d48f1accf392b696218ad20d5eb307f9197e1e4c11989fcbc532d9665e4860ce430ccb757843086c74acaf2fdee9
          ]) (by decide +kernel))
          (br 82
           (chk 7 3 2 1 3 15 (p512 [
  0xc3d52d05a549326713279599011327f315467b0995699240c7fcb4f5bc848e331f40c54946f5949035887aab503336029b08362a02404c719248a026b29deaab,
  0xf71064659a258578cd25a9c88bec57c5e8a45cfb96894b1dea43c993ed523144cc0cc915ec735acc405198b92929687c5cae9f5ea3455e7f8ff3d5014ca8
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 19 (p512 [
  0x75788face599cca2a4296c8c5b99eab98e31c774c95553a8c2b93253abdfe18ef51ac28d293463e58a7e608d63fd66990f268a5e888c760a7e32501599f6069b,
  0x85ee1ac5b8b32320c558ab16cd62cb1c47e728088cc7d67608809ac5991a8c559965f89cb04cb2fd46638a331ccb399f44cacdea52c63c8c4cacc8b9a24caacb,
  0x6393a3c92d59d479192983b44b311e5195e991294653aa71462de0e59c5deaab091cb4a756a025b87f5991923f010ea3da46910c19ca64a7a2e4ca0281519235,
  0x3da4483a4627496c1cf96887340d322323b88b453d4d13fd4621c40840a860287a9c19d0f53a640e64792e960ca6b1eb0f43c5d66af17e2af078baba48caf41c,
  0xaf58ba8c7b8c716ef52467fbec479f5961a53917a56be52311f29e723c8cb2de4654bd448df619d4eff5187faa49d06b67a8c3fd46879eefb0cf3e4ff5191e7d,
  0xb8ea2ae674de0226e7bb3ccb2fcde0ea80b3cbf43cf6f525a8092d234a98c8cbce64633642ff4c8812642fcb33796f1914240c041715766acf2fe964d61e56a5,
  0x2c1bd4ff182599bc7b8de4b0756786f7f8c12cd0143deaa7102fb2ae818cf7f88d4a50f7a9ecfa2722de47012ea4eca52d6888cce41d57e6598e6f17ea79ec7,
  0x7ab447d9199a13b1948c3595233dfe9959c0c3e59a3987ca47450bf60a46cd3aa521ec60a6aa118230523a5bfc3044e9a6d6274a94789d94bd491bdd4e4dc9ba,
  0x7d2a49931c4c87f1cd4e47d2963a2eb30832dd236587b1963d9fc67ad6c7599290c93994ba7c3d4ecd2460f26495a7310d66ff1a2548
           ]) (by decide +kernel))
          )
         )
         (br 135
          (br 82
           (chk 8 3 2 2 4 14 (p512 [
  0xd258a7264f60f5562cc2ad3a3f91ec31868c96b452528cab60628ac32c4cd19b0142866b1cc504b3396eb3186669f6831667b15e60aad424ac2c66a9bc65eb4d,
  0x865aabd565ac9a981645218ca8695d5e2e4a5014644656a8b94eaf43d141863790e0f491558f69d2d264ab28d2575d9abd46295247883518a3598990b380a328,
  0x5755948450d6bb6aba0df2945cc1a2f4314c314faa3a7cd42cd1950b34a792b4644669681dad11618c3519117d9192448540ca123c2a5
           ]) (by decide +kernel))
           (br 67
            (chk 8 3 2 2 4 17 (p512 [
  0x5588c13ec578e62fe671d9f6a12ac61aa4fe334c128c9e8ca8cabc9c83d9abd54eb30a7345ea15e54982a5a9c99598b37d8a71661954256b3447d6660bd5467b,
  0xcf5369cc464cdac83e94c29e329eabd753368a31c8bb0ccd1866898a51608c7119315119a9199e94f50d119bb0e2aa30f58b9f6618c33d4c1468c1284c8a3ef,
  0x834acdac3106564acb028ba574315e8f618d123c9d7aaac19cbd2d29c9f6a123295c44a2a3d8615f45558b995e18a3d13945289194ad1121b0e2a11e818ae5bb,
  0xcc1578608a6379649153cd4b62bc6f09d88942578c529d6e1d49d3ed1ef91524e89923d4e16d42c12d6278ce4797d06555354850150c5697e3f056c4652909ea,
  0x539474d5652e91940502274914ac62953153062206dea5bd3f22b5927a4f62b210a1456d65ba533722257d0c4e98a3e43f50
            ]) (by decide +kernel))
            (br 72
             (chk 7 3 2 2 5 17 (p512 [
  0xc5bbd4808b540ccb0f28f618cb7aaac5594528a4d5a29ec540de79a1a9e3399653c8c406468ba3d8609d37ab4a1668b77aa8c579467a85fbd53232d3f689f67b,
  0x5ba2f4b4194f4f5158632d9af91112dcaf418ad3f8794785bb0ccd65c8c152c513548d060925ba0ca7a58874f565871518a0faa14454e3f84e9e51e1f6a7669c,
  0x18a4aeaac312113d4d4
             ]) (by decide +kernel))
             (br 61
              (chk 7 3 2 2 4 11 (p512 [
  0x30c12bccea71dcbf5085995636bd51e2cc772568fa32f54e9f416d4e3ec60932a71558ca8441ab59a29c268f2b331c8fa463e93268a15ea2848ca42cd3d57ea3,
  0xa181a46af256fb2464159640d4348cbf2cd32f55142be9a2342537b22a859a58873559f6a71962fcc13dccd7a87aaaca7468b
              ]) (by decide +kernel))
              (br 71
               (chk 7 4 3 2 4 16 (p512 [
  0x633456184cce4aa8993454b47e72bcc044ec45170eb197a9e43d5967dbdc558ab45c5f232997aac48b98e6584ecdca72ee9bca47ac5ca1c8d864a4773dd56a3,
  0x99514609f2a1a46a6a2a284ada28c17a8c12654528775183a99cb0c2f4af39a0694a2e8facc2dd5e6194eab0ad5556f22a368d23ea7491a2a7f0c7568ad3
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 19 (p512 [
  0xcc7f0e71565abc16c668a6369cd86a72b8de31cf729c832068b9ee53d3c418cb91a32f51bd5614e50b0c6f0cb3eab3153e414e8e6598f2351829ce6c31bd6699,
  0xa2f5062c55866695ea71af45586246609a263b0cfa598b37a9e51aa32867c9598a833b348ac5d4e02c7cafd2317d060fc8a923a79eb473e4fe2b406c7e338761,
  0xd658647d237a9fd3a4a48cc54b319af91ea4a4d191a2a7ca742868a7abdc5586f618b37a9e50a30c509030108180cf44e4a961ab45b8cd4e98f1918e3fb44599,
  0x2963fa2a344f53147136b0c31cde41acc1fd86ab53a345b8b37a99a48c6f15e3ec7d96d2332d8629c2dadce6418ee334f51dcde81091983294e4a70d156a0253,
  0xa8440519167595796e29eb366846586af2ddea115619661661d98240b0d06af1dc3d5667f5083facc9ea3239abd5245cb50fe1fe2e63b0c68917464f27bbd556,
  0x6f214158645d564556226ec32adeeaf1dc0df053dd865ba9c4094e3bb35062329cbd54d0a737902cd29a2059a2cdea730a737883559f50a2acbf2cc2c59a6f3f,
  0x2eb342bd465845d567d2222e902ad4052325291923455213455e4f60688d65862f4f71f4a747d177a8731567db0cde7f0d15fd112ccfb32ce63b87ab04a90339,
  0xfa5b94e8515e5385fdb5023aa0c5b9bc15c659d481418df59246598ee5388115c6f29d06cd0de2d9963b865c8cc10ceb30a6a71666f41853b0c9ca6b2329e8ca,
  0x16d0
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 81
           (br 82
            (chk 8 3 2 2 5 14 (p512 [
  0x5948ad3450e44cad5591329eb1a8ec50c258ab62e3fc56d16020cf9693b294d44d5632b65a80c5dea911ea689524668e0ca3b906d1489033d56d0ff9097e0299,
  0xc642484cf067b396e9bc65022cc41a421898e3b90ec51943b9664d9f4f3011151846397f2f2228acdcf231e321b4773e46118eb111ad194ab46190a0af629a35,
  0x3d45a8c5ab99c5baa4af26e2af138b9f67926a9697d7aa0494952d113a10eff44d8a68d1c3693a339063066e1ea9ba536733696334af22e5aac68a4d434a
            ]) (by decide +kernel))
            (br 61
             (chk 8 6 4 3 5 16 (p512 [
  0x651c62a5ac0ade2633e8a53c997d8751ea994854f48dfe9110e4dd9e5f859a47394d40895b2908a568af90a6b5731d4e50cbf274af31d323d65a4b54b44df6cd,
  0x997ead096d3473a589ca8691a6b4b5394b19f4f3ec50982753e8c3a8e63d2d034383ac04a109a50a267d11f67bd4a7afd32ff099688bf0ab68a9f352de5288a4,
  0x1f1394ded6a797f1948d32f515e289028290e2428706726d4f39554a5bed063ecea10e4c98b4b05ea854e5b90e0c7ce4fa7aa9cb7aba0d6651d7f131ea3ecc75,
  0x1472cc608bf5086097e639f63223602a707ba5a80cde9a6063e47d019184068a9cc7d4e4dd1f48c1d65291d3c8fa9cfa405392cc4d94e588a721d665595f
             ]) (by decide +kernel))
             (br 72
              (chk 9 4 3 2 5 18 (p512 [
  0xbcb1234fa114811d532cf7a8cf06550be491bec679f480a65fe1d49d062ce58e5bc8d4f898bf5654713a40962ad15a558ad5ea842de92d125e274b156c4e2a79,
  0xfa5fa7a68b0caba5f130692a58affa386591a40b0c3e58689a1cab10eff56c543e86b1949b17a43956a122e750a25b8ea50c8c4853aa28eaf9618a4822ca62e1,
  0xd48b92d2768680901668997f8628daa2929a7b0cff334a3c4c94956ad9194344cad7c90147cd128662a2630d5a68c8cf99ec84b588ba5f6b23d8a4d5a2142a78,
  0x95e4b33496a0a55d1c61a5a82d8e8b232064b4f79ca0212d7a9ff5740e3e18ac329e2220236b0ca5a5a94d747bbec94d3e462fcd17c9390c3aa9ef292eb018bc,
  0x8f530cf9414265a294939899eb2d7b8619332d4452f096b463e7fce494a7ab393b0119a8990347a587cb0cf516eff2ad5e33cff0ff6199a7a8f54f818c53d47a,
  0xd25b57669ee61c5c58d2d9c93a4c853a5af52859b1f202ff252124a2a85862754f110ad7f99a68826e73133360a5646194ead9e83ad54aaa6e8af90cf344c596,
  0x52d6b274b729f394045b9ee96d0c284b755d3a7bcdc4a4999692
              ]) (by decide +kernel))
              (br 86
               (chk 8 5 3 3 5 17 (p512 [
  0x9a2c344c205eeb1a84948b665abc94a5e4be264bdfe9ba1cfa5652f2a448d219e97f635c4a5ca68b152529687f23e4611f237c9110ee63c8ca3c56263ddeaab,
  0x3a5137879063986815269a5ec65fe2dac33fd45102cd3d65a0c77fd35051a23ba22a729ec1ca6432311348c598db2925a97a7a12db7a42a12be275920823d1a4,
  0x7ba433d8988c98653502509f52d7f89b4f59af90ca3e8fe5494e07f3467254a06bd1942228caf4f2549451a223455346d3e5024e431e72a71948fa0630d36669,
  0x9498a8710e4ead4948c51fd0efb102468fb0f2b13150e336ae57c5c909213e92925297d348fa5e
               ]) (by decide +kernel))
               (br 128
                (chk 9 5 3 2 5 19 (p512 [
  0x4368f2438ee48c6d1dc81484fa52ca11d465ada6d1dc81a782390ec148c6594e19d23c98ea6d1dca1b26b319e3b966817a8c74bd3d19e91a3f4b2323ec85fe99,
  0x68d1051608cf4b29e6199b036785a8a2c11e4af31d033fd668714fb699a274af1177a9ff4931cfb59846d8c1074bb190d9e2847dacc513c887274b31627936a0,
  0xa77a9577f95eb32462c4a111e50b05232c94b2bd66214679822c48d3e964b37f8f53fc513b8b3182599367fa34b1369e44a451a596e2c58e4e54747d29818c73,
  0x1eb039c8508a12cb0c4790ac72b347a5850964d190c8c7f8b730cff2f9dc619621a262a34ab31cbf1d4b1608a5a0694b04cb2fd3a6d08d2dd824e89d3043991a,
  0x97a3d46893d5ea8a63c666e0b1a69bcab0ff3e93b1f292a2a73172366a2dd451a2a4a3f4b40c7ab1eada9681af43eb1e5e23c61af652c1252b095b2b27f91ec7,
  0x378a7a5a348fa5e8f0eb750f52c
                ]) (by decide +kernel))
                (chk 9 4 2 2 5 17 (p512 [
  0x4ea6d434b3a95745d064d606cf18b3a93a2dd375a82dc9933cafa598f7947d4e689f72310233d0e4c91e1feb7082349451ea84579f40f6aecd29ef541ace3339,
  0x293a8a118a8d0da60a0da2305234ccb452d4ea7847e96a753d06b37a8b72c45b88f206b6a717a539d4a29ea832969791761aa647d2f54d3711f6093a4d8ff54c,
  0x212434f27a8f94d96a4313092836882f58653c8c52e3ea78a1b4479264a74193707aadb44a791ca42f52923467a1d8633c50b054f1124643a5267891d34cb125,
  0x7f92f4d4c1a784d9d47f58426536b31fe61b3c30e6e7f89aa9a8359d3eaa53ca711e3e91a53c772b2a29e4eac30fb43aae57986106b34be9f136287da7a5bca5,
  0x58b96aab29c16253c64775098a871eeab9238ca5f130b32dc658ca5b8f4bf8cb349696640cb34397eff24297b468e830ee595862c4ccada3a9069b898a7242c3,
  0xd63e89966ff909630da409fe790f26695e59cb5d5e7a9baccba8ff3c9174dd5ef9a280e6b37a95e7cc5c59becd19685aadc5b96a870ff9b96e43ace064dcb513,
  0x8f9555424c87725e90a9cbf8c9f45397ecd129508ea8f92f8c96e1e57d2dd3d47d663e4aba9f3d89897967194146d3e59a4643c95ef97f857a853d0ab9ec4c4,
  0x90a5a0ef2d48d45159a5cde32aaa847cb1423262cb5434deb24b47cb168a31626af12d1825547ac344d423eca730d8a87065315865f84b542f91fd4fa2bfc6
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
           (br 129
            (br 167
             (chk 7 3 2 1 4 11 (p512 [
  0xe888f7304609cd3f6194332d568701feae67618af1dd9668d3748cf6246773dd1121c60afc3bb2e5e9b03d8ae9d0a1909fe8e142cb55e6e33c3c95ea1c850eb3,
  0x3fc1f523344f64f537294c15ad86af2567aa4657ace13d919eecba3aac1fd9
             ]) (by decide +kernel))
             (br 82
              (chk 7 3 2 2 3 13 (p512 [
  0x1ca4b5186ab3787ba025593ac33fcfa9b20254824a57293fd1968a1c9693594894b266d2468f9529a9fc917a9fe13b011a2ff50e4226d9a30c9b13a7b23e3299,
  0x8f0ee3f8af0eeb74be526794d4a51ec31ec831ea61aac5991e3246196b01359623d46196b0120c68ab4fe3446b1356
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 17 (p512 [
  0xb4fe1fcb523cd7230fe918ff639ecab96a57b049186d5fac536246cb28e8f09d3deaeb3861c8cc1a3bd5562bcb52027ab3cff08a568661b4be9d27a7aac56699,
  0x589d197234fcff564f6910cd3d46b918e621cf55f9231b4cf0759ea5aff4783b9ac733045793a508d1284d65660a8f2fc669ea87618bf242669222d4da17c809,
  0x861e4ad4a50118a809b4cf19e25ecb7a9fed11052a51e68ad6462d4bf222918514d89b9e89c9b66e144c533e56c39f86387536847a853d4068ac316e2de46f55,
  0x4f215a7994881889fd86202a2b0cff19e26d621d4b743c6488aa56a2d4ff1ec5b0ea589fc12c8134586ad0c71ecea9b182579eeab3ea3c689ea274a94ac5aa3d,
  0xa7fb2c30e02648bf4e962c118e48cceb318e5f8d1339966d0ea509ecfa9b2d22a4bd2ae528f8cb2acc737ad626dfe1d4ab2bc48cea1e59ea118ead16e56a7427,
  0xbacf23358c710e6748c90adc63ad5660bec32d42048d334b65ab04aaa46608b58f9b43f8d65aacc4de466090e5f966ff3794d1fd3f48c9090eff3d8b5274b11e,
  0x3a7f0a19595a59a1d8630ca118650cfcf75aaa4638fe202b58f8c913a3f95ea147cbe2d56747cb16089d2dccd2d523304689ea9f99b1f368a92ac7a9fed12d49,
  0x95b0c678cb5aacc0d65aa5f596199ac1166ff1fe7b508c34ac830a161b047fcfc7f9ed3a871234e99e5088d2755613b2b324558ee37a345e98259a04598f52b5,
  0xb0cb515a51c7b57992ff3f8565667f16d9a9d0b31fd8668860966c35086389d7ab44c12bcb5514638c7345eaa2982579e45796a1e4c11f8f67d55a347a98627e,
  0xff2d4b316a1dd8630d662c47b3e9568516a3b8f619ecb3450630c3ec850a4fc55e02574d17a
              ]) (by decide +kernel))
             )
            )
            (br 63
             (br 57
              (chk 8 3 2 2 4 15 (p512 [
  0xb956a53e8a1bdc61b3501196f53fc2fa2a6b4c82db2ca72ccab438b313a4c9363f41c8f8babc21c7e838f614ea2aac8094eb311efb638ff18ea7abc66bdd96a1,
  0x3266ab4d11eaa53ebdc0fccb6193630d1f23e9b688d12d430cea3da748d568d129c8fa969fa745aa36021ecc32ad4a29c1fa8ec33fd1e2344e91aab1364695c7,
  0x1153bd49fa8a4b60e30e43b0cfb18ab4618c34fdea242ab21c8fa388f2590c3d4fb568ac9112f55a7ab0d4e196369f655ab4a743856c8d3632d1e29d471864e9,
  0x1213fc8709b25ec17f9870111f21da2888c14bd
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 22 (p512 [
  0xc8d9ca1e964fc55c7cb9a269ba02c321831d172186c6b1eb4b13a4d8ad2f56a23d860b5184665f9374b8b95c0fa5a8ed5a10ca580a1c1239c99347a59ed5eb3,
  0x2a6094a7ca3c32e0e1f4a17b88f8baac47922358a7454f92dbfd06af09b18630c7d2d536ad1f661c0427f2961bd419d3689a3c7c9f6619ea1ee0226c2313c7b5,
  0x3e479a583329d3748cd689a3d86264a732c4c97e3dc4d364f53916a911925290e4891e305eac30c37ac8c2fcc761c055611a5b1ac27451a3b2d7b2028a9823f2,
  0x8ab63996a19cbdc29d151965f304222871a53a15aa1997233fd323e451489f4439975519632ca5aa92c0fe863e8a72fd010671987e5b4c9014385fbe501489ac,
  0xe68b0c5894a4794e3455a830b69b27a515eaab3e8bf32c2acfb48d8e65ab5420993e4fa5e9969b23c344f92b4918d1a19f74b61a9c65ac4658d6479f6ab15666,
  0x641cc3918c321aac43a264b4d132dea29c28a6897e6b50d8665bd59206e90b0ccb06d454a553997431116197e65bec2d94e7da1c2d9f6ab23d5a09d649221d50,
  0xe4d114a56bd491c048088e4166e4361a3c335367b12d29a5e296339c8861f65a9529b1f291265865f8f665a1c568ad19a8e0fcb629c324adaba7e50cb63f61af,
  0x45acfba487d33d152521d6f280d2e5e4e5114566e3d409996a522dd2cfbb296a97ab44fd1f4bdf260ce626a9897a0e9cab46194d7fc06469b05329489a0a94b,
  0x12352d2c8299a7acfc68b
              ]) (by decide +kernel))
             )
             (br 72
              (chk 9 5 3 3 4 21 (p512 [
  0x896a752c45aa8a4dc055e4ac29c6a218f667db47d7b9132264ca7aa7bdca556850bdccb202cf2d4e606b41abc7b8af83a6ccf226c722e6599e1e4a7639cdeaab,
  0xb4a53c854b0c9e9177aa6c0f95697a9d31c990dea961a1c65a3c222429426710a81619367aa9c13a56a9d86a57b9cc1f59f5094e4d90e266261ec872d49b29e6,
  0x2b4fb2be2ad12961a2af444f79f8af91bd42fc41bdd3a15e2d702433aa86269b1013e88e5691e3596e658f61d53626df630d0e48c7b21c7fa6c8617a43936a12,
  0x99aa791890a2e97b441dd4ea28862bab4a298b4eaf33912d9eb3433e4688a2ef57b85b1a4a10b15b8aeb553c3e93a53a0d5e16cc72bc432c41acfb47e7a2765a,
  0x1134b6966696e1ad0e658949112854e9697e2971533d6343b0c9eb35eefb06885b514cd10dee8348d96899ec27ea2ca5214569621854b0c284ba3ca02669d427,
  0xe1bc532b58e14ece871ea5a99a2c4cf5b83de6e2b5f291b0c1a586835798e107073e4284754e99a7a85b1025a9a28357bdcc74381462a2f9f23e5eeaf31d1ecb,
  0x44f22c7811f60a3443ea9c2e94e689d42b54e53296379ad8e8f09d7c8a23e4b653d4552cd619c5310c62942344a17c8da6796c3e50719b63c0865334a7249ade,
  0xb648c532045b0bd838a2248f92dabcea771a22a5393354e41c7c8b25110c2e93aa557867a2aa74dd8e6b0b1a84ce358772c66b2925b7b8a719d066f113358f91,
  0xf905b2bc16a22ada1915414cf6289d1f2839644f2a5422bc81264faf70fa298c52dd0722e83a4619cad538ae4b5794318a508a645d02a710caf7b8f915e53bdc,
  0xa141c512dc4e8fa
              ]) (by decide +kernel))
              (br 76
               (chk 9 4 2 2 5 19 (p512 [
  0x39dc8708aa9d8e57a6c7b898569472b5525096ac3418af0e4639f4833dc808ea4f5ef4f27e969ee578f62c4a52be97135588547d2d202539cc9c8f98cabd6721,
  0x90e27f4b0ea73143234d8f6658851f4870b2cb26c41c33559aba0e731f2a720256a9487619361367d165a695aa191c655e2bd795844f57f4f7b94b0b62853d5,
  0x34c65011422756628a0a405192ce467cabd6b390cd9583355a9b23cea4f448da29eb0c6597e55ccb5499af52ae63c4dee0b6124e647b0cb315ac757cb458cff5,
  0x937575783ac4cff2468c887809fec32327fb2c7f929405866599335129aaa03056383ad5c94a7a56bdc44e469a8dec727a7a95d82b25561ac808ff44cfac7598,
  0xb9f97b9794394c4c3abfd8e10f1915b3d27b4f17f4ae4694c4c48d5aff57c543e54e67996588d1368c326ab9a6c66c5d13ab86728491b2c7b26c205867f9823d,
  0x65fca51eac94acb496a6399e9ac8d137b84ad86399662ce6b1913759c7c26e6a9ea8659c8c4ad8616deaa7ca45f8c93aa0258aad5f3f142274b510f476191912,
  0xb35a53d61cde32294f918eb326c60cf65247d56af0a564bdc50c8f33cb39e98f231633fd0563cbc7a99a162af0c36391a5aa8567808f941cd4949573266a82a2,
  0x60cdc0
               ]) (by decide +kernel))
               (br 82
                (chk 8 4 3 2 5 13 (p512 [
  0x691e6898f291378ba7e29d179487943acc908c721cfa46aad5f010ee3d966538b3479134d8792cd0e48418f2194a2e8d23c4a58630a2eb3578a76683cb1d62ad,
  0x8ac533652c908f2354e4d89b6490e3d896bd4fb7b8cd106abc5c5f8ae8bca55e44cb1afc5fbdcc755cac559191034d1f5361f51e1e4d12d50e4854b28a90c5c4,
  0x6a7ca6f170a74387d27556484b5515438b91747e6e48447d143368b4b94d545593f2ad2d5b97ef717e23c9a91e7ab0d5e26a9d11ef75598e3dc7bcd496bd490a,
  0x2dc62a1cb520e5096eab0a152e
                ]) (by decide +kernel))
                (br 62
                 (chk 9 4 2 2 5 17 (p512 [
  0x594e639a232cd131ca7829ed5e304379022be9e4a4797a99a9d27a45dea68a6c107490eeab29d8666863b0c9b7aa85ee3d4a726c4dbdc3aabc29dea7b3fd1e73,
  0xcc4914b24a9c68a2691bdcf6a10755583d902a733c19a7acfcae339d5362ac55a84c94282da744ea2e5e95d050853d53a50aac5d13a26ca16598e7517a62a346,
  0x3085b2ce222cd1a8720e2f9dc46a6c114773a906ab57833a1ca7272579ac6197e2755a524f52bcea9b0b62b536cb1962755aab15a5a88d3349d40a0dee196d12,
  0xa6c42966a7638831566598ef544dee8f186359823c99e2ccc34846b0755a8f29b0ce3c9c50e46843ce4bdc050a10a102a72747521506c310689886639663fc5d,
  0xb57a0dee9b068986c73dcea8099e2cc1ed664dabc7f833df4f957a054e3dcc717a30d8e609e43cb45568d22e47d23196754643a94ef95a8832d8b33d47b15e67,
  0xd1866b80842b0d4e2055a47d39454ea4fcc716641d2c89866598bd1ecd648ccb3a95c89906ab579392265e4c19cbd4638c7408f25889d65ab42055a274c17a8c,
  0xf6b330c288ea45d562ac5b3da0c64962559868505b2d58641d968710622257956832146f0d12b44e3798329d02876199a164792ce6d32deaf70b
                 ]) (by decide +kernel))
                 (br 67
                  (chk 9 6 3 3 4 17 (p512 [
  0x685b46942c3539073e4fb29c7d9eabca7a4466f390ad3ed8666a0ca2a42bf94b4fe7295c4d362bcc3227470cb41d8652e26c514761a2ef50da30d8e5aab556f7,
  0x93a274b52a5063142d62a9d18a8d0b54e8da4696d5a2b490d34499c84195a36b0cb50f94dc2b44f90a74b56199aa11ea8f65844d354a62a67b0ccd7d89cad23,
  0x9f9fe3e51eb35388328a5d643153041534b53acc83b2cc72d51a27490a0c7529a4853a47b4468ad4166da2d56e958f70128e2d5068088ad16c71755abc2f4655,
  0x484b512b4b4c288a843a93a8f8a85d405825a4771ad1106990a755216a3534416cb528a748f31d9623d662dd15304a299a1853a47d8c47ace2e0f990a748f096,
  0x18a19cc5958962ac559cc50936c33a8ab314b313662bfcf530d5a8d0218ce6b10119e9621a6cb32b5861374b314b189a3c9084f4ad42514c74787310647d8e0e,
  0x404329d46119e9ca026b1fe9ca5a56acccb10161966731ea1d5132dc68bd68665aac7d8ee8099e101d1d2d37978cf598f91b4d12d52f34b394ae269b
                  ]) (by decide +kernel))
                  (br 71
                   (chk 8 4 2 2 5 17 (p512 [
  0x2501a29ea7561a6c48caf619668b9ee30cab01b1ac51d4212d5a7561b1c57bdc96bec369f631dee57a6c8c95a31e3eb5a58b7131135389b2d89b2cd6a26d62ff,
  0x9abc8b9ea3d5967dbdc50815b290dea5d15427a9d4cf0bd2860aa7638af659ee7d85694ec7599cc9196616ed11bc5b95f232cdea14235c04338da3492b4e5553,
  0x453d4ea10160a2a17b393cd2d05358bd175053d55a20b4b53b0ccb06b638ad9e96a2b45394b35b1c56ad60a13ac33d5963d8235865a8b7453d55620b453d4435,
  0x4157a257
                   ]) (by decide +kernel))
                   (br 57
                    (chk 8 4 2 2 5 14 (p512 [
  0x6983453351a184559ea358f67519c1bd35ac877a28a9304922dca71dcb6830f92f475619f6810c3a29294e5ea850a77ab354248d172b4a71f68bb3450abd36f7,
  0xc29d07550a34509564d88d242ab26e5230672b715741ace2eaf0af29c6fac8cf6050242875204835a4419b5ea45d69668832ac55ab4d11565495a639a28bbd45,
  0x1eb0ccb25a852b22da7460463bd4ea4ea9e9b68890b0c3a8754e93655a0c3895a8d0a13a91a855a92903aa0a2516d863da7448cf69b5390129c429067a85b3d4,
  0x8d29c534f2415297a88d4056a3d4cd2054e0d65399ecd7da6c628ba3a8754e890a842da743c8ce5e9d51a0b69d285022858e314c91d4628ea131423a924c7428,
  0xc32cc5989498675558ee
                    ]) (by decide +kernel))
                    (chk 9 3 2 1 5 16 (p512 [
  0xe02b51422851326e425ab44a58a15b8772269d26d0a28462a0c9b46c5c284927b558810a7468285026ba59fe8310a9b1929186519280a0a38a349da59ed66af,
  0x855a94f234d8908964fe0ea10c1509156283ac55074ea0c32d3aa1ad41525116d86a70a120451305866114f30507419362bc5c7b46883a345093a1dec6a5a0c3,
  0x4f6425a9233e51741d02830f64843ab0cb5418d142b2d3a1f283a2e3fc7b50a3e75274a70b1418f640a2e0d620d6ab729c57a58b71329a3593a8f8b71ee80942,
  0x748502359e4c11a27aa1543394dbdc3aa9a6694e0be7c8b54d0ea307069acb494b3441d698ba04828ea19cb75a9051d482ad6ae309a228e9bb0deecb418f60d4,
  0x718ead46942c353894a2f131426487529d1a0a654b14a132d06c3559232928ba8aa796a66a84fb16a1e4a12a4cb418c72a46d2429d40ab460902222ad7d85b11,
  0x58a2851ea6d1135a8c336a6cb35387515a15a77a1a0ec30756194ef555a346694b2cd367b0304b5508b6c3334484b56199abf418408de908b64288ba726d4550,
  0x6c04368f27515ad106d808a91e4eafb0aa36a9c5994d55891ac633cac7f967013249c9a28099a2a5ea754da1416ac92267f9ead128468866fb3a96648d0733c9,
  0x3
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
        )
       )
      )
     )
    )
   )
   (br 161
    (br 149
     (br 101
      (chk 7 3 2 1 4 16 (p512 [
  0x7c94c31eeb50ad2d5ee87a2dae8e845b3c55ec2446d2acd1ca390f61dac4151d31ce75393843c9c4999ed748d2e0af8351ca5927a3ad6a9aac55e8ec33dd5f15,
  0x3a5e404968b56b9ea9391d80c0d9ec1a5c9787ab3d4d2be0af70ab24c834bc7c61c3c3dd9a87a8a889867fbe44061e2b35f1feaca8b4b8f99ea3c8c0934bdee8,
  0xaf49d63474f52920649c8583127558bf28e80c9d16cf2029
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 20 (p512 [
  0x7e1e6394f4b51dae6790f2ba5763e92a9e43d1153d4ed733e7e1a3593f5118e8af00bddd5e63cfc8097a8798e2534f88d2c57d3f63b3d476191533df645def23,
  0x49c151753855a64a98ec548ba5a50a4a11cbf459172fd594d455c76af4709298e296424d474419573f39880ddcc729e963067329619aeaf21e2a71f64c5b29c4,
  0x428f831afd2920c934bd0f7dbdc8ea228f887a9526838ff5f89315d39242879829c88ea729645cae4e4815ad4e3fd268ec04bba2e49cc73585f445354982a622,
  0xf262a3e1e51143b1e5e2425a9268b6b81525ac7d2544526cf2fdfe04f5a97a14b7517b2d2d58e83a4c8ea9a445829691d49c93d3d9eaba3c0c1ec4a58e932fe,
  0x5476eea9c554796bec4a58e8f8b557c13aab22dea92ca51116a5297e63a527d8bf2f4c749916252aba3eab22ebf1d20eb5a4f3d678cd1ea278894590624e0ecf,
  0x156457e233d4061e1871515f60e2f0fa582b2d730e7b1118e22c58a9c9e962936bc567e4e51d4540e7474062f491174051d2fce64b98e5649731e92bd9393f13,
  0x9e15cd749a0e8b29283b1c63a9e2a15c8aa2249b5c44c1c8a99ec729e533f2be8ba7a80845c76444a1838f69d4fd4e639154042f8f75f12c80abe8b31d270f0b,
  0xb0ab3153fc8aa221bcbf335fa7fa2e8e173aca72a12967fd248aa3abd8092d4151d3fc82a3abd28e8b9ec9c2a51635d21475276794e0877ca3a2d490a8a6bbe5,
  0x1832945453a2a80d2c7a94d8ea4b632ee161a9e1d2661d4f45d4e1aca4b3d2d6aca4a4d1644487639215354b928bf2d2
      ]) (by decide +kernel))
     )
     (br 125
      (br 150
       (chk 8 3 1 1 3 14 (p512 [
  0x688752a8e2627e93dfd4b24e28c872acff6b96d49e8ec758c2de362a4a448d4d94c4e8aad11525e63a6e93ca48aa5e40e26a919f39689272743458f1551d5b1d,
  0x196ea9929978ab25f293de7a48ec214f94a92c5aa8ab4a481d4ccd3fe72147233fe2b130c718b2924cab6ba962a5fe2a4c727222e46a6bdc91a9a52ca444a9a6,
  0x67fadb4f0c53feab451861dc65548b890379448ff20cd792889585253e542a5054bdd3d33e4617f2753c6ba4f8d3fe8eb1852dfec519eb1a4ed19bc54b38a39,
  0x13726f6326eff0c331d9e40a
       ]) (by decide +kernel))
       (br 159
        (chk 7 3 2 1 3 15 (p512 [
  0x19fe679234ba0c7fa2c30dfa58a4dae5245097a52517238086192e5f8ff49d9461a6f1116361a525faf55b151299389522d1391891a2d6340d2792aac515870f,
  0x12527a619ff2f1270319e23d864b9172306bc8e4a40c4bd4e61a47119eab63fd239cc4d0124e4952323c53c9c215116
        ]) (by decide +kernel))
        (br 165
         (chk 7 3 1 1 4 17 (p512 [
  0xa7fce443d8645d11929fe94cdcb18a152515949fa80a1e275732f4295865f57f158b8a0a9b157f8a6a84cb92c9c496925e9014a4bda2841af69e2b75588a072f,
  0x7e7f28aa729a44d4561bde2f2922e40ca496e8b90364e350f5562643d550a4bde2e8991760b0e8a5259b25186cf06b29d865fbfc445173f503948b9c5d0343e4,
  0xa353c1fd46d733451ad6418bd44549292c71aea35558630c619
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 18 (p512 [
  0xe3dc7bc550f14792a0258d59586e6a11014f5825f88aa9aa2b0dee8e862afd3abd1226286580915285019487ba2a913264a1627bc5513505ae51d239cd254f27,
  0x2949692456cb4722e122ad2949728cc127aaac765258cbd7e32456d96b118e3f8bd536ea2d2cb3e67a69d8358c5419b4751c5c1264bd6d453062a23a9358afdf,
  0x8aa1c1426b51a3c4550a629fcc4851a5ec315c8b16251aae92d78b851ca4b1c550f47419329456925f57b1707ce162a94929659611858aaf4cbb98f9534acaab,
  0x27ca84bd638a322c566932965d1e2a08f9ed1e1e1bc6597a62559c2c8c4f5618ad1c52927038e829ab2b0e525ea8c6597b1d40e5e1257b982a30e67bae65e947,
  0xdff390b4d950327a31d69ac8c352d345198f459493d928c729451956d71966397aad24a16ca363dae80887b1b0ca481ba8d634792963d0e29b491a3293e5ae18,
  0xa44467c74f797a6e4761e1ef2f25e8ec968a11d3269b1394c0c2b2a2abef791a1e4443068af7163b9b34d78b84530c4a622b2bdd0f157038991133d0348e3a44,
  0xcd9a93d4048b9491144ccd5264a2dd1197a9c609256691345a9488a028794d15a738b92548d0f89a8dee43c2d69243e3a669ff350f78897eb9a93254f6c74527,
  0x7b93d3dec7114764a1ee8ac94c523ad122e4563aacab66f0f113418c348d13c3913ba88ba2d014f48bb0575879172230f22d1317f91889a9b699292394ab4970,
  0x75404d74dc21626a0a6e8ea2c6bb0eb496e5644e95aa12f4678a1aca2630d7b5d18f6f918d12536f575639b9298bbdca6ad2669598e9f227a
         ]) (by decide +kernel))
        )
       )
      )
      (br 129
       (br 151
        (chk 7 3 2 2 4 15 (p512 [
  0xa2c4a35642c532ac8f751f0b217a95551d0117f1147d0e16f1da699a33ccdb49fecb19e928a7c854665894a4a8b32d9a7fd2c2268eca41f5f85fbd4cd44d6e93,
  0x1064bb3c336428ea26b73fcb1a421558554c9d22e3
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 18 (p512 [
  0x3c67cfe72b4cf6d6ff0afa7f1f3dd6e52559679855ae421ea66a7ecf10657e9244d5a27e67a8b1f9287bb1ebbc4e82b794a6a0b789d7ccf8889ea831f445ff4b,
  0xc3962ab196cf93a5b4d8ed1c8f84ca825a68f0533493cf4f62fcae93d9c8d1a4c7d1167a9a49c93a7249d3920b77272cf3dc7c8e858563414e51193d1c2248fb,
  0x48490b326897b2943e9b27b58c72a422e82b712131c89b5a4c5fd1128ed66596f7724e2ccb716b273d596a7b3c8fa0267a4e05ad564f772ded6a52524a4d12d4,
  0xaac8fa5288a9e7ab3c2ad0f90d359629aaa8b388c843d53994c7ca6aaa175ea66a230726b0f155528b68787aacc7aa955620b5559462c459e47c32d9e60ca67a,
  0x34464ecb678a35bc274cf5b92e93aaccb12e27e59dad6f5b99f3d1292aebe93c05171d1059c9214a67a4a46398341575ea5064e5dd214465a9a8cd445293d487,
  0xf4f50147d3fa989fa4cb3126d11bc9c9664b54a0af9f96693276521225acfe02ab282cb5b91f3d52723ea7a4f5357cbbaa696925938b12fca59fe6c968974895,
  0xe48fb2c2ce3e595574e4bbc7c7f8993947d6793aae832902aa92dacab489af27678ab55d3f94854d572de26ab32e7b1123e2ef1f44d6643e9a25e7e294976ad6,
  0x89a4f9b23ecb0cb5ea9a6793d16f1349e421831f44e729f92715a9cc4e8b6b688cf55d3f27ab5a7ef533457957451ee9ca3e514515395be2d9b55c4e4a3dc8fc,
  0x1829fdae3eb729a197492a4ab5663ecf25a6591f13f8fdad394b56e0d768d659f3d1ea80a729f913af927284cd1597a94a66c859e17e67d4da322667d7c8f8bf
        ]) (by decide +kernel))
       )
       (br 137
        (br 165
         (chk 9 4 3 2 4 19 (p512 [
  0xa9c8cd8f552982c930ab59833914e45a7ad79487ada5593366bca4f9a68bd5dc92be55f0f26b8a71e67329a084a6d771246b5ce6223d4066c94e68b294962ef7,
  0xa85bc8cc75ae722cc2b4d73fb0c61ad6598b330cbd17a8aadf0a35d5755692a3083619492adae5babe0a4f54927aa6b5c9ea4b3914a63d55f3292fa8a9926b97,
  0x5191f18ea755c8c4152156d64c390560a5a57d04b6a5b4d27a9294d4155a1bc872bebe416d6b329282a5a7fa2daf152de8fab696848962af162c7648a7b0d17a,
  0xd791a2296bfd4624ec0a0f232dcff1662d9232dd571f28abd08b64a732d13f649235ae7222df31156cf418ea749eca8f95b5b882d5d07af8f9b591f2be0f75f,
  0x2afad7115592708ac92cb3935c57e1e2c52d458c335d5e5bc1457e1e45be47a92357c45665846bd0493d34829fa61eba3d52d90c8c5c67311222ab9232de3ef9,
  0xb8d75590f35d67250a35b9572daf8d71aec13e5ff1f10e49cd7242a09e5525b9572f51105ec3c92abe0a7fdf54e282c314e43d6e23eaf6bc8c47d5f87916f927,
  0x4152144482a1e88ce430a25aa3ccad323b3aaeafd055d3fc6bc5d3f2aaa2a9b2710f20d8e5796e31caf5986f2dd464e49cd05712467aabe2e35cb7b582467b6
         ]) (by decide +kernel))
         (br 69
          (chk 8 3 2 2 5 13 (p512 [
  0xd57ca4be51124f170f950511619395ba2ea3adbdc13d5b6832357d79adad622b5b1570524a495059ca84a0a4a93b28218fe2bc8d6b091aae8e5767ab13ddeb0f,
  0x2961a5f6b129445215598697d6c7a88729d8a504892cd63175fc9c4beb73f18e526be8884f68f6f5752549d7e122bf35c57ede63b0c63add468b92d282a395b4,
  0xe44998691ca43e68ec528e7fa5a83c547a8ab629622225791160405d8ef5a38b38baaed6156873346294541652c912355b1c51d56d7c59411462534d558c0a23,
  0x4
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0x71115696e4e61e18257b0e4e7f887c8c87c744e5865b92324d5e4ec852949eb6a7519230a71be1e4f6aeb710f5bafc1bc4743dee538b491d9cc3d6f6b3fc867b,
  0x461bcbfadc9c2cc6095e4eade3e35c872acfe5048fa2b6b49c3c5251f92a422dcaf35e5257e221bca691152643472dd0f5f95d18691af2f90c7111230fd06b6f,
  0x93dad3f21e93ad6b30a743d865f95e1750eab3f92349d1112750646af24a909215bd2794a236b7b896a4c7717e6b96e56dea7caacff06e6b90e1874735d1f55a,
  0x939506b6cd8bbab7578ecb546ab055c7d665f947618bea2ac10b3559863450a9d5396b49855b5c35d3918d23559fe6195c9393948d867fa9c539ae935792710f,
  0x948d3a5795b4a49147cad52c9c2dcd63f8891fc9d8f9622c4c794b0468a7a2bd263f893ab7232fe8e2464b2bc9d6b8f994849a3e9d5693d4a63b152529198e8a,
  0xf0fc285828723c9357891ce448e1eabd1cabcf4ad8a53e6af2918e44ac44398e21cc790ec72f4b7ba9812c4b74e887c8d5f1f14d3e5129191f48f0e588d72228,
  0x3e49d217c979167394963a14e470f4e888c952948c4c94c3f90e47d232991f0f6092554d23139a9a46c749c5998e479fe7e2a47a98691b1e5a2549d1232ba2e7,
  0xf76064ec32dcb314e51d6f5196e939672310ca3d7c133292527cc7d2363848afcb30fc51e4a8aa
          ]) (by decide +kernel))
         )
        )
        (br 145
         (br 85
          (chk 9 4 2 2 5 17 (p512 [
  0xb9391531e5a4551f28ea7c9c4f4aeb461e93d6d5f1d23a2237f94a3e22c973f59e18f1d49c92a9e2dce6d7c18c74e48aa3e43d3d53e0223f6d9cb5ca7c9e973f,
  0x928a915b0934b0a929cb3e5a1af8329c96b3c6196aa58d120aa352e9e2b30f404af4b682cb56e7b27202ad84ec7d1513dbad6c689facb8788aa0361086a7b2d5,
  0xa2ce464a1e82a534d8b8a2d8494a9af54047aaca3250fceafb4b1752b2a6a74af51a96cba78599aeb14843f602649ea6bd2c3462a4555ecb1fa879eb4da09492,
  0xc7b456b682b5c43ebecfadf1fa5815d1f1074b6bade63c054514f51daea2c956aaf1ae5a48b2c4a35a90133cc32d5962cf0135e963e5290316eb7fada2b452ea,
  0x545eb6571967f0a0a54ae3f8ac9eb5b1fd47588538ae1406ed7516b79f196ad925a293d9cc7e1e3141ad87014e445d67ad8fe61c3c326b6b392c4558f8788090,
  0xd3c9054050f06f1dc734e887c7d4647d8e23d9e7911f82cb696d701fdea8aa3e63c04c9a58f547c7a9af41494b283049af580a3f4b1835b87a94a291751c5054,
  0x14f18b90a8ec7242518c753d59a59970f07f619065b89713ab717c15e8e83b0c658ee4b96651c5768d3e1ef524251842c7c570cbada3e9
          ]) (by decide +kernel))
          (br 165
           (chk 9 4 3 2 5 18 (p512 [
  0xc99a592c29e915a092cac9f263cf92c8c553c3c60cfead94e67b5c8b8c3294953f91153b243d8b656c4e22e2e13c9d2bab64e0fcaf22e6694193c0493b3e0eb3,
  0xa415777acf5ae0ded708b7ac5c5798e6b95d6f1156ba2e35caf12d9b1f23e5b98f45568a735c7c92564ca46ba1e53cf428cf663a2e3e4aead33e9e3d53d302a,
  0x5e53c28c7980b3d5b5064ecb23e3590f238c92b8c943d6e4144562f0f22ec398257ac27ace68a2dc9fa72c73d577ac95f45ca32bd2d614b38af829f36121e7ca,
  0x16f4fb7c3c4558e8795f31c1fd9ea32ddae31c6b98e7f1ac3b96e64dbccfa78879feb731c5bd3cd7336639ae31e1e5bd878f9ec5ba0231cb76b8b3c3d0156c55,
  0xe5248f80a2e2ead07bab4fd7aa4e20aad4f47bbd71b1128abb8616eef5516f292ab226a7bd25298b8bba82f556623390af22c45d9dee404d757c7b5387bd1567,
  0xaac293d258a53d4224f6153d4e15ef714d2355e4ea4ec514549e92a7649276bc5c2d9ee536025e96766d8d1bcb735ca4877649ae7f202c797aa7829453d4bd1e,
  0x1fca73dcad94e7b9eca69495ea7a50913010b77aa8a6b9654b4c9938f714ec933e7e16c7f14e93c05461224eb14a752429ece3da42a4c055f051ee67828d217
           ]) (by decide +kernel))
           (chk 8 4 3 2 4 14 (p512 [
  0x78af4e912505fed10970fec3c3b3c20aa699ec3c384cc04b157851e1d3ab50570fc219627a8fdb0e15161dc809aea36186b8d6a318a5a9169723ab367d3e4ecb,
  0xaf0eea3bd5621bc773fa2c7e87b1e64a30d32688688d27b1a25b13c7f21877186b7458b722d674b9469d8784e91e57c550128ea320230d2d5e9fe4569a94d045,
  0x57b5727458d6b31469ca8a668c728cc306fa0932618c351dd4688f6618c33f8b5484d10a1589a23f9ec8651abc489ea0870528aadd358a15d7ac046195ec53a8,
  0x9adfd9b1a2bc93941d69283217a9ae5fe8b9f177c096717756ac28b8b8f72727290888b2488ce68a0fe96a2d8e4b45b93dbc15f411fca787a4e4b43f94e5bc3c,
  0x15f5751710aac915
           ]) (by decide +kernel))
          )
         )
         (br 151
          (chk 8 4 2 2 4 14 (p512 [
  0xd4e621b3c90a3a9e91d8aa5f0e56c5d52d2765264c14ff20a94ab3155fc9c49d9e7c8ff2b6575357bb5d278aa021ae80b3d5b908f93fd1535c10dfea333e3f4b,
  0x9d619eaa6c84ba9eb2da79111378aa22454895ab0e8a5159af709ea4a47b4ab2948d710caac951d678809ae82c551d16b112228aa1c88a3a5256a62b3d2e5642,
  0x47c8fcb52112933d06b98c2da4f92a41bd65ae2c3154044995256d8c2c59ef5173446b27ab0e4296843a45594d55d2e6c3252445
          ]) (by decide +kernel))
          (chk 9 6 3 3 4 17 (p512 [
  0xa5526491f456a64163aa6c9449622a691d3d6ee222f761aa787252535ee7fa3f419388ec543d98a6f22aad9595351ab4adc8e9ea1b95ec59253151561d1e1f37,
  0xb63f1d0b3a391daba961256ba3b1551d46146ff57c6bb3c2cd5e4b96e2dd8f632d76f0af7f96e63d2e3e7b86bc151115a4553268bfcb087b4555e476c6c316b5,
  0x969163d5534454f4bb3e4e43c3faacff33c8798793a8c5aadc4c99a970ff2de2a57d66af12743d668a99e19b0f33d3a518832acb75789cadccf4bd8caa9a27ec,
  0xb0b455220b61404a12b533150ace168e4062a4569a273473feb6b11124b92140459bfd622b3473fe2b3d2d630cab5992ea6a2b290d1264a3d3da34953a34499,
  0xf829ff279e857a96ff15f290972cd5e7bad457aa694c968a24f0524f0f12649493c15667cbfc9696a9e90f92add9b1f166ad85bacca324e8e2b33d8a8adacc97,
  0x796ac292d4e55aa320a2b62aa5abdfe112ab33c7eaa667c44a0ca415aab33e229122aaf282ff9394118f506daacc14fd444f70997cc3ca58874554b57bfc51ca,
  0x4f9cc459e17e48b3cc552d5b24a087a396cfea295b406965157f157fc9caaa0243d054564a5a887a0aad586824e535ac84ccd52d1f287a2b25b18a5d8d2d2023,
  0x1eaab8285ea5b05888ab30e1eb3a382d93a58946b3252972b2524a4ca5ee8294580c56a635c80a7ab495252653154947a977b19ae0f54957e55a44d74b68e3d5,
  0x30e233d15da794764d1228eb7599470f5a3ace23252522c71556e228085fae7215dc35d258a913112228aca6d64445257a96a4a2b2ab8294994c5490a2a94d34,
  0x324f9202a38b5add2e7cce46b99aa295b3e547
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 137
     (br 73
      (br 69
       (chk 9 3 2 2 5 25 (p512 [
  0x3d1cafa8f2b9496b21e9ea8d2b13fafb0c8388551aad2d82843e53474152d5b8ad9f73f7f8bc95294b453d8e9852caaca5b3f0fa5bb1c17f654b64eafa8e5f15,
  0x2736afc87ab655add3a4ac87a0655d1cff578b730cab29d6a1eec3639274fd0f59c1c9f87d9f457a64874ae8e5585fab2a69622fcab2c527a48ab214b15796b6,
  0x7fa9cf649c43ad6818fb3f98e87d1cce2750f334c70c33fe7aa388755cfd6eb313d56c44ca493bdd865395627ca523440d22939ee51e1e43cfe10f61a84b1219,
  0xd8655bdc9fa9cb154833547473fc589eeb72acc35a9874fc2c92a359425961e8892f7cca40df6ba3a56f707e5b8b74bd2751b158e8913f0ae5f95e57daf473fc,
  0x9ae1f6ad29cb13693f294f9488b17e92f49c40e8ef718655a9466445132f7a3be4a3a8a15abf2ae9a7ad6c1f4b713e5bb0e8f0f518ab4143c8d63b96e62ca440,
  0x1cab3ee8ea37ba945199216d5e15d4e0c53dd0f7ca8d3f2bd7e2069ca574756c5195e3f97ec52be284991d527b5bdd862c5fe3ed033dc7bab73f5b9ec3dca75f,
  0x8c948be53bee8e55843a0b475b9fe4fc4f97cb70adc9e9288a8e5ef91565790343cad28586157474bd8e4bc6f10c1be52c3156c725e6395661c458a588c30fc3,
  0x31cb7097a23474eb148eabe61bdc488ce17c2ab73526523a98663929368be1b53218f0fada
       ]) (by decide +kernel))
       (br 81
        (chk 9 5 3 3 6 15 (p512 [
  0xb3ec94932888f24e88d16c619e5ae61d7e1af6b7b86bdad5f470bd7ca0a9f939473fe3e30e4e91cba93b0f2bc4a4912bed6f740c43cfb7c905274bd8ac7d6e7b,
  0x1d9ea74508ba449e55624eab3fcfb9695f97c545854e3f8de3c93a2b7576b97e61c28490a949ed357e1fdaf6b7b848ab4d1314bf35c87d6d5e1ee3dc9d69cdf6,
  0xc151d55842b14b17dd345f9563ecab24842ca61ea50f7a698f5370a3390ef93ca24af8baa4a24f4943cbd949fe8ed1c9ec7df61434735d1d2b4294f93e91eaf1,
  0x1477c93e88c9cd649c5f92921c9d2c64efb31c4b97a941dd6147df624eabd6c55a3e5f98aa59688623b4d49cd78c7294b52dd11a3a4eab7b8ab3ed791f72d05b,
  0xd3a4e4d73c82f51fa3ca61efb2bc2832947d3da9aac8fbdc091c89ef2928a93c968e7fa3e505450c73dcd794d1c87a224895a4468f275587b8baadca451d8f1f,
  0x35
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0x24ce4565a9f96d362dc5095230cbf959f62a58a588bf3167e8905fcfcc795c1c1bc83274bf959f6264c727e8e8fa960617ea516c7d8f92947cc7d1563a6cff2f,
  0x8e57d1c31cafa3ac44151115257ca58630c6195e75a3b142958e57bde062bcc717e63ca4f74d8f93dd0f0664d88929b1cad8bebf20ea3c0d572b0dead9155ec2,
  0xab2aa54bee0628e15236ca4628f794a224eaf454c16d6c321c9c53a4e4a44743d556389614c8f43c37a1ec712c67d59872fd6924a9cddc33d7caf0de2389e295,
  0x9154457f298d72bd1f475582bcf7a3aacfb358bf21e5facc94a5a82859578b32f4af4e8af29c8795f29415522fe22c320a88a7cf630d3d16705444283298391e,
  0x85796f294e6068f84a69b473173f11192a5a8f9159496df62be7dcfd3623b3f28e92a9451d8e8924a113472991e5b3e556f727a51cfe0bfa3a76522bcbf55c92,
  0x78fa7e2cc294b3278fe2955f4720b3f0a38dac729cd7298af4796d560f93ed15618af2aeb3338af3ec85539ae5b1868f861967474fdf6bda0b033dc3c569426b,
  0x7c435995613d4151d2d6d65aeaeb3818526a62acffabaf65b40d8f1f0c32d91f0ff5ed1f21abd36818af15e5323d5f16ec5c0d564f5f73f08f4e8a52ce0627cb,
  0x1ae592c461d390994e8ce54acc41abc61b0eb7948a12dd630320e16f2947457a3ed631caf2daac0b33d956af2dd6c166a994bec5
        ]) (by decide +kernel))
       )
      )
      (br 77
       (br 138
        (chk 8 4 2 1 5 15 (p512 [
  0x1908b723e9fc753a9114e57953638d314eaf2f4fa7b89495e96c1d5720ec73dd421a663b0d233dd1f2b1a66385869ac74fe3a31ca79592bab8638d1abc75472f,
  0x7e9dbfab44b6824b44858e5395ea91574fe82991f72968891986ad55d21344449f68fa9cb4ab2b79ec742bcbf8e8a72fc9f2acaf2d85b97eaf1a48527ea4a4aa,
  0xfe82cf4578ff54cff2d0a9cfcfe588b32dd5e2acb75e8a5bfd293de5a14b43a42ff1a6ab15eb78f8a12ccb74a53a16f232472912d61a467f146b11668f97754e,
  0x11f28234d
        ]) (by decide +kernel))
        (br 143
         (chk 8 3 2 2 4 22 (p512 [
  0x47e90652d7f918abad8c952881abcf723a2195e31146579eecd5b8aba3aadce44b62e5bab5669d2ce53966638f72bd6e17b39a59567d8c929c92962af40ea73f,
  0xd49951896b1d038eacc124fd60929528671ee462b72355c29aacb69083387f51c5c81a1d66272a35b86728d2129651a7243addee3247a96ab757833a2ed397ac,
  0x434843e4bc874854627a36b05a62966763a9c0fd129186098ef729d176983140d6eab051a97233e5215b8a33e4c1539a6af22e0cd929ea96b258e2dcff818872,
  0x4e54b5ec8ca531c27cc19ca3a3264352ceab71061f668929445239cd2d57091d2e72f72ef030a6439f6a32b69198e64c74819bd6e31d523fc339eeb728d6a890,
  0x11d
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0x3ea595e5b88b52e9218f2d68d9e46a7ad75b9c87d957234858315f88dc43ecc72acb718ebbdbd3d91ce4307232def69eab71d9f9774fc29725bcc5cc72fe56f7,
  0x3ca494a7a5053d13da2d7e3a5352d4f44a4a1928fb9ec769e57c56c5c7cca6963ec449827cdac7a87aadd5961a2e2dcf992a2296d2c31d1e18f675bc8c285593,
  0x232ceaa8c1559f6c714faaa3a7d98ea31466388b48c9d3e8c9193675560a0c489147172ddf74b2aa9295731cd3555ea7c9f739292568bcc1d8e519f32122eaf5,
  0xd865bc0d461a7171667d2dcd157895c5d053ec37cbc3fc8c69aa612cbf97967032dc34e2e1ad6e34e46a303fc1cc15588b41d6e34e46af588953d4449f2593ed,
  0x4fba7a46554a495a6d22e91a596755d4d9c895c1cf990835ade3fb0cab1dc3fa42872de062951148c8b860c16ae69d6cb6a3a3e5226b0d355e2e3b8f6439fc21,
  0xe871035bbec8e9113d448deb494bda65782253961a9e918c348523a495797b4c8ea8cfa22caf1eb214651d27e6997a57ab49f9a72faa869cfd4b7da9cab90532,
  0x525f3f23d450fe91acc34dfe918ff48d67211fe54cff5f96615f5324aff838a5bfcef572b612a8b2d55eab95765d4681adc97941265254ada645897b4ca3bb96,
  0x24a959f55
         ]) (by decide +kernel))
        )
       )
       (br 138
        (br 151
         (chk 6 3 2 1 4 9 (p512 [
  0xd32ca6bc9d572f62b6a393f7369cac938c327d276997b3e54624f4724ed7b2816d5a6bdee5a8b0d3b0aae2cb615648ecb5173f
         ]) (by decide +kernel))
         (br 150
          (chk 8 4 2 2 4 15 (p512 [
  0xb6b8bd2bc5b569050b782a8cfb1f6ff1297d882b0cb648cb73fd16ad1fe7da7cce246ad41502912ae55caf569a67ba7f1d18e11663b0caba4e6998e6b82a3b2b,
  0x5f053fc3fd468bafb5c6b9075fcd73ee5248ca4e05fe0ea7dd65292b2ad9f694dc44a4b0c8eb27fb5c82264a4a32aba85290ff344feaf15ea352ab423cb72bca,
  0x54d5728c55abc4656da5bfc918b0c8cffa6a4a117053fcbfb1e7e2de7bb0eae28d57559292ce0cec323ad851c8cac9
          ]) (by decide +kernel))
          (br 149
           (chk 8 4 2 1 4 14 (p512 [
  0x962c91a52c520abf24628b697c88f7ea0ea114747abe83ad6afa4b4c5a862a3e960ab27c836295ac31fa996983eabcd5b0cb534d7e2d4a729ac347461c8d8ebd,
  0xe47bc8c689475f98e5b11e8390511e83ad63a8e4a5a4a2d5e18653a2d6b16c2bdf287c646bcf4359295394ba7b150aab09fa39561ef4794a3a2d6c8d1d5f5797,
  0xf18e6b1ed1f4b14e4390b7b24e879221258a6393f4e9235790548d2731cafa4a2c41d8e8785fa74a923cc72d8bf304c72c482a463796263ad7494585d4a55f3,
  0x31c6b18a35abc29e1e35a1453cf641a0a639fa879
           ]) (by decide +kernel))
           (br 142
            (chk 5 2 1 1 4 10 0xd321ed115e2de3eccad2908a343da228ab748d133d24255d999ecfca6b0a27463abe9f29 (by decide +kernel))
            (br 72
             (chk 8 4 2 2 4 14 (p512 [
  0xba8cb5a0e2d6b6c961e6baad5f290bf29da24688d62923204b12ac7cad4fa246c523c7fa8d5a043d1d872908f2a469295867d94e6b94527cff5f99c9fad5428b,
  0xfa5095a43bdc58912792d69d518284a76895a44b0ccfafcb6ab0fe428b5851d155aa114268af5ee3145adeea13c96d2f53a1eeb5ab6919ec3b2966b0a548d865,
  0x314a12dabc28f4b578ada84fb2f67e9d619230a10ed5e43b0c2f50650add463fc449eea34157e7b2d2a08b7b0aea7e861c9d214952335df2142af1e49d82835c,
  0xc8f919ff4735cd657d231f22467fabebe25d2e42c31f2ad9f6828672b6f709196e96afa08b70c52fc629ae96af0b67da1482a468faf67aa30b73fc4152349696,
  0xa5adcff20a929fe9192517a1fcb7233fdf649493a7a64
             ]) (by decide +kernel))
             (br 69
              (chk 8 3 2 2 4 13 (p512 [
  0x3d86ad9184fd1c5869723828a3495237f8bf57d231062c8ea29439568a548d1ac3061dac68c961e6b850b0d5aa31ee58ade5220d8103f6190e7f9fc7fa9d66af,
  0xd1b296da4d165210e56547a6b0c6195630c7d3e57f5695987c8cb0a930524291bfe7ea115a3a8835b91e2955628f2757ca5a933d51893d6d4b0c54f6b6a5c3c2,
  0x14727eff07d2969b234145bd072928eac8a6c8d05b2a922434d18e619069195b492463dcbf34ca5568c3418
              ]) (by decide +kernel))
              (br 148
               (chk 8 3 2 2 4 13 (p512 [
  0xd0521e96ad578ad29f470fabc9a2ab15b235ed04a68a9569460c32ccf655d5d4ba388d0c3346af4742a8252cad43d7a2849d23c6b29e68aac418d150a8d5eb7,
  0xb21f4c552abd462e36d2da5b55b2daa6b0eaea114b56d8643907464d155abc29e32bda38d328ca91ee69af42467b414f7a590eaf56d14494d734462d7411e87b,
  0xadd2d86438d1534f72ae92afd1941d56af30aa6883a324d614c3aae830a73dab69268af49285ec8d592958252d5248c56cf7a5aac91acd5e30cab24a91bdc91a,
  0x7ca434d24ab5adaad83dd476d46557571573f8f79094d6383ab0c871a2ab0bf6898e7d51d24b6973075a4b0c87296878eaaba6a14a58ad9ec
               ]) (by decide +kernel))
               (chk 9 5 2 2 4 16 (p512 [
  0x3e5bd2dfea3ab882d1d6b2af1f3fc8321f2324e1a4f92668e87b444ea47192468f9fe48c34e4e8ca3e7b578fb24745548a6bdc0f27da690e59c9d1f51ab57b3d,
  0xa35bc7c586468290548cb78f8b73455ed7558274993d8d6c32ac5b95355c7c51e8a6b9953ea14bd8b78fc1459a96bfbfc50696204b72169a4c95627457c9e0a2,
  0x34d4b918a7c8d6b93d6d5e16d4f90e7fd2c43cd7a590f49c579aec14f9feb328e7d95ed30a2a8e969f9ee57ade3e41571123a3a1e43ef243d1eaf1a68290e578,
  0x8f648d2121c5b92e96c1aac5260ab3296ff6bcfc598a6c8df6b580eafb2de9a7cc8cff415aeb88d3524ff414b88bcb0cff24a93a0aa79eee74b1667c887a8cb3,
  0xa2ce3ead43df62b4a3c9d0547d0fad850a32689067dc8c53c8991a0b0f20e3dd3a5a89d2d4b611f2369ab5562f6585495ce96486b61ecfb29b232930542b0cab,
  0x474b56cf6af568b0ab4b5b442ada25898b05161a3a1e345492b55e524fb235ed0461993524a397e57b4cb710f91accf624a91b0c48d867fa0c7cab221ee648d7,
  0xf1ee3dcfb18efd5368e87c8ca396956c1426ac2ae8a6d252347d0a1fad1161469ff2529a8794da592534557235797534cb08fa6996c91e755d20a4950520a7fa,
  0x6bd421131987b0c344bd3f68e9
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 69
         (br 151
          (chk 8 4 2 2 4 14 (p512 [
  0x64fd2740d7e40d6e34c15da651a068727eb709f6996f23a3893b4c819a663a1c81adc60ce6522a4a15246390a509ea5ba8c18da6fb16e5197f0310e5bcfd8ab1,
  0x5551d4253afe4e41427cd63fb0ca32fc244aeb7818bf29cb7186539f74716f5b9f8359ae69aa4b71f6a70a793a8c218d7034287c94a8716e43a8d8ec50a788a0,
  0x4ac31833ecd393a06bf2dc23d825f9191dd114fdf6519fe1a6872dcc794a9c14e7f9c90729c872c8de1bc8fc387a9429f09fb5a1c509075494ac318637b5c519,
  0xd322249d4d41d5a1fd5235d
          ]) (by decide +kernel))
          (br 83
           (chk 8 5 3 3 4 17 (p512 [
  0xc508895b9294455f2dca5608bf27449d7e66a967b93a5bd24c991ea17d8cd1ae8ecf4c50ce6bc9c60c3d660d2b35491d43cff578a39ae879eeb7246ff49d467b,
  0x5887a8c3f41d0e7facc21511475059eab61af111dc244af8cc952c62250a3c224f7294918892546521a3c1d5624231695d7e0eab4393d7f8ab444a13dc677dcf,
  0xc7918a513d3190f29a5869d1d4b9c85062e7fd2d2314747123a3a227ea4aa5ce69248c7fa46a351c949a663a3d42fb1ea87a220d31b5ea8c96a8f21f072dcd75,
  0x2ddfe45d3d3fcf943a8c609f26b94a315177a88735ca5428c543cc15b9420b121d8290b4cbf43c245a687a852721ec78387d0d24f3dc9521eb7222d747aacb78,
  0x14262bdc4ae46c183e98a2996347b5a7d070a7c1cf78ba1c6083716c668f1ae478c5554d743c7e9ea4e5ee87e2d6e
           ]) (by decide +kernel))
           (br 88
            (chk 9 5 3 3 5 16 (p512 [
  0xb4ac3dd9a62b4c63ace461ee1fa7c872acb356c1fafe2e1a63da46ad43d1d0f65590e8b869ab58a5b4d35fd1c698ee448f7390ab69a072b9495b0f73f4adfea1,
  0x1ca39fe95c0d1717e63aadea23a94c653d0d687956f50ae5b9477fc0d0a2acc13fc5f2952357a54445a62fcc72cd0718e7a95f1d27293c143dd7f5f558a320ea,
  0x5f55b270876989d324f72910e7fce51d88acc5b9fe3250e56d297d83e92257558ff2fcb79e86396f25315ee3dc62d1c5290e9fadca3bfe060d2592247d4a4992,
  0xa3843e8e64c8cff9e9478e92741c9ee649d9484790f47019ed6118f67dca51da3adca3bfe0621c4749a4b45c6396e919ad0a52d034fc648b791a433d1a69fd6c,
  0xca3bfe06ad11131dee9491e5b87a9fec740cb7b3864c45f62dc2dcc7488fb111ea5ba145b9570320688a2ea56284f956912657e8924248487a4f412973f27f19,
  0x73d646206b734cab15e7ac8e0a0bf41e22d32bc51ade2ec5146339fe1f529aa91e31ca37a89d27c4e92263aaca30c569a944f98e5fbee225b89127cbf13f7bad,
  0x1470368f63faacd3a392734cf78b9477f9f49e864cf64a9ca4e0d7479584191f4729a9eade5213e63c44af1f6b
            ]) (by decide +kernel))
            (br 68
             (chk 9 7 4 4 5 21 (p512 [
  0xd866b9272757f114f83251d48a74a50d6628c55591ef50d6629567da14628d623cc5559f62b54b1103f1a485228912147b4e9eaa323a3ed7e418c547c0d6ef7,
  0x5b17eaba38b7b1567a792c11d7ec58fe07ebf55a4608e2d9eac33b9ed462834540c8e9ac8318630e4a10a50cb62ed323a83afc95b5cf90f5244a5628a92b4ab2,
  0xa12d494a3b8b061923074eaad7e0ade2cfec32fe2e1863f45c5ad7ca4a1e18b2353488d150f40d574711796894aae8f2722e1dc56906699fd5663d3c6b97e445,
  0xa5b1163b140d717d324e922418f52754a4456a2746b17552c33387748d5f13ca64fd231862d4c7c59dc639fe0e18a6baad1e1dcd711e3f877619aeab3d887a3a,
  0x691548339a43f11e6ba850308bc9d0fad861c9ed65b90c2d8c318dae30d1e1a56e6b1563d43f618c39187ab0c9f8b9fd461ea9196e3d54b2949452cb455a5231,
  0xb95c7f0fe2d888902bf3d44f4eab46087b4eaccfa1494a55a7f27c96a067ea229d5285f94ac327c5f9035b93e52a752221e504fe43e0e3db0cd72cc8893aa518,
  0xf11e5090341e8a174d22fc6b6042d8fe1fc5d1aedac09a53a30c0da8f2b8feab2cc508bec128e8b97b9491731b029d7a94d45d8125a8194269305ae40c2e93e6,
  0xa520a359056b9033d4fe1fd461aca588b0c618c36b95641b046b8d755b2451e0651adc6187f509f60d311324fab
             ]) (by decide +kernel))
             (br 63
              (chk 8 3 2 2 4 16 (p512 [
  0x27ca0e7a8c6d1c23d8655c9ca0a7294a8c83927adcb4519568397ea1252418b393bd45191e18d0714c8f24696af6282474b15d86675aca32bcbf17eab23def17,
  0x8aa31ea8f6185f98693a8c4457f0755823d5a68b0cc10ad2445d6194655b142ad8a66bdcf62fca90da3d8d63eb0d0e30ca935cf91ae418ae5a956f74fa74ff18,
  0xa53e68e518ae1f91135cf607b56b0c61a8cfb919673ecc511c8f18ea10a3a3afd56111628fac3438d720c2995cab4fbdc3156622240cf5a397f9199c569ae5f9,
  0x56cb3147053e4f22950229505488f928c3a9227b54b0ca59f62cc470de4e638a3ab60e34cc74882bb0ca187c8c7c8f9187271a634d2788a0b25a38d391a7c18a,
  0xfc698ea7b23c56c1c294f9518a5
              ]) (by decide +kernel))
              (br 53
               (chk 7 2 1 1 4 15 (p512 [
  0x708f51cf78b9a66b847b0e5243d2c9487e21d526f52b14a59294e4d7a398ac71861f9468393ab301ead11e54651d8f4b6294718e5293ac51f6b598e9523deeb7,
  0x1036b90ec30a53e4d713e51e3a9ca842854683b165ae9635d0a7d0ce83618a569bdc17c83245860af2148783b0cfb1f2d35494713e54be46d30546282f
               ]) (by decide +kernel))
               (br 123
                (chk 9 4 2 2 6 17 (p512 [
  0xa2543688652b1452646fb418a92d4a3c0c87bed1eb705317c91628a9438ee6683a9dc8728aa08a1316f6a3618952968314a7caac314ad55a3d6e28ca162d7f17,
  0xdaab21c4388761a4641d56611076296a7527a93a729d888a10a191a8252d1c5fcae3a9f13a558c7298c53ed5a2acfb5f92341c41d565314681b14bf25a52bed2,
  0x325f252aac689426287551c8d5f5f0c9444f619e96b597b17c7783896a8ec520e3b95ac30a6c70f651b5d56872b6418c929a92b14a1698bcb14a1143257c83d8,
  0xced761a464792330ca52d4bf51a74508bf0ce2bb274b53e5240d2d8e8a114aa787ba5ca441ca35f9af112969fcb4534ee5fa7f1d5583eb0e4618b3d4b43aca4,
  0xaa69f4d7618a135cbf55850a9e3d4fac351888992919a654aacbba46636282ca3cc32fc1dd866babc61b347daa461a46a33a9ec475ae5f892afe0e3e437c1c3f,
  0xe31462a94b79323a8c7a3a4f5b18b4f51b0c0ee57a8ea319248a3e4648c6ba3e7e56d3f16a31cc33c92b231865a8355fd1e0e2232508391a22c552aac3446319,
  0x25aa499a5ab1c5f8ea62875314de2b929445230aec5a7f4724abda7f0f83883d6d4f52c7
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 18 (p512 [
  0xa68759869a974513e918394b3eca590a7dd1c430a961dde7f110295251e4f8af141478de4f95c1eeb6439394b15c432b6632974d5b90f2cd4b2acd383c8e7ac5,
  0xf41c916184f956af7c95c82a065bd5b3e6ee1edae4a55b504f98390ca387cd1d5e8292541cf58782ac6095e53478192d4867eb728e95a9e2bd2b10ed37c8b71,
  0x9ca8c5b9668b8fb45cb34a95c20aa3b788bd6e4e63a065fd392465bbeca5c0c8ba46a0c1caf29969034ac83a7d250b39395e8197752d8729186f910e579ae2cd,
  0x53e0f50d8af87d1c435ad3f5b8a11eaa5af6c767d27bbd6c61a46949231edf6878a5d1d232528f7a856eee91b0c876f18749c69a4e57a3887179c8331e4b331c,
  0xe7e49d3f0b759a227c93e4a52560dac496dab3d2c7c92760941598ab2b5257d8a6c8d254a696570d10f525622570792bb0e8e218c324e8f31e4634c51c9cd741,
  0xb05952e232729641abc55b1ca39f21a77b43e52297479294b1244ad6ca5ca62257127ad90c90a53039592128234df252d2b9196548e22494fd24af91f7112bd1,
  0x4712352c870fa6d16523e4a5ca46394787c8c2ad4ba3c9c1572716d5698f4b24eaaaf2a495e8e21c441f55e1f4ae2aa1444587a3a1e93a0a56d4b51e52f5a094,
  0x7e95e8e242aedad5b2064ec9c4ea46aed2c5cd42a595e8194b928c75b5ea570d32b85710c838a70f0da9286d68ab4819f6da5ad815954940eba48caf15ec92df,
  0x21c7da1e91b250710ac12baac479821f27aa1ec321a8c43d863d96943ca36bacc2ce4e87a9614783946c332486bf29640d5a7dadc2b4952ba42a694d3f490a22,
  0x1073e5231aea91aea518683982
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 81
          (br 151
           (chk 6 3 2 1 4 12 (p512 [
  0x246c54a5866bc9cc72dca3d5c304c39ca3a3e54521f0e17e61b06061fc30cd63f90e37b146bac437b16a79398718a5f96f03252a38bf3fc9d4a14ec32c646fb
           ]) (by decide +kernel))
           (br 61
            (br 83
             (chk 8 4 2 2 5 15 (p512 [
  0xe4e64605ba3b0cf79392549c8fadc464fd93c8d3afb18691aae48cbf35c619626b97e897b88948c50add3a21f2357c746b854ed6c13ec9d5ba1c8f8d731646ff,
  0x461e4e43067a93c3c51d0f6093903f0f4e887d1d2757acc9ca1ed7a5c8c449ae66887c8d1f29329608c348dee1bc31a33394a4754eadc29a60d2d8643e4a8f9e,
  0x1293e465d8249457ab72912df34711a42a0a215f26f28e810bd7c98f51d13111ae53e4e5993d3
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x12462451d43c4b238fb55c55bd4a535a2444a464a46f7a92952a5491aa6835b8509f71d29aad29a3ecd1526523eca192d1ca6852a9a7caad5a0d5534fc9d7ef7,
  0x46c5588ab21c7f123112472d15b1d0fe3b93e8e8fb2647d4a85f1f55ad35e81baac878afa8f23ad97c24542569dc91982b5956d7578851f29197a8e8f594a5aa,
  0x284d73ed8655ca58224ad734cc518662d1491a4e3164b47528871dca10eed343c9f475521232fb5c2a54d35c61449dc688ee379f48703f93f5b2fb14835686ba,
  0x2fe8e3ec379f69f08ec315abf938c3099a5c8c61c3cff09fa3947919fefb6b8c32cca12222594a7ca2469bfd0e7f10e284876b83fa24796292323e81a8a93c44,
  0x38f94d358dc8fc3c91c9df6246338ee9f09f5995a9d16e793787a8fa9f12546582d72525ea8532b125a908ff8fa524a51fb5ab6315233044708962b0c6695eb3,
  0xf9f6928d791c9c4f93927cada7a3e47d672d62a7443e9e93a3e1e4b7a595618a5090f3fdae431ae16692c668e628ab948d3449ac60a4655929a0c7cfa2dc2dcd,
  0x5e461dc8ec6433922893d4955b8633fc87bec7f92ac1132bd1ae439f4d18f8d11ae3e5863d46f5bca45bc8c344f27cc841a42088e7a5bd4f51d1f9c94b251864,
  0x6b1bcaf1ae57a3eab07d4968e7da7c4f95f2393890a4b4730cb30c333b5c2ce8ed308e9296621a3f2743b142be8e888de438d30ee6b35c6f558671dc51e9687b,
  0x65c578af3ecd74715b9caaa49521a3d5d0314a489ea57925346431f5b816da31f5343449656ad325057d2cd621a3e10d6f290fa4889152c848f9ff236b842afc,
  0x1f2877d8d13ed0396adc7a8d77f8ff438fa55b04344915b9ae7913ed32b47fa3e4a5554e696ad8c31a62d95e9f1bc4a67a92afe8e
             ]) (by decide +kernel))
            )
            (br 123
             (chk 9 4 3 2 5 19 (p512 [
  0xa2b46b9b456c75564e4814749cab5f657c6198a8897e4093912cab5bd6c34a3a7a9af4d4487db5d1d2e28ed154b2d06352a2e2225091ec124ef911e41a955687,
  0x8a5ab5c30df2488c2ad47556304ab14f7d91dad90f48e824a64ec3222358c53049155b4c535864a52724556bf448a3a3e1f54c4b246629ea44aad6f3d1a66ba3,
  0xfb2428ed6d4a5b4688689f4912dd1442a074d246a6c7425556f544d0449d5f51d1d23cbe485277c98230d290c59ca8aafc8df61825fc452925430d8a5fbe42a5,
  0x2934d54d5b9c9ea272a9a9eab252fb1a27da4b47a2c9c908f9306722fc92be4445ea8ec8d5623448cb745475f6474629aeab25291bee9a4943d64a93dacbca9a,
  0xdeaa4850d1c8795a48b45497dd148e8d12664615a7aa3a23579656b72323b172654f0afa3b36a7c947ca52224f562b05564a51d143257d8f5293214769b39147,
  0x55ca134468c0d2112a56ad648
             ]) (by decide +kernel))
             (br 158
              (chk 9 3 2 2 6 15 (p512 [
  0xa3f46997c62b0435c8f2158a3b96223da6891296158ab7358d7304b75acfb8f8d347cb108930587271a6873f9272dca5c7cad90ea99fc9396e2de3e3fdadf2ab,
  0xdf4753c1be8ed309fa3d5c34489315863e4b15ad3f2735888a3a2934744652c30bd5358659c8d0f7d835896a799caf43d575bd6c5b8a2379825dc60dad031bd8,
  0x875bd0317ab71a619d3e6080c445129c94992a3ac3a388f92961d1e4e304b30b794a4ec524e31ac69e1ae59d1e46fb15f51d8651cc3ae861abd2da08a71ae598,
  0xc151118ac3448a4a7c631bc6291f4f8ee318de93a7459a25f247d235346ba9dfe48d8518a4ebe4224d18f8afa38ec8fbfd6e6b05bca51147ebe3e5fe496ee3fd,
  0xa3e5992791b14489ae13e6b99c77618c343a2435d3eb103bc8c4b1bd1161a9c35e4644a5a8fbfc9ca4e7e84eb0cd33d58222282a7d663d46193f0524729a686b,
  0x3eb0c4fc7ca3
              ]) (by decide +kernel))
              (br 148
               (chk 9 3 2 2 5 15 (p512 [
  0xd0da5e95e1066b894d621d346b96d3d6721acce81cb58a4147dc3d2140c6294b3ed47929eb3906b33a3a81cb53a4146093afb5884e9834b15fa590635bed4eb7,
  0x4c7f58aac524d734d5635d3a3e577167178f9860dec3218b330cab12cfe30488bec4b53a1c4392d474ab7a88715ef50f2579212ce3e218d61830336d7491966b,
  0xd73d463a0c529f2304ee2f8de9d358c735c6b98e60a246ba7463a663e17e41c5cd311c698d38b8ad2f50f93a74279a61dd1d43c834ea3e893f847d8e4ec8cc13,
  0x4e4c747e4614a6b98c228d34eb0d233f85ea9237a237949d4d1111be9693c5c1273396d8637c8c93a1e48e729d53bec2fe96638b6378d717e831bd3a1f4af112,
  0xa3a8b9bc5f848e8ea728e96a7477619233e46197e9d2472d378f920c61a0a81d1c51d8659a2e63ce496a06d735d2c5f8b31acc60d6671bc35cd65f8de9d61947,
  0x123127a3a2e8eabe63b0c618415872755cc73a
               ]) (by decide +kernel))
               (chk 9 4 2 2 4 15 (p512 [
  0x3339233fc6f21ca5bec7f98a7d98e1f69f3fd663ed0e1af4b31cfb12d6e891ae24a7a9a32313268d6cd648d4b7da7491a723053a2dcc1448b72763a81aae3f2d,
  0x2488d3d4b3ec4ea9b25166908d31a3230d13f4d63faacfb9cd6d8a2a6b5d2cfb2227c9ae2b305a3aae3f27246528a910d5a415119c888d2c90d34a7d0431d7d5,
  0xabe96222c155d1e4a52c157253e6963fda71f18ebf9ae1fb4ba38a5957253d63ec518a8f8c3aea60c7c7f55c3e474122e7ea0a929872bcd3a28ad5268229481d,
  0x9eb118f86b1b43caccf9908f941523156af2ee9191268c7e4ac50b3444ad9f6a72c2b18f8f51f3214158a21f05112f92ee60aacb5bec414f961cd32ef1118a58,
  0x41e932ba88babd752dc8c3d54988b069651ca3a6491ad6bdad822646c7096b717ad324a68b05571f16da5a927d8fd51c68c3eb61f7233e456cd344aac3f51256,
  0x1211f690aa63ee4655c647d956ad0ad08f1e59c9481a463f4c3889929feaabe
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 89
           (br 148
            (chk 9 4 2 2 5 18 (p512 [
  0xa30d172b29196ead20ad74765a29c419ae0fa6720cd73ca244c94749cf2f521e939568b96f4f0ab0f67f618612c430a864a8b932ad24e45ca148d113ebee729d,
  0x3aac764234d0301ecababb0d23a5ab67dc3c10c5741d8691857a46c32ad1f93ab4339f6b70f5619325b94f21206908d343e9e8fc74296c381a46ad95657b5e7,
  0xa9291d2cf60d81651a7b19c3da64b6c306741cd71757a9c56923578fb2ac55a465bd2c438785569655b0c87bee0655c48d868b9f655ab4d79385d246a7d355d1,
  0x9a634ccd9ece469a1f1d4291d20c3058655a3ac70c31bcce55c3c9eb5cfe1a6673241865b339a68b8d6cd2f47da933d10f33b5e4e2934b69d0729621e17a459c,
  0x61f8f660b1460ac45898e8f2d6d37d9fc4e45b1ac8561847d2e2eaf24647cfb31cd323e83a1e5e9b58221c23586c723f0f548246c12d9f663b0e83c3cd318a7a,
  0x908f6998f2d52b14a58fb2ad8e218fb2ad23335a61f6b745c3398e8f1566ba2e43a6582b106f69952608a94b4c1a986f41ca5c94a5d3e46618f534d078b8c118,
  0x2a4d30c72946f5596f2510ea4a7afb18e4399a7d18242a65170c7818b669854c0c6710ed331d1e31cd345c63a06339f52a1926d20631dea7
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 15 (p512 [
  0x86b77d3ec23efb2acb621c7443d07a5882a474b22291a3b5b619feaf0c13251d559232aeb67db4c879a65584fd1e0a524f521ea7c1e462b6a5a0ac357c9d4f3d,
  0x232de9620ed340d572514721c9569a1e6089f2a4cd92d0440d0fa396efb0bd47c5b698c1338d391a646993e504fb91c9d62415752d4ab97a9d12547d41486964,
  0x40d5b259c846abc818f29d192ab0fea90c93ea56420cd7c88f82d2c6990efb11d87d4c819f6ff2972323a1f74b87adc92a4e40d0e5b9aeab8f866c85231a65f9,
  0xcfb568bd4ca763f2d18682a1e5b857a06c35064e7d88715f619ff030c31ec6ba5abe4a57d532a5232972516efb15eaba4f413fe5a2dc3f5867dc9c61cb48192d,
  0x623e92d1d0e8903f6995e828af8fc5d8b3906134e4e48cfd5798e30cfb9c917296559f663952ad18e40e3a4960a7fa2e304f5215328922e3ed2745d1220b4b45,
  0x195f1724a5a99a29d7a2be2e5ba763e1923ca3446a149194e60a74888a6a934754e4e92d3c31d1e4f84fa467b5788f9f2794eab451cc730449cae33a74fa51d8,
  0xfd4d59481d150f8c882c8d21a48cd1fc5ba764a21d4b3e4ab90e5ebfc31d0e5397ab72965bc8c504fb7f8a5c96465e4898ea64819a6a587aa9cc735e465baac9,
  0xc10d6a5abeb7411567f8879ea7d96e463364235e3a494fb9392544491c858a1ecfb2ae478fb52d5aab156b74763e2ad5357cb73fd194151dadcfc4399a5e8d34,
  0xa5945222b2a1f25b6aba2b4cd43c6999b2747419af52f6967dc8d6221e7cd5c5596e8b8af7cd2c55a97451ea52cc7a2a3a2ae1f232d67d9113e557278f8a751c,
  0xc743d0334d050ce609a65364256490d34bda3b1482aa71f15e34d7a
            ]) (by decide +kernel))
           )
           (br 61
            (br 63
             (chk 7 4 2 2 5 15 (p512 [
  0x3124318925d4381d64ec511a558d61eb4b5de5262a9d1ec30c5579f6448a743871314284eac155afc18b47ab8a523829b15215dd0e7ba7c47a0643888a9d82d7,
  0x12315a9921c3797a60932ab3ec358ce3a9561222fb14ab568c51256299a35a7435a6488bed4e444ab3446b315121775fe7ead2d66
             ]) (by decide +kernel))
             (br 83
              (chk 8 4 3 2 5 15 (p512 [
  0x143eaab293de962534b958a17da161e5dcbb90f6b54d0717b52d7e52e463148d272a12dabc53c569f7554f65291c3e4ec3162428a1186d708521d870f2653aab,
  0x424855e48cf992ce47aa7ab59f71d7b85b08a5697a7b93d9590c478b216e63165425e94f2dc8f919292dc8782850ca4f73ed534b0a12f4437b99a6f0a1556524,
  0x8796c48dfa1eb4b236422fd230ea92cf5476288317a82d2e5218a94863650ffa5a7e62ce5232d94d0fb516525ae42c9222948854eb5c1aea7d2cfb94a
              ]) (by decide +kernel))
              (br 125
               (chk 7 3 2 1 5 13 (p512 [
  0x358a1414a7cd1d3e4187cd1cff438b748cb166a4430cb748a1e0873a8d6d3628752dcc31864fa1d122dd6255aa494a221bd1e1ee93d1cd74f833d2d6e2dd569d,
  0xa52acb116c6ba7c20d424a93e5f99c87a3e6295623ca527cff18afd6992343d9a34d627914a5f93e142c513ef76991d669561fed
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 22 (p512 [
  0xf4de4cb4c149a5a43252655ed75596eb10af1895b5acc5a594b3456e1eb47306ab15a314f74795718291d2cab4f86749cb157d0413d565e982578bd50a65a71f,
  0xaf3dc579ef4f0d67b92240cf736d2d5b94b0d6e9d0fa9291d7b86297e4fc843068f257f86f2654b12562abe462649285948932af10e488a12bcc527cf721cfa1,
  0xb02a3a4521a58c327ec227cc337c94579065593e438c327dee7d0f747a65a623cb58c5578d11eea3c94b6ab6b843deea3d2c40cc6368ad22448a846b7ba1e13c,
  0x43c2f95aaa98b290154647d5087d56c442b4a194c150e378c50ae5eac2af4785741c8524e91a3c90a0a96a1ca3a4e314ad1b51e3250f2922294bdca39472527b,
  0xf251067b9024450e20cf741c3b1acc0a1d223794ac354b14204ae83869428ce1c4ad296a114327948a59ac5f142857b90718a674182b8ce41d2c689ee853e8f7,
  0x949f244fa1ac573dc918d67ba536951e4a5bcf757cb7c8e9f4b1073fcf94a450907236182fa44fa855789f0595788d224a59286d3e90aab608a50ad578b627cd,
  0xc20c49205425e8a6a927ca851a234f241d03488914ad0327cab0a66ba37465914a1ac5764282a536924e82a565d29ac3a4f2312788bdc253473ded339618ab2,
  0xa1429f4a397a6092549ca0a4b234f96e579ae8f08f12475618bd4f88327d4230d0e20e928a14964ec32fc50a4a873c84faac5fa850a10ebf48c49cab9f6b6d32,
  0xa7cbf699394a53f2d695c94529129f90a998ea842846129448e962ca44468b26baad5e698ab40cd3418ab1564cabd0e156d34f89497eaf15eab12ad322266a3a,
  0x34c5ae527cb4455b5c0b6a5d1e5296a7215329304635b929265062dc41cad94a4f6b4392d2fcb717ac1206a95580cf1161a1cad20c5e
               ]) (by decide +kernel))
              )
             )
            )
            (br 63
             (chk 8 5 2 2 5 17 (p512 [
  0xe13a53d2c8fa8e2b696c7a986f52d230790cc3b2468e2947d22448a5abd31d5ad3838c5053bd4779c8bd48853b0d230ec5b568bd8eb4d1e4a492d2d4745d7eab,
  0x1e5341834eb634c619ff4b1ff3fc999c69cbd4e12f1bccec35f888be432922539f2891475f9fe6398653b4d0e08553b0cff47bec82a4a878a53044895b8eb1e8,
  0xb129c6192341d4e29cc3438c347a446186741d5e30d1e8318a122c522586164df5b699ac3a9274e85a96d032236b297937ba1e2c4f93047ba2ea5699031eea5a,
  0xcb5ee02968f9333ad660a9cd70de87948f749ca6887215f24499d8a252f51f2c52251e25a9f35c29c93d5cce47d1cff08f35d2f629eb230a244886a598e6fad8,
  0x1a26bc952d13e5f89f21d292647ba5242a74cef948c63a1e24e7d35c9f314833fc4f8feae2150314ed6892461ae9cc94ab
             ]) (by decide +kernel))
             (br 71
              (chk 9 4 3 2 5 16 (p512 [
  0x78a77e95f1f03753912214a16195e5ea45a6314bd16a3dc9eb72222bcd6c38195518a569f4316d32504fb0491b4862a70fa4895e44a648795e246af62b5cb6ab,
  0x48662d5ae43cd724a6b9325abdcb15785302e571ac5483e6f0da378fa85094b04daa714b1f4a51ac298d64cd1cdaf70fa6295210ac52b4da315fa8914e92aae2,
  0x6706381a765228493c7cc70c321e220d6c39485b8fa9da67b9112b4a147c61b1ca3c3c464ad53a3e81a7417d23a3a7ef74192327e60b1ca558bec5292229a5a5,
  0x6b0d66d61ca4a5c7d3a31416c6f31d8aa5ab4638d6a944848a7d2913e8716552d27102214dac514b7e92548cf4609f262ce58625f2b439ad4e13f471adeed30,
  0xd8aa390d0328e87af69e98a4b24614a7ca44b5a584ed2c6f8194b639ac27c832465b13e18d875b9594b17a529234e522c31bcc73594749410c8520d86379ac5b,
  0x21e43
              ]) (by decide +kernel))
              (br 67
               (chk 8 4 2 2 4 15 (p512 [
  0x851a2bd3f1f35f4a8592250753cf5a6ab0f75a8d327cf2107813fd3a097d1c6b698a987b1401a9ca69395fda69d7c87bdfc9ea072f3fe7e2dd5616a832fd4afb,
  0x2290a5a5f9634b83852dad071faa2c5cb49fb0514e9288941e2e292a782ac492888dad127c87e3e52b83bdc8294e4a9252bd2d49e0f290b25ad3e1f3450fd074,
  0x822228fb1d4a21e7b98ec105cb623e298d642b14a397a278d62953aaf29c29e524e64a96bdc47d3a495117bc0d6e18e878d62d2c1b5a5653bf85bbdcb110f629,
  0x314af61844b0caf31ed6839477f86b16c1553450a0e88c9441a2e3588192e5eb120e0aea79798719cc761ca490a9653bdc18aaa96e8e359873d95b4c2bcbf31d,
  0x12960dac3f1ee2dcc9948c713ab77c8b52dc5a99491449ac2bd8aa3a0629641abcc735cac
               ]) (by decide +kernel))
               (br 85
                (chk 8 7 4 4 4 16 (p512 [
  0x2cb2d5d214fc358dd4e57b4cbfa3c1c318d65286621e3ba9450a3e91639ae65c5098aa7bdc3f47c529dd5e3ecb528e7bb1c578912bdee8fa0c51d1f4e9de06b7,
  0x792b4b55318a4b52a52e5648d5ad32bca0a7e96c0dee48c5092a772bc2b555a28c5a0a9caf98ea995f03948ad10a489111ba9c4a98aaf9e87712a568a12b46e5,
  0x52bd43ea56bd2971f3783ca24f923eaf418af1ee5ea3e2bd0f274bdcda56770d6879bc5543e95e63a54ee4b51f18f8718a8fcfcded320efe5306b31da68793e5,
  0xe96a516d1dbb94b5f69a40e7f5303bb4e8e34e3e1af294445729e5615ea521ec11a711a5d7c2951a63852b4cf742893a2e53b4c57982449ad3e3dcc70a72d8c5,
  0x292f734d031dd052d44e8377bab6214888d67d2bc836090334c81a1e495ef291a71d2bd4a2351d414912bca516d0320e7f4720651ca73dd8252c40
                ]) (by decide +kernel))
                (chk 9 5 2 2 4 19 (p512 [
  0x8f5b2968fe4cce0851ae4e9f95e5ed35388d3fccd1f2911ee638f747cffc991f3de06671477ba3eb5a5e8196e87a7c1f92f3396b639ee8796ea71fe97cfd06fb,
  0x3ea464b7bcad3ed314a878c9c5d1d48c8e8bf1aefe5b7b8c304299d863192f16d6257292969474b6228ebdc31c7da65ac444a694b29a58b6f713f33c3d2f0632,
  0x99a5894a63a151f359230ee7acacb66f538aaa0a818fa49c5b0b648525378af41d1d8a49c06cde41d1c30523a3ac4aba5e314b6a79e848d127a9226731448863,
  0x97aa14a590a63c647ca4620c8abeb1491a4e9292349eb6f7051468833147d214aeb79073e5233d2732f35893d1d234bcb6c3044b0dea30d0a2751909d61bd47c,
  0x8b54299d06f731d6f4b20e47c575886741c7b9863381ad8ac357a5f2b418f71f27bcad1f147555395deae9e8829f3294f5074181fa0e831dc286466394a8d13,
  0x5e45d3e6b7b91107d2d8d6899e8feae3047c9bc639ee1eef93fd3e578a74199c4953e244855798e2227fa7c7b98f9313227339aed620c9d0c19c8a14f95e1125,
  0xdcc73589d4b52728287a5a9cbdc3dcd614d4293b292053d60892a4e5b44a9c4f882a9c52a7cd6af05b31e8e7b9fe13a0c5dc60abd275392924a948de891ae9c9,
  0xa094f2353d2728f93157539825a96c8ea4e1dcb65acb7afabcc70af2186b12335abd0f15ea720d8a03b90d5f7b40e532b1f26095f1f294d1e1e638571225ab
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
     (br 142
      (br 158
       (br 149
        (chk 8 4 3 2 5 13 (p512 [
  0xb97ac3538d11a24ab3cb119e61a9c93a24aca3f150bd699867fbed534524a40d9e5a91533ca7618c36886796ac334eaa55cb530d2122261aadae48ccf34e3f3f,
  0x5488b5d561ae919ed15618a71a653952c32c468ad59f2124e24d5e1295ea3ead2adf640c58b3cfb9285a6e268a2482b256a1f45aa24c919f29618d32fd572bca,
  0x34b999157b4c959567c9c5599e5f8b5b2cabb485eb56b5ab99d3eca3ad75915a68aa64e30cd14055e2bda7152064b865c8d15bc8b516a91b2dae48d11454a6d,
  0x35c2a4cfbc9af2515a5fb4454b0ca699eb52d216c7dac2619fe89a69
        ]) (by decide +kernel))
        (br 159
         (chk 7 3 2 2 5 12 (p512 [
  0xfaad0568deca995392b0e18747272a9d7da2173619fea7d5c565395a9668b1662bcc3478b1a456eab0ab54f02b8ab3450c33fcb71ecab598c36b9ef69b5c0d5b,
  0x23e5a45596eaf47d1192939485191ee88c95871254db5d8621e8
         ]) (by decide +kernel))
         (br 138
          (chk 7 3 2 2 4 13 (p512 [
  0x154aac1fd4f26f0f26b69448974045e9a6b22b4cb47cb48ad565968fc9d0f4c9272d280a65a65ac7b23c3f9e44b96630cf6a316b33a8faad9688a24ccb4552fb,
  0xa6b210141577b3c9ca3c3d32cb2b243d1144890b2c8b56acc4c83eb2cc35ed5ad30bd7b9662cc5e996ad69a6c5e959ad882a6489658898883caf4d1a68f75851,
  0x6bd6cbc90f28ad123d522
          ]) (by decide +kernel))
          (br 68
           (chk 9 5 3 3 4 16 (p512 [
  0x8a9dee56c4bbed0324647e72cd14e91b0e1f451758fa6a93b260f31f5592734435aa4a3aad6ba687b9013d50fb1b2d6bb494d4d843c976596b51d572747d6757,
  0x52b8d355629b4134448abe4de22fbadc3c61df68f866acd2347c53e8e4be0cb496a669624b8a3b2d6b979474e5198fd8e061ad1f16447e07711231f55a649ec8,
  0x3206d1488ff47c67a3e4153a56c0d6b3908fa72cb9190520691d3c4468ea0d7d6608b5893a53a0571196a9a6911536a62a6d72dccb53c819525aacc9c9f6971,
  0xa9e51c64bd962a94a60628ecb48cc97aacc67c7c324ad88ad23fd1f3d5059387f92361ab4d133c51ac44eadc51881a6a9eb38195b0cf7db1a65c450515a53d3b,
  0xa6a5dd62a68a94659f23123b087dd1c54d8cb89a254ad69a5ad6733cd74646b9f6a9a787b2d6a393a94a45570306ba47694a4c958bd42c5fe61a4633d010b5a3,
  0x48c05191ff4d25c68
           ]) (by decide +kernel))
           (br 89
            (chk 8 4 2 2 5 13 (p512 [
  0x194ec317eab7d865d846697afb53ca0a9e8c9fe7da9c566822f58701919190cb81d3d25679033ec7da46650cf819f69519e7dc947d8fb8fa46ad1fe91bd55327,
  0xc596558792c2992a4a7a823ca54ad40647211562d63e4dad6a7d5c2c44a533411574fa396b7f894dad2553f0a3461574f58d1cffa685a5325ea9aff1694ea52b,
  0xf69b8a7c8e4b691fe828a6aa77930e1e29d116988fb349bb4df656443d865aad74753e073920253893878c32d54f81861d1d3724ab143c69a9ca7af6af91d142,
  0x12524c81925668fab124661a9c51ca7919
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 18 (p512 [
  0x9da2b59c861b3c9b12e32d9e59d6327ab8cf12ead14753e067f881ded5b1a2cbb3c8cd39094f49caf986fb25d530ad558ab139bcb2cb758c8c619277da9e1f4d,
  0x2e4640c3f8cb51c8cff4b9632ad831a25e96323678ff206619972333d6a1967dbfd730f733cab4ca3233c7f6896b1e5295689333d2f58c0c56c1429d2e6795a2,
  0xc0e722562323908d1255251a67f9af1f045a45972f20aada9e6b9053fe8a888d15a64292c8c819a2b192afb54b3c2aa7dd1e06ad9fe2b47f9f65ecf6a71a6b13,
  0xf736a48ba39fec98972d6c6cb15951d9655e6c34eb62c4b535d962739553d5723938694e56947d930d15a4bfb992f2728e8faaeae554ff60cbc8f232c2accba3,
  0x12a2f65291895588bd4044ac64f22d4a3688fb40c2cc94f70b12f52240d323fd1f23f03b69032c632950d35e8bd2de06f50b72d64622d1f97b467251c9a8b09a,
  0xb15348c91ab522cb0bd7fa466bb347b9ae7fad42f5035165ea9a1ebf7d90356d371f665c8c659f71f5b8bc8c96b9f62d4fb4056e48597231ae5b9967dc7d5697,
  0xdc484f6ad3f81ea6995d9656d1cada3ed71414e59669c9d6256c8f3ec7b2dd4eab0bf32e5e56c59e0237b2c80b5c65a8c5a9a232e8a7f865d7e429b918915149,
  0xa2c14346067daf435c84f6b71ee53a423d516141bbac50165941adb4c5a90f61a06698d72f4b726c3eab4f6325692cf214960258cfb0cb9c9f6a9a763e243013,
  0x28ea2c95398794f504fb23299939195644c992b3d844cc85258085ece47b51443d599ca763ecb0fb7b962494ad2c68a56ccb35e4243d5b3dc9ba72329d45e672,
  0x26d9b030fa146fb22c7d9164d568bd3452135e0220b273dd1125e7ba22fb538a2a72f74db0c90a0aa28f5818bd
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 68
        (br 159
         (chk 7 3 2 2 4 12 (p512 [
  0x945656c31424644d95695a8426d3a7b9f606bf0b192a6e67a2a273052c55631c8f98f0145536252808c35bc64669527b12a495868faac2de4a8fa6d4f81ab6b3,
  0xcc44979621172547d6e2028f89552a32b72c5563fca989347cf7c5add370310f415377ba2a2ac9b1f4548ab4eca494c644dd3e063350341424d4735ccd8198f2,
  0x2dc9ca331f4b45b9928
         ]) (by decide +kernel))
         (br 135
          (chk 7 3 2 1 3 11 (p512 [
  0xe273474a5631906b967778f8b323e31ece58d2758c668e50539a7c0ca0992a7858c9da3b2cf718b7ba0a51cf758aae4b2326e246798fab62750394891c7e72d1,
  0x2c4c30b7446eeb492950a944dd4149d974d163a3aa628aa39497
          ]) (by decide +kernel))
          (br 156
           (chk 8 4 2 1 4 16 (p512 [
  0x548e0a495278baac56dfe9384b63eff26d3711f66c9df657d571ea47d4fb3d1d0581892c0e52b31f681a4a3ec539469299b471eaf76792540e5249cfb40e32c3,
  0x647dc7e0649652ad1ee4595a5ba22a719e8f91f44424e8f277d9190cf5893b1f41606b509526ece589ee246f74a64a51e9e51d5718ea723f758c87da07198892,
  0x56d478fa6e949eefb07aa4aa13263e8cc0c7d91f496069d24e47e0651d1f918fb2063fd8f2392ac48f9734444658f1f3dc8cc95f648d474
           ]) (by decide +kernel))
           (br 85
            (chk 8 3 2 1 5 14 (p512 [
  0x32d14f939a2346567a94f91961574f58188fa063d94f0110325e02489a28b8f75ad0511648f7b48b333d691eea0aaeb4aa7039291f136639874523e8bcb63335,
  0x4f4d1525aa948fd6e563d5252fe47996b10b732e069528a8aa8c8aa032791d048f8bcbed034ae823ee524ad1f4a5ea2071f18664d1494bd55a2fc256a54ad163,
  0x4a56cd161cf730e7bc7d17948c72fc92b2c7ba069b2ae8f96a54a945fb0e5624af74550145c80a331fb1d1454c7ba8e59d3e062cc92a4efb8fa2e31ccb0c381a,
  0x49c8fc0c8095740cc33d482aa69a5864b2b0fb496d254a464045abdd87618b528cd12a5
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 21 (p512 [
  0xe49c27563809ea516334711993d3e060a57dd0545127658cb4cc062a4dc818fb45e8a9bc7ca398e67a2e28f2781c64a7a3e91bd65a47c8ca8225e4ecb26eaeb3,
  0x6925ef528f1952b0c5fa4a48d92b48a2d8e3253c7d4ead66b0326e47d1191858e3efbba8a3bfcc34a4a2a831f28ea7a52a6a848c901569417a9474054288c8e4,
  0x29f238096e94a5caea8a92c7c9293e458c718e61caed6ab9238f89b27cc3479231a245186f55192b5f8fb48d6ea5a092523ea2c64659aec9050a9602bf20233d,
  0x52b19a2961404b49277dace4bec60cf5bed301495ee91d146692f7b858a2cc315a9d2a53e63880cbd2d25b1951d1e9e1ef2b53d012f249501a69013dd254cc8c,
  0xf48c958f64acceabb1c5a65eb515f5ae5ea349def2512f4a4a55b96a31cb52fe5692b449394755e568f94755c68c7eea1932f47d71b1c0496b0a2c55249d2b49,
  0x993b0c1accfc3ad255cf55a656173bdd5d6149d632e6b1cadee808a51a2809013d6bb4d49d2d2ae96c65671a296c7c162809a35d95d868e47cb105b99667cbd1,
  0x468a8091197a2e96911639154452d25ac7919194552d959452b656d32a6b2cc4cb4b0856d84d165a5a88c8c8a97e044d74598f2b28e3eca148e03192029ba9f2,
  0xa764e7ba8d964dc6699e8ac7cb0865a530145e8af734a9a9a28ca4a94929a6c9d4218e307693264a8cd16222328fab4d122a19f1f8c9a25fb1c9ba8af796bec4,
  0xb3e4f2322e8a8c3aeacd2467fa8cf70ad7bc558e93863c0491ae294a9b271ae489272660268c5458c9393c64a0929a28bf8a9458ca5c56c49c552929a9499c4f,
  0x1fe96a4d533dd2f1473f52d49d267fd342146bd1d2749c549f0f5405eecf101678cf9398e9728e96882c5519404a79a25aa645a9a280
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 148
         (br 149
          (chk 8 5 3 3 4 16 (p512 [
  0xe5742024ecbd4139c0c0fa932757b33d4181c84b9824e8e7381d154a8a852d34285ea3d51669c151528e3b9af039f8a2a435740c50cfc4299a40e42a54555ec3,
  0xad2e28e6bc0d2167a2acb2063da2a28f034fc819a6970c92fe06a5455564062eaf0a92760640cfd6697e1532f12fbda9e25e8bdeccbbad14978c7a38cb49c859,
  0x8ba6da624c678cf63a449b8190134463a6cf5558a145ca766af417453a4a7d94a739792f8b8f64945154780d5ca2c0c69cfd9e40d56bf0f740e8ea99011eeafa,
  0x9af471f6818fb40e4aa56795513b1f202a118e4dc0d9ab114735e061ead39f8d309b639af031474be0701528d32ad5335d174bb24638cf19e82a451709567a82,
  0x52a2a9f87b99f033d8a656d3f8faac6792e8a97128ef7142cf8191f7daa48190397aa66b8bea79f647cfb1f70324a7a
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 18 (p512 [
  0x5e8b2f22b374d887d1c7bab32724f8f1738784eb0e4ecb187a6ad63466e28f73a2a843de2e9389d7ecb48b896a964e515ef2fa793718ecf56ccc99e7bc9672fb,
  0xf440cc76897a0d124d4663d1eab4d9691f166a9c94929258fa2ea6ab4a6b4527a089287bb0d2756c3d15404b5a5ed19b925504b145c24e067b8d314653a9480a,
  0x51a067bd1d1719e8f9fa8aa4487895494f78f91f18f25464d150a968a30c69d14495551a254d152781942a524ea9ad6a69ae979791955433da34519e33e8a4eb,
  0xd5257c95562a78b093c5c651f4dcfcaeaaa2b2a3a3ebdb3d96063dee4a5ba949747d372f15b93aba13a58c3cc5a4f1f1865f8e2a15299e5355d30d2559a2a115,
  0xd671f3225594d59da23356d59d8614a22c8524d872747e8b190b333eee33ea72501d967251bd6e3dd861bcb7adc498bb194587ec056d0bf68987190ee30d3a3d,
  0xf6b49676b33c558d15b85bb44cb679015ac559f42accb1968e9933
          ]) (by decide +kernel))
         )
         (br 138
          (chk 8 5 2 2 4 16 (p512 [
  0x865799688b126e3ca3f4117f2d15d9ba82485a21634d5052db0c8c3dc93a68add355911fb09a2aba3891c067e3465b2b27e7b9a632cc30cbacc04d191cbd5a99,
  0xc6ab8fa909233ef133715d23f5991aa73f2b32f4d865cdc659054858e97c8c5fbec9bc3c47e4e9b882a434d4d6562569bc851f13aa391e2480952504fb8f92d4,
  0x4d2fd5d1f66e978fb575572467db0e4ad23a7cd4268ca5fd0434e573f12b61cbeb22572156432a0a5fd042fd579b923a0d3434e573fc494f23e95a9eabb13352,
  0xa90a9a5693a8ea6bdcd328a9f95d55d6b95a9c2ae6a9fd3c48d2b65b028b4bcb5a5e3eccf8f8b32fd8147d5eab9e6b3010cfb992f8f8516f32195a8224df6d10,
  0x17a61cad1f247411f634c7bbecffb586197af71f67f3c8c71fefb2cd1e
          ]) (by decide +kernel))
          (br 149
           (br 159
            (chk 7 3 2 1 3 11 (p512 [
  0xeb58c79188fc04f52b74f28f25678cf51e5ed30a5698a0af4d7344b5326c7918a3ae701af92d40c51e0757202aba8f254459eab28e2d4d70ce558de42d1d3ac3,
  0x127473dc808b549b3c80afc928a72951
            ]) (by decide +kernel))
            (br 123
             (chk 8 3 2 1 3 14 (p512 [
  0x74b959404908c9a2aa76117a8192d34cd7a3a6f4d918c70f6919475fc045fc5d4aad0a7cbc67a8f2748d33251478189194a32d17474dd177a867a8f275764aa9,
  0xd23e156c72d49b2bcbf8194d91a94809594dd05a790522d0153d6ba38ab54e82324b118e57a5e4da830325ea0c069a8bbd4498f255aa640c47c8f64d144065f3,
  0x51d4f2a667c9d2107967d14a78cb2d68b2f5ac3c9324d9975728e9787da2a434
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 17 (p512 [
  0x110158c7c2c632548cf8f97b271a67d9fa97b1c499864dabc809056794a23267c058757a28bcc0454bd4809faa12025495e64b0c7aaae8899255e8aa0aae42a7,
  0xa240cfb63b3c4b977818cf7da4c52ac4658fb15b03b195757ad68a29456da681d14adcb527a0c7c8fa0253586203474d55b44428ed367b0d1f0a5a3a3efb9390,
  0x19444508619221f9626735e062aa7523cb163882d5519254b19394592d1d52cf202aca324b4574ba9a7574be0696b3c3ed265dd276989357956a5a386b1178c9,
  0x8819a759abd1e8a56537495614d4b4a32464ff5a68a9ad6ca788b99c8f495a656596404b9c64d75a587470ff4e9ea58a4a32eb68b959586029993849d45aac15,
  0x334e8e80834d865f963472af373cd6416a5895703a3a6e26e969fea163a664212a9ad8455c69819a655e6f5914f81997692ae82957639ff5b2e6bbaea968c7bd,
  0x3c9c1ac8f132a161a46af07b5f9ea1eb4790aad4b012ae7da9a1013458e349af592d2aaa02346c2991ae6196a68d5e8e414488952fda6414c32f58f479688290,
  0x7b50c864648c6b18ecbc0c97a464d53acb18ecbbec31e5e7fa4c93aa6a7a9a90917a28cb49aad2e60cb4a8ec3051266ae08f1fd3499819f6c709340d864b9166,
  0x1730ab4c917033ec579fa3d642414fda2c8c69854c669a8ba94668ab3d55763881aaf7928e9ba855e2d2a092aacd1d3509962e8ea68cb4bc
             ]) (by decide +kernel))
            )
           )
           (br 159
            (chk 7 5 2 2 4 12 (p512 [
  0x780a9e7b8b9c9497c0519162b3d1d1615f1f3dc495058f9ee9d091568a52d6af4a97f0115a5f8a12fd5eb1558f747cb4a72a792f80aa616e6bc8e3f8b4dc0d5b,
  0x91f92856a337fc5b36a787f24b7b1626793a5ac7d6661a6c5fd39689958c89cc14b4952f711e5a98eb19287bc45011539290568c7c58c6716a7aac24ab78f8b,
  0x11934ccf02069b2559c0457e4a80bdc8
            ]) (by decide +kernel))
            (br 145
             (chk 9 3 2 2 4 21 (p512 [
  0x3cf7446724e5414165b1f14d81c055a2c69cd1d351ee51d539c9399ad9ca787bc3e823dd479cac45868f05928752c43ed2a16257d1d1fb3ce5250b1a2cd632ab,
  0x4b457b9214bd372071f26e8fb3c9ba4af74ea6ca084b68f5d0757b9634119e5389d43d4682b444d6c3018f9351aea0c04fb1eab11477aa034d4469e3d46994e4,
  0xad94f29f03a3ac68b19092c0cd3a2903a0903132af95f90cd53750602444ff61d011dc2c906344ea80b1d9e31c20ad32be8b1f485015395b40492a6f4d0f25a6,
  0x15aa39eeb1a2c9435cfbc294f9b8fb56e9a2e688becaf40c40df6939a665853b4cc7adb3c65ada7dc7e729a8cd4d4508a13454649c81a4f750ead34ab3c53cb5,
  0x4968bd808ea991469bce59e40c32cbd939f681c0457c7c8f8631e602a31970f4e94ed114d97a9e32d358784151f344cf659f7473de72272284a9678f753beccb,
  0xea4f3724f41808fb3d465a6eae94193c04a7a7ab48198634863a2cfb32d322dcaf1e44d642c91415355e52a64d640cfb2065aa2d2d0c77d9167925a63a4e90aa,
  0x6fac9832bb5f64cd4b09866b9f737a78cb40e9a3247d8cb2f69f2753683011a61fec72ddf65144d659394e9394b5ea30c285165ac14fb3fc415ee58bd66e49ca,
  0x282cb1594b535adb3d6f1ee1217ba85866592758cdc5e8a0ce52d59c7c65a4e9b89b8afaea4f5b47e8e49cb086bc9d5d31cd33d5
             ]) (by decide +kernel))
             (chk 9 4 2 1 4 16 (p512 [
  0x1d5367ad32512623f0367946a6b467215534e5f474dcc70ea2cd2a1852f68868d146898475509032945de06cf14b5b498fe25f474dd394ec7ca2a729bbde5afb,
  0x641ef010f734d9ea69e6b220701648929a2cf54d14516024050353d175354b279795b1e42c4cd8facc0b166987475992e167a3c7d9e2d2cf97c643363e0f747d,
  0x17a4e9571f28252ac68e2969eb324aa0d364e2a72514d7ba3ead53cd11257b8519ef614960254d14515715063e619ef272b27b8d3334f732ec6cf9b87bda48fd,
  0x52cbc2c777a3a2e564bb91f2eeb4ace8e7bc3c3dca34658d8fa1f459a82ae8f012c45898e55c7c565699aa842fd7a47d417fa5c65a3e29e822f4bf14ea328359,
  0xf4f5986bac2aac9e9a0f747d32a6dac53e028c8a32dd678f89d87aad4b47051c04f71532547d961a2aa9164dc051f4b94528aa795357c9929b7b80a6ccf51d1f,
  0xddc4ab3d4b1f26a5ecab8c8cba789126a9cad493a643d6729aa4e5aaae3e232cb185b5cd52d132ab16b8ca3e5048b33da65048b30d57270b76163f0f24e32d9,
  0x5d4a33da657d14b32d259d04514972b2a2a72cf19e5164b4da7bdc2829abfcb74e6ae26b5749c8cb5c518ca912724e5eaab678465459aa5a17baba6c5996eaba,
  0x67d4c669835
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 151
       (br 125
        (chk 9 4 2 2 6 17 (p512 [
  0x4d7eb18ca072724ab4aaaa499210ec51eeadac93d25d5522dae27a62b4cc37f853b4c9d5f87322c9ea5245b5d272fc5fa525ab0ca393d10ec32c6b293b4e333f,
  0x326590e3057b3d29660c946084eb0586438c31826534d4b292aa9c947928c32d4baa9a43d244eaf67a29a5258228b0c61a94bd94a9c9ea52182a36b923565963,
  0xaa9ff1122e27547191ef03a7d2c429014a57e14e40b04a51fa85619a61ef5b60caaca65a34d3935c2034952a9a60a52c3508699f29130d7a594bd17b554e4b29,
  0x29dae2529ad252d28e9c92552555528c960c44678cf1f3492f5354b62e81b368a2c55b47c8fc64aaa3e8ca023e66aa6a8dfe20296bdc3fa8c69946cd35cbca56,
  0x6cf496aa26ca5569592b67215af75162e33ca3adcc12b47ba8b176693727ab0d3dae7fcb415e8e28c7ed3e731919e5095a608bc94aa38c87e94729d471940d9a,
  0xbc94a160869ca5014ae2e1931f4f5356693d47c64a8f7b7fd1429cc19e92933d8629eb9b0e2e8f8a2a9cad11194c5ccd47da633c87819ff390f79ea8aaca4a20,
  0x13d4d55933429da67b869b152524b55678b4d1cc99187
        ]) (by decide +kernel))
        (br 129
         (br 82
          (chk 8 3 1 1 5 14 (p512 [
  0xb20ca33456a51d290a23193294b0d5a58c58d87454fc618fa5a98a30c9f92dac30dee3fa6c69d2e0e52d2b2b295a6f292ab273fe221ef2544490ab2a2b156e8b,
  0x1caebde421eacf1ac9b203358f82858673174cd3dc6799b1f27f25948cf4a6232b25627d9e518f749c9bd2c314cf2b13a7ba6d863d495129619a64ea9ac55489,
  0x7ac85ee61c3c98e69b344498e873fc4991280946998fa221a32147c92ab2cd242a5aaa88b0c588932c5eaad94a6c3252380a8e5645a93ac3334499a66294d67d,
  0x94afc9294247b0c4054592a8ca0a461264c9eb57194cd908a0c94bc942
          ]) (by decide +kernel))
          (br 91
           (chk 7 4 2 1 4 12 (p512 [
  0xfe8aacad59a16b1f7f87aa7489619875ed269b1267b98a0eccb678c54b86119a26e0e61a3c3dd86c59189333c83ace51bd45049383d164a314933de2224dfe8b,
  0x929624ebd4ff51cc3041bdc41d1e0e31d839187fb1e3e678d14bb2c47cf758912304a3928224858fc8d216891f23e4791f23d623dd3b251928f9494
           ]) (by decide +kernel))
           (br 81
            (chk 7 3 1 1 4 14 (p512 [
  0xf18e669fec18fd2c63982202c3358c3534973f8cb0cb9ca02c37b9015fa6c5157e4190e51e967b90120251e0acb33d4b919490a9488c52fd254f95ac33fe228b,
  0x32329a46b3e4227acf889e44459e919059c862c8d11a3cb47fc7c488a3e1642a692716277406463fe3e9d2229c99a334c14e4f594889a394d2760216266b3cf,
  0xaea229ea4acf534f528e2
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 17 (p512 [
  0x193ab391e4857ef5196ff588bda825164b070bf4fe8b1194a6c2c4ad247419583264b3731c9733d96334b549864c9492d0466b2cc712e2c53e1fe8763b05371f,
  0x42c331c6198e96c1e4631c9194265a72c39094f2f3632f3398883d50e4fa9e63969a2a7f250c92656a7a89331d5a1eec33d4c79192f218086594f5164b074849,
  0xb53d4cd19e4f9373d516116b548d870106196b593d65627e4683d1c5f953299092919f494dc9ba57591494ad9f4f888c5485ff4b0a99593e5e55a3041ad39bc9,
  0x2c628b6b58d2b19aa299695b3c97808a2a824bdad7394c849492b1fca12d5867fc457e8b1426391e34ccb1969f66895ac67abdd4714592901a79eb0791a52494,
  0x14f926cd18a91a4a23d96f5196ff588cb0c3a394727c9765c8d6b10e918cb5ac8fa38fe1fcf74f869cad270710732d4f48d2b619ff115696328a9fdad2b2d693,
  0xf326d64f4fd2427eca6560cb34e46c549490ca5ea20e92b2ca12249692ac5489fe22493a84d11426899248e56f724a4c8cd132a134643015a89f24c23c959a6a,
  0x2890a7c90923a39eecb16a9366831d6a56c844953f83cf49f8c919e939091f29049d152328a7e8a2ab2a1a6aa4b590d1d86575598891127e90d1dff2b0caa089,
  0x913fe228f1524c9559285098b230c3a4b3c66c1e8e18b052b4b11ff1119f259e8972ae5ea76029f1398289f314c714765c8ccf908cb24c47926b130463996a99,
  0x484f51ea33c909927f83a22444f54ba1cff0f7398275223aad4bd6790744b0c3d59e62c8c5894741892986
            ]) (by decide +kernel))
           )
          )
         )
         (br 145
          (br 101
           (chk 7 4 2 1 5 12 (p512 [
  0xe53f4f20e80d0480b447a8f54053e66a5d7a1fe7920a9ec04506029ec555a0d734cf29f29a7fd056225c62d1e4f58758ece245428b0ff1fd1e3fd464ba756b27,
  0x7d8e5188f13ea36b8a37a84db1d473fd2c4163ea393928b1f16f4720a58b4ec620a5352580b1cd31af47a5b3413c8f6bb0c4886b1dc7f6198e1dc80e547f1861,
  0x9713980a3eff26d451192ba0e23ec741f0e41d41445ead31153144dc
           ]) (by decide +kernel))
           (chk 9 5 2 2 6 19 (p512 [
  0x8b1c7e8aebd68e34e7b3f95925115bc91ead9acb3afa2737d496964450545b14324994551145ab49b8f52f4fa33ece1f62a0a77a95b39326224550147a6cfec3,
  0x274a73f4ce93a8c359ea8b0bd1bc77519169b80d3e9619e9eab6f520a8c907a4a228526e83af4a38cf88a328aa8451e8a7f901b19154057a135a5c0547a49158,
  0x2928c9aecf4ddee7e22b795048090115269325eaa2d24ad8a1524586f2a349e022f34d564f57ec64326931110144480a8d457aac72512731e0a19ef5466c6648,
  0x88cd1d014e54235ecf9520acb93db4935b1d3c27cc7679ee2b4b1a026575ea120a4569ac5101cad9eb68b938465154f59e51dee415254558a5253d1ee8aa9d39,
  0x301202405396794953dec454ce6388f41c7aa9ef6d32724facaaca8a15af545424a4b116b82b6f69cd15422b77962ca289d1d6429c8b4faf74d8a6a7a35cc53a,
  0xad656e33c53bdc50e7da620f47064a8f453d7165155d4566ef728e20d9e809478ab1c338d3504a3a2264ad280a73597b8a12c6cf3dd8e31cf74b5118ad6d1624,
  0x149b28a8f7a9fe25e2a1eea75052588892bfcf52b4bd8ca7c8a8459f24fd6d1562ace53d49a08b72712d4e6224b62a2c6d1222a522a7aa853e45539539394848,
  0x60a5cbd17a9b83a3e8c9bc2c54e5e892a6e0a41e324e4bd12582a0eb137b344f51f2b6c64d89b6491f9cbfc66854bd5227f8f520f5f2655a64a949288fab4a73,
  0x14662a0ea726cbd28e95d3c9c88d628995e8c5244ad2b2
           ]) (by decide +kernel))
          )
          (chk 9 5 3 3 5 21 (p512 [
  0x118a56c84b1c9492c644960e67a32cd0d762d597a850c868a444a1494839474a62292a2d8a56c2f57d22deb11678f51a67e96a5fc467a2bb45465598ab0e7f2b,
  0x49a9f2152a8489344ad33aa7a68bd9ac044869aff8c9192c660de4a2ca4a5d1e4a29eacca6225a47d2f483d64d72b20bb0141583574462ac7618aeac6aca9d4,
  0x9655d5920e1254d67c8519145838c98b94592a22222a6c86b229efd8cca42aeacc45077aa9e5a68b4728a7ecf4249fa19d590d78f5ea231529a5152933e0e53c,
  0x5598399e2527bab67234e96f520a7a91288a0e8a880a5d153d50ec708abdec6699ea25d3e25d9f4f17d3360e7c99e1eecd31e4a8fa2b4514262925445128fbfd,
  0xefd58e32ac94152c18acf27c875391f52e831115227c3f652a720e88aa58b210a0d8e0e88c945e8c749623197aa2a47d211ef4b20f5911f45525b1a96d712650,
  0xe14a58bfd114a55a33e731933e5e9417f867c155b465593dc5ebd4a0bfd154d845682ff65c7c8ba4a107508f947d05aac5d254f68a28555a79452930747e4228,
  0x509b92892b0cbf4b4bd568c541c3e64f25a3c544de8e2fc51e0eb1438f94f8a0b15278ab2c948ff30c7a9fe5496261a2c92b2c7f98683a392728f1529c7fac53,
  0x27678832b4a4aba53c4562446532105095a93bde92aaa0f171558393e2e7111eb07a3a2e9497941dee4452d3d449e2283d1ca398755186c9359554a4bcbdd372,
  0x1873956527554ff2924695a29287a0c1c58542bc9ff370a78392741eb614ebf314ada8f
          ]) (by decide +kernel))
         )
        )
       )
       (br 139
        (br 69
         (chk 9 4 2 1 5 18 (p512 [
  0x680892d25f6149b4e4c2966723ca3a4c8c52da6fb9382d66769d2ca356e9e2849b18a4dadca310133d46478735baadea14f588a3dfd6b93b4cab3d4af2fe56f7,
  0x35a64a52312e6b9665f8b63f842b34d733dfca2a462cc632acbf3f86348d4ea30cd5192d335668f938a32cc53d471187bec16e51b0ccd0ad4e4a36193966d264,
  0x5a9523d4c3878cf4ba3c14151cfe2464f5b61a1ea3023cfe7715d8aaf41c202af43deab7919074ac244a72769aac6b94e5dccd3186728c5f98c5191951e9296b,
  0x62b2d26ea5c464625b0719729ca5ca547a4a5acd959474a501101679fea312588dac2948ab3793338aac46d72b111a4a032393b4c33e0a87a0e43c58a3227a0a,
  0xf3516b9aa4b151017e9f329a4929315150a14a485678698a8fd62a8e5a5252d22a9aa5a31bfe0e26ea30bf8c95a838ad8abfe220ff3360294d2ca497ba386941,
  0x56295b83845501316968f93a1f2b1fe5244d95af55dd4f2bd07a5b164b9471fec90a64b51e51ab40a23fab4c947d2e4e1bca71417ad6e1eb316b66859c84609f,
  0x528ead11e4058a7a9ac428b728c8f24301336b61f21bb14ad18a8aa3c7aade96af28e8ca7280901628a2a5b5b56c9c2dd06bdc3c9c860bd4ff53e0256a6c3590,
  0x202a491ec
         ]) (by decide +kernel))
         (br 77
          (chk 9 5 3 3 5 17 (p512 [
  0x2c8d5740429aa358d4b7dd3d8648d352f2cfaaf391427d9298082de96fb92d1496887a5aae5bd3d9a23c48a02b722280a96c37a8a794fb5aaed33d4bf2be56f7,
  0xba0e22abd48c8fa2a91bfcbf202cd6994604b1fe0218d3b2359abc59851c7cb5aa6ff19f2b2bc678537f8cd5152d838ff51c8da6336ae970b52b6a595f4b4a39,
  0x809f32910a5e8c329d5b150ff4e70a8ac7c3b8a4c05293f94e8fbec56a029c9639b8a7af9291fea7c044ea42910fe53ab69723698a6a4259c051faba8c283015,
  0xb0c8ae5c4a6dea72025f9fc4e276ee8f9af3e47f599152b72d1193f60248a4b354e480a8aa7ca435cce35e021bcfe2f55ab39186f29c6066a92b04892cc1874f,
  0xe67dad0754d23292338bdb595a7c85eaaa6b2865691d159b2915a5fa0e2474f54c56c1ca5dadff152ae7d8a654d2b256bdd8c40505a2aef5766c7c9ba5a0d794,
  0xac33fc539566b554fb26e53cff2576b55e7248e822fca5bfe6abd091acca766a14929f69189930cfb48e6e65e5630d839aa84958bf486ae14a33d2d07a79010d,
  0x15
          ]) (by decide +kernel))
          (br 149
           (chk 9 4 2 2 5 17 (p512 [
  0x688fb34c52c4fb318dea72fe2959e2036357d4e5319b076997e970f90fa50d148092a56a5cbf09658d3ea785343a9c5e9f658c91296fe4e6d727699ea4195ef7,
  0xfc0a7477ca02d360d5e1014794e55d2cbf11e5fabccdadc9c09666a028f2fd8645448d158288f0eca2ca4fb66b0cbf53ab70f058b34a50fd18257a54ad66c7c6,
  0x56d15b184b50e55d4f4569c1cab5fabc1ad0128f57a597e558a12fc4894a6185b22a6367a7caaaaca4b1a2fc30cc133b347ca44a5a38a58aa9da616a2aeaf4b2,
  0x24b494b68a7a88745505336c6454cd838ab51c8ac14cdab8a130ccd25458a0a8aa0296a9f47080d5c5b51d9a10561d5e8a30e2aa719aabc7da656dae294d3106,
  0x17e82d5c284bd21e0e4060a29d2951caba58cf96d1455d4e4380e667aba9e52a38bf28ea4a5a9f14728e80a16aea7a295721ec62c4cf0e6bb905b1a7e3ecd18a,
  0x67
           ]) (by decide +kernel))
           (br 105
            (chk 9 4 2 2 4 17 (p512 [
  0x5101496d2969f29193bec294919391533c4058a3e55f45254a528e6794a405424ac9c3fa4ead518c5839255858b52ca5d3c1dd472714653c62c1e8a93abe46ab,
  0x4733cf7a49159688aa8e961fd47b98f7b5cd42953514b4b51ca69e504bd5ac5487e2996c3e99a202c318d6b4e4d600dee2c6a5d254e2154aa314e1aca751ad74,
  0x7b8c3494cd5fd6ba3cd451ca4619154a5461998a9f2ff3357f12e8e254cd30ea72d25a2986728cc333512162a5bfccd2532d56cdd4a15a22aa3a399a335ef2d1,
  0x92da696643813b0c7d5ac8fb3496ad687a3a8c6187722546b588f99f8566cdc92aee8a8a0c953925e22948cd30e5aada281ee66d14ff33b3c9b9fe8fa5d225fc,
  0x325b4b51ad73730219aa396a6f41080c552d20d46bfcd45ae8e8faa61628fa8c67508a5c7d2a4051f56ce5fe043b0e967b99d6b0a5c7e725266a96b344051fb1,
  0x2928bd5a4a2d852516691abe024052925280a746794aa721c529f2af4887ba9eaad142bcd6d72726e9a851c953723f359ca5a2e661a8c8aa3ec9d2d532d25242,
  0x74735f9233fca53e6323fcb128a66c042ec560eaf090cd4a3ab937a4a0e5264619b07579013e4bf1575390e40546c3202af94862cd54163e2a2fca7295ef4f2c,
  0xa161a0e7fa1c43a0e29c87b1acc336024194a404448e68321dfe4dcaad248acb6c613751901494f766d149aa5a43bfd22bf12351896b14a129a96d16c2668929,
  0x2248aa02ff232448633b8fea109bbfd7a9503ba22aba334561a9c28a
            ]) (by decide +kernel))
            (br 125
             (chk 9 4 2 2 5 18 (p512 [
  0xfa8a585f2bf5ad7a334c5146a718a4654e2baf45299a21c7f9fd46a118a9ca523354556cb5672719a3dc569352152d4fc9d7e162519396690ea7c9d665590697,
  0x9f244ad5fa8c488a5514a28cc91518f747aae5a2c2a790ef7292b0e4c535ee7c9821f2c52b53e3e50e4a5154d54ea3202949f2065538f2c13e69666a3c7e8fa7,
  0x55869404ff514cd10a3fa943f5253370a40a4546bfa48b8d2c7bdfc66a3c58efe47a1cb08ee10ea94e58a478f7508f71fd5a0ee358fec327dae6687bb0c8a866,
  0x4d5259c8a75f4cd0da7eb06a599aa323c5194a28cf762a328520252971a29479496f5cd239ca842d4c1244a0a945094ea0a736724aa0d2d4666879274ab58b5c,
  0x13762a2a80891a8c912d5ee4953787929455010ce4d546f715b0fa7894b0c13f2d529039329ea590661c3dae23f4553c53bdc9ac3d9a3150135dfe7f252b4ac2,
  0xfa0a6a2f5358783bc94877bb340a54544ec1d1ca79a9158fbfc7f9823fd4747e2a3fc6b9ff154a53a10ec3115535865f9376b9ad1f6285368e9cd3d25335ef2d,
  0x49444f26b08f60a9e96445ee52646a32964e5117b8f752d469ba461ee6708ad25297ba7213e96a39ad3c9493749529a4853cd45594f1187b5c5153713b259c91,
  0xc52f4a70a64456e5abdcbf03c98294c44a497a3e6ea26f
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x2b5c514f551a0a3f949464a4d6dae8f5782988a53a82f743c5f20a7a8f587b5c7ba1e6b87bd167296851a9292b1501a0abc94a5abaa0ac584eabe974f5ba0eab,
  0x3c428ea8089e405ea454835288f2c522cf101504f96296a61d3e13d1e252f5404a4a9e3ba751993a1ed75187f1dc48b44358eea113523e46d0492a3e9c9359f6,
  0x51e0e6b59d2c879ae938f7614b325d0fad99e25c2c6928cc9c8792e52acc3cb0cd74786b18a429327713c5f0d6548ee43d121e55a7f284a390193927c296a87a,
  0xa5a33d1f7a8e61baee204a727dae3d4d767d8f29e4e2649f57a8c415aea29ea87adc112674b4f50dc809f24fb5c8a96f47e039f1af4f20263cb72713e62abd46,
  0xf3d5465264e15b8099ea313927d42cd202b58ca3c3fbdc6059d35e829ca524b44b5eec94a4d74e6924a4afa7a32b7358b13346f27c9a95d1f24e399fccf0a733,
  0x36df5b518a71dcc52d2830f7b3907494656e1fc538feaf15b445014e692303014564a3d5154069e49501525114e6524a5391ff358ca8c8299a51482c9501334f,
  0x26e8aa032159ccd20296bdc94a028ca8b272025364e7e849e02a357a0f35080b57490de57a8e4e5bacc20f164461e938c535ca3d9c5395e35cc54643e3
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 149
         (br 138
          (br 107
           (chk 8 3 2 2 4 13 (p512 [
  0x69b14b43e4611f0f6189198749464275133d5a9233e5473de4a2b667a8ec345b2c93956678908dead27a43eaea92b282b1d863e5293dc9093a4bab4ab2c59693,
  0x881a30521d4f0f20a44b1d0a31e5ac309f484a593e90d249291262c44415474d69220a89316228527e63cb5868b18e5a87b7d87919c90912c7618304f647c8ce,
  0x18e968f743f4e2d468abcafa5d0f47c8c52d35539212258e0e6f99394914e4fc849298e8714f3d8
           ]) (by decide +kernel))
           (br 82
            (chk 6 4 2 1 3 12 (p512 [
  0xc80a1e41d11055933577ca0e24652af1264f937bbc3d7e14f5599f1148ca28bcd64c5516932990b0c5f8d32c299a38ce98ac3a988f2424eaaccf31a96b4e2327,
  0x7caa653a467eb4
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0x3b4d5f4f13e658f729e465a429a0bddd0e83d1453d3c91a9f370a64460f212464994b9b91124c80d654b438d352e42c71074dd4256847cdd079f8ad63a2d869b,
  0x16acdac4d48153ad635d5ca58c1a465751d862b6c354d474fb2cb18c55e596918314f73e8a15e71ecb196b5a4b49a295babaac408f93f6b65256b32d2da39235,
  0x24e9bc452d459a73f55c65c3c3459e03aaec72420f690be64e6387dc9cd3acd1ca396b01d8e878c7aae7358d4b888a15ada6a76194721e7b0d6b1c1493a1f591,
  0x18692a9a7e8b5495627b8d353c8c1ef253459611b2121d8628482d2d4e1a273498c529d2552da729a2abca99370cbb58e6698a9ad690be505629f72752c56523,
  0x520aa750b0c5fa0a4f96a31da620b1f3dd965aeb3539385d2049351cd3186a39a6791a261942a914d4d58628465a7e8e07d5e9225ab0d267b84868ea9b0d4ef9,
  0x4a335743d262b58e0e67cd253d31523539015768e1f24652653e2cc548e7e18bb5b4c9aa9a6555928ecb1a27ea7d8a5649111e3d8e65a865a1c3f2ae229d4050,
  0xf2a4b4d571a663cfcc107d2754227b052fc549ce1e11450c858f590d39ea1e2457e676425355382c9cb498e56a1e5647d1569f2929ae764f1153b0c55cd6ad83,
  0x5adf282a0e5753d27b618884794262dee5aabd667e2ac809015268a93a84ad112498ab0ca80926a12b60a88a1c5494d1f480a92aba474520f275095b21638909,
  0xa6afad64f2fe9ea6aa2d8c1b68f4b20aa6a22a39534151128a9adad8a24d6b7dc9c809794053d3ed270fac8b5d35470f9a3a4490a528c9054f57a48e92abd14,
  0x496a6a3b2c2234b416a654d6ba683ed2262be68e444d317e5e96a914f66a3e52748c252bf508bd28556284bd48d5ad3126284ad6990593aa47c9a687b068a
            ]) (by decide +kernel))
           )
          )
          (br 143
           (chk 8 3 2 2 4 14 (p512 [
  0xa2282b0433d393f652cd2ae41535444e61d5362528292915d63016694b5d2bd4e7da4e51460a7e2bccd38c14514cd91ce4568c54849318e90a9dea7dc4682d3,
  0x9e9399a971599e8b5346c3234c8f94450f21f2340ca9a4688a076d24681bfc9092d4055db0a72cd2b648ec34549e82cb19a4e467b36469484b0da48b24a91cc8,
  0x7da9cf70f5559fe8924d8e3ec3da46c767a6c939fe2bd4591897679f254cff58c3fe06cf1fef915e7ea22136d75156223d9b233dd6a4d52d1ae7fbe494b3ca99,
  0x9f21eab55c48d6b3ed567f926c71326693e1fe94b45524156a2b294932f54d4a555888a96ff7d85f3fc47aae46cf13f69d57818f548cff0cd
           ]) (by decide +kernel))
           (br 163
            (br 145
             (chk 8 4 2 2 4 17 (p512 [
  0xa61853696af186b5818af69851696af34d1e14d7aa8a83d2cd315e69e1d8a20682d2c1455791679a5b0cd32b2cd50848606af6b8af34c8195c40daec54058ecb,
  0xf98ed72ee41c83c848cd2d864f5074844797b145929334b83b4d5e0f6a28d383c847aa5467bdd4a30d8e18703a78acaeea7c147be9c57a228ca3daeab080aade,
  0x454b5494651127921c3896aee5868b0712162cf4cd818cd4867e1e45ac6545a5b0c4858662d9ac70486f26293f0331c889eb4b2073f61a9ecf0a2cfd9afb27a4,
  0x754941f4ce478909627be2d9a9f2bc969
             ]) (by decide +kernel))
             (br 140
              (chk 8 4 3 2 5 19 (p512 [
  0x34041fb45aba22aa9f7295f9019084592a5fca52155a9c679f681893c94a5bf622ac9495552594881bd54f206d7a69795542bda681ca68a1fe7ad2cc5d166ab1,
  0x86b5996d331e52bf0c749d8631701274fd1873f10380a227e93aa5206c1949f2af0fb7fa5231d3fc188744467a22d31fe88bee964a469c4466b4a7dc06b21f2d,
  0xff809114053e08732d866bca5574b27e4fc619af2d888a2926bf93ac3126fb27f119487dda5a51a35780d64a699614a41b0cb5679f3211fe7d850be5a649e021,
  0x639ae65bfd292024e9f2ad18e33e4e96841b0e7f8305a8a5224b5639528f64c55e06cb678a528ac32e6
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0xdccb7a8579ef292d4a9a2c1c2752d7a93d20ec353e5230d4f24b274f622445aecf15e4f5113f5873f1861eac33f46195b45818c71f47eca49693acf88a955721,
  0xfe818c340d967cad59e1ea10cce735ec58a0e88b3c3e60a7aa029f0f5399f2a2855d3f949cd5e7f87aca5254f4cf3fe22c353861c0c8888889eaaf2957b0d053,
  0x7fb14f715e65862b4d2694c14619a6ac94b117c883b4cf732c346066984b4ce69c0c9ec458630d2763aa4838ff498a64f9071a24ac0d523dd7ea519a22e06b11,
  0x93e54d14ff8386d185447166b92927a96a4b1162b0e7e0de50a6e88b1c9f22c5ee5231aac8cd4fd03a2ca60e1faf588b0c58abe2bccd14245b0e52d35285368a,
  0xc67cfc569632715e69ab23f67a21cbfa5b0c30e7e69bed4f11145b98d73342bd863168b293fe06252c317161e2ca0820795a6ca5865559b5905555ec3504cd94,
  0xbad225b0334d27548c32fd4a49d573f18630c8f5492d5292d55b1d9e2bd27282508cf45c0c45a06fb24ad3588cb13c9fa4e8b31c9fa0640e4e6bac4ad5a855d2,
  0xac93a0696a958e3e45657ec340eae494fb30c579a6bf1f6a0d667e27e52d3d61996f518631ca52bd26d753e520ab7ad2c1b5866b959aba9f0325a4b64aa7c9ca,
  0x5e4cb4a4334cfaba7e1a7577ba7a4b4f752df34527aff28230cab5f92a5eab220693a2507294166f7599688732cc49864589156d04b0c94fba587aa
              ]) (by decide +kernel))
             )
            )
            (br 148
             (br 103
              (chk 7 3 1 1 4 15 (p512 [
  0x96b95d1af3d27af59f85eb1c97a7c445de7a57d6b2727aa9f5752c535a69e8a14ec0c88cfcbcb1d8640c2a606c314eb16b8a527e52e8ac8a9ebf0ee81ac59b21,
  0x963d692494d1a2d5c3b92e43cfe067c831eb2872fdf719414a7aa6187595167230c61b1d378c8f783c8c8192e18658c0e32d71429e8ab995a5a4ad325dea2c4a,
  0x14a588a52a4c15568b570ab3c91655c3391f4b09b47cfda6658c72
              ]) (by decide +kernel))
              (chk 9 5 3 3 6 20 (p512 [
  0xb27aaca9e9a95f9faaf1124624d9719558a71965594aab94e296069d0cb43e424390f5667aa910f5394ac1037ac8517a881c16d65deae5dd599e8c790cfd86d7,
  0xf21e454dd4a2975b3164e9eaa7918932744994aa7149a6a8a7ac8e42a161b3412290ac490a76063784450f578954e911ad95ca09bd965392127e4958f87c8cf,
  0xc8e4a65579183558ca9c90887a0e7aa9d5b649210b49b23d0f4995b91ab48ca425149b47aaa23d032255aa521e22526838aa91260c3cf53f50720ea7c966a41d,
  0x94b2114e60ab66597b56ca7b5aa71161861cfd4b43cc72961ed4ec19253f505a2abe474f09b92ea16589927501132cb093808f51eaa4e2e463d5559090f24c7a,
  0x19cd4b87b0ea64d523057c3d115f840c8ba6d253790b0c91855d0fbba7f2115e4193648afd874552d6423345a995714ec18add5e963ed0facc650527e55e1e80,
  0x8a879ce0e20aa5d7e46a714b4e6bebfa6f5b316ca9f648490ddc87a226d41ce6445219c92191cfcad888c1487a1d4e43d3ac16191920ef543c4e519ab8a2a6a9,
  0xaf5b0c58790f9091953487a3289b5a46adcfd87452969f8a7484d1090d7ef3237a98324c4997f0f18f2117732c6baba6e15a934de1e55e230726f2315e5498e2,
  0x1e4fccb29281862a975b65a7e69abe464842bcc78792146490b1c9eaa4638ceafaba4d4b60c20ad3466ae8790f1775fa0a35d5d4b5793d41582a72ee465055ae,
  0xd7d562925253daaa8307295862beabb0d75c5c8454e32444a54858634e467b853aac4454ec1a6ec33df174b1053148292690e2c91a7b6d242a6a85873f27a8ca,
  0xc31871154d19186246a72478b829ee92ce42aa9e
              ]) (by decide +kernel))
             )
             (br 158
              (chk 9 4 2 2 5 16 (p512 [
  0x7b0cbf15bab90e83a429fb4d4e15258b5d4b2425a88b2d5221494e6d6917f9eb3f0895397ad367854b1426f2381a7ed72ba29dae61c3c43d866ba07572d6b311,
  0xf76340d57b69864944860ec34fc9740dfe1270f22c7b224a5a43417a87fab65724c306add8d6d91982ab9233fe7ed7206bf34d621639fbed572bc8290e3fcf95,
  0xa970553a46c33eea70f0d63fe72b090f6b8a77c9230c57f9233fdae7d2067ca46cda6893b2cf51f30f2065e4d335e46b11eaf71ea87a9e832112355893a98659,
  0x61865b5cc30aed6d963358769406461ee1526095f5f2ad4f05ac849d7c4059661ab7232bef9a0865b5cc331429d867da46ac8c5a0be66a0a2be4896295913a60,
  0x3451ee9bad59e2b2d31ea3d4e245a8b3f3fd4e4945e5a77733ccd3fca099661959678c37ecb4ad8f7bbaa6aca0a2a6a5de4c553d1433d1e7ead60f23035d2705,
  0x3e4c51f27f8ffbc857bfd8a911feb51497cd1469861b07032acd3359ee35e7e156d757d372c
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 19 (p512 [
  0x1586d332c9fd06d62749722c48539baadac316b48e0aab2af350fd61cb69e16baaa928cb0cae893ce559526d6afb4c49da6972bea5c8c5f55db59feafcfd9f11,
  0x63a6f2355ef29ac063219aa08f527caf6294d4146291ebfce5572387d6c6992326e41d3757aaf79618c32ac485ea96b4c7fabf4b1ff3f2470fa093f13e49d594,
  0x418385591ea594ebdb1c5596369a5cf7141a58f75f4cf334a0d34fd28b75908baa8a7bde4c5828d3196618d130d5ec517f61b3e5b079187aa2d4b32cb58c754c,
  0x5a69b9f723a9bdc5ada624f6b32d8630d27202cd20345a68b5cfc63d2ebe1a6c33fcf93de820c5556d630ccdbcd64ff1fe55d45b59f34d039cfd86658ffa59ef,
  0xe9382892c3e460bd87b0cff0f5879a72353d04699f206bc0cd326cf5acc16429a8335a745156505a74b09f34e067dae73719e6995690cfc64b1f0f9187a9ae50,
  0x25874d9084798b6352c5695ecb3edff45139a6a0e1ea34e6f391870f918cb3269199683b1c977fd4c525624aab2618cb2fc6595f4b41d277fcd404798ac387a7,
  0xdc6998f3f678a4a429fb4c58b2e4fdf6cd2bc1accdaf92152e92c353c8cb58a4de672a595f2c7394dc8cd2d5e9394b4e4af49d9652d3f495f6ff0bcb3d3f0a13,
  0x3d479524cb67c850f15611a66b3c5595d2359f494dd3f90d64a5a7e32ec390866b0c49c3e734d232638d60a6c1cf5afa9f492c690c
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 135
          (br 145
           (br 173
            (chk 7 3 2 2 5 14 (p512 [
  0x2e7acd514f5a6d04bbada1565e9eef55368235d275a8a09faae94750556f51eaae99b458f8b31eeb3aeef52dad79e8f51ea6bc7c6bcf424e7d23e028fb2da339,
  0x35536b864bd45396ad714f94ad2fdae9273d5a33d2527aa8aa7832cb722d3d5597af505898a53b3b3d4551f55b5e2212162aac448af22d0165bd60e59d6d53c3,
  0x3342428faad8a28e90bd64f450f51ea7d65921242cd13eaf599635
            ]) (by decide +kernel))
            (br 69
             (chk 8 4 2 2 5 13 (p512 [
  0x194230e9655dbcae0f251b0c62a4259a82f518a59c9c92abaaba381bcc3a0a6a2446f30c7762851a7cfa49d42cb2ac1b927a5956b33f8888b37aaacaf28d4f4f,
  0xe9411dd073c8b34a9464fd4b2ddee2cd4e2a46596f5d27562272f715eb19034f6ba65f1f4b0c527ad5b06b1579eacb4fe8b251ea6198e3d56e15eb759cc749c6,
  0xf641c7ad2cab3f85bbd54eb313a5bc628de2c469254ae21d1dea16747939271dc9385d618f549d3e37d1cfecb1ea15eb7d1a0e2ba9160c5aac482c5597451862,
  0x1570317327ef549ef6a5b0c11ef52be
             ]) (by decide +kernel))
             (br 167
              (chk 8 3 2 2 5 14 (p512 [
  0x7d2cae30cf52dc7720e3b96f4b538b3abd270f2f51eaaee2e8e1f4af245291ea94a4e5ac447ac949394ec31ea61accfe27460d5e6b9eabc915a09e451ca69aab,
  0x5e30cd72cd3b4b1ae49c7725d3e30cdea33f8b39af5918ac91f2576b33d29b1514652d4530d5f299ab2c4b98e5b98641c5155f251876f24a7aa0e938f56b8c7b,
  0x59d1e4e404c52c63150133706572ce51a065e48747086a397a948f53354535cf215d5eb1a08b325cc5202314f2af2744f92e284af2d4970b89e4313e405154a5,
  0x30caf28c77166509fd032be571466196f6f169564ae0a37aac6f22d27abf479629662ddae30cd70a296f9316592d2f0651abe521f4b32eb4518a
              ]) (by decide +kernel))
              (chk 9 3 2 2 6 15 (p512 [
  0xa969b187aa0b394a53acd658c2a7ef70a6add5e314f7618c5a06af30d46304af30d674b0aeb141f49541e7aa6ac55e4f5eacb14b55a94a6a7a47d2965b368b25,
  0x7a54e822bd1fa5d8c0bba0ed280d2c80c0e7a304a3a098b51d41103619665bd2e72f55584f53a47ec74b13da3856933473f8794e9462ba4ecf54158bd4162af7,
  0xea6b8d72856e1eacd16d58e3eb71fd661bca751d0327ca3b2ec3518829454d264c588fadc7f599394d7122be0ef53d8f706ea11415694b9ec7d81283111795a6,
  0xc7f51d395ac9d9614e579aeb3147b3b0c65cd7599867b28a3b9ae1aec32d6ea35c66d1e82cb0af5b9ae35c9765aac3f94ea38cb195cbd2d47a69739cc9d473d1,
  0xe3fa82c507da0ac459d8347e96d71a2a084ea2a79619af59062d1d07619a34514752e023f547a092947d322c4895ab343f95a80947c384352caf51e8259da230,
  0xf16a61c44629eb4d6b86749caeb34ab2bc2b94e29cf6c309cabd5681b5c7a9672ac7b61e4c5395666c1c35cb60d72da9d662bcd755ade9620a9925c9ca745495,
  0xf53f47aa824c8579aef53dacc4ca96296a9bd535a096a4442cdea6bce6f225eceab1ae3f60268b2c8392e59d070fe81bd4a3c9ca3a0e8f618a75b91
              ]) (by decide +kernel))
             )
            )
           )
           (chk 9 5 2 2 5 19 (p512 [
  0xea5a8e5337619194f45198353c7fa58c19b97e3054bbbca48a8a6cf4a6d5451a9aaab0460d3d860c3b9a9efd5354a29e52e35394f4a7d35f3479389acf59afb,
  0x4f2ab59465259cd2c52cbf948286534552cbf92aaa1fe9e29e40ebe6bd4b57cf79313a2750e53a3e7b3f28a27e7bd150e4f44d577a5d3c609ee49d6453d597bb,
  0x818599833d34519ac8ba983454d460d36ab291ee6597731cbf3de232511924a51a7a28cf749582306aa54d14d7948acaab29445259a8609117b8ff29a793d223,
  0x843b0d3b112b8a58a2c9527b5ca53d09ea6f296190730d3f473f96b49a2c0c19bd654f94a220a68ca4b535594f444608a928e7a1825b94aa35ec4f58a8cc469e,
  0xa83559ec2753749e5235e7a30c41d374d68a7a93d93b142be8a93c0424e87618a12ccf5589592ab458090e8e404a513c872acb6ab2618cb20cf2b7156908b758,
  0x7a3e4fb2c1ae6f34482cfd6e4fa0ed60fe4e9a20eaafa2ca457ab21bc4351cd12760a88986b720a66a7e96061ca68ea5c1d0523e9709d619ea30e96b316247de,
  0x753f92724ecb35d4b4e8cb35d4562b0c9349653350f5a38a3a6f296191f4453e4dc159bcca58668d1ca79875fb99470aaa4f471fd254fe52c327c29b012c68ea,
  0x94b0d27889292942bd3f1675994b0d05242f507ab2d6727559270cb2ad6652e7e60ca46099a9393f49e5288d0419ccb6192232cb382a64b74724258a7a296659,
  0x49e3e2d7290fec347e7eab2d23f8894f5598fa4218ac3166af0754dd86196c32ad3a58d66524a4466b29eb0e234b0c547cb7598af07f3356651a0ec3948b70b3,
  0x5de5288a6ec357c8caa680a7a2a6f5
           ]) (by decide +kernel))
          )
          (br 159
           (br 145
            (br 85
             (chk 8 3 2 2 5 14 (p512 [
  0xe22a82a151163b5cb712e5bb06b1a02a58c94058324a93adf4b2b90524f4b20b250d15752582a0661d24caa4a58c668e1a68f26cfe2d45aadc82983c5d163eaf,
  0xe4629ec7ca3c939eefb22b4b9e8bfbde4a27a7ba786793a90d1ca78cb0c538a73d99e33cfb10a80a2a54a3c39b267b7b9673ec88abe80a0a8ca3c325ee8f9ed2,
  0x7db1d7f23c68b3c51c8f8aa222b632a520a8a9214169a2b515888b1c5521938495868a3
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 16 (p512 [
  0x6d9e7f947284bd31cf6298c70ff47b3c599065a8f6a7a4ac449e066397a958c9a357d4f25a5388a9228f4db3c2f45ea9ccf7b91ec3888929475163281b3e3efb,
  0x1d7a26d2d4944a5ae9ba8430c7b6ba4e30cc753d25ee35c913fc7faf47f9ae418f6a1588fd2069ca4a40cbdcb8a733cbd9e96335cfd49445b3c2f51f3da3b342,
  0x18eb735d9f8b4d97b19e6995ea714e568b58ca3ecd28e3d4f6c3186b1a83270fe67a6c90860ce4c94d840cc792c151966915314a7618ada79aeb7a5acc2465a5,
  0xd394a466bdd364a586b781d2c30d6e5a8ff20cad2862a2dca3a4b2957ccf88901444c32d632404c935c7f1ae3796e24b01a096b1f11580a336f33c888d78aa02,
  0x545aeb391ee9e892d8d21a4c5423eee7b8b72f4cfb1a8e3254f9e93d9cc449c9fa94929888f98ac658607f4db5d470def720c2bcff33519445060acc16c65ec7,
  0xdd4e6796323c3d98ed78a94552537252b7c954188853cf5298cb0ef69b15ecda9e0c15edee9b31ca747892ddcb73dc939eed708b418cf4dd8c3d459928f733cc,
  0x187f34d6230cd78a97f4e4514f6d335e3e1fb1f18e47b4e020dec30d361a3e399ec16345819599ca02b77b8b1404d72dd9e5146f3fc8fa2a379ff411aebf97f2,
  0xf731ca70ee1d8c51ef055b91e7f87f2dc8f8a867a2b478cb0c34e0a7ea328
             ]) (by decide +kernel))
            )
            (chk 9 5 2 2 4 17 (p512 [
  0xc16b8ad61da42b5874581a3f29186b1a9ea2a3f1127a35e528fcd63215b1122c9e99ea2cb45aa6aa696334e964f535505621399e962a5a3d6b27b4d8cc9dfefb,
  0x23592ef4f23c4b58610f3d526b233e9ed7092a2abbcf4bd0f616cc7bbcb5873747e2231c9e85aa8a529af1547e8e55c9c809ae312a6d1d6b618d71ae939cc890,
  0x1226996727558fd2ae9652cab4dca63f032524f563bb8bf52c48a1c619ae69ab2932b7294d68e24a7ca7a4a5aea0a6acdac6c39ba3e3f6028187b9eca399c285,
  0xccf618cf93c15561fa94a4ac30b72c5fe30d692b6522fcab808acca4b59a2fd2d68f1941e965855d06bdaeb22ce933d157251262bd574126c2dd065dd593f566,
  0x2a6aa7a4e92b3e2212719444ff1a27f92588b3d067bb58af0fd5798630d5b1910a284ad2fd221ef6b325272fd5961841b174549d5e3dccf20f8ba7c449487ba1,
  0xf513191ae488bf6194733d262b5478392730d1f1112567abea38c347c1424ecf88a8eff1865784c9a301166d1912d7126ad2a6a3bfe32828d327aff2be1da4ca,
  0xbf9097d2f58f7307ba3a9e53abed7272022f4ad455864f55b203154843cc45fe53e0f370f5574f655c7c94a327f89cb0c7f406a61a3a2b0c93ab27e856a03453,
  0x14f90a5a454a4c8682ff147889fe8a8adb0d4f0c7619fe495228f3d8968399b53c466d28f0df07558b3122ab101466d2b887fa1c
            ]) (by decide +kernel))
           )
           (br 145
            (br 147
             (br 125
              (chk 7 5 3 3 4 17 (p512 [
  0xa2f55a35ca550ac4a4a8aa39425949e9470f66b6194afd5851580866cf5394e84797b3d27a304428de9d619fe6ba8c5ea554e4f5a91322f67acd27aff2956319,
  0xb8bd2ac224d63f932a3658c359cf42aca7a7ac329546fd1a2142d727cd1a4861b45377b8619fea32d5695667a53d3d56d34a693a4f49d13294a44ff658c73fd7,
  0xc30c19ee53d8d47a4819a78a559a6e4b53a5152d56a8cc08ab6
              ]) (by decide +kernel))
              (br 167
               (chk 9 5 3 3 5 19 (p512 [
  0x29079ab0c90b462d4bd4289ea8d624bb3d979b17d2f66a9e8b52f4a130cc57eac23f52d5244060e55997414d6c64b5ae4b62235cb315682a23752029eda5934b,
  0x2b4d5596351ca3ac4c728e829eb5b141b1a8eab88a8c41e7a6754db193db789ab16508f707698c5284a3b4c455013c9052f5fa454a168a7c629aed188b28d054,
  0xa14b5860a129a7e9ec8b618fc7eabe2a2ce32454f51fa911fb0106a4e8bd3f60a688d78aa7c534fd8a8ee1fb1541642c313e61c659626b0120af5464a393d82a,
  0x4326b67da2915406827906796707c6ca556b12b2b4a523f62a828fd599ae414b4ab258992fd20b2919256acca6962c2afa9a8fd6157580d9c82b5d973d2c2598,
  0x583a32ab2ccfd16667c46b617acf315969509f2cdea9494727ccf147a2a22a14596a22a808ea79117294c8af0f29f33c3160e82b4cb0a227eaceb635d8d5342b,
  0x72924d6027f6194d22a80c14cd4f901454d71fa5a93a2d52f2167b2c9490746515a688ad048194e8ad155a5152941d0182aac94a8256992414f61bccf1436114,
  0x3a0ac535d7f334a69353249bd8e0e26a7922aa5bfb4ca69fa8c882bd6feb328e4a54d90966669012454231515404fa40c8b2f4b32a53211680ace4059a82abcd,
  0x14d8
               ]) (by decide +kernel))
               (br 90
                (chk 8 3 2 2 5 12 (p512 [
  0xd59882a3dae56845accd766c64901566ce8c9aecb107a490564d2ccd99632c77a5ab70e0d6cb1561ad97670eed71aea3688b10c33f5223ea9b1519655c1e833d,
  0x549168919525455068ecb29aa28fd9c9672cc9ad2c51cd767a02202cf45692cbc387fb2da2a1161a0a0a51cf7a29379c89ba9315a6ab464901b38fd11305484c,
  0x29264acc829af5b34483ac6a3ab61aea341d05689398caac61e6a524bd68a334b1499aa72ad939406323fccf4
                ]) (by decide +kernel))
                (chk 9 5 3 2 5 19 (p512 [
  0xef15b1d3692454b38cd30e52cb3dd019b8c32c229c5eacc8b83d2d032c283b0a81aac629566b96120f4b3f937b7961a3b2c41e9620763559294550365d367b41,
  0x2c5e9569c93d4053935855c54cfc5e1c63505809675497a59d5ba3147415073fd9e244752b53aa165b448088ad2c8aa6a41e5aab4a47c9a23d52d83a22bd22a1,
  0x5790183aae964150111959eb68b40c90a0a515398c8f5635619eaac465fa82949465574b06b59ca4aacd7bd919a5e1d463250127a8a95a64a0367242a5ace96e,
  0xa924f6cecba5e1c29e7a41dee41d5ed196368d4723283a0a41f475b45a0651483c8480a0e9508cbf5395851f3d08f9ea0e52717875586b06d2448b2bcd68f152,
  0x39099b49166669ae115a699e5993e8b336c73d101a395367c643167a28c8b4059e3fd9d963dc909632333d35d9e4162acb9b91127aa49acb323288d9da31a39e,
  0x3ab64328e9ca021ff494867b6122a82a32855190741458e7b6168ececb1215267a3f5473e6323f60a5154988d2c5fd67206a3a2b3d41c44519a3ace8bbd90116,
  0x9ad715b8389129dfb679edecb1a8e31a7ecf5112932d1fa7bd3483a23374e6b79b10518a82aa456a751635cc53a8b1a6f215082cac282c059a35cc54044dec6a,
  0x3282a6e889074465b672521f4ff485654542b65a9cd369235d5358ccfd6e32b39395154d192b1a028b9b96f595816757d22b4d167472cb3717d2434d62967632,
  0x11517b0141c3fe9a2860f492c24f60a4f60ea6e143de9311066a3d67192
                ]) (by decide +kernel))
               )
              )
             )
             (br 156
              (br 140
               (chk 8 4 2 2 4 17 (p512 [
  0xf4d76768c57ac663d6c63a6d8652d562928fd8c59c953eb047f9368b7da9c6795e18e8f4f45788f7f99aa126c06e63a3d42cf1faa2a9d8633d4b2ac7ad1e4ad3,
  0x9a6b982c719e55a8ca29fe66abe4ab114d81ab61de9616b032068fabca36b935206cf101a5c951f7a8af203253ed9a9d2be1ea6ba8caf4969627eb61ad110d13,
  0xc7678d7444a2b463f4b12a5e98618d4228cfd4c8cd5a8a5a4af51a460b34eaaf16e5b4c76b9367f85926ac4903a683f6f34b7fdb4a69f6cd1797fd156a5b5451,
  0x2d4a36b8b57fcf4689ea951ea3fd9f212ea5359a4a84cb34b58f9213347daf6adbfd9ec716a1af473fd464958e1ae7fb04669ea7f8b6abf756ba8c7e8a340dfe,
  0xab22ebecf4053751c
               ]) (by decide +kernel))
               (br 136
                (chk 7 5 3 3 5 17 (p512 [
  0x75dc26dee4dd4747b0cadb0eae98f62d5b576bea38b19cd7726c9aa77a9f7492b625d562155926df6524acac6305862c56b3d818b529d5e5258e30ccf3165ad7,
  0x8eaf22566c30a31967f2cd8616712ec74b53de4518a3acbec61ad47a84d956d352caf539f65ac7ca09ea20b3d5156d2524d996bd1ee63b3d873716a5dd868f94,
  0x166f52b25396e3d55932d932df2a7b959b382f6
                ]) (by decide +kernel))
                (chk 9 5 3 3 4 18 (p512 [
  0xda485f72f012b56a5144a4b15168ecb5ec0d14e95af53febabe8f7a28ffa6d2451d4b5f4b9d36c62ccaeacb474de8a404ad5acf60721149b1aeaac9827ba06fb,
  0xeaa28a2a935f59d5e2c6a2bd4a28c5d4abd593fda235c7a9af7b317673fe82344ff565455ad2e071f14dae859a8a61d766e538b09eb5d15b57d47ae95aa69e44,
  0xff2bf671ae7f9455f46bd66c6d1b373d2f64a6ce65ac6565455e8ff1ee59d14bd99680b4499202b5afa6c7ea4a514b712a6896f4762deaab18eb699e948b1d95,
  0x53dafb3c5095ab115b1eb3dafa9e8b49166494d765857bd55615b4def6d31fed4cd525a0a922f6d759d8b1a67b8d759d46c9bd4b699afd3fe96344afa8e56b5c,
  0xaf50cb67bfc489ea7fabca3996699eecd92867ab77b26e9e9eeada8cbcb1cb18af34e0235d376798e8f618b3aef695eca5bfd4e2444099e44962cd5a861d7c28,
  0xd63929404c73dd3258cb32c663b16bdd4e4a40c7b98e7b27aa295e910f6638f74d996bd618c727a80ac4cf5acdc244559669d7a90331caf2c5fe245671667b95,
  0x473ddae3dd9b630c780bfe4a992a6a58af061a2e06892b67a19a9119a4dbfe4ab52961ff4b5eae62ad7b2f5ea52cf70a3a5ddcff9295d2b6b6a714781ade7b8c,
  0x5351c2d291a597faf9675ee8ed7196b4af6cdb190133c8099e9b7fc94a3a9a35cc73dd865e4b32067bb5cadbfcb38a3245aec39e94754c9d1ee4593b771eea39,
  0x3d450d3432d7b0f35b7a95b7fcf4639ee5e69aa5862936b394b94bdc57d466492260b5cad8c57cb0ab79eb0c2bcc9488cd576d20f56f519472cab4d2eee59d
                ]) (by decide +kernel))
               )
              )
              (br 150
               (br 86
                (chk 8 5 3 3 5 16 (p512 [
  0xe54c82a2b611ee62c1c7cc45222070718668922c51ea61a7af7446420cda4c946bb0c51e9294c0c829f27fc551151a744da52638f78a892bdd6340dae669fefb,
  0x394f9ea4a41453586f753d632be3de4aa6d2dae154a91ae891fd4d7f87b9ff4b166a352c5435dee829ea30cd75bc97c98c328e83bd4ff132d724a585497ae34f,
  0xa5d3e0e41461c1e7a505fe4163e2935f2aca4c154141e4ac516649596559498283d6930541d8a4a49292b4520ad77ba24619256b93d1866baa4bd62c447bac6a,
  0x610c782b5c8fd748fa0ed129266adaa2c94a694d29ebc92305a48c350430cacbd642
                ]) (by decide +kernel))
                (chk 9 4 2 2 5 16 (p512 [
  0xfd242ad05619a33d47c9e903a4a0ea0c958a51435d259ea0e1fb6325d03a7b162216152440cf48b62b0c99083c8586d12c2888ff8fc9492b343351668a553ac9,
  0x65ae2ad1145452deed71a76320e52556c1b16832514981899344ae9a305b09fa3445589eb0da28388b3452b6106bb0da34d7b8911414853561c1c52ac25360a7,
  0x2a15e51a2a2258ab715eb2c1d3e3e54f1a6629ee8fa2b49a388ad2c6289e9a3038fa8e8a9ef491ef111ee58d033de921fd52af0a5a0b49629ee88b1c47cc7a5a,
  0xa7953159c3d7c8adde7a31561206d13ec8ad8cf53fc51e0a8ad3e9a40c679ee18aa9305873d8893d136b1956d1157418fb5c83a227c95320a66d24f98faca3fe,
  0x8b1495a0c1d1f7a8f519f4f668a7adcc12cd4109d34e422f37b3d5eec329ecda48485152434fa4b0ccd29266a9e53d4982bd69b4715f8aab61867ac148ad8d03,
  0x55b91f56d15115a4d35114b835aa419e7acf83a7c659a24f5ee8f853d5929e899ec4434e9e688d17b84a69eacb167b076193d504ac89fad9a22b29ec8529a786,
  0x16c2594d12ca9eb0e0ecf2b2a09618284f60e82aa6425663e40d5ba4b141125eb0d8b11165819a655986525075658a2de3e9d15e8892f150d1103a4b15111471,
  0xd127aac868c7cacc
                ]) (by decide +kernel))
               )
               (br 160
                (chk 8 4 3 2 4 14 (p512 [
  0xa8af539a27ba64ba875b1afa56e0e0e35cf588868a929eb0c1e6224446293e48b4e8e34d0356bd49e95ad7559151ae66cf452a7a83b14628af40d4aa2b469b21,
  0x8ea5c55a215d648c953d565ec45ea22af940cc7a8ef70ad55a527ba9ab13364a56c949252a47bca47ba96bdb69fb4714758a52ad83d14628a3bd606206cb56c7,
  0x3cab57a2c61ef6331d1f55a9f156b8d328ebd29ea3aac9ea8deb111ee405473f8ad1924cabd22405fa15f012dd63cf94d7fc1c8a9fe818c31d54d3ed1f3fd8a2,
  0xa78af4dd4b17a9ba4465981a6bfc929f653e9a3dc7c9eea3abd56d7b190114b7f9ae35d56af47d4a4f54f14b659eea7d8465a96d7acc54628ee6394e7b88f3f4,
  0x101302f53e64b4b24abf8c752d81a696952c5a64ba92c21c4ffa59fa91
                ]) (by decide +kernel))
                (br 154
                 (chk 8 3 2 1 5 14 (p512 [
  0xad9cf9928cb2b2a4d3c63a9e69bfd2583d2ca78699ef153ec7bc0ec2455fa1fa90d85234519a5785a64b8d5593e32c53d3780c0cd7336421eccb8f87dc7e8ac9,
  0x9658eb6d70a7ac9fe32ec6465ae9fa696313d586026bd3c0cb578cb5094701ac8f76bd35572114f4f62a13d63cf58ce1d5da685a95e63946d729cb68d781d3c7,
  0xcb28cfbb18f715b4f6b36f15e585ee9bd8d8629f5b3e43ee92ac8afa6bddaf152ba34caebd434d0367a52c31617ca3363206d7a78a514e52b02c3053d3d81d7d,
  0x252559f6acd4c18f61b794f15e
                 ]) (by decide +kernel))
                 (br 144
                  (chk 9 5 3 3 4 20 (p512 [
  0xbab47bcf4ae9663167a669fe82d8593450838a341cf75599b7b32d5b2df4f1ef45a38d7064b2dfe23299232b56b9f43dd036be0440e9e538b18c92956b367b4d,
  0xb629d5d56d56f57bcf467ab640cf783a2257c67b34c199e33d96bdd84a7c46c61f3475f47d1477ca9288b1418c794f9192ad5ab39e8f72baa793d56e0f479489,
  0xb1a0711518678b37a9928b336ad8c559f264651151b0c52e9eae94f59b349495b7eaea456bab089b2bd8699059bd4af83a2a88a9da65f455c450309b6198a576,
  0x99c0d8435d5f41e977d16a61c44b19692a549b2a9e88aad29818cb3fcb726cb0aac88b0235e9e7fb37034b87a9ff031fef94a44555fa5ab6606ca7cd842a4f9,
  0xf62f0e81961b1a6e9e3d5112f79d584444a7e755b1530267aef5da4cdd4b1964d8ea28f074553253cf5558a7c1c8399a7aa2361a58b4d3d192cd7b52c7aa9f07,
  0x82d74fd41c7ad6c3d59e828f510565d86ba8a8b0d8c62882a2b6157eba67a52cb0c
                  ]) (by decide +kernel))
                  (br 155
                   (chk 8 3 2 1 5 19 (p512 [
  0xe9ea58d5d455fe1ff3d59cf53353ecb2ba45602b18a2c7d29455969b929630a3b2d5b589a15967b455769e51c5ec4519302a4a221edeec5c5492b16a6d7586d3,
  0xf518cbd5255d31ca32bd965752559ac461af67d95f92b143e67a82c5492b3c7d892dec444faa361bdec60f558c453d10388b1461bdd934527a8aa9a458f54543,
  0x52acc1549534b18ae95d61a9af7292ad949b0a4a4155b57d8d4f6b95356dff151055898a7d98633505bd862b2e06111bd9f6c31f6c711140d86a37b88ca4b030,
  0x129565611794f54f92a
                   ]) (by decide +kernel))
                   (br 158
                    (chk 9 4 3 2 5 19 (p512 [
  0x155f6108b54c51d6f4b32ef22bcff628b159c1c2ce0e8fac2cd568b129c5b9f34b14e58986d314e5aa9e970c56196ef71a61fad3538d32bd622acc37bc159345,
  0xc55794630caf3e5254facc88892b4907bcbdc7ba2a8cbec8c9fa7da4acda38f753ca3186a796a53abc699ee40cfb518f7578fb7fc95752ca4151132d86595594,
  0x619ea47c96b499af71598fc143162282af3074897920e0be83b2d6253888be50541e96af1ea444b157929bac0c539296297a0f2c561858e0ec54551f29d5ed30,
  0x8ca5232563232b335e9e32cfd3fd4f47d195a90151d8625325aeb3430d5e818af5852e5395b2bcc37b8fd2bcf72d60e29d25668fd3d4c3584314a757c5488c0c,
  0x8a752cfd40c3f60eaebd5a74f0aed6cd3b196714e29ece2d60e30cd3a6abc5394d8ca0a59e02a32ce4669ad7a58585af0530e535af4b819f6ff1492cdea8fa9a,
  0x75bd5f25b491151851c45fb77a5bd42b9a22dcab29d862b2b128e6bc160658d11404b520a80a8d031927ea0680bd4c194e81a321eb691e51945546d715f07a5,
  0x3e91292b789d57eced186ba64539a34757ec22a69a51cb19932583da45762280bf48288fc152959dae80a8c11e809af8d4db3e41c7bab6aee359f3f883880993,
  0xa6db696d71490cba3d860a404c935ca399f6d0f66195d4150764a0247dae19347b6e344164a80949576225e60e35d01345490bd559a664e06f619669c94afc1f,
  0xb63566bab4bde2a51d773dc5ded25f549c797d8aa336720ac0a2b1f122bcad224579a99f2bed8464a32b4d3481ace8f94757cc35748a95cafd6ec2ba96565d5b,
  0x1112be202fb315ee2bf49605a715111495967d83ed22b6a8f49266c6ac94d2d45ab2cb3111af95e8f9112be8e15f4757ca3aee1a5792a56
                    ]) (by decide +kernel))
                    (chk 7 4 2 1 3 14 (p512 [
  0x191529c51b0cb7578a74a962ad146818c529d5e58a945e96fa795aaea4acd0c3888335438b3eebef7a391f3d4a5d3c53f2682afefd5d54d103a59f666c959345,
  0x19ee5351552dae52d9b59111536b292bd4b7d3c579ee7d855925619f6f7afab6a792553d03125a5aeac314f4951f628a5b0d4e20f251a74f29d62af20a52d756,
  0x2931508cc554b5
                    ]) (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 125
             (chk 9 4 2 2 5 18 (p512 [
  0x147cd1e6b1505acf6c6aa830363556e2b2a8cc197b45b5ac2132b330673191452b63d9634dd462c6559e9193153da5a7c8c84395d429e97a53926ad8ad35ff27,
  0xd70f25193a1e4d32769aad8ca72c394949234bd10e5ed1c6994b4117a31b495a4a4ac28fbe67a2fd65968a71639ea5b474dd450f652a8a32ed74ba08b9ac7495,
  0x2933d47d4f19a38ada9b1540d19119459f2a50911faa6a8cb38aa3e17f1940d1f52aac0a3142fdadd1e925148929c9d16652a8e34cc12aa9db5c043e4aca868e,
  0x2c6518a331d5a4d523778a8495355928aac8fa2f52d50a7cac8faa7942ad0d4b0cc73ab5cb0932a50a331ed6911425496a0ea932752d4f95a29b2d6b94a5863e,
  0x46094b31d9e7ba6c678cfb0b2e52cf7928f749542314f756a946196e4f41fd0e9f2b5a64b8a59fec358dae2c29ec454da7c549aa4b1f3365b370a0a6e9aa8d3d,
  0x3cc73de8a818cfa5c442bf4554d39b1c7c67b364a2c294ad3151fe8ad2c66d166a33d4556481b5c58d9e35eb76118b9716e678c531ca1619ff4f1126b9f27fab,
  0xa9c04a2d06c2166a4aab1150672d37f8ad964953f54b18e15da48ada5b0e9f1547e52284f952d632c66183ea7ca92b5fecb4a4506c61629ed8dfe17130df33d3,
  0xcfa584558f5327b259696b2c6a0a2231e6a58d6c6994633e7a96d2e7218e47b0f354b53d28d2eff08a96e60c444f4b3d16c656ccf64e96296add14bca929ec54,
  0x12d27a51935638455199ea82bdd1c609539aab6c7a28d32dc
             ]) (by decide +kernel))
             (br 129
              (br 163
               (chk 8 4 3 2 4 18 (p512 [
  0x3270c5618c3b1a9a3f539414a2c448cbfe9612933d864fdcc536529aa9e809552ab298ca236b16b8c8cb698de1a6a533d579b93a2c17ac3464486b32965a9707,
  0xcd9b32c2b652ab1292459e65b4424556b5173b5956162ab6094b418f8cf2c433ee669b2ca6aaa5345559b6b61d865accb68ca54f8c8628b6fd30ea7b07195ae2,
  0x214651f1af299c929a6861c45291614e5471f12961abab322294a947a9ff4da5cdc18acf35cb5986b39e859dce923145899ecb29a67d25fe4e60a2ccd70b32dd,
  0x7f9a220a9abfd4518719dfecf34597930cb949fe55d632d4a0aad66608fd090d55397aca535b5ddc5b535514acbf65296a9490a3261921b9894b0d412d62209b,
  0x1894b47aca5350d794a5a7fb4465a0ab516db58ff4a44855d2bab37f98294dae7a5655d2bcc11325ad6359982ff9c8a0bfe6b850a3
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 15 (p512 [
  0xae4e3fe72c10937f956b9ad62cc3dcde68adc55d36ff5290524ab14a4f724eab24a948b355dad8377a084f6aecf57c9ed74659569cc94a988f2cd963dbfe6b1f,
  0xf6ff5997133cbbad6514b32accf929374cca54a2a72520a94d5c829ff4b20a3fe96a4a532d0b5e16b2c9a4e296d794cf42dd2794ce5822e657bfcb727a92a522,
  0xd264a32d6b3d829393434b32c9c9a7250f249ccd2c4a9ac93d49a66524a4d12d44ea0a13b2992932f5558c2b3d5926424d9e5b824f39b58a32a5aecf4cca4236,
  0x311b5ca59e2b434603454dca2ae2b0a5a2336b94c4492c16a64e488a72cb22c67ae6a08c5506d68ccf5ff2717916a68c667aa28b5c96921a34b515270d75187f,
  0x893838839ef114f9075bd4cb4ac64858aa6a96ff0cb61d41948bf7b85869f1127a888ad35e3329b5925163a4a8a466721ae9cd3def110baa9a66d54659af1923,
  0x22294decb78d1948decb222414535af29659268b20e8c8c5c1d19bda0a121b78fe32c88a734bac88cd2dae49ca6eec30acd5d261af293149388
               ]) (by decide +kernel))
              )
              (chk 9 4 2 2 4 17 (p512 [
  0xf27a8893e55d754e1eb290b1c168e9394a49e22cf096c9e0a9f4564a4b4c74dd67335fe12257c15011468aa23531117ad7c494a2c555b82a7c4462aadbfe831f,
  0x1944515b5ca54e41446491949f24f919455594d5876ba78f527a525251d5f29aa531522b0711596992568a9bde9283c44ffa0c9c9e99a414ada0a94bd447aac9,
  0xa488cd1c809226b56d432127b0561867dad4728f532d6a99454f54da394764be454a0e9ec141eea39929d88cd64a116ad14727d3b3515583a7a92c147ba0215b,
  0x46622ff4a47c89ebfd298ca6a1f5592962a4f60a0c1b5c04f92b6949ee2f4aacd66e8c91996c44444ff4f8f75689ba8488b16d653480b170f150ad88a32808ff,
  0xa72556423e6ba26c51b0460d6cc3b3c96a024852d3d8674dc558613f1926480b0e9e4d4808cf619629aa9f1914d51d96a496196c551633cc1a8e5eb2aa9cb535,
  0x1112e28087d55cfd9e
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
  )

set_option maxHeartbeats 0 in
private theorem main_closed_0 : ClosedState 218 (rootR_0, rootB_0) :=
  (br 157
   (br 105
    (br 139
     (chk 9 5 3 3 5 20 (p512 [
  0x18bd4691b4bcf9a9a6f2e3f4f917a58a5427df25892380a6c3f50126d82978c84ba842d97b4d13e8dc8d5a1365b32eb393625ccfbf94ca4cbc3f9014dc6d7f33,
  0xc91f4e65e2fd9760c5e9565f9329b8dcc498a9244a0233d6218a532ce9b25d3123a404f9b394951e4289dfc58e6280d5c7ccbec248c91a2c29916892de20b499,
  0x3e3dd01438a56792e3150523b012271fbf92747636abaac116ae55e8e284404f9b1acca93249aa3ec52c6b5aae42334cbc04c547c5360262a3ebd202406d6ab9,
  0xe2192c528ed3e5784b44d663fabd1c7ea0a306b1416c25d56151d499c8c1a936351c15e5b2cd5319f2d9f763a29ee19eb3a5a42670fb67cbf271f0af2449b10d,
  0x162844b360287246b48ada2945968673ee967f5987b8fe43a4e13c7715c7fbf94d7e2c52b0674f90e404976b578509125698a5783b39a7c2b4af80a26b309119,
  0x6a929b97bdc0b6cd2f4732a4c13399325690a471316b48aab27106b5a958a11c8e94c2443f2dac4a54a889c8c7ba955a14a8b11329489bec5b339069f1f62252,
  0x865350e9b11c8897a54895405365252e5694cc591d4852f4f13e56afed619a318e64da7c1f45b4f8feae3149599a8ec9466d246292b525f62b54945a5c52a3a5,
  0x9a536925a6822d2beb3cc124266d36731b1fe8d85b22c8da825eb35274f88b16250b35274b91b12d5e485632bab49fa59921265431b4dc8c22d223fa421169f0,
  0x11aa2bfc7ea059e26c5255551632233454495c939457fada40b3c25d5f076924211966a0b454e492d2c58cd6de08359bfd1d67d3490921b4aaa19b9152c67c86,
  0x5bc7f10c2b8fecd0535992e4e4b8d14fd2059a8e86725cbf48b3caa88660af64b8ad3fc810fec9272bd23293a5c7f992c1b78238d2cd
     ]) (by decide +kernel))
     (br 153
      (chk 9 5 3 3 4 18 (p512 [
  0xed1c27cb16293b0528f29898fb44e3227c5253faac4d631ff219796b13d4c5ee93b2c265ee53531a38f52954d93a7c7da272f33e3a16c80a6c7f9964da5e36bf,
  0x513ab8bd13e1f52ecd21c4494a60a52fb3e64e23a9f19a27c934c8fabd1429a906c123a47ab68e14a8eb3d1363c641f52e9fa621625a4b1ab99c8724a039624,
  0x5494d48d7af719a23e469894b472aab4a46a694a7dc9d3e67c743e9962a4b12f480c752f3e53e679554c4cb17a9b4bc6c9c84ab053e2f5263344fae29cc4d0e4,
  0x26d8f1305ea3dee2929fc960a7fa264fd3144d8e505139793993c7ca691e4d97a31c9726e0a7e8974fd1f4c425d621572ba8e7f23d5b0149a2614a334a126d62,
  0x19a3fe9e6294d18f3f0fa9727e4ba4d5a12745b155231e63211620428ec47629ec5bab93a3e4589eb2141462cc68e304bd7b967284bd13ef71927ba753621c8f,
  0x4e46393e49cc751e9aa913e4b9961f536b11ee6392d32cc5a694959e72ad
      ]) (by decide +kernel))
      c0_sub_0
     )
    )
    (br 141
     (br 143
      (chk 7 5 3 3 4 14 (p512 [
  0xa169ecdc7cc9d32b3092c9cd74cc9bcc4f96587b27d7357c732dd3759b3c679ee28268c3d7b3f4f942e62ab12750525112a0c44b759833e52fd494f955a173f,
  0x24c8c9a73dd367fb2cd74cd1316a68a6650dfa92be489b043fd823f54b216cd4853d9b8f9938d749cf94de4a4dd314f6823fc9
      ]) (by decide +kernel))
      c0_sub_1
     )
     (br 158
      c0_sub_2
      c0_sub_3
     )
    )
   )
   (br 153
    (br 91
     (br 142
      c0_sub_4
      c0_sub_5
     )
     (br 77
      c0_sub_6
      c0_sub_7
     )
    )
    (br 152
     (br 133
      c0_sub_8
      c0_sub_9
     )
     (br 141
      c0_sub_10
      c0_sub_11
     )
    )
   )
  )

private theorem solve_goal : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hr120_hyp h3 h15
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
  apply main_closed_0 c hn
  · intro x hx hbx
    rcases init_r_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with xr119 | xr106 | xr120 | xr217
    · dsimp only at xr119; subst xr119; exact hr119_hyp
    · dsimp only at xr106; subst xr106; exact hr106_hyp
    · dsimp only at xr120; subst xr120; exact hr120_hyp
    · dsimp only at xr217; subst xr217; simp [c]
  · intro x hx hbx
    rcases init_b_0 ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | xb108
    · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at xb108; subst xb108; exact hb108_hyp

end OMA.W315_119_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := OMA.W315_119_H1.solve_goal
