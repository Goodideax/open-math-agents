import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315R1H1R1H1R1H2R1H1R1H1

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


private lemma closed_to_H1 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 103 ∨ x.val = 108 ∨ x.val = 116 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 < x.val ∧ x.val < 116)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro r hr108 hr116 hmid hr103 h3 h15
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
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h103 | h108 | h116 | h217
    · dsimp only at h103; subst h103; exact hr103
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at h116; subst h116; exact hr116
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    exact hmid ⟨x, by omega⟩ hlo hhi

private def rootR : Nat := 0x2000000000000000000000000101080000000000000000000000000
private def rootB : Nat := 0xfe000000000000000000000000000

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 103 ∨ x.val = 108 ∨ x.val = 116 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 < x.val ∧ x.val < 116 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000408000400101080000000000000000000000000, 0x20000000fe000000000000000000000000000) :=
  (br 127
   (chk 7 3 2 2 4 13 0x2a70d2a49ebcd1b1962bc65b0ced8dc7c8da1a22f01435963ce3ea72a613d3d8dafc1a284b0e96c59d6a9cdc3398e4b8f53b57645cd1196508eac352993046986a1418f6cb1ad5e0f68f1868bb2c65abd522eceb09565a228d942c34e562186a9284ed5fcac5da12799d61776317caf419455463e47c86ae57e47d4e2132b47e7b33 (by decide +kernel))
   (br 117
    (chk 8 4 2 1 4 14 0x2349508d2153e58afc5894a294b13acac9594628ca55ecdc2e52e498f151861a372b28d0d1134b996b14a820e569eae495a9495a7ab14f89f1626f28cc35ec5c4086f5ea562f5468690d2e42e506bd196a54fc945ca0246a56234bf25d961b478a545faf64a21a6d3c62ea90959597a226d35492b34d51588a92967a2a4bd5fccc418892fd7a3cd5225488a36bd1e64892a46ed647aa4764f4f54343d5625497a8d30e2e254bd11286a9b250cc69a9689d9e7e05f9cd7a852547ab4c5faa4a51ea5fa353ea7 (by decide +kernel))
    (br 82
     (chk 8 4 2 2 4 16 0x1093d5250a7371712c626929e2fd18632c6d859fb4d11b61cf452d8659a5e1373fbccd71e27aa3e8d85a364bc834ce26d12364049b89292c6cbb79a66344789a284cdc8f8a284e14671a32516701858a73453d216793c65ebd1e29792e5451a174d1404fd1faf12f468a668d25e16a90c3a593d8d94b46ebe4965e1674b2ecfe52d1f46d1a494d15491f404892aad888dd8e3e7ea035914246906d10b330cda1465791d067ec944dd5e1eb3741c26169f2365390924a89aa461a129f85b4c5c892ce4f558c5ec0617172c29b9421e73754cda30c57c451f1613c6aad28c32cca99bc2e9a3cd1b45c92a1268c2c23ece2fa4a8b9ae9f5e8d123430eb280a4a84a7e7b2b (by decide +kernel))
     (chk 9 3 2 2 5 19 0x53acc3dabc4aac459b4e5d8a7478b151a0c5e90d44909245a22c4ea9709240966a112a449a2419424354665a3417a7e4b98e5349731f061ed1b34484af4cb468a71452e4923b47b509014464a95142094675e96658cc11b52a850c75096675146579421a2a1488a15c9968d618b90ce46d8ea72bc2e52a688b6b32362f91b53966bd978f54051f46c369da7aa84a7a3e659ea8d0cb4688d3d54235d7a5b2028fa5c444da78896b44bcd853d8d87f65cdc9b9a24493d61a0d3e2847525c6883695ec3379e230c7b4ba544954e47af4538655c9968d11b32d8646ccb4fcdd52f30a1869fa4b8530aa57a9e36c34890da7e8b986c94899966b8284ba913d467419e2d14a8659865f9e2d12bd1a0f2689e2471127a9a28325c929862c5fa8487330eba23c7341a144185a488bf6895e3cca353e128d4f878d65391422855e4b9e2951225c95e68a35523cd5326e57a8c2264a58a7c424ca9297eb91525fd157b0b0bb344b3508c72044b52ab318e4b8f5598c34957a9f79892a54d12fc4252e5da7c5eace16236c32e50b548911769711aa110630d82848bb30d7b0b5891517a202c746d862f50192bcc4064a6890946909344c35ec2d5f2b14fa59764acc7d391532d1f4684795f2b29c5ecf51f61854b2e5e61d130bbb3a9f0d12e86cac659512bd2ea5aa427a56bd051b45ea95afe173305d98653aa63e30c9f2be562e44195e588b9163a8d355d92847cae66951524f857cacbf99a128d85b4c979866590d5188991e659ea950cb4b8fea119717cd74aabc25d966997e47aa412a5c9fa5d618bf69a7c4f942ae883404f10dab10eaa9326a5a36a14aacc78886a0eb643626a30c35caf61717 (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000408000000101080000000000000000000000000, 0x20004000fe000000000000000000000000000) :=
  (br 150
   (chk 8 5 3 3 4 19 0xfd0a12fcd34e62e76a224248b98d446135b46c8bbf62644cf12cc5ca6f09a58bf3b4d144596585091967ea1b379d9112eccb95bbcf511da98b0c448ea1a77afca18d8b5e3494a86262d6ad9969dc348ba5c9dbc6724450d2d7136987a99b0d3b51d42656f7099345ea15aa113734edea3b04d584a368a9e23349919619ac3898a919aad2be5697256d388bcc4a4f586a3e2f62669894c4515ae87ac4d151eb0d13786a2abf3c5a243488bdd8617a5cc342e61ad344c445135e8f55c8489872b58a5e2eeb137a5a3e15a4abcc47aecef95895c5cc326e8fac5d64aca3a6ec347de2474549e23b63e9bb0d0d11b6192b435971705160c254222286bac8fc6c76b048d9d6ad0c61d4bb40a845ea8a60ac47eaba8b9daa95fbfc888b9293092649523af10c34ae3a7fafd7a8a8a292e4f9e65e8af5763a7fa1299569fb01 (by decide +kernel))
   (br 95
    (br 141
     (chk 7 5 2 2 3 13 0x18b5cc51d2d3722aad971355114a6aa3f529446964ee6eef3ac2b5226b8d53c5a6758eb3f58639ac426e9f54dfa355de8b9d6cb10b598a330e6e2ccc34ed6226efd434eb65937186b132e22f7126518cb52d293c468962b09e33d778d12a4d52f6628f85da4e56ff (by decide +kernel))
     (chk 9 4 2 1 5 21 0x142d5494ed1260fc8f35bdcf51ea27c7a9fa91424cd1465d9874fea68313e2e50d7eb0c425ead3aa8a9102f5146cd35420c8f0ed86bd1fa5257ad17898323aaad4c92d3cd75990d212a8909545634185b58d8630d25425a755196475a6bd8d34bccbb19a2f1b997320d112e54911a2cdaa514d5568d52e57b011a6518d14be925cbd45e8bb23ca36ac94689e2449ee494d1b9d4e96404d71aa6688fb9acc495fa569a661aa4598c32cef6202c3b0af428dfa7a9ee61b447b9a6598d3478c3204cd43466bc5469f1ea3f51d469aacb9bc2c494d11328d85842de29f2a4ef3dd9a56cf714627c83619a23de4b0b0f73c8a34be7f1d5e854a3d0d10188a9d5a11b0d10d77b34859aebd94bacb594b3c468b264364aabc754d4a42f5a23561292c2d461466ac2cf7658cd3c4d123aaba524a4e6eb1d665a3a80bdea6404a9b16b9c2c73216418e74b47d762852629ced21617d5a445aa9f14e76aa43d5d68fa173f698d356d7335c9332e2e223014a486bd47ac956647517434949db6b55c55e3aeb0e676b2c43427b55a665c446aacc5ad5a66aeddf3b1738ba4213da27795228a8ea8d572a288a3a7bb3460932ad2aed1758a3424d108352c9ec385868bac68c2c335d68595154d2d76ff10baa90b7894f4f52510d85a3a849fe3fc757e9db55142f1688cd3b4fd24a869e2f7548f71fe7bbac9328c5ca4b0b5e8a4c2cd756ccb8b89dc34f71823554258b2c554f186a2aeb10d1ff09aa909a5aeddf330f73b5de7fa161de68bfd0b15255dde6bd2d764351154cf7305d62eca11deb912e4191554a1a4fab4ed698419fea59a66ba5c5ebac7f9d6b11fd8630c778b48586ac2da68f55c4963aeb1ee30ddacb9b869bc46b97a66bdd672b (by decide +kernel))
    )
    (br 105
     (chk 9 3 2 2 4 20 0xad555a13c48723a789ea3d652eb15b09ddc55b4949486cf49ecc4122ad768ad53ee24764298d549ea62a7898c6dda92d2ddf092623c531495e65a4f186c4413f1f3bd176a853a9f1f115445df4b56c044ee12a5a4a2850d25562f742c1531d79a12ad89f95223aa54fb0c305e680a2b092e67ac96163cd090c324a6195e58a7d0654c2c4350141aaa54d6ca7b59252550d3bc41ac4c37b853c35011e71d23a80c5486a03257587993cef2222e5de8fb1c86880a3c7943616c12bc3c4f73ac994194eb19d877b1c9f3dc77c35157691d222f30b977cf4eb42d610b7926ef42e1231d322bd0d76ab6373711721daa568889ce1213e9ea9f1d4954a524832e494a628ea6498c9498a1af1057ab51d6aa1b0120284a3a92cde164e50d1631d2b43d55a52a5f4b7bacc2cd0d45e165a441a9d17778d54361230c306029cc34b37b8a7a1ad5928ad434408955691b2931cafcbdea28e56bbcc32eddb1311a7a95212f1d494f522e859430d10979a2e89a174f1698ba4b395c87691e8ea4c529698586650a3a97608f311ea524ca961885a22869d7570d677dad6208384a2e22a6aa22f33ad86a531ca908352922b14f91d3b5010994aaab0b5d845eae8327c619e25cbcd5e19c4c5ea78a3c78892e15ea9f23a54ad62966ea5bdd672b (by decide +kernel))
     (br 120
      (chk 9 3 2 2 4 18 0x1aeaac35393d50116b61a5f3f26e6597230e7ea8d4c7fa2a24b11454cb3ded6f314d354f543566668f519563589735e8cb23cb126e379e6b3a784693efd29e37906b319a3287323ccba783ce1cafb9cdc5993ebea9a66a6286a25862a44c94a8eacc59abc952a2b19e64dd1f529718eaf5a211dada0d878bc2c3fe7e8ba2aa8a2226e59ccb2969e92c742f4ca44c4453e22f717a7bcf465bfcd1798d15ac619468f29ecea92475ea5acd5988fd80ace174b0bd75a9a658295665ec2cff216eb3ccb8c75a259c9fb5cef8b8b9c442bdee79b2ceb92cecb0a9e7fa2a2b67b61888bdcc32e4f3658b932cc37586bc446bc5c5ebcea223b0d85ccc3fd4a185726396619b113d4a527a66a1ac31e6c722263acea20b33752dee2cc419664fa96f731c9721aeb23ac35890b202195325c92a68d4449bdc68a3eeb0cd7bacd7a29eacc751f24a4cc444dd664197b58ccb618a5254cb68c2c4b91d9b9e6a5bdc659a28bbfd5f2b11f34546599ae142b12f4d113b265deb32e4319fe858952cda24715ecbb99863fd1d23447996c31ee5cdac68e1ebe344659e67bcac5e92b618efb5cc44acef7fa2b3da584cb348ebf4d53ce4a3fd114343f51d7fa1ad10cb7fa1b3d1e63cd5e3fd86895391d32cf31fb2524a9924ab10cd1ce228aa1abb90b3accd479966bb0c79a9e6f1b (by decide +kernel))
      (chk 8 5 2 2 4 14 0xd50a625d6b618ad51c04cb15a95a762b4c111d68a5c9db1e1227ccb172549324aa5e161670b404c72c2895184f9470b8fbcc958c730452b2c8eacca384a3e8aa1aef1124acf365a161df095192b3cc85a8d86b0bfcce8b31da6ab2d221a3095c4f521b2948501b593b1470b3b4f333ac392ac2f71aa68912a78b4bcc4b2b280a12609a30b202769ee7acacb4b5ed64552bb0868bb51543597130fe518f33b5de334ed6b8ed868a38591d1664fc2d6144def1b (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000420200000101080000000000000000000000000, 0x80000000fe000000000000000000000000000) :=
  (br 155
   (chk 8 4 3 2 4 16 0x14a4b22e44612fb35c564849aaaba5b4b61845a13596b91d54bcc6bbdc8e9e224cd35782bc5cd35897e2bca55c886bc4f33dcfb54bac424fe28505799a6345d62a3472154b7bc4c8ea2a868c32e5154356176876c150d548d152d143eec62b284bed191eebfa588bc74fb788829f6f17587735c8f2fd5241626bd0b32c6968ca2a1e7093ecf7528f76b879b4cfb31d7222a93758fb1a25092519548f73ed5ead2e278911b09575149e3c5d61e69330d6144cb99e64f3ac5e2af7158632cd (by decide +kernel))
   (chk 9 4 2 2 5 20 0x58c22c7f61919bca134b0de9993345868d0d3d33aac94a8aa5aa684a661f655b34bd2b632464ed4765a266ed2f60ac71161ed86999194142533982a32c33ecab3b8792ec2a4bb769c45b4d879c6445becab779675f23282850cb505bc8cd414bb20a669c556177053351927a5e99a7115a5e91166c24a8972b2ae2b0d15f61263f98eff12a5cd149b2128990944daa62ecb5f798772b488a7c9b23a8a99a89d7dd61fe4f2bdae41479a267dd7d770549ede659abcbb17956d8354cf37f95e84b5c5157a669f62e513516f23ed66c7a5d1c50cf3689da266673bd561f72d3cceb14333d7e8e57c3b4be9c9124e5fec31fe8cd0d8f1f1e2ac905a583b60af36395ba3951514a49ddf72f1962b9de4150d28e18705799de712ccde55d5c829de2f53d4bd477d90555c82bfcef3ec498ef3fc7d9e36155d5665d0c57acee62c6cd5a4618ed5587d9fc4f4595e56d394f569bb87d99783a3bfc55bbe96414eb33466a7d1d0668f1a8d8d477d8ff304d755b0d33059b1aeeb396c5c1feed4963278a2e25a75a63174bdf6334fb1da78a5a7dd1c335e28cbfc96a335755bdc30e2e33aae26cff7b87b93e9330c7bc34559f64b5ef171ee7faa59a64c934548acb50d828f714733aae3fb0c3ad8649ccd7a0f751e924a64afb598779767da4c7dacceb56afc2be5e3ecf3af879cbc77a3e8d1dec11f777bc85c60aa92ec3bd2c5f9094751325aeb3be3e8e3ccef42457ab9571d698bec849d6ef8b8c745d66d3 (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000000420000000101080000000000000000000000000, 0x82000000fe000000000000000000000000000) :=
  (br 156
   (chk 9 3 2 2 5 17 0x8ac2cb195d3edd6232eb52d0b44d2e44c8c9515965abb6b9493c4d7999190bb86a3289cb4c99e6bf9f678abf3363bfc789d62af1948e1652d2d58df615b15808ff89bbc8288cbcd13619a241501434ef7882c60ac3345d63cdda465f72f21a859e63fc8c92eeb2ae96abd867691999896c55191ddf63fc831f686d8cef55c7d9ff3363c7c4b5f67f833a0c934bc8cbfc27de28cc3486a4a4363e8ab0c3c6c6abca5132c3057585cc2c8ac154b44d0116b4a57278bec28683788a53c5297da266ba96ab1d665a86ff57878d8d4b2526897296bfd136383fd79a697a55e1b052af191ff4b99c5c8ba4aa5860966f51e27697ab0b345e9ea66d143feba2bd9a92849a5d7aa509775a16598ed4190d58ab6324645ec944bc5c85a2627e2eb33b6464954b08d7a9da3b59a3b55b190cd3fd3b8b9da29aaf23216336326aa463c64aa5558ed1aa76a528cc5c3be334f1eb2f405f644d232a444e2e79abc89a2e86acc1ab4b639663aab47890dacaf486922b196bdc52e2e79a16a28bb92717105abac482a4ac175852c5cef2a65548f4fbae76252b5ae47dad73b5787da95296194f4a52331dea4648bc542b62b013d494c3486c2e3e10578982a8d347dab48b9ef0d978eb21a4650d99a4af71d72f15aef899054347db0ddad3 (by decide +kernel))
   (br 153
    (br 99
     (chk 7 3 2 2 5 15 0x6ac2505212698f17abec4a9064d87786a3aff1f67fa1af72d6849057fd6c84d2482a12425f68e90d425ef25222848237da3a8691121a769832d222f13edfeb92fe9694b34cbfaadeeb5c4c30d433dcd34191f1720a20ebe8c8c30ce3daecd17fa2f1f084d8d4d5697a58d6242484c751f44d72ef (by decide +kernel))
     (chk 9 4 2 2 5 20 0x4b51d2b64aa1b114247ac4d0b2222c44bc55117d905334977fa261eb130e2a6c54ff758578eb2d2bb3352eff868969da66bec465f74547486a3a5dbfc829fe86abd131365792e69bad53471e26bda53c4cd8c9139692d24a7ab3aa6a1a7fa5ab125a799f6cd24a86b052a33486ac4ad08a8c9a713226a3dac6599aa554bdc829f6788c32bceb17e619e2424f57d95e255d6973ce8e25a86ac4c12fdee3c43edd64754d4bd1c78bdd4a1f667162f73fd5ad12122a4f10b1548f17a9d666a131921b2d0eb3361abf52def5712a459098c9479285694b094447fc75e625b6757d5715592a93470c65c686abafdd622c7512e534eb79d1d57618ff3dc88bec7fc14a29ee7dc655e14d96a0a2c5f63bd1d575d84653679bdd57415558597942d4b51cff1ff0589af47b85dc45137faa6585118691143484bacbb42d7e44cbd5855332c76c363219b114550d78b5c3d5fe8c9a632dd63ad4a2fefb30d0d32cd357d423acffc987fd84f1668bddfca2aa2f323296baca2972759dece4447ab4eafbceae3fcf321b2d21b196bc7c84a2685a961e2973dc8c9a709ab9fe8fabe1a7133ed152a6409e67fc268e53d5760d6b57ca79ef613c4ff4b5ae55cbf3fd2d3c4fb2af0b5cbbc7b8f73bd961566735d861226191ab17588952d43186b4a9644bacf708b544f7345570b78845a5ac342d7e10d67d16c311a32d6222d52eb1e286c2e0a2c31350cd73bc55c2c6bb0c25d6260952569e2eb8c8a3c34d758450d5d585eea59ae75c64ff1437fa1b05578aed5d135ac4a949254abab8952aed660da477c64a6d2da717 (by decide +kernel))
    )
    (br 162
     (br 155
      (chk 8 3 2 1 4 16 0xd596a3a76a44b8a026aa945f8955c8832556361884a1660c754a30e1a21ab9305ea3d49176b4c8094f295e6769fe3b4fb8a868d35578ca274b1deaba267b8a1244d1598f53bd623cd1d44d5222b05434853d5133bd72c71a22fdaa425da31cc18a8ff588f71a67bb046aac54a465094b5ea6245122b694b572ad0c378a124bd5b4b50d535ee1aa8e906cb7f8f724d5a3c515699f6af0c18e97244c8e972972fcc35891d4b515434f53555e22aef162d1264bf5688ea035d3450d2b55248df6eb2e2899ee12f093c4fb41496a0b13435d6296899eef33ed8e1d6f742cff3ed5ebd21a7fa268c97a4650d63971a59618a8bd2fcb92b4fb758f521689bdcff3ed5ecd (by decide +kernel))
      (chk 9 4 2 2 4 19 0x11f08ebfc8b4bd6778a123fcef3ed67b4a5d2308faeaf13be175751c4550d78a12454f12136355e0a3c482bcd133bcfbb49094bd7b55e4651d4f47c84a3f5b55d133be32c723a7d90944cff918ad574f1334a54743c5a258982b099abd8cbdca8886ace9755c8989b82a1ac722686bdd2a1f6f1545aa27cb12c67fa2677aaebb3dd7a5356355cf52e59320258dfe91aaebb5688f8bb7fa2679b1d57548639ef0d4643b4bd7b9771366cb476a46978cb8088f30d431eecb2d2b8a023c686a3c75237f9f68a87faec7fa2b5358c97c8c80d0dde4554730477a8f2d212aba5a7fa5c2cde24bbdc8ca2b677994714f48dee77a8f7589d2c8492d426328094723e4b8f32e68ead8a842de31948c96c7dea3ec7dcb50b8283ed4315153053ddda12ea5a5a76bdc84bbe265c4f12968cd3caba0278bbc4b6031f203478e8768bef786876c25153c50d21b1d44e5ed322a8c87dc554a3cc7f9f680a0a16279c14d58fa565a33af114f78a0268a963a42cc33fe1a5a43ccff4ccb48abec68c655a4345a616475fea5bc50921a859ee84c64799fe8491f96c143dd4b5863282a12fb5e91d43486da54b23a86cb4fb2c3191f71566abc2af2334d2d849e27aa527da3e1a31d3362a4760234d2d898af34cf148e1a29691da52d2467fb448ea2b5d23e8abed5a1ab2d4750d0d18ea9498a52cd2ae7b8b198ac2ad8c91948c89cb50d28ebbaae97af60aeb (by decide +kernel))
     )
     (br 123
      (chk 9 4 3 2 4 19 0x18b4daa75d55cfb10b86a4a217257da121532522f0d698ad89d44545eaac9d60bf2bd425e91a31d5a52c760219a8b97b6923612426a62c4b33ae5232cbf45ceb7f97789d2c5c6c6bd971406ba3bcbd4b99a2ccbd1e6978d3a7c04ffa58973346b8f57f9598595766d461a19aa5c748e99b0b19b0d13d576128699b6921af192885334acaf65fc2d4b9490134cab16285961bdd454b89cdc54d3b33878b1e63ecb674ed530bd2a4c1b3bcea225c9fa5a863ac5e90b78ac263a6c85b4e5e1ab0945d0b2522ba6c4da12c70eb84afc1e51731ca552e12abab840a9663937093c484c04b09631729713296809e2a959c8cb88d125c689ff47263532e2cdae9534c4f13fcab2e278abcc11024756622e58d758d4a88ba9ab12951af52525f95268a62ed2263d61231dda3b6622cda23bdf6ad356ab98f1674d4955750eee4f8f1978f1a995394b34425f6304d13c5e6334f1598fba9af697191e66993e344fb4d8d348d1352d5640480914d12334d4dd5245c84b4c8350c8ea1268c8c4fa1aeb5f848a84a965889922952a51d1e2a8b350d1ea8eab5664643562659c5c78c743d5328ba12ff579194248c92e91bcc3ccb6a6bac0ea9748cb654c4c47519799f7371e2a9a1a35e6eb35e91310d5992ef5226eb2bc7aa12a1bfc598c6899e31d226a18d759af459ccea1aae8ec8d632d (by decide +kernel))
      (br 150
       (br 102
        (chk 7 4 2 2 4 12 0x28e86c5cff464639d68ca2623eff86d8444d0d63aaea594b3ad0d7891348d446b88bae55b75aae0976aa8779a59634ec7d906a5bfd8e596262b585848b315aaba5cfb52de7111f679a264dd1f1865dbfcd7b194335ca3bce96446aeaf (by decide +kernel))
        (chk 9 5 3 3 5 19 0x4243d6c6fb45d132feff2c67fa966baae69b0ccb0ff778f5414a398eff3bc7fa26d720a7aa26b0b452a34daabb15654469b5542869a282afc4d96b58c7ab4cbb52d421ab1979a266b9a2b31fea89e2544799ae5652a849eb05434d511778b265d8d545e96ff5087dc15152651168abc3ad3e56d8e655e2808f186901898ff7a88157c808c38f8ebac8ff40d84acbc478c34acbd52a186b19de7fb1d57769aa2267fbd52321ad5226eda88f10c331974619170d0ab7dac2869fed588ae475949778f33acedb088bbacef3ce6e2342557663a842ecc776aac5850982abdfe0ff3ad868ba2a9586b0412e9527c4195f9709561a3cd18b8f58f86a994951ab5122e82909a594375d1ca9a9e619d691c7c5c9d64260a7acddf61347aaed05354465aa3fa3a46a0aeb09b6a9eb4b2463c4bbb1a96c77f888bacd352e26b10c722305354b596b2233745ec6a5b0c6acedf62eced25c88a8e2e5aa8e9db4b07b5da26c77f863bfc8e9f6d55647f9593b48d61c15e6a92124249b3adfe8988d1d432a1ba122a8e98e86869ac743176090db08911d655a33613d5f63cc1e675d76f31d5ac4caf3091e684bee0244d0d406a23ec4edf7153cc3ccebbcc74759fe55d553a8eb3fecf0914f7da123fd096aa3ab94362211a88c250d3cda2ad1495860a55cd786889a6c7dac49f1aa354ff5893e869579bbac4db1cb30994d9ae155624f966bb1aaab8f38c9f682abe1244423cbf2d85e6b982ff296b1d4c8cab2f11e6b32ae3cdd655d5e63cde3a18e75b0d093b4fb35c639af231fe7595f1f1867d8fb47952b5c5c425177598eef2cc4469675c4d72bd (by decide +kernel))
       )
       (br 105
        (chk 8 5 2 2 5 16 0x414a3947b4a3e34f17b1c555121298d2c25e128bcbc2bab952d3b8a893848bbd2e5f371668b91a8287aacd5a355238e89dd342969e9dd74bfad697a9f638ac2c56d3d26ca52eced8ea4a06d8ed8c85494a7d76ae424bb1895ce6ebbae49b8a8abaa65c91f093c4a6cc696ef2a28aa971318ea392fb488c9eb47848f542c25d8e63ddf93ab8f1262ac9478aa12c31799b98e82a2b4f21297abe96f316245e0a7a86acbc82c5cef8489da32a53542fcba4fa344a96245c315cab34d25e8b9de26c8f4fcf62a26cc13d4bf8e89f354595235ca6e4bd631556bac45c8f455d70d (by decide +kernel))
        (br 99
         (chk 7 3 2 1 4 14 0x2871751c8ea224a686ff147babcc419fe334ff88a47510574c33b912ff79a868ba5eaf2328b9f63fe9e9da6e1772357537a89011767da46ffb1c24a692f799694bd3747d17ae9828994f30d3115e97a9ef3a5c54889098ca0a48e5e2a245a024bc266f571098c937b1a46788cd4c4c1246f144e96ef (by decide +kernel))
         (chk 9 5 2 2 5 18 0x20a91bfd2f3bcfb1fe979f7670977f92397a2e1fe6e2ab1111727e8eaaaa70511abf2ab19ae88ba5e974341732f4dd7a7abecbfa892320b715dc6aa6ebba5c8b9538c97f5dab8ef12f4dd2e4dd5780c8c41afcaec655aeb1de7d8fbb38ef6b83bde282c2eae8988cd5cd5334d71a2344fb172529e52e6bc7c286fb404ce5fa0a41613471e684a3258d09828cd5fcbc2929da3df6848c32c49517278a8e8d82c5c849a222ea396cbad35f653632ad2ba51c77d5e122135719b61b18bf24d5b3775c543bcd78ca3a465133bd1753c475fe7f4786ac5cef1aa971fd9651d233ecef9296751c4f9fea39df890bd9ba8e4fbade62e4d50973ad1e65afc6197ac5c1482aac7999677cde223ecef26f114752345c3ed86799474dd176aaa65455b5cbac51df677aee5e0fb536eeb3a5d472ea60dec8bc8c41582d71f6116ef424eb59cf34b9761d679a5e8ed50c1a39476b8978bca44bcef4bd4c778ef88a9b378a94745c889ea92a4680d45632a223a8cbfdae28eff3eecebb788f317e88a0a791e6c10b8cdcd57991d1aa9e9c468bd477cddd70911775bc6af4b117948a3a6f1945dfe1ff17808ff828fb17aff3354f476226b88eaaea39dcd7798ab35cff3ac3fcab3563a868ff5e9571ff5b42d5a66c64b3a6e3fdd6fb0ff889576a57a4689bad36749479a5f4b55e8e64e17058490b45d4b3aca593ea5254a7c346886d4f54254d661b52a22d172974f2a655a7d1b050a7d0d6b3ae2efb0a5aba9653c759f685a9509aea1a3eceb5699b19089b2dd619b6b7da1664d05abcde2aaf (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000600000000101080000000000000000000000000, 0x280000000fe000000000000000000000000000) :=
  (br 99
   (br 125
    (chk 9 4 3 2 4 19 0x17748426e5a56c442ad238c89b1194851f41ab4a91193d9aa54896a374747c76255e36d27654c941ed6556922a788b34568d2dfd4559555949e6f5145afa8e4453b969164652357d2d9fc543468a53853aa496a84b1488a92ed0e2a4a123536565197ac14236421aa46a76ad1aa3dd5946aac559fea715aaea5ab1948ad10253956d524ab1888aaa728d4b60b1310e4d8ad26c8215b114168a20cf32ed9a21c5391a58a0c569529b89af44c9a22b51e508a8a848f234bd669131e7190994465a68c852319aa14b87aab48d2f48d91ecd5385e99a7b1771b15a8f4d8b13451110653a273f3be2b0910e17d165388b29cf657d0650c7b14e23093ab4d8bd234b8bb492a2a8d925b28ec6720a88a4aa924a88d0c16343889e32da38b13c50946d211ff13778f305d236ac84a5a426435512d88d0c8493691c948291125c4e7e48ca7c555549447c4c58c46762ec88a3763163714e63eb915207bb2cfde67b8ff07b8ca26831ccf72861cc6db8ac69b568829e60f6832b59a58abb3faa894bdd4f2c67211a8ca5aa9ab4b14e63eaf (by decide +kernel))
    (chk 8 3 2 2 3 20 0x7ad753957ca7bcd1f0a92ba66c762644e8605d93641aa2a3bfa3713176a9883b1a3b1f143437f9e72d1113fe9e798afbfc9ca3a9b2ee864463ef11fe252b94544355b0923b136990d44c8ac6c7f92e869e2bb1e2bd236c117684a1ab92273b96bbc8d929969e22ec9b5bc89a86ab25ca1bc5fe46cf1798ef34d1384d54a1a2e23cef2867a9ef2d89a2a1e67ba5b431a64bc4e234b1225688d2b4cd14640a6d1b2f62627256a369ba1884a26a5bdd1f21286c6dde22d1b444f77988da3e89bbd77191fe11bada770d778d320c5d94e77bfd362ae5cc34bcc74ef4563e7bc8c29e1a21aaea5aab1868da6c4daee2612a5eaee3e2372f2467fd3de705 (by decide +kernel))
   )
   (br 139
    (chk 9 4 2 2 4 17 0x32ceb19632cd7b38d7adc34434d7475d71f0d765ab64ba3e75bbc4e6ae35ea22546bbd52db0855b5eb624ca33448d94661b5c8aa9c7f9de859aebfa48b123a6be1e3ef11e29cd2c7b9973d1febf8ff1a31d096ad50861afed747468aa5571321286a728e9da4765a28e963f5094348da1ac116786a26b913bb4cf5de3ae3e4f45ca3aef47d7ed323e3ae8e859494367305272a39ae779e214677dbc88bc58b4a6ce4e49ddc51f1a6bf1217794752d968f8c5c2d1f9cdb6ae27f293c494bbc42de294d9d1f5e6ba1a256c34d55767a1df093d4f73c41de60c24f5759eebfab6b62427acec7b9137ad1c5fe268faaeb8cfcb8d6ec3191d6b39de47cefad846304bf09769956d50f755957758ef8dac42f5aab88a73bd62a3568a33accb0eb32e363fd46b1146c36b830dff1f46673231ae859ee46c859eea3afd1f35c4358655a1635e2b692726b8f27bd2de2658ff30e86ce5478291323a7a8f556c2c85b5e3343 (by decide +kernel))
    (br 119
     (br 95
      (chk 8 3 1 1 4 14 0x161276d320c69a8c46eae3bacebb19a55d217f8ff1832d3c61a48d49565fa484ed84d541467d9771b435fe7ba5e434f791d8c1227e9771b7f9ee8a8ff5ad5759cf79490d2e48cbde477112d94a423ed098c86729e2a4265f471ee7e9577f9434647f9eef11ee7fa86e21d6ff3dd439085ea8ca16887b9fe5d96c71212ac996b90cb6a97a9b58c743fcb94b9ee31e971dcf76689720c4baecfb28d5a1e268c74b92b57b0b (by decide +kernel))
      (chk 9 3 2 2 4 19 0x5da5a919e649ab43cccb46a8c60bac2b48cb5e2a6a8d77ea946ba1a4b8f6858d711a4bcb582a3bfc235da2b65a8ca5e2961659c6b9673dd9435d5a86c2c69d1c38a1652cbd771310a11a9b4b51925ea9aed0b2655a485130bb56c64a5b4d460c156a7b153f54b090a32e269932968d390ab485232a52167fbc5771d1fa42ee29090b3fc859fa8f90b8ea94a37888da3aa5212ed217298c86ba84a31f686bc47da132196b347e9153f54aa714e92a123f529295a23896f24c2aa8ac158425d821a30b4bd02a51f6898b63ee36a723a668c184a8e320b6b3c75293ec8e97646d028c8f2a50a78d91d3c9eea378913494a2a5221260c2edeb89ab191eef1a588f46d292268cb041ef133ceb63de36a5a8e5a3acaca3a9b1e2339e6465f6a71fe8ca16a5099859e642ece7ba8e46bd23229ad54953b226bd232ad7da1a7e8b6a1b8705ea3d0d3555a9721a9ca76f109b2ee2684bec7b9139cd2c53e2a8697ad7859193dd0d0434b8d57da9678c2e5e1298dbc5fe53cd31a6788f1355194891361d472ba4b9e2f74d9fe2f5ae5b21a1aaad8cc2c6a9c63a1fe7ea16670fb539af1b10b455d6539af2f116cb21a4950d4563a7e8a735dfea391ac42529fa5f615c51f1833f4d5da4b18aa12b88a155653674b88f21e8e5c4fd4554e2b44b94ecd908f3434c15c45862a86aab292d255ca1b8c7484c85a64842f61a7fc75153ec32c52aec914b89121ecf0b7890d3ecf34750b21acb1d64750d4599a50a9c53d2e5391f4f5fa4761a25e1767196d79192f48c91b0485a47711157da4721216f1a584daa6fd053b1c547fa3a5ebc4949f684c865ab9 (by decide +kernel))
     )
     (br 137
      (chk 9 4 3 2 4 18 0x1ef5f4bd552ee7b9d616c8712aab6bcb49c9065d967758bb85c145888d97882d9c771771f2c4a79626aac32f0cda3c4428551768cd88ab5f66b8772cf5512f3935e160975def6c7cb49ca8f057f9392722c63ad32beb3a3ac7cb4888c38d9624091f192b5eea92165dca72bf1f59cf77d85dbfcf7554d796860bdd1f6988ebdd111f70b19aff5545d8f78eaaa3b4cd6bcb5532110b1db2f5d9153f5624a4208cb2ed226bbb5454951d8c858aec5db1eff42e0a20c8f9ee20daf7f1eb1d96b44888ad2ad4725ebb8ee55aec57b344b5aa82ac5522ac8dac5a20d15fd5afb4144350eb8a3b6921a55a423f50d47521b3d5616223052ab2147490a3b2d7f885a5f672c286a4347344414cd42d5268dc468c75d643547119a3ae24363ab12bac17b85d956a93450d1ef196bcfc7f9766b8ffaa8f73fc758e89b1874ba0c8f9d646953711674fe5abb2134712f4a5da9296790d55f620c97a8ebb28a94a5c2a55a15b2923d2e46d1a8ebdc46d297da12ed8c885a95090b17d8f2d125ea3c647d93644a168f9fe51cff6893f8ca0e0abd (by decide +kernel))
      (br 143
       (chk 8 3 2 2 4 15 0x4648c9195e9a31d23ac31da3ad77189c3962bba5c7995aa7549533b5a256d4f54d451963568b871db778c8f32ed213452f0975d9e6f12bab897679c6622fb1625c91d4e57a6693948deb0d1da68a365ebf48d953ab9ae8e9632228ddef0e03dc44c7877d9531728d474f1918bb4748ebc4fb508a99e7571535497ad70bb29936d59d70d4765aff12da29e21eabb3cdf652461bcd1128a7aaedfe4fd670ee798875dbfc1faa53b68a2c4bb7fabc7f89eaf276a4749b8a22b9548958688d2e44da36c329f2f14a286d1a2945acaed7b05 (by decide +kernel))
       (br 161
        (chk 8 3 2 2 4 16 0x1191ea8c95607e82a32265969715a5daaabf35e5f0b28a2a54b20d217887762d7e464f114b20de21cd2e9b116cb19a569aaa2afe227e82fe3296d9c78a2e1af72bea3c6c318a29ab6756a722c5162eed51ea92a430b414c395b1197896abea79724b4d18aa0a8cd9cf5a3bec414ee3c51b1ead10f227a328daf5f78f20a3c45c505c3ad28ca5c3baac8eafe8ca0a58ed22e6aabf8588aa168292dc4b1f7728a7a85a69b7741dfc4457663c8ca0ebe466d37129f557d9ae12f0b12f24b6957ecefb35de616b3ee22869198595c6be2def3f14d85955868aa9ae8b1e2cd5e9051567dd545597eaa8f16b9f68b63e3663c8b35c7d97f1b19b0d2c2a9968b8a96aabc52d8e91d46d555a48dc152d25a8dbee7eff (by decide +kernel))
        (br 94
         (chk 8 3 2 2 4 17 0x4a51b1ee3ad7e2eceb94a372d05faab0b56ca72ee3a969d68dbc485977050bb7f8ee42cbb6ba36539d659caba36d75f8ad35e5f2309fd9ca73de463cd09212bb29cf70eba3d56364bc58aed4f4a483828774fc8b1c43c92ebb3ce225dc53d2344529b3aef3f2fe79cbcf785bec3cd477d9a2a790b296aada485c14fb5fc9448490d55fe868435ae7b8d78ebfe462ee53a46ff7d8fb8888dc84474bb90a371123691c3486cbde2157539f6f32367faee0b3d25e42d1a4ba128288da8eb89aa2ecad58c24a3cec1c67ea39e7457d90551c669559fa5efb5387523b0b46cfb10ead5f845b0c971e6832168490653a35af19 (by decide +kernel))
         (br 125
          (chk 8 4 3 2 4 15 0x14728ea2c14f727266a8e9d9ef1914582a32465ef2329e9d9d62fd9b1524a8c9624651b2334758ca3c552253ceb5d90546de73f14948e0aff172828cd8c9878aa4b0b23251cf32ed154665a9285cd1cf3668bb9ec448aa368c9154651bb89671dc6ac65154f6221772da8942ad1ea42c4bbfc872a49b3ad2a1daa142843d9c97156508a142a448c9da7a9555250b475f8834e442dea7ea547eaba9ea1562465055151528afd3d4915792f20a8a8eab1528ed3fd4742d2f4b484bf4a3a9e7eac55ad117e64d7f29eee4e5ee59c96884d96cebb10e56afcf717ea79f8f31e2bba3676aec66afc84ab65e2b5391ea8aa5c85a12539eb551027ac957321 (by decide +kernel))
          (chk 9 4 2 1 4 17 0x424eb1096b9e73f04dd3c336d2b8bc46b8d766a9e56cb61a15a5499a2b4a9345da5b4cd94c3632474fd8d8d517ecd0d766abc8694a2941bb2c429a69b6199a15719578715faa4d12325f8d72554f3b8832567ead88bdc465e6186f14b4d33f5ee15b193f5154448ca37052fda22bed71522c5e235e5acb34e1b2f25e1d71d3d52d2b6128a9fa3acf7548c1aeb6786c8c8c88ec347aa1b19658ad1fa56aa4d11198e95aa5d3d7e5551d414829ef1928a555695c8d12a6322a447ae69ebf9f8d1a32a4a4aa95648290d4b96791b2c46552bb886bf4d55d8a956afe5e3344954aa923ad12b47aa4a868c32968ca3e9e4951952e5ebf0ad4bda286a9f236bc2c3b692536167ea3a4a4518ad538ee5fc8c91986445234dcb461d7c948bf14cbda7e4aa8e462ecc317661dfe5ad71af5b123a7c161a29e7ebc50514e3c5ae3c63ad1434a8a0a7b97f475af239ebfcbf9ae5388d688a708d509aa5cafcf1142a59e2a914a56b44aa9233c5af1b9e8a53ccf71ef3d23b4f1daff1ead184a2a2b46abc6223c4d525e75b36161a6f30d3799ef0b3b47bc464b21 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000400000000101080000000000000000000000000, 0x2280000000fe000000000000000000000000000) :=
  (br 137
   (br 105
    (br 151
     (chk 7 3 1 1 5 12 0x13f236b33bc8dade9bbf442e6e2a4ef1f6b3aaab47e9f66088926eee4b9debb2b64b9d71d1095753f598d57793f3bdd66ae9f470977d94e3568e4fc7d94eaf12d7d94f49b08a7608a9a8ce44b8d54367253a3b171724893292a12c7 (by decide +kernel))
     (br 155
      (chk 7 5 3 3 4 14 0xf729efb515211ee4a4f5485f7611f71122245d154261676863a3df63ee777f0a5a4317444f7b591f4452d53d1e3f4a94353f276f751c0448dfa424fd11eb31daa97da43552caa78ed7ea122a4b32d72928d117bd1c7e8c353d7b3b463bf5117bc742b49176c6c6091e45c51e2e948eab91eac1b5a36eb (by decide +kernel))
      (chk 9 4 2 2 4 20 0xfb1775f3f45da243b90e6a96b4352d94d3d1b053d2d7f2eecf3b10d122ed56c8c1eb4b50abaa28972a642354ed98ad252cc72c6323b646232afa5b4fbf8619ab2343602f722259c975d9220bb43ddd67af8a731e7621c56a1b112ff237792d1f6ad759191f71148dee3ad212ec869fa8715290a5c4cbde162ec8f5fc4290b5da1c439f64552185a5c7d9daf70fb56b1cea21a2ed0e2e50d4b9ee7b07b76a4a9da16a320a8895a45511989553b4c32ee322ee4a8f419314b5230f70580cfcae9f68a95242e4631efe414eb27f0b808fb5d9233bcc718ef51d70b29e61a17214bc7c435197ba428f896c7d4b29692bdd4f9492530da14b4ad918b142cfd294fb82ce446cef569ee92846df6b31ee439226095e5d9ecc322a7baa292a42a97694f4e490a4a2b632f718e90bd6522b5fa2c4fd3b60a1b50575d1c7e932264b30ad4c9629b10ac110aa913930a962ccad428ed54a44608a32a586929624ca8456982639328f13261a95ee4c43b4c3b498b8c8b331e96f724aeba38a909b7795aab2e476c34c74b8989223ae1aef3d54f1d1ea2c60a18e8dac48db04b9272569dafb425de14b779dafb42484c8d1d40642356162124ab042b4c18e9aa3d652c7186a509b255fa52a52b17b8fb30c518af3dd8e3b5de832f23d58e914050248d1d21ced4245ca12eb23f0b15f8ea5af786890a030b474ed085dfe7e46e8f052025091e56962f754a342b49cc16167796b5fcf77d8c295a94ce50131c5692a3acef6aa5263a8e964658b5cd050977bbec51d2ca5a127da0aeba38ab1db092728ecb4fd166518c155a947e9f6b5abc3ecce2ccabb5ae6762762ad0d8595e8f9d653a8e7f17 (by decide +kernel))
     )
    )
    (br 130
     (br 70
      (chk 8 3 2 2 5 13 0x1293fca3c6c8d94e58a8f3f14a25a974fd83750a579962a3d242fa0c7fa1651d014b972425695784092ac58ac6d0ab28cc34aabe7e4fd47272a3a55d7172b622eb9305d61d6758dc3452e5a8d88328d01ac89f8a745dd76746d72156a254459d8268aa2f320e12bd1474e6364e50152d5e14b513449b92e9fc05fe4bd510c332d5e3f946a117275798a5bf6164bd1725e8bd1cf375aa47a92651a324fd294dca7a47892364995f2f7986f2048dbfc7f887548bef34893951c7ea363d546ff1525cbccea27efb186f3272868ca8f2acad956a34186d1fe9120d36c7 (by decide +kernel))
      (chk 9 4 2 2 5 17 0x1472ea57b5c5d84da850a4a86b9555f1b03ad1443956519255268633a452a28f4558bf43cd762aca1122ed6b8d758cb4a514b14309769fa2549b0fe4bde66adf6a112226d0ad10ab6b976fd8d92910b40bf446dda585511c5fa955789bc6cb91ae8094f3d5422ed629596840bb4d1294b13cc9bc2d46b306094e58bac589724fdfe4dcb52a2e5db0d066929aea5881297455657651c3b9fc3fd0ebb1e66190a5db5e362a68ddbc85897799af3f53c4b95e49cdc2254f3daee58d1c47972ac889a39199ba0e123ccd11ecd720479a7f2f2964bd764de36b30af80ae47d9aeb19696710f3f28eb142c85cdc8089b84a4b2f758a7b0c25d3761bfca394e9bbac4b9099bc2d462c49fc8c974bc929259f92e97bac5ccb4929867fc6e72bd27254e2a5645d9fea3dc5391719fac5fa10ea3aecacbcc8da32a49595d4af525893ddc4b9d45da29d1b8691b2a2588f375a026f25c58bf57a151524f3c4ab2565a23cc758893958a5425d674d972bd96aa44195685a5e25b4b50d3f4bd5e524b15193f4268e8082195e51cfc8ca16a5baca589158cb4759432f9cc5c3791b438a13f4ea0db2d3f56228f51406a607561962fd429012ec5d91eb146d7a5fc673d4bfa3641af48d8fd429d425ca37e89596ac44e63629d47537f92d27ea7a6ebd1d5e61872d21461af65ec7 (by decide +kernel))
     )
     (br 155
      (br 141
       (chk 6 3 2 1 3 12 0xa32841dcb331e8e0a943accb9166af31d5afb161768a16ba3a2c46abb48d4755af723aeb161344d5618d53f8f7424769eeb2a5a6aa3a4950bcc51cad7b8d52bed198e8d515e697a2319 (by decide +kernel))
       (chk 9 4 3 2 6 19 0xbd51c8ec2c47452d9d2e429620d5489aeaf54552cb1829d8537da4c5fdf68590b5ff1ebda0c47596204b6ab11d16d476592db5a875311d434ed215962acfbb5879af621b2f2642e86b327665a3a30ef615286a12cb344c615aa159a8c659825e8a92f4c61fd47404294b6ab1571959a3c25c80a3d0623d662032d42496a128f11f7f15898ade3f50d1917f55c747a8ab3eea296ca455a87237b890b55654752d142f73ede6c7166b38d17bad22b51d2f484a8e327d9213ed094652e465214552d2ac45d2d425f679a5caaa0251996a3abc5195e85a02d7232ac8cdb4a5a80bded62f459aac7fa8c07541926fb3cca35e956971ee3dd564765acd1a24765b190d56591951abe223cd1528c8a9ae859feaf2ee59dfe6b9e72d0d7908bd3465ac110b5990b3cecec5adeb5bde86424f7146659ae8ead698aac558ed474ff35d2e3fd472d1f6609ee5e65b437e8a895efb53c809e72d11e3cd42f7342909ef4315f1512efd25a345ef192ad8f4b0fb42c96a2aaf31cf7242b2a2a186fb2acff3c9824b51557965639ef4b10e8610985aad150bd41986fb296d7186c70a955bdd1e2330b2ac4b51d405ee8f5992334450a47094551910154521a5a16ff08342461c7616f70c150e96bdb5ca5a162adfa848ad7ab354652c61e96858fb4252d61a5c50d4b7db06c70a14271285a8de73f112869f6554d794a16225233dd15252fb2468ed14559f73fa187ab450928de62aa555473dd5a6b9e7211f70128e80c56c23d4d7345171a31d3ce5a2bccb2128bbed23978b11a2d747468bcc7baa632eb (by decide +kernel))
      )
      (br 140
       (br 94
        (chk 8 4 2 2 5 14 0x1e74b4fc2bdfe2ecf37d94b4fd2e811177fb549f92e595f6c714b31ca956843a6ca342c930f33ee8a6ba04a2ca47da2e8f4bbdc2ed5e08ebb4e5067b8972a48222479668b145cc13463a3ccf7474c6a4279becd1a2cb46ba8e4c4c1478fb6a8f348cd54c48fa28f31de79a0c9763c245694e528cd2ecda2b4bb5792d1eea3a5a6f54c6cb59b1584d59c8ad5483ab05713463a1d561668ff3ccc1989313347995ec31f666a9c51b46360ea9752c57b551b336128d (by decide +kernel))
        (br 70
         (chk 7 3 2 2 4 15 0x1d4831568eb448e9a2b1109475dead0ff68a426192ac11aa8a9426099a52cc13350656abc8e9061eb1d588f5569823d4ed2726695a9557c5c9894218430a721e94b3cd4636a84a5ac4977a8578daa11234a5428366853bd50946d22122ad354799ab098a8f51397a99af78eb1c668cd2955e6895a5d51d1868ea166aabcad1234759a56b1ee2076bcca535eda48b0cc74088f45562a9 (by decide +kernel))
         (chk 9 3 2 1 5 19 0x6aa4235562b3424c1454ef3449fa3646dfe7b875095909eef52523ccba23cea28a450950bb43d47f9eed176982889635d11523d6677a94528a57794e688f776c74978a56b9150a17dc6c52c268e1dc2e9aa388a59891d2ee22b33c853a54a5518390fb3de366aacd5e28ca51ee518f78d8ea236c9a96f7558a51d4ab47acd22cd0ee3468e59d290caf70f73c9771b598b3aecf758894acd5e5c475354b12368eb448da2aed313095087751c49b44448f23dd09599a29123684b3468a164aa8c68a3ac1558bb0917ba2ab32bc51e2a7fb44669712c56668c247787da7ef73d50959bb45894657a9d0633459ae2ab46c84b54509f6559473bd76ed90ab448c8f21729569294859a14ad18e8817a89883920642951fe84acaef21233926ad76a5ca38951225b52d561971d50d261626123ac13351e1628f32c55cfdd651d1d15b392f2909ea85a134b15694bac6095a589a259cfd4642459c746aa5249ab42c51d7b9af47156589aa40ce55e1f6c328c8e92a9caac812728ea3c85ca458a3b474bc5c96866a4aa535466cb4de1e68eb55423ac8d8916189557b3515176d5558cd3449f91d23dee51848a3aa123a09618cd474513555e1d4d547577710ab244ea8176890bfc52a0466c4444586254a555902af0eab14b8d51949ca423b51db8a851125d5aa91824e48d9f6952a4848ef55ab4515795091790a132d6a91b2b410ead335f6d5206220913b8634189136ab48b8d57fa728a9ef2d58856bfcef33456bde3ac7 (by decide +kernel))
        )
       )
       (br 145
        (chk 9 4 2 2 5 20 0x4bc3ce5f672f63ecf53fd1d618d679860d854f10d0b50d362130b5189b1f71542d095d8ef2130b3ed215587dc85394b479a5ea1a1c54afa5e9212a616778ef8690b2ec5b3bd56121b0bede697216798ff43966a3b3897a86fb4ecab538ff1094edda80aec485fe80a12ab6b861962fb0ff9da8e2f3f2b677868ce4f31e6ef27317476762774f56c51a0d7645cef03cd1a53d9f26fb1e63fca751cecb087f1f810f65b3aa6fba1aee7e28c799660fd095dcfd530fd7f9673bbd8bb3fc9fa76a79dea34d850bce5ec71fe798f33bd4215aff4062e2ac35906ff405ae1fe80a86d73cd7633543176262b2af2fda1917244c31069b51bfc7f95701638ab3fc7fb5c5586b29c83485fe4fdaea32de3b5554267ef324200ea37ea16ef1437fa03174b88b9ae90bfcbb22e9765d2c53a5aa8a860abb3abe86d0c86a4aa37790d42492a12ab202fb9f8cb2ed453544b9965da4ab99794b354b14e62eeb13b57ceb5ff2610a449233933466dec35d0d663eca12cd0e475e63ac532525e9aa529628d1da568f3599dea12969db1cab4d9ab63c68a2e4963a79a023b44b22f7f28b1d404f342dbc31d86558a19296f54ceb50d3bb3a7e0a558cee2f395186f13b51a34b30c75993b51936a12fe1ad464daad521e74b0b6a5a6c9fc2c4da16273455a48d3d4cd5294254a044a93645d82ab0c13890e9094a669eb2907d957397ea52849ae8eac52ef7 (by decide +kernel))
        (br 150
         (chk 9 4 3 2 5 20 0x19ab39519cab501059bd672335e62cdda808c74063aa11014e4ee8e8ad10e90ca4f3a19793d6969723a40459c769e406761fb01a5886ca672ab0972bb294e55a30cbd8eac48889dbcc79a3a80d7cfb5090d23d2e40480a8497a586a99a76c753955aa49c8a1aef4b63a362965db0d1d265010bb30e9f0d1766698363c84ed21a7695a176a5c86ee40686a9508f72968d8cd3f5327db1c9dc3480a3a5daa5563b46b0c75ddecab3ec468ea7aaee1471190d2c7dd0d2eff2768d91e2a427cec909671b559794b8cd25e861daa9242a1a5c3f4cd4ed5286aadfed70d1af9fe7d8a9c75935fc474f363888c75397bd6cfba78bb3ec973dc76acc2ed2e41a8c638d78daae864755f46dd610963a376f3dc31ede7baacfb9d8d4aaacd3554f16776b0456a127eb4456bdc5d9e711a5bbc768fd3fca16b9010ee77a5cfb75ace3f52918553dfead9a37b4758f1f0c38a16bdbd7677a362edf60cd3cc445c99ad290e973d5d72f0f3b0982558aed85ee434bd6b879d84c10cdb0bdc1fd52d7228f33fced21a7f9da848ed60a02a14390d2c5011e6fb202ab1568abb56631cf72ec80ab6bd0b3b0ab6cd1aa59aae2217684972bd1f6ff3cca29feed4b8ab0ed7d8ef55aec50de688aab4b23aa28fb2acedb0aa40c379a3aa12ad8e2e5aecd03fc813aa6cd7254b95e91d515da18ead2f4a91da9566a5e421e6ad9ee4e4f33dc97a5edf611fe8eac4849dac17a89b485153f51123a88ab47ea3a7aa350d2a686af5a33f09dc75eea58af6b88ed2dd635d1d2ce7e5b559524ef19a57b5c7b8d13bc7faa546579263dcd759ab542334bdb1df61eb4f4bd3f484485fe779d71d4b8cb52cef0ad2da5c7b93f3ae1a16d797eaac509deb3172b0bee7317 (by decide +kernel))
         (br 117
          (chk 6 3 2 2 2 12 0x354cd5f56912ebb40466d1c5e9471ed659f9df5515a5557ab122a5c976909ea68890a0d7b291475557a9293f4245e9e484a35aa80a732f151a3a42356729fa5f17 (by decide +kernel))
          (chk 9 5 3 3 5 18 0xa8a243fd8e53aab530ffbbaaa5dd0c769113cd4ea2cbc3f6d22a623a6c7ed847eab6ca554fd4951144d1c3b4fda399353b2c5388db1ca79088d9fac7236a7778928cb5d9254a58e53c6c8dbf68e242599e62e614ad4455f203174251b57d2c556ee46cff638a7a58406a2c78bdec948ed0adb2996a12368e253475168651cc7a5a9e31ef657c5457856a4ab4d1d2f8d8cd2b4cb45d4f45492c6e9652d1ba8ce461861976bd334a8ad2be96325122568fefd8d8cd1fcb2aa2c71865e956bb1762658eb3bcd0b1696aab32f848acc24ed5085499b4729c84a367fb1d1a1093f58f1b59c889db25084ae6cf2f45d5e3f4c72eca1808ad0cd4ca869b29cbfae279a9445d7a65296548af26de68d17621d0ba1876ab4bb52d5253a2ea14045dca950d8e858c77aa4a2a5435e9114054f55908b351cbb11b262c748567b28c7bda9ef315f0b8a85a58e55c5d152ed1b3d4a8c9492a2e29cab1526394e8babd1b468a745d4b219ccfc9fa861fac72f56707ea1a364fa59312851b668a1235522ccc7589294857b61c45eba66ad2bdcfc9fd4d430a9a9c6efe4951730e92a535d24a8888d66c6c8ba22284a52c4fd2352223cc3234a541917445292233156d2e8e14a6a95a5e8ab46c5e024fc2b4cd3558e53d6955ac3170469664aab5ea92afb2946e72f70d1619565ecf23b5172ad5e51553a597663899555872bc7f8795caf4ed30e68a868baaaf52a63d4ed26c5e996b93c9533fd173b55f4b15330cf5296799fb1e426c5010bd5dcc47a97b211de98a8f4b84921216485423bca946cfc84b1ca3ca62a4e51717a52e8e9cca43f5625ea3cb4aadee97 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 145
    (br 123
     (chk 9 3 2 1 4 21 0xb3344c999a515a233567093fcef1522b44f97abf35c5eb3456b1c4397a66ace1214c952ae4893ebf066c26ae97acc85a12d7618bd11a64c975ec24ed68817eb1d0aa309216d17e85f9fb1d345218dcdc8d9fe7a8b335d7f23b953446563aff17efd618c730ab79ff1b768d115668b5c58932769aa56afc2b57ecd31ca596f4dd5652ccd5face133113fbfa5e27d3114d2f848b1953318da72fb1f6968d58490946c2fdaaad16646df69f98a731715658854a3a9cb0cc7425da8588d0b3849febcc754a3fd2a2fd17059a6f5b3ac9bb78b3a5c2459c2cd15684f9e25fe72f57d8ef3ec6163a9c95a2cd4b5b2969c884afefe77d9c7893e56a54a9a7ea294278cdc5353fb8a5361668d73342fe6f0927279d14269372fd86bcc757b190493fcb7a6e9f182917e8fd0eb337126aab62e789ea2625e99aff8c8bfa36c38ecf4a8942788f19c91d425ae344a93ee6e2fb572b6a48a53f6a31b205371dad14647e9428cca4b1bc5661f7174751914259c258e46452a131d0a5bebf5622131d3f47ea54ed6097a46ceb1aa91216849831d236d71fa9e9316a9ae5edf42f6131919a769aa8b9f6a15fc943d4bd8591b2525e99b0b28dae0f5619d69b13648587496ae9fc2c8cbee722f5e61d685becf317f7d9fe3edda9b1daa35684d946ad11a4bce4779f642cfb56c6dfa2b4508bd335ae464a14fe7256c2d66277391eaad139619eafd3fe2f4313d566a6a4a96564fd4fe4a56826daa60a7c5e8d726d2ea32844da947d9364dcbf4fab4c7092b38aba597ab3848fd4c459acf0917aff1665093e6aa962f01 (by decide +kernel))
     (br 99
      (chk 9 4 2 2 6 18 0x4fc9f93f4de364fd37536875926ea19769ca3f4523e7d90a405aa569da304a912d7dc14ad356365250553d3f11b5197a58956ef1528cc7c6aac63b4bd9c9fa17d5aa71770da2bfc053b0cfdf63ecef3f4545fa898d8892873927e2e29cef8689f1fa5d906992aa309d55a4851b1de56e2c779f74f273458cb3480a4a8f84895b1b4bdde69854ab6bb20a8dce48cb543c47182a322ee36917fa6c779aa1a3793b4fba2b2a464a911978a1a436c290b54a7b0e92a2a799f76527d9b3b1e64a91a7e9f696a5e30cef34cf1869051f6a4ce4a19654be9e66bcc79cee2a2b6422a45dd5d433bcd34be3e1fe66a92fb4352555c4f976aa8ef514ff9faaf4321b2f1fa82ae656cde3646c406c653d3e9c95afb34e2eb91de554f355dfe97821de64897629d5aff8ca3e3be023ec6695a7fc6e2f312d221acd56d398d9228c839aac4fe3646d5690a9c7ea5b1f2ec8d9aa968ab4183f5d94f3be429b7f877cc51950de62ad1b8a8f10cb211e67fa841374f4cab44cbf414e977f9debd80c74559062acad6692e3cc56b344badea7b544bc154e1774f3ed3629c5c8a78dbecf321a6a97b010d52eea280adf259f829d252ce7622d2e20cb366bcd159b88da9e5e56e2f09 (by decide +kernel))
      (br 139
       (chk 8 5 2 2 4 17 0x26efb3fc19a529daab32dfe3f966d71ae668cd7e9a22e3317da129f286829597dce4669de6b9fe3ec4fb350935d66ad18640509658cb2ae3fd3c78d0e964ecb0aaf4315b3d8d854b5d574e4ad5887ed64ff19a4f9016a8d758d2d3177a8c8d88aa12b16b91b28cc121a7a8fbb1a129f14665b5e761296bb2cefa587aa0a84a7eae19b195250549515196fb9c843636ef3d5093ec6a8d523547371df4b1ff5756bac4dcd7588fe50c8b6191b405375185e8a6a1b54a1ac4bfa867aa7cc5c6df64ec9bd645666e9ea8d1f55dd73f0bf4594b47d561863597a6750c319ea66a2c619fe837d9de58c064717f9eb5752dd6272eb404fb65a5ca594b23e435aa4e50d58ced729889f42539415d6d3 (by decide +kernel))
       (br 105
        (chk 7 3 2 1 3 12 0xb92fceb3cc2135b5383d6aeb3859d72f20a264c14f853aaf0d758299dc3d6af250bf4fa66171f1fad18b9434406f256a431dc592575901a58a58a59d62f486f2a7264ed4b886d3c86baca520331b3bbc29eb0a2afd3c566618a31fb454fd1546d7e2c501212ad2024064abcaa484c85d64752f1558dac680c94ed77890c251f3bde737 (by decide +kernel))
        (br 86
         (chk 9 3 2 2 5 16 0x2027e8737fa3ebb3bcf311d9b9ae11b2112241976242972468b1d435fe1371d0bb4ba36ff22a8dbbdfa0eba29065dc75e6d11faa5aae6ba2a7991d0f3013d50d0bd434c17fb45d6435153d50134460bcd4f518ef1feeb17ea30ab7fa1ad13ce36a71761771d908c12e4bb8d93b35c7ecdc475458da773f1ae8ca2b4b779ea46cbd2e4bb79bb4334f553cff9f91f7593f8c879c7c5c9ea25501152b91e6ff5dcfc50dde9fa3e4665eebb3850e2a85a5e6e2ad158d89b3ac5f9d658c651f1d7010eb339e68d9631553bec184c1758bb202608c10e501b893b4c8fd2ed5758bfc2ee9e8ccfc2ae9729dd7370bf7f9d65ee6e54e16a35e91b35c7da0c9b2165fa8cb7bad3e2ce8335c2adfe75a9d490bd1076f42d1575830bacfb304bdaccdda228cf346cfb0e6b1a766b9e64554737598bf1ae9f3ec35e369f9d63ad1b7da6c9ba92b321aad9ae3ae925caee5f09 (by decide +kernel))
         (br 155
          (chk 8 3 2 2 4 15 0x619e479a163fcf366c24d723a8497a345e721213151aaa8885bd5a22945ceaea72f6a35e96f1a280a131d20a7da1a7789568d8c869f65c97f3b8a9091f6aa8d7b0d4c5ed45439095957c5c4f1b9b3a42747574bc849e28ca0af3a2bacbd8a1b0d4f21c8e90e80ace165157f7d8833fc859677dd0ca2dfd2e4051d10dde2e71d19b5515301242ac8a9496aab8a027dd0dd62fc849668730c53bfd1f1a284bac66c9442e9e92bbd463bd091e266badae20a8b1fc5ebade73f0b932d56216ab285662cc779d6775f8471d677aad7b519092a51553925564d11fa0bcd132e3b0b1d68a9db094888730ef1116859a21dc87c380142cfeef4f8ef42d093b5ae1875935d451ae5ebae0a0a745dbc733342f6127591a6bc15e661c4f2c6829454c53e79d84336b275cf4279d6d11094fa8a79cfdf71b (by decide +kernel))
          (br 159
           (chk 9 4 2 2 5 20 0x53da33fcf32c27aa165fe9e1618adfe329ebec8e9ea59ab2758b89e77f689da0f18c9660d5055cac70b3ce9e5fd5c7d856687874243d686b0aaa97943595554bbeefe7f8bb216a8a5c7da174f17f0d4f456571a78f553df67fd0d723f5462a29ebec7aa7ad1d3c8aa9ea5d0de63ec424eeb975d9c53e0a869d61219ebfd0d424eb5c91b426fed70ce25c8b3048dc850d5589f20a8d9458c89f58e7a67159aacbca2d0df63ec3fda2829f7432b25fa127dd9c84b5dd65ed091af1b1ae84bacb351a9c859199c9e6236b1a448cce47fc750d1d6909439ce1d4e3ed0b2728ca1aa747458d4f7d9e655a5c5390e1fae6a31e73b2167dbaece26cab182a314676c35aeef10b4f6c6aca764b853474ff0ef438ee5fd9c5db5e9e2849b2fcd71e6bf9af554352f849551054d97f4f3aeae4543ecebaac24299fe6097f4f5388717e7797a79a64a712e4394e6bc254701173b0a9e5654f3d47a99abb4eece758a33cc7db466ba548ca16ef6894f1fa759e7571565fd015d94675d9c68b5d321e2eb1d6fb53ca353855bed3b768a19d6d1aff0b29cd73ed871f31635c80d0d4e8f8d72a25fcbda747d43b38fd4a53946501778f142501544b1a7675a36a77d8eb26cb2a5e874a446d665eb5de640482a03633d53b426af25 (by decide +kernel))
           (br 151
            (chk 8 3 2 1 4 18 0x12d495050d5b3c24b1827cae39d8c78c7d6f50d361b50d658435fc2cfb1f6969328a9a28488ca2aa52a4528a541576254d15ebc47da1242d0932ceed52c6aa91f3bcd12fd2eb1b392d34525424d52171fab8bb3bd6347557a2896a17670bd80c7ca4c2482a12fb49572eb2b65fc6c2e6129283361276a6ccb30e3623f7b0dc86c2d1b5db5c46cd5509572ceabaee16779f6b31fa3cdf66589cbec84a3af3cb8736b919aba9c55d433ac75b2cbf4b8f150cf346d0b13e42d7e59ae5ae116972cd4e2364bc2ca73f5df4b (by decide +kernel))
            (chk 9 5 3 3 5 18 0x424849eabb41515252f30a5658e6294b132ec6798c12f482a1ab11e6a97587d996549729b2fc33aacee0be43b44993b4488d175a42c30eeab1318e9e6345d62eced46c76d0d0ea7a6c3f636758eb1de1a15643aee4230c9b5e9192ed010fd68a9e651d70d54afeae182a8d5d6318668bc44152a5ecb465c242f63a5f9da32e323b4d1a1c6dae202968c653e975714d433cca7a1679853d436b97757a5a6ceb2b62e5d65483aa028b2eceba590d2874b6bafcfb4b8a9424b385dc359641a1c9708dc74cd548cd86a12d70ed25c43b2c83ab8b16bd0c6b876b5c975497b18d675e95518ca945afd4650cf31e6970cb7de1cada86489e6262a4bed6fc3c6d4b35d4f1e6a192130563405055450933d9ca1ace908c38ed868496750cd7a59212fd4335e3652c634ba8d4eff0ab28f2ea188aa928b28cf33fd0d068d25161fa8696d4787af9ae1a29da86a711d5e50d454d74054e61c837dd7c58df6688bf30563556423465a162fb3467367495d64650142c8d9e6346a7bfd154070e27a9cc39ae79a3228e169719a6b9d635e3235e1767a5bbc2a44b8d178a0a60c2eae7d9461a2858a942dfa345475729c5e986538bca9cc386957859f6eba295f29a9d8669d679d9cd75dd8c808bb79d5c5db062a29ca4d9c15cab2c5d6345252857614315404bdabe773bcab632f6ad89f17a6ad66035117a7aa2ac19c97b13668bcca79e6689f6bb13e689f66bbac1aa677d8cbab8d13edd677d9e5b1f (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 143
     (br 150
      (chk 9 3 2 2 5 22 0x1391229c976c313e54aba9ca020ab78986aec5dea7f83c6a282aa68326cffbd843aa4c72721b89151d394558ec38d8b131ca92731b17ef569847a9b6345482a2a80b4ca886731ec71b14f3fd367ace48d9ea8aa0290ab572564f52e482a33294bc2a60aff4542a5fe97a2ad52323d5fe97ab48d8ad2c5febd5d8ed1070545c20ec29088348929a39295d9675b57356e725ad159bb0c1429734cbbb18ab5ae7278a4280ae67e3d4b91ea5ca8a950b182af461906658cb4aa4421c8159ea69fa527f8ff46d7abb28a7fc04455867f9eb3910645d1b949377fab55efb1471725ebc6c61765c93295236528d82c4c3b1bd4d34e49cc651b28f1528ebd7d96346c30e36a2af44b95a5d9330d7f8bd264fb80bac9c95361828ec6f5405d6d70ed3ad8246d8e3ec25d0d78a02eb35d7a1fefb3457658cb1901a29fefb0fdb1bb572ef076d84c1264f18d87fc35011aa7f8ea99759a21feed3acd177d0c90ad680a7e82aa23b4d51423551b4fa7ec357882a84a8b557618705235a209b82a5482a358212e991d4c15682a4aac32648d82fd8e0a3ae6f452a3595ebcc4c879d0d4f5691730c3b9def318665d0dfe7a8ef7eaa71d129204993ad0d7f9ea798f3464f57d96145c3fea69c90679bed0d788a9a8f1b45c56a2e79bee424351b22ea9906fb1218ba1ac33cea2cd (by decide +kernel))
      (br 130
       (chk 8 3 1 1 5 14 0xab6bab2c3d8c6b9865657630da7570b148becff21a5e9e6176c32355128e619da5454ea90b646b44789764f4fd544ed54a4451b4ec77f8ba9a2a8a169f3cc79a16bb21ad73c6b31b2163fcb90caa92167f95954a54585f67fa95fa2f295a68ff21454c6dda107630fb5d9e6545531b1a2f12365f9067d9e678c2d7b45042a7caf2a6c6a384fb0cd38d88d8bbc3a329bb0c54a365d9e2b9859452b29bc6de6345ea3c5af3f2c69f8c74fcd3525722a45ca14af254a54068a53ca9dcd5fac8ed1b48d1761cca36baae4b8d353a7de715 (by decide +kernel))
       (br 105
        (chk 9 4 2 2 4 16 0x454488c747a5e4bd01455734f0ad8a9fa285db451da7e9294452f4d8fd3557211f153f52552cc490bd480a1a7d95d45d2f3eefa4bd47af925404fb9b8ad4044def292c34a2a7e9c93997c66b651c6a8758e94a94d14aea2e51eb67dcfcad9177da2a80ce6e6eb131a3a9e3c57b56e321429f2e47dbbc355f64cab6027a9471864cc752588bcc50a7e5f895295722fca11fa8bdcd3229efd097a5d177ea7ca9485f61dc9fc5cfb15b218c90d3c4fb1f63aeb661b073f15e86a2efd9bc2c515318aa5e94a024dca90a953de29949492c8617532223eef29ba9a22efb3cec68684fa955321680b54bb177253d6423d4ae9f64462a42deaad189aec750da289b9eb213c6a20d54a5f6c71f6a7147179f91722e6397f23f0efb3bc7790b45df73f7e8fb23a799157da9cf10fb339471723a8bb1c4362e8ea17199c8b19aafb434f376cec799392ed2922315284a8aa6accf48d7d8a9a8e46bed868598f42dfa223153f44c5f661ac5322ed0b4364a0a2aa5212bc9561a62fb435db1b (by decide +kernel))
        (br 159
         (chk 8 4 2 2 7 18 0x3b4455761e51b0a6972ec8dabd3e2431945d1246d2911f179cb0cada2e5d93b2ecce45d1557847c5cd561b0ea9a0c8a9e227cad404ab3c9114055322ac3186ab6390157a37371760af8bacefb418bb2bd19618c38d85da368b9a2f11f6c3c3946474bfa3a8d46cf19bc2c2fd8633539868495171ec8fb9a32c3c350b24a4450b266ae53d0de21778ca2ec37d8a542cfb80861bed0b4748ec048e922f19bbac405e23c5197ab5c5cd0b41841bac971d685aae863b50b8c885aa68369df625cd3a1aab1822ae1aa39b91d42cb9c64fb9cbbc44501b38871872ba5c4babe2a8d89f2e67d89f668cd4754a4baec668a592ae425ecea389b25d3268af5e23c4c135cc328d1b3ae6ef3 (by decide +kernel))
         (br 99
          (chk 7 4 2 2 4 13 0xaca36ba66a731709fc4986a9901508f20fd1b210bbafafa23465285292a77d1438761c6c41a0254e2a22a9b8ddec14ea3344c3186bb176a38bd27c76a4586fb436361da68bfeaf1913e588f6469115d93b4d888d1d012a37d41aa63f515053a29e4afbdbc44544796b55d8cc31131b7d94737 (by decide +kernel))
          (br 141
           (chk 8 4 2 1 4 15 0x5716c3b55266a1b5f085bceae9d8a9bfc7edad25436bef116357d194beee7984fd8d5f0cd8a9fa8d0c3a2c668e2c6439777751ea6fb1527692521cd75ac5b789537d8cd0f1466eec3bfd254543cdf7111f6fd53dcc2eda292885d4c76a4261a17572f7478c87727cc354df61de90bed0d0c33bce6a1c4468bfd4eab1e29e9f65688cbed0b1218cb0d9a1de485529490aff76a4a28b478a868bc4ed86a841de76aae867d9e63ccfb61855c2cfb758f313e56c2cfd51878c2c5653e56bed5f372324f8a2d1c7d94eb187535d86ff13eeb398a917a92bc49f57e86186ff42d463ae6ebf (by decide +kernel))
           (chk 9 4 2 2 5 17 0x4f4b9abe7fa03395144048bbfd25419013fee6af997474bc2bcd1a295d20339b9911afd6c589614bd2175875d5d2f12aa3578c194fb1d5d2f083b1aa62ec8325dfb734c8bb2f4eb22e5f90ea368c2c809013fcd118f3bf0eaf9fe55b18ff5acf25155e17a5897ea3153a2a429922eabb46163ac5d9a2ef15faea4b5365d0c77a1630f0b578ef27c9932eb397e5170ea31a247a2e92ad6a890b405259cdcc68d7c55d0dd73b0ce4f99a4a939929a23348eaa4771aa9f2232512aa75791129d7226ca1a9d3d3444d94e4469e68d144054e85ce57af310e3cd534e47e97b01445e20cd5de175357e4251ca7bce2a5dc8aa1697083b5ae661c5d5f0e6b59e67722b53578ad93b478f66599c4bf0ebeb0c45d4761dcc558cb61ae697abdd6fb1961570bab94617a7d8f380bad110cb7d8fb405d6ababe423cd0b2ba42d1d4057e19a79559827dbac3f6169d868bc5d630df6afa28549637da1aeb22e32d0d759aeababcc18acdc4c5152b6a1d757b909772e6c9ced5f4bcc9d0d7b9c98d4748e99a7d8f3474a53cdd42561a8eb048e9ea8695aafa294d29e6b99b0b54d430ff75a9e8684fbae86a9a4259e174528679879c2e423fd17435d6695a160ce475c56af19 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 151
      (br 105
       (chk 8 3 2 1 4 23 0x98982ed26e52cbb4c4988acab5825796221d76354ad5fa7c98aa2b331e369686d14298bce4a56cef24a9b1de5dc6c5c95afb90c244c51d77845acf3179898bb5fb15136609de6391d5987ec7562f71ea528a6a7ad5789213c4da1e2f5578b17594b54c568b16a9da6d0d52b642af848a3aa71b8a863b063b190b11f653cf636294b12be323ee4a515154655222d1b6391b544a7ac567050ad4f5de1625ca125da6242531568ada2b5446e7b057d8fb23cb3212759f6ad7bc44424ed8e961a2c345dc5cd2dde2b51d758b97d8d52e4a71e25cbbc8eacd1b4367317182549592b3172a48d13e54ab5217d8fd234ad15aa915b21131b1c5d7e4244254aabaecf51eb55176b929a3d4c255532af1727ace56653d454dcb3272f52b48babe1b0b (by decide +kernel))
       (br 130
        (chk 8 4 2 2 5 15 0x9b4b6962329759d475dc2480a734f163b78b79271b31c638a18db042ecb38d98e5ed46129c9e29696320451236b31e263d3c9e98f098abcc7d9e6a49725241cdae8cc25638d91b1e28da12cb3ec6ba0279a6c8a8d78dacd5e4267e50cfd46cbf237095dc2c769e280a6e51d3f888f342e364de9286d14a297251c5f9f73d8d9e685885d0e2a2548d91ea512ab18c8bf9293d1f66191e6d09736a545f96d8da328d549451f69c9e69b9af1b1117dc957a1e239b5c8cce62eeb (by decide +kernel))
        (br 133
         (chk 8 4 2 1 5 17 0x7ac24f710d335ef254544ba9630e2a889e6404f39b88b2e5177782ee2290a5d4b0bb1cd2eef4de861225d92a77b54f565bc448672a18c3424f315a809254f9e6af186bb3de963dcf1212a29432cd9b2115e61c5cb3bce7efb137788a5445526b9094c4d70f1459868b90da1a7c4d91ea95e891286d7588c32942f66ef3608f315746d8668b2d371e6fb13e354bd79a6d5e1ab4b1e7371aafb598bd30452cf53ad026b90d2f562c32967dace7219a7896cfb0daa1986975d839625110975291a88e84848d57d8b1509b4849aa1b9a27dabd5b1915a354909b5490f1b3a8692a6e669eaeb22e6bc6d8619c7f59911464b3a8659a7c23d8763166ad4067e4fd6361d6735c4459a59cd7568776aacd76bf (by decide +kernel))
         (chk 9 4 2 2 4 19 0x96a1b1145c43566968b312a752b5ee1ae65b0cd145de31b2425653f5144dc85e23c65a4b55a0fe639ac8d98e5b25cb694b51eb72123acb202689379092112131d673750cb61230ec3294954b5098abcc39976578852bd472eca3b34334bb9892258b5429731aa976a3bf63642452cb92ee9ea2cb51b2373d2a27bacead1ee3de8a8d937166ef26e122131b5c945294b946d095789ec6e62bd0da969e251d1b5fd763dc7956b36223cc56a8efd4850128a426621ef31425aa4f5310e290a5d9b119f83567e57937509ee88c264a236b35cd4d50d3f30e908af1aaa89faacb0e969fc042ccc35ce9f398bbec24e127b81ed8e5795b55e364c4c115a61a5c50c6e96294812b5ab0979a228b953296788cd3d67254d5af70a5bccad539ef1b079d2dab091eaa999a84a36af09f51d8648561598f72cc6aa6c8b9889f84cfdf61e253d31a59319fbed154368651d4f11b798afbedab092631118f1d35d0d5dc64297174dd191a2bb32e36057889da8ba5c25abb6aa8a4c51945e863d6a61eb191d52145d873f222569115168e8bc6df66bafc2f4d13544dd7a7a9ab21848bd789f68d9010cd4b8bd808792c290a5c5cd9eaa62caaa5a66b0d43a3bec2f4b9aaa8ea2bc62215a66a8e33586fb3d5015f866856976b3d55396abed0926f1d14b9ba36f38c85f9e7094462a30c9b8d14e632973c4a4bee2eeb (by decide +kernel))
        )
       )
      )
      (br 139
       (br 105
        (chk 9 4 2 2 5 18 0x17f859f6bf254a705fbf51a3ed2b5926e399ee6a94f464356028acdca7aae17091de56856518fb4268e9f83f3045361285a8e6eeb17f7d94e326fb21737759370a37794f4b42e123dd0b59a94ab842e6eabc24fb4fc2eeef849d63ae7e9fb88fba39593be731b296105589aa92dac6716333882e240fd2e57ac4d5b5d3df6ab85f9664de1275daca7d5e161477daaeeb56456ce6365ac14ed6abbac5994f4b2fe9cc6ddeb91d63ad625798e14afd3c49b94ab9abd667b8599636b2221fb49495e21aa539b83c4fd9bac24e5634fca76b58a94eb7d89cacceb292928ad9c94ba7bed7217f339dafb538c4922424a560a7cd509e8690d6aa72b90f17e8d5a589f8d8eb9cac5de3bc9115229c836aae4ed5f8fb3ac6ac2491212ed0fb425aaa58ccec5f8f73ae124250b466423dc8d4067e5c636445019e8b5bed011d64ed4951d1b7d9dea78a95fa3446df73d8aa4a46ddb31212419694647e94aa7285de28e162b27e94e236ab2c4a79dbbd723f47ea94abc6c237374c54a495fa80c2ca5ac677bdd661fa46d7246d73355230b2aeef1de8c9da7b8f79fced7f1d (by decide +kernel))
        (br 117
         (chk 9 4 2 2 4 17 0x255625c88daf4b977947ad8d79fc34236a77fcc44a97a4ee16a594e7a9ff491fe94a922928fb18893dc931ce765cd631878ab2c8ab0eb1a4b1ba396b28e19a9147b0e7e08966c95619cbec56a3a3d4a53551d2128aa7f0d42ee6237096190d585fe5652521a8dd1c5cb5de246df6147091a2f13ecb99a27ac943eef67a913610b178a7e18258a0e122bd4b225f76bb1cdc8aa7a9c9612c63c9f657ab51d9b8435e3372e6b1bee8e173474e596aba5c2c4b978a123c4bd305de65860bbcf5272a39defb16351df6869aef1a489fd8c6b8b9dad1ba395b8915e5e8a3a3b543fcbdaf36b46ec615aa3a3ac4586c6c34766e51cef0fb5aec68ecdc57b2d2f2d0cbad9de10d539a35b3beae92852bd4cd6b884b54cd0fb619466bcfc6093f4b6e73b4f8c10ea4891d6099aa30d760a4d5a5ccd732cfb0ff43561b7aaf3b1f73f9cc642c48d9b90b5ad1b2936322a529e2535254ad2daeab89e8d7559e34b4f9634dc1f89f30c91478ceaba0c2c5ae53a8e7e465252c27dcfd579c88d944fb1633ed06518a52c6952a66e5ce7ab1a389fb5c8dcdcfb51d7b05 (by decide +kernel))
         (br 133
          (chk 9 5 3 3 6 17 0xc32cca8bc45596760cd1d3d6661d2c3ecbf55cec5f95a7d8c34593f4327661d8623ca1a93391669f13b8691d4e686b1788a1544f11ae3c4e645ac4cb2e21fb59a59e343162c39bc6c3794a4f89f4e69a20c3b93e404f73985f1dcf73d50656d0c30c83a199ccb7d8a1bc5091e31b32e6eaf0cd30d013f94349529a6a3652ca5c74a5a7ca1ce441a9655962ef10a5497a668bda6a36bf296475de5f9868f788bf53c58a8692c748e9deb8a7c0dd7ead23ab095a5fc6e6e1fc2363a57a1a4abc43d63b3726ead1e277966cd50a8c58ca54fa722da59cdcb8a2aba97e5e852a2d1b436b94b545718486d0b97dd8c869871b0d7b18da8da946ba12bd0d752e86b5a3665a344f90680d5d5e2fc52a127aa7c47ce50151c1456a123dd212bc66a7c14aa323cf778a131d286d7a58cd4247785cc51d6de284ace971d484559213dd435195eadab85991e55d3c2adee78abc475eea5a0a77a8e73192b69b82fc6e3d6331d4070653deed1a363476b55d1b0cf5b5788dcdc7a99b194c44dd4b598535f8294f545bc4fd19d1f1d14ba7ce5865f498a96c35a423d86bfb18af1015755bc79192b5eb4b1864fbecb8aee3f5014555e8dcdc7ea0a808b97da6e106d5bed5e4de36ab11608c9ba2deabfa18fd3d4b32127ac144899a9dafc2adee82a7290c65473f0ab7d89b9f6474fb415399fa3d57618618b94dd3e27f4f4c6021aa9494244b0c29ae67256bec52d6322d86bfa194b1cd6317e8f3dc6755c3d5312b4bd0f5a595eb9a194b4dcf747bed0623af7414bf3ed376594322a7e8839fcdccb11e65c145d4d5849e2909439cc643f91e8085927c8148afc1ac715fb354697 (by decide +kernel))
          (br 101
           (chk 7 4 2 1 4 13 0x14b014b461ce4a5842bd531a3a72f725a9b966618d54b4adcde3a424ab2fca5bed3e41468d26724b44767aff35e8f1b2b2354b146cefa59ee1ea7ba8d1b3bc4e5468d93e6bc365a55e327d8b3a6e7ba8cb357cec7f915578a952d1d51cd71ae5f9f6ff8d882c6cefab919405ee29457a768d9fefb55c90c66734307324d593f5867a8809fa94a72c37b85cd3cf53bc9495e5fa3286bde86b7aae97 (by decide +kernel))
           (br 157
            (chk 7 5 3 3 5 12 0x9350c52af455a86b1106a194e4587baac56acc559027fa0daa29e53cad5ca3d433dd620ab39d8c41ae53ec71064582f59c4ded7ad4f96b58858d0cab7b8b1a5abc9895e8aa0215ac7272b12bc9f59cfc5ccef9ea4a50cf73bcb3788d7968ed4f42c53d7ea2286aae6f1b (by decide +kernel))
            (br 141
             (chk 8 5 3 3 5 17 0x125296ef35c94bfc6b9ef310ab7e894a3a66aaca351dfe2cdef4313e92949669fe56858a54d1116b92bcd597198a7c4999aada185988ab0d3f719f866c94669ff431ff3f9c8d5224ad52c7894b94bfe8efb0bd2e4913b662668b93355aa38a5982ab1e27d8fb9e8fb3c5614f692b319352d5678d0c1671d559f6931624351178a8ddf37252a48812561a8a89328c5cc366e0cd3fcb3b1a446a8c32259b3927c4999aad7da849c8f78e87ddcc9ba24779f6ad66886cddae52cfb51cd77fcb4509225c8a8a45152f6c69c947046aadae76a723ee8f430ab28daf3d7fc142359a212ab2cc8e93e53a2dde2c6cd4c5437b82a9477b9cc8b475866b82cddf1d15331424d75887da8e733dc7da0a244ad49cf53108ebf4cd2b556539571263348d414e644aacfb459ef437f882cf455a0a449ef434c546bf (by decide +kernel))
             (chk 9 4 3 2 5 18 0x16312d404fd61a3c546d61677f5ac9358e9e2cccda587310a4facc4fa4c46b347acc51ef708ab26558f7a3b0cceb58b5cb52107f33ad6f752d66354cd2e4334d5488790fd52cf246dcd3e29f4b45602c34782c74b7aa622da3cb199d06c7142b89fa8083362a5ed8cfd1584fb0c933c501253217b878906793dc26ebed6d29406c63d5ef214558f4316246a86354c7809ee28650d73633dd4b4fa2c20cb325858a0dfe4c4f507adfd7162496d648fada2a4b529495053f51548d8cb984fbd51e7fd1d8628e27d47a598b2ad477bb0cad22c619fe45ac42a58645af54a27d4708d4f922c70f54f8ab30e9f4311615a9fb184fa8e97619fe8329e45acd720bfada2ac322c7bacc0ea8f61d1c59ab59b3f08d2e8e222b436196650c5ae7e7bbd47ea42b911553e862c47ebc4972948d7a9434fc5997a45d3d73634f93f173a58c4ae69e7fd0d6b8088d13e832cd5aaf04595656ac4933fd723f450d5e9f9eea518ea5ae450db4a58714168692d64ff6188b27e9491ec30b178bfdaa1e28ad8c78d0c0dd21b89434840ea4aa140896bc6b253d194951547b0d9b39 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 133
        (br 155
         (br 138
          (chk 7 3 2 2 4 12 0x414cd21266c6531065675e259cbf598bf3ad4f778779356d4f8ef2234f3348e1de479fb4f1aa66afd2e3c4ef68c747595e46ca92fd095988294a8eb468646d86d71de7e9a21aeef8c89f254a9468b328d422cca950df6ad (by decide +kernel))
          (br 141
           (chk 7 3 2 2 4 13 0xb9b2cbf3bc2c48932ee6284f168a946193e54aaa789af0d0d786a12344898ea3459946699e2156d1586aa584d16b909474d75fbf4122b328d457ea1a3f50929421b596195928e128d5153e79c144c53b788ef4689da624750ca94f8d18e9196b97d186439729f4757ebd2622fd19618c34c877accc33ce12cd1e65991d3bcd517ebd1fa5f8a1236b29f1fa77b3612434bd3f5a2ad (by decide +kernel))
           (chk 9 4 2 2 5 19 0x434a11564cbf422ca35ccd1789d6f30da2fd3b5ed547a9fa3d5f6519a2ad0354cdb898309aba8652caa967097e97d50cfd5a68a304fd2c4b913ead29eb39f8a5aaf594c4b38bfa2d1e65d745c91e23cb4ae67e56569a2b0de24356708f59986f71869711684966c995dbf8f1a1a8c0ef3f306babcbad7e32cb38f7aeacc3d4f73353e54b0c669ea5692ea32ba2cd5323c84a8e7f7f0b3354a97b92e2cd46f314552eb343508518eb5297b093f4aca12c69fa1575d634bf758fd285473f1d67895a5eabda31d079dc6ba2f4eb2fd4330586688f71162ccd157d0c1871d28d4a6abcc4aa7de217a2f566f72e6af2ae7aa0aeb29e19a7adc51da5afc59b56121eebd0c3a9ea5354bdc4c75092b68a284a9212aeaa77f17f4318952b4452916479de7bacc246e2bf8a968ab47a9ee0a323d7ec350ee23d55a9f9fc64aa9e655c568c14797e9f17ea9077ab8f751ace3a2c459a94f31092a63a4aa7c5f966ad8cb4c798ad9fa8a53d3f5e63a52e525f6a23cd3f17e6596d554b699ad2a8b71a7c7479ca4fb788c33544fb4c28e96a299abf84c44464f555a8611f4b5f8cd5094f22250a62b38e8a1798a152cf3a88528bf6697b090bfa5bf5462a268c24d18a9a98fda1b5c529ea7ec7451aae7ec055e474f323a7797a82c25d616252bf4fb232f71727bc3479aa47ea1a2c52a1ef1d3f4ac9cca952a7da725 (by decide +kernel))
          )
         )
         (br 159
          (chk 9 4 2 2 5 19 0x2c4ab418c34b9dc4ba1c2a50d4b90dc3ad24a69767242f70711f9564c55b43498a1ab9618d179d3c28679972c326d1650ca1c851b2aeae4348ed2d215a5ee2ecf5435012ce8343acc346627988b2623b97280ab74b46d668f17650d7f3ba761eac356c834348eac743bead250cb1ca4f75a69a56cb911db3e1d69588a1bacc329eb6bde9630ceb484b3a868746eaa2d6c354c3f521aaa8c5b5461e2a5e1e8652eb78f1214a48ea42b9619dd2ebf0c7987775c921456ce1ea9f404972a6b63dd1d404af23af511d1de9e9d9695550e8b59b4cab8a7af4d13d50d94a03051e2a6a0a534fd4e4773dd4b1fb31598d1a62bb3dd7a10e4fa2d4b09798df44252e57a344bace7fd54c391650cb892a830834593284e1d2e50d55b3b34f7908bb2b415d1669d9c469e214a66e1c98d2e422e552978abec61966ab9ee55cf7bf88755cc31a261a6d2a2ba84a42989754c63a424d153ca5a9f6b22b57b8db423ca3619a77fb384bd54b395620d8f5fdfe8622cd32b4aa8d354eda9709fb899a3d672f73465fd6b6197fa187b69d9df6425391eb711ea2ad5a8e8d350ca330eff7d1e27fa874b1ee4da8623d2e69d5c4baae26c59b0d093463ab59095aee22ccd3243553134b56d9eb7190bf25d462ad6623ab34e5632c28cd745eb45e23dd67176b32722ed074329ef37d9432cc5597e419668b17ad104bd5c875188759c642ee8659aa6fbc38fb0a361f065daa69cc6543436d23c56714719286b196721233572d28496356e428dd948c88b6697a8dce48cc36aa59c3fcf7431ee8f12ef319ab328e96ef (by decide +kernel))
          (chk 8 3 1 1 5 15 0x2fcaf17e92905232af2ee2a90d0c788f146696658d1156a5c66ae23a4761a28e62f12ce78a9ea5b4c45acefb9d8d125cbf12e25e732146d691866595a869a292921514ad5f8c353ccb4bc644a519a287358cada7bec9c87dc94975242f5ae56afe52494a96a88cafe364a545355424e5193cde34ba1bdc688426ff1951549abaaa2c6b3d3d1b3dc5da427ba369914ad12ce335eefb243552ba758bd68d5e8623d572d268bdc65a9efb2428db5e761371b1568d929466e22f4eb9cbdc16679c6ede75b5ca78a35f95697a5bbc579571a2cb53de255c90a32cb35c7baaaa5a32bf418f7232cb2fd4630cef0cb519ae52d863c5a319186bf8d94b175abd749cb44244efa7ca51b12e4190d475a225cf76191b3dd962accb6bc648ea324752912e7ba0ca3a586bb0c8728e36bfa194b4edf6ff (by decide +kernel))
         )
        )
        (br 155
         (br 141
          (chk 9 4 3 2 4 17 0xbd17a285dab92e63f61268a9424b34ac8ab769a24387e9dab7c751184a44c3a7ab6878a62fd4264a425a221266acc50ae4bd7685ec26229f1629085fc75772c62212243c24b97690d2c4fd4c8b7a230968ab44ca3250a1a2cb154353b1a2f12863a42622d7056a86b21873d2b63a0bc8e9ae2cd4727cd758556c334622161b19665495aed7e9594c4c31ae6a95a66997115f85153161c4632f70916689f4c572173312bccd8a97d0f3154f52d0ea2c29ea7cad3c9e2bd0e2cd88bec57eb2a49de1a634d636f848c334cbf8abac56955ac887498ad30cb931da6182a52b4cd19a43a4c2ea8f6f5092d2a4f11e2cd47463986d3888d5284609676f57d118c8997bbcc295614fa8e555478487731c689533d5844f5865c8c72e45e91ac846b5c2a28d48aa4bd758eb424459d65494614a3be3c8b2a4a739b0c5e9661b61214359444a96192d2cca931f5a5ca7c54a964fd15e705 (by decide +kernel))
          (chk 9 5 3 3 6 17 0x60a329885e30d09a585eb0c93ad860ae309b193d56da31d21b292334d585210ad11ea9a58bd0a95299a1dd2d5e8975cc75e230c1a2973de96658a951c75295092d828116778eaf45ecb45eb5465a5aa92b46895256bac4b9ee548f7b39df5b8cbcc758cb909e61e2d58885ebcd0929c79bac65abe333b0eb13f3f6635d15eed05597eeb3f6c7798e90d3b652574ed1ae3c5a2968f75ed2cbc95a3acf779d148ecfe334312d186cd12dc4af5e62962c5fe5849f618972a5732d4f44f89fa1861d2cf118eef2be5a2e4d530ca59489f1872d54af4568af598c3908d5548e2cd4c62227e57d3d291dad125a63498cfc98dc5da9f1493465a53c75698c7a58d175d1c96c053d18e698911a649ae4cd0cdb5abe5a908c72e4d5245da2c73b4c652ad098a7c76b452951ec6808cd27646abc63aac933ad5b438a858972449a2345a52a4af5ecb427d01196a4ae50996c54eb828b1a96f54f46acfca6890ced099ec445e96288c164afb (by decide +kernel))
         )
         (br 141
          (br 130
           (chk 8 3 2 2 4 13 0x4f45e88a58aed4b51496a7a5e9515154e4f612254bd5464aeb3cc21545305da7e85d224a532cc14693d3f4bb588a8bb4fd4a8d72fc2f16ca70bb6ba72b115122de65ca728d5e840d4cb1081a996277286c39431dda276d5c76a1c17e8e25672a754861939a9bed8eff176aa8bb11ac72aaa784a8ea29250d7c2adf091f759515e6614ad853d6cd7619471907129d133d7f8d328c55ae651b5cfb08d2f5f6a9758c35145897aeb35d7e24a9f35d390717690eff2b275861a7d39538a6fb2ce873f (by decide +kernel))
           (br 159
            (chk 8 5 3 3 5 17 0xff0d17f85b79b5cb314e4a511599a2ef0bb7fa1a1ae35ddaff2230d518ff424d76190d44567192a29e9da9483dbb529618bba98ed335254644a4af59ab47fa223feb62cea35508f61a7c465ff39638b314a8911555424c4586a9a7c7fab2a9967392b54e2f4cd234795a44687e88d5466c95e6675114a4f354c1e6cd495aaa9c2488a7a92bacc59325daccafd168efb0d17f9e6186ff98a4a3fc27e6292b1ca9966849fea3a7256a9c53aaaadd65f6152598a35693ea71865cd5b7f966c70c37fb5e334b088b555149494bac9ed646a9db457d8b921cf18689b21c569dafb7eb4c29dda56459bf5154a5113fde22ecaf27ced09f2eceebfb0c594895d887136635693e2c3599cb1c9ca42438aaa7d3961a9df74310d779e27e8ef3c5433ec778d37d9e286a9e22145a3bee52bf (by decide +kernel))
            (br 161
             (chk 8 4 2 2 4 13 0x11d3450d3dd113ac8e97aff2ae78a1a585792ae8e9ae2a4d761aacf17f90d1a2f17bcb4668870cc53d2ca119aab9c8a31daab2855a19aa92f5ae52ccb35d0d445ef190d1aba528889f2b5ee22298c745eb44873dcad29dfe19b110bd1367ee557961946ff3ad256bafc69d8e58caf1da88a9d5a3a898ae4cd3acbba4c4453e9c95a3b4ad4e526f72c63acab2ee935688cb1e72ffafbec78ac67f9d61e29692d63bfd564351d3f47eaaa8ce547e9fe8cde4869fe7eb447ec947fa9d7e3ac78a32ff1feed1d6d113656976bd27c33519233397fb1df747 (by decide +kernel))
             (br 95
              (chk 8 4 2 1 4 15 0x4ec426929ea1a3f5494f50d92d5c928b335d2d7ebdc7e95b75d1c2a4a7689767d85494f3d3eec62a73122c6b91e3dd3653af45484f22eb6cd071989311175b5e99b5717ad561853a447521c2454e733dcbb498ab424fb2f45397a93568bfb0cbd3bc474ad30edecba8ea751bfc669de689aa1fecd355764948d6b8ff5e8f73ecff56ca4779fe3bcfb5c9ee3fc7b9fe6ba8f3d1ae77cc44f9af195e95b3c4fb1524f97b1918731668f75bc659d74714e68d5e1a083470fe77c24991de869fe51a9d5b11 (by decide +kernel))
              (chk 9 3 2 2 5 17 0x1fe5db44779aa668335ef4b35cabdae228a86197266bfdfb3d17a29cbb0a929dfa5eb0cd57fa2ab5cc46194e68c34499624a6be86c94aab0eaf8898e9a22ab5b35c3f5af6b17ad19e8fd92d1c9097b638ad2a6c7a586a96658b1c4c58ebbbfc4f95a88a72f71fa26dda2f4cd15ac7c85fe5fd497bd4ebe335093f450c95690ff669da7ed547fa524a4fd336aa92af45499a446f259ab47f94284a4a2ccf12f488d2d5566cf68efb1fa1797f8b6bc4d1a4a8b473bcf77d83c6b6f73be1b2d1da9ca1a0cd488cd2355aa70a3569225d84e5875bbbb1dfe4a4ff7b89090eff4550d3dc7f95a5daac9895b531563bd7679d16ae355731e61e75f157575385d96666a535f63bbe763349c9e6a71e7571565dd531567d9e668bbd8e6596f1526694a9111a518f255ab54eff262799fef7a58c32cc61ae6ab2122ecad2f4cd3c5fe94d4c2acefabcec15a61bb4bd7fa2b4b6b8d554d3b1762d8af558599bc7fd2f16d70cd63996a9d6c31ebe36926a992a68855334913895324d0efb15f7d8fb30c5eb4521ad8a12befb32ec34519a598bb33468bcdf63cdaf09a3c64988fd949da262c75de963b5299d8a5c25252b2b59da52e1288a1a63acc84c86ae222f31698893d4a5d6a2bee8ed3 (by decide +kernel))
             )
            )
           )
          )
          (chk 7 3 2 1 4 13 0x2b666a9e63bec28ed5152b196a421967db55291f6a8a529e94ab1788fb55c4484c3496a426a8b988884c8468ca5d6485f6bf2ca5fa23311de2b490a9d43638a735d463d4d13b5091825d909868a754a8d963cdf6514950ce56976d514ecd758fb31d431967dbb47697ad110d7598e52ceb28e42a7578eb28e7f19 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000028000000101080000000000000000000000000, 0x4000000000fe000020000000000000000000000) :=
  (br 133
   (chk 9 4 2 1 6 15 0x1053c4994947893292af482b44a788f829ec8894f20d5e4cd73589151e333878acd34998978b8a52c4af4a9533909799d160a3449530479a267f0d13fadc5cd6b2b33341abc20d2a97105226af544b6a99bb2c8b8c0ae6244c29896d5244c994251712a908478ba124ca0d2e1e48922e0ceb12b52a8357b4c20a834e9aa434359224baa5a65eafc2d9961a257a0c7b53d177897e2fc56840a949d2b5095897e836987a8f569a0e1e5cd395148eab25cd5e4bbcc5897ed382a7c2952a5f915354cd20abd0bd789a71715d3354a2950d4097ea10835e92a0a25fa0c6f9b91d7fac52e3c505254bd88aa3cbd4960aa53f8b1b2cd754843196570ae7f106b59525fb4c9fa12295a7374f852a0c28506f132c5084aa0da6658ff99cdc8fa6e4de4b0557b0c54a1a579ea202d53d49f296d23d4ff354d38783a95e15f3340840a0c7f52a5449672bd344379a6a914a40a7c4252f3f8289f2b4d33557ebb (by decide +kernel))
   (br 97
    (chk 9 5 2 2 5 21 0xe30112e7fc44294bd27ef33ae3a4062a8311154b2c66c3428506474cb2c4eb3c51115f8eab2758a94ba222fbc8ed2f4953546aa5ec62649292a7fc469b2d12a6588f9966aa36474f92e25c509627147876b1ccb29696a3c88c969a2ec4a9d441abc972c2a29454a8836390d4f69a46cc79ca84658f6254a53a9454f51d50ac424d96a97f8b12951b071478dc9712e4194d529769f24abd2a5d7051e6578b12948e94a5889325c7975d6d1e0ed336b657aecbd322f33ac68c6b4a8af46ac47597645502285e225d1ea54188321257952f392882aa2eb4251b0573fc8e4babc418ce48ac4509263d8f34baa59719202509e25c8a547a36294d6115a697258953051531d10d5cc45d6d304720cfe638cb65d5e0e28f4b8633fca68e24b50d4152e8f1ac4a97a2f6a260a0dd669c5c9689ca8a71ac92d5ae222234b46e8f1313e3c52e4b4888715094b051e74789a2ed71513ccff1e58e294a90ce639527508f638672a576a18284151d2aaec670672ed1eb12365daa65a2c4a929b1114af316254c75a631d534451d1e64b63a23663c14675f172834f905153828cda0e9a27c7b8ea84d3139106a18294d96a229557c1c1635950a5a6aae220e028c87f27cacd2c60cce0a4cd19a688dd64af54c34d8e31cd33554231d9b1d266699e74d3b60e4b46392e99d64af54e264145655192951aabcca8c1ca8925555e66bd362215278b2c4189383ad62babc2851e977f886bfd1d0a51bc148d91e14a8f1ba4c79a3a4750d4550665a0a9775cdc6883b5493f535111014faf48a9fe88c15d66b8a9838fe20a6a9fea12a6363fc25dd68da0ebd58a2ebf (by decide +kernel))
    (br 105
     (chk 9 4 2 1 4 16 0x3d4d53dc45509478c7404f7aca9a1de7ba3c79a2a89a0ddb470c753d255c9025f8b92ed4f494ed528f127a48a5a9ca350111552063a4b394357252a0c975789531c79c95092fc5fa129758c1446c7bae5264057629f575352e14b4954d3d83892aae5d2661274fc5aee8f09751d5a58bbc56c1d8e868b725c93082d3d1ef33bc92a02f741d531d1de8a9e62b48f10647bccbf1765695f013d4eb434849e658a1af78e95723cbf17eeb82a7c5c9de2b4d53dd01aca9a434ab8f36a85cc955752c246a8ef27e128aa663a3dc799024aa0cbb2fcb5bbddb3b115405de8289d09d8294a8116ec7182b598e95418ef1d71521a80a55051ee3c4814193aa54b901578bf10977a1e913ac82ad6832bc7ba1e8295ea54f876a0a972be27170b92fdde828ad2e58e172ef31c4ce0e75a3daa18e8f2ec5d97263e463a126a941e1a15a93434895787698f912250529b171ded50ea31f231d4352e09975a123561ebf31caf4f8bb434238ce31c9d56a7cb72bc5b9725fa5d6311 (by decide +kernel))
     (br 137
      (chk 7 4 2 2 4 14 0xf51da285aaf328e152c76a8692c4c7565061fcf64b54f4955e57c93564769ed2e1813052725758a9a8f25125a3a7e9cb5cacc1d770524a76857cb43d9624cdd683a0e0a4b519232829767790d3dddc96a1ab14bc447b9333b45da9e99a4a9524a75a66a926ed18292d12d86a6e9788b2c4795320a88a3d260b6a141423a4caf25a414f575a5d9717 (by decide +kernel))
      (br 93
       (chk 8 3 2 1 4 15 0x1de3aa127f9ea66c747f9ea8a89f84bb47fac48883f9da84a0c937f9ae40509445de9714286901a99fe47483a1286bb441dda9f354a794596ab5262c506bf1fe77877bfceb35d2e4357e19652a3aff3bc779fe970ad7fafd26534779ff1d1df1109c95b53475feed41a87191aa17aa6a0da72dccb7f8951da92b5492a12b90833460e8492ec788c3c2bd2da9884c74d52fcb5b06424f68e90958a0c3d68e3b68a9cd4dfe51427a9f49a229cbb60e2e48f97776c1e86284a52e450cb486cfcd575c14475de3fc868b5bfe1355213195f85f2fe1e838a929a849ff0f46622107394445f8a15ad59579830712a5ebae0b33 (by decide +kernel))
       (br 141
        (chk 6 3 2 2 4 11 0x58c14508c1d2d5f2da7c4fa4aaf0a53357a414f11e23d9bd722855a2e51977a4c2e454d1782a221bd8266a3d26eb0be4f875d7d432129296d375c917415435887f57b2c355eebf (by decide +kernel))
        (br 130
         (chk 8 4 2 2 4 14 0x25d3f22eb1a12cb3cc32d1a5fb44998f24b88f25d963ade6950b9469aac712a2dc958784191e9311e7b17a7f0cb255722554297798a9a4c971aeb72fc20d725faf5d69d29e848a14252e928ce4244983a971fd7a2fcbd20c789065ec5dd632c49a86a9c961e2e60e9f088a8ec7798658daf32747b5b97e16f17254bd758f51ec68ded3922eeb1bd2e11f88bcceb51d3eb108f25d960cb4b926f3688b11d6930d12c582cb4a8418b13f996f324aeb4f88324a2f96e7f1063ebad7aa522e588fa799fe1d69331ccb4797e838bf06f2fdd679d643e94b1917e92c47321267fbce5ab18929da8fbce7ea90b93c4762e4f62e4812f42128892b7b4e57250ccc639724fc95061f46f52e0e1e227cb63dbcc22f6b419e63dbfd374cca3d4d96af (by decide +kernel))
         (chk 9 4 2 2 3 19 0x80c7492c548f9fe8a86f839ec2e63a80a4a8a91d57a0c80a0e8a87fadc7fa9a6ab1cf71ec3e8f6b111d419aeaf508ed0f5419df0923b15213014bcb415256b1cbd76877bb4d52671d1aa76aa33b848d58ac645b91d4258e1adee2031d788bd3dcff8c877c24ff4b91d0c727e3a44a7296a42475097aa4a7ba02a11018ebc4a2a129dc6507371e625cb72f65a1bd7e2fe1e182932fc7fa863fd270d3d50f455a21e7211ea7b89ba0c7b7fc351599820e6f013c5191428abce4a17af14647fd2c7fa5c78c3c47582266b14b88adcd3e3fd0d5ea0e2eeb1aa0d5488969327cfa7584f98cff3cc849fe25af73fd7e212a127c974566eed1e6809fe7ba1b1d5c8bf43c48a84275aa79a056e2344b51750a1e3fd6ed526431afd522b2eb2327ac5d151aa8c9430913f0f23a299065fbfd621fe7bc7515126479da3b4d52c6128ac64355ff0f5289714a84915404aef31e268a3228612ff08ea0dff3729b0f1194750f4193f1757b2c3bec27fa023452a3346397a7f22a4ca5de2244969da974963249414e4aa7bc47fa5d5e24a99bc5199b86a8ff3555abd132b715ab92b68a8f6b10ad3d8809e67d4f9324355535563510b72fe8679cfc255e28c858bc478a5d1e4652d778ff879255fa75d621a9d0ef274ed3cd3eb91aa7897ea90ff968d587a548a9518ca9499a2a17eff8691952ac48aa1a6aabd9711 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000020000000101080020000000000000000000000, 0x4080000000fe000000000000000000000000000) :=
  (br 133
   (chk 9 4 3 2 5 17 0x405153c46f20c2a4812dd562bb454c57e1168ba94b7419291eaa8a8b594656b08bddccd4188f55a95e2514d128aaba2e4608b9c929a8929a2bd4b3c95f6f71292655a3693a3d49095b454c63a3d61a214a54e50d92913839254744953b9ca13574562e2a5234447b95c84a7286a2a8f2c286a7e5ed325f05172848bf3f909ab9654749188645d1435cd392a8a2b50d22f565454dc9d643364a8eaa4668be6bafdef37316b988bbc525425a641829b6978c1ea61514e5eaa2beccfb56837b841d5cd3bd88ea4af73ecd31aaaac2430d19586ae585ee474d584d1478c566e82abc809f616eabd75812c2cd84a2a156b93ed7f405e220cab12a41a2668c64fb1f689c8dee53d1355d7662d5e555151e27bd3d6b2ba3dd053d69e9da2c565eefb6991d514294cd44c24d34e46670691a122de2a3cdee294b9454fb69d3c3cdef13212306b5952f12bb0c3c6ae23abe6f3f2862af8b2725fbb83de2e7655d5e69ca6850d4a6ad652398bd445cda98c55e2285110d555d347aa7492af5721ab2535d09828a69f715335253dd05949254145d9ec8297a8b06d2f5163da6c45557bfb1e6bcec1ea77ab9ae45f3e465eeafa987aa764d9ae9d2526b96e5ed8d294d34ee2c1aaf59ca7614a6abd69b532128b8837da02ad378c9b34ad354114fb4be4b094ec7dc566f0f (by decide +kernel))
   (br 161
    (chk 8 4 2 2 4 17 0x3dc4760e7ba2cbb1ee808a5ac7073dd8e86aa72d27e187234556b83a1a22d4b2d7074362245507949014952353e3af11297b9ae8ac643dc2449b2b9217baa74983afc3348386a465f8aba46c7839af170f686a623c48690678b3425eed2bd7278bd47a8b93460f3b1e3313571641c6bc8cf72466a8d13c97f2f1af17a98b13b4a49db0763c3c35e1e9f8af0b96bc3cf3c58aca7ad7a9c14b18f654d6545aac344edbb896a84f1af8ed18668a2e30cd13cc148ba8eafa52f12394b4a5ee1ae98c5d1187917558a9c3c8b9ee87a0a28e712a49b8ed2494dfd7f1b (by decide +kernel))
    (br 140
     (chk 9 3 2 2 5 19 0x2752d2127adec84d5c245432f24a82a133709f2fcda41883494bd7992d5145164b131170d4c63a16f4b35d371065bc4e464769a21aed4765e297474dc68d150d2fe52f717124a89925a3ae31d23ab8c8c8ed35294bdef3f0ce558ed3c5e66a8f3888aabb4d52fe5e28ef79493f17a204d12f4de19cc750bce0b1b2528daec585da4745696e47d2e122de1a52d0d2a65e1850d94b4c46cc4a36c7a3a5e3b5237b890a766d4c4f16993118e69916af8a3bdcbf77296c34ed06115a5a5b474e476a4682b0261cfc79a36a9a47090f1799ee91d14a39ef2f18f3b92beca38cb222bdaae8da2a82905574bd84d1de66992931df60a550bccfb979293c4309168328afb7b894a4af79babc978a3c4ccb31689a0c89c94898a9b09e2a522692af489a9e3365e98ca4545ea9898b929532c4bd8994f86a54788f57d86927d06af7b9af171ea69abe5f9f63d4fb6aa2216e419aeed424fb9d87a9b5ee52d094dcb4aaf3b1ef312975b8b88abed3b434ed3dc92c4e530f (by decide +kernel))
     (br 91
      (chk 8 4 2 2 4 17 0x44d2d06152cbf2a5a6808a2c251354e5a86c752929644d0192835c25134d8cd4191723246345096383cc25a64b4c734cfe26c84b4d162e48b44cc715a9ea3ad3a5c1cd726e3d8f5424185164d9a47ba9921285aa2946ba027bc94d10f792a12b10a545936bd1ea54a1a8aa664634c9e8837693768c1c92c06221eeed264a53544f622a69aa7907f83afc13c7f45b4e5e22a9c942ed24a668f2f794c3c8495133469a3a58c9487a5e4e4a9495a6a57b8d30f563d8e0e25ef56bc5c8e98e122c796a6ef31073b4d5639ae698d3294d51ea839a689ce494a6e9792f3460f4b20ea98784de1e6393cd38489128483b5434e3a4fcd397a962b05 (by decide +kernel))
      (br 135
       (chk 8 4 2 1 5 16 0x1232c7073c4436465790d8ba5f0915697bd46a89e5253d5dd0a41d762fe83dc42fc8c638be578ff2f7ab4c839076995f88a1207f6b9ef5725a284bf76c1e4658cb1d7d89948f53dd292e55f34c7d9ae3d50d84c1c839f6129a9a36a11e6a2771eaaf9a6c7979231da7dd8cf566a6c5f84ac35624552f41c91a2f53b18f73ec4f4ed88a47591f63eeb35f45d9a82aa4698a4c1ebec1aa66b9494e57f4fccb9195b5455320f5f949514e43fb4cd797c4c96a7a918cd48d52a89076a84f5f64ca131148da648d11a68d72a4b3aaed38b88abecf73c55194cc46baae214ed3c66e558f12a7072acbfa7ec74d83fbb5011094058bbf901abc5cc5b1c2feab99ea72f0fb97aaf376987ac1d572ac918eda99569b202d31a697a0ec7af84d8d5a8abefb142968de445517d92d68c1c6aa468bbc5533b (by decide +kernel))
       (br 105
        (chk 8 3 2 1 4 16 0x27698d1d3714f4ee8e9bca49b97251e6257c444c55b012968d94b2166f0905155a5a53752c74f5494a5c8e1254ced86a52f709bcb55a9e85cd9e62869494c537514485ea546623d55efb9489b0eaad2f6b28d556557526963566ea58e8bb52c604bb8e9ea86a6e470714728ec6a2a274a557d1436a7b093d5f70509951d258ead64de52918ad445294760e82c4c4dc91936851da25a9f4b1256abee12212d548d11242caaca6ac760e5a507444ed48e1a8296313657c262a1db378d91589cbc459ee52c86a5b6314af7848a59d856a728da95512444b54db1c1c52bde622128549458f2286c1e3a3b51d5ac96d2e262951d2649dbec9f44d5f17 (by decide +kernel))
        (chk 9 4 2 2 4 18 0x4540d5b1c450548d8eb3cfd2f12146cee6b923abbcc58df635583769392d67dc84a9c558e23b0551c9c9daa3ca637070d745a3658c78942c752c8e9db1b83cb4799072ecaf82a4655c4c668cd1db4f58c9fcedf66b8ab2fd3746d453ec88c94bd849ea142f324afb80929868754bd2d1ec869eab11daab89884a3696bb4f527657bec7abc4949da78c348486e6bafe0e4946bc347db0c579637b9257d8f755a7c252b1a2652bdd624f95ef524a9b97f2f8b859cf797a76fb1e6a28bd2764b2306a9dac725ea39ddf66bc443489ecbe3688c050d252888cd90929445e2564d51da6abec61bc6463dd1b5f89eb554580c1c6aa1a768638f25fc1d5d46cd7889257994d446032d0f731e4648d57134dd4418e68921a8abf2d23a68a2e76cde0e8086d15e8aa031d274d5115578d1918c38890d8bc1de25590d0ed4acb48ecdc899a32322e9192143542589e3517b9234751709b768b18da6e7bc1d7e3b476a224466291a9e51e76b19634ee6e31c30e7e8dd1c63c8c88a4737bdc54789372e6222ae4626e565729dc46a32d096b34a54ed2f88c8478963a895958e2a7bb128dc9455ad30111b3dd9a3557257c5df62cefb41c41d479ea5a41cc73b4b98aa1a5fd2f3ce474519561abb1d2b297a8e4fd477995f4f20ea7a6e41d5d53cd150c4c9fa0e20f1d4e50d8d883a9ec358c97c7483c4c83a27378a93f51c89a3b0796d7e0aa9 (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000020000000101080000000000000000000000000, 0x4080000000fe000020000000000000000000000) :=
  (br 162
   (br 140
    (chk 9 5 3 3 5 19 0x3fd0b254408ea4acb45b95e3fcf327890adc4daac4fabd2e536729d09d7faca28aa48494b2c2a8abc289eb531aeca22684b555d455e6a683ddea6a8d55b93b4d85884d94789867bd34788ffb2c3646b10ea4349f17695408a2274ae93a86a0ca39fe5babca9a8f33588ab29aa3abcd51028d9d69ca748d9d63fd2361ac6c254cc33fc3cd6b454eb40d74690eb4ee37024ccf346da3051f69c8ff3c4fa3cc9fc2c4de16af3ae2a12a54c54d18284fcd35ee1675d343487d952d14e4fa2a53b05aea944f90516234a5e1a548a127cf10eb3bc93116124166678b44479a2c0aa4f75289b1d4b16ac743c5225087f9f652a54bf4769acd15e668a953551285216a88ab453321b4d42cd55890d21a34e043c8aa212bb212b73a8799d70952b44869fe4e8d11ef0dc8ad2b12a63aad1fe42d1f51d21a98ff2bc25587213ec2bcc353dff2d24278b343de17251fe7bc369a3eca9a8e63a86830ff9687dd2ca90b1a5952d5a3bcc99976869ef0bb289b11ea9434bf07984a1a89b444247d3a976c11ee5fd557fac63a1a2f1484799e2495ef1d296ab9ef659199b237433378127eab8bb8d8af2de66d11028dd841990b99a36b0ac60abd16e31d15079ac58ed15aef61df0b426ae3ac6396eabc8c8ec4c7db4e7e48d393347fbc4bf3ed7b3b1aa40a0a6888aac4b2a94d52769a4163a13f3e94d42e3a42e0aa514a68a4a7ba76ba42c7f9eea509552d759a3ecd11a315052e06ba68ccc669a31b5693f52c26eaf0b3ec778af7dccc5d99b1b2167dbdd7b29 (by decide +kernel))
    (br 133
     (br 155
      (chk 8 3 2 1 4 14 0x3555d4750d3d43d4a94369a8ebc50921a8ea13571428984ac4cff4b852b5559558d324a8eced3e354cd48d7ef7212898f1798529ab1d6990d425867d8c3b59652cb6134c61d3434d49b296f6b8acfc9294d8a8b72fd6586a3a62cff77879a5c69956b7156b12fccb1494ba7255b0d53332b220ccb8e9ab4fd938aa2684889a0dee2e36b41c3eaa4cd4351d99abc69883779014552a17c52b4c55cfc69abd3e4ccfb54ab4474aec267e30c61a5caf3ee663cdeebd (by decide +kernel))
      (chk 9 4 2 2 5 17 0x90a2a83ddc137158392f6715283c8c929212b3675ad2f48df6a7bdc3dd1f509154954ab5886acf6324a4fa1af7426d247e461eef5494bdc8c2a5aa86da65ed32b625f232ce66bec5acc383b4ec755067b18b97b88eda69e8f8548f75a6ba7d0f558c34a794b1d12f4b8b97bb36ee5350d1593d4ee47d2e41c9769d8ca6a5290bdc335ee52c76cef11076196920dee14a61ddd4f3ddf641d2f20e5ba2ac7a9e97d8da6af12166a12354a58a9ea424334eea53fece335597b879a9f1d4c4fb426d25b9093551d3fcae97eb7109aca3b67aa9631567f9eac5a127bade473f22a52ad62a51d618790c2f1454f512f5c5e34f49450bde4641d2f2528ebc483c8eaa22b2384d5c5756b4b883b38cd495f69196e3ecc35788ebccfb2c7232fdee19ab4becae9f7552dc4d9095bc8e7e2e64c93f2bd065355391bc6aebd14f52ab2b58a562e5e8f8d31525eb0eae63c565869714b1d2b64aca6ce5ed574a48b2be0e25c41d5e2e48f3ed34a7aba8e8c8ae35d5367ea9123a695741d4a9f8a91d31a8ed5c176216344d93b712c50223d82bd84c148384cc55252a4f73bc54a9e77a1292a94ff7d8ab4344569a86c1cb4a3a86959aacfda64545de3aa7a7298a2a83da55521a41d61419594757265d9de250d4917b6729a948b3d65495496b868b391dc5a5cb75ecfe0b33 (by decide +kernel))
     )
     (br 130
      (chk 9 4 2 2 5 19 0x8b8aa368eb0c9791b49a668fbec40493b8aba99aee4068e4369aff1494048932cd1202ac9f5558ea728389b41ccb8a8af25e3ef31167f9e60d1acad23f96a723ce2b23137d5b22919915754259d374bc4c7f878a02772fd862373d455f6eb2ea0979d52a6a8f4839f6b09224b50d4e4ea9d5c81d13625e9526cbe1f633a54c749ae55e558911027d2ae4ba7d4a1d613931e9b1546ceb3e9235a54996a544a89775a7c9c9d70d20e63a1b1358875cf51312d4d89741d4a1f50d4abc4528f1294fb9ea5a910a5256925fac4489334f50d2760eaba9f3940552d331244e1286916133b8aeea6c7484c8c899d7290ebbf90934646b5a9a3ae53897f9332a4d31229d1a2bd0a95293a69ac5e62f4ed26c899e733176b19164dc543ccbb9994b58e2b891728994ad383adc22de67d8bb0952a5f680c6cbf0bf8dc7d2f3168da3a3c65e8fd2c0958aa37594a6ef338392323657b0c69e7ef325eae3fd577591d1e2853b4998472fd7680c1cfb25caba0e52d578a92ef3b38f31a32d435393aca4a723b5a286ccc759fe79af56f43 (by decide +kernel))
      (br 148
       (chk 7 4 2 2 3 15 0x5754d0a55ae9a76cfc638d5295df47142a39dead32a8ead651ced14a5693a76a84bd0bbd0e2aa8a3f73076c5521c8d55f62f4d132a7dc843ec55e230c909a2fb23623647bdd557f071732c6b3d0e3a909210efbb9871b7d85e95a78c745bb343bcf18e8bb66a157eff2867d9ea2eda254dda698bdb1e2b2307aa0f5356d73a3a9e15a8ec1c7bd2ca7c8da713 (by decide +kernel))
       (br 145
        (chk 8 4 2 1 4 16 0x25c75b4a12c24ff3dcc11e6639ef13242848cd7b8fb6390d78c1c2ee12869f630d09435fe3b509839fc25e3a18e898f74b6931d76879b1e9e7da4a1e6c74de2aef18e1ee972ec3b97e3acf3409569f31e127792a494eb4253952cbb2fe972132f89879c262a173093c4f53b51386b4c30cf1345394857679a967f8ff435579f925758f37bd0ca3a6e45ac61e27da6c7d8ed509215faec475aad3838952f268c1ced44e1a2c6cbb1d7f12f3723a86a6f3f7faa44fdfe26e1a4365a7b92d7aa2a6945fb4d5115a7a9a69fa267594abb1e7150ad3d5a269d2c5faf612033b1a96ff3ce9e27e8497af7435153bcf53ce4ab7 (by decide +kernel))
        (br 120
         (chk 7 3 2 1 3 13 0x1e6a9a5ed51436697b4d2b25c55917ad14ce0f1f49483a9a2c4a905da6a949579c5492a9e53c8b31d5da184898657a3ea13cda647cef5484d294c70bb529aa55996ef1de54d0dfe51ca3d74c33ae2a2f7695ec745e9ef0d (by decide +kernel))
         (br 155
          (chk 8 3 2 2 4 17 0x12f41c7dbcc2960e27cc72e290a0f8979880bcd15475131f69f2568e484c74550d44caca3a639870711d839f6af20ebf978b29e72f18f1d2ef0d58b4c9791d839da47431e3ad379adc1a71d3b4f34b4fb186799f721186bf838d3868a526602a914f212ae9db776987694a7bc6d5653d773dd9646cd375915405072fc2963a8aa0ed320ef31aa84bee5e16b4bef6d317cf716962ef74f29f3325eeba3bbc3cceb2a4a14b50d8e8d38a9f654497b4cfb3ce0f4d077a4dd61daef44d96434ae91d77a14a9455136987791f092a5e635521455f73b1eea6875a6679a0ea6c75515b8999d71d778bda677f41c759de99d1c8ea7296d3480a4351548b19270d44e76ff (by decide +kernel))
          (chk 9 4 3 2 4 20 0x44cef55483a123b5594f48ac1eaa4f51bb4969808294ed8aa3e79a6bcc2c4c753d137ba3e838c730c529ef4f08aa696e40553470ad80cfc3dd07276ef0db48aba8e90bbd0d04b2bd0dbba8e51d8707aac748a8f74263a22a8e9d74743513aacec83a1a30c2def64769240c24b9a92f71ef25436d21494f9df0923b07a5cbc484972ee1222c993d4b39ee2a68eed0c390a034d1aab11474061a8992151dda6aa9a970a9769dea6aadfe47d132968492e80b4de63342ecea66907a196ea132cc12e46a8eda599a4ca743bd8927d4754e12ad16e77921768d33ce9e5dd6355569a9869c1d13acd24a4a0e89a0258aa4426427b962bd15e61a124b95679a26d18e94d2c51d29a58a3b7314d5da3a75b34769fea92023b4b17f99a7baacf31da549e6d39dcb480a1276a421aa83c7c2d3154b52e6387947d2183bce9a19169c54c08fe54bfc46d8e255725290154bcc9694d4c463bce2a84bbc5297276c968e3bca6c84ed4957a23759534809ee8fa9a7aa0e92b54ed978355ff0941c9fc544558ef39dbec77a0e1a661bec4fc262a868eb31269521435eed323612f09969153b6aaef045b4eee769a261c1c5da1b438e9211d6b73bd1b50ca9a3a66834c74d577a1a4ccc35e89998cc325d532d1aa152bd3b6422f612fb24224283a3665bbd438e8a8c857a425da176cb86d55fe454eb3fc934fc55d4724d7654cb4fb049a7ceb2a63a8aa1a8f9f6d39d9093ed1f093476970715a7d88b1fe0e86b4ca3a3b1b29680bae5ebf (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 133
    (br 146
     (chk 8 3 2 1 5 17 0x4bca4a86fb287191ab090ab54c8b35445d8e862f48a953534a6930f2465ba12167a99ab431aebbd261ebb1ef3b1f687943554fbb1c847785c9ab5958e1ea888ca1e9b7ba42534416a694c3c3d61e90aecc3a490d30e5e48677572b21225a6baaaa0359878bd8c866a53177d95d5660b391ee6aaa6644f77da0a2874d27509272a6b352987abc8c9432526abdc7ab5e1ea7a0a2327dbdcd75f90d1ae43cd7549a35923a4e99aa54455643cbf59cf34156e3deae17f4f77cccae93e84845a535d435ee0bf45adc84d5e5e465098e9393ed194550f8b83550db4ae691a32f745c4fc3d3ad305f34e1e20c52ae691aac588d7a8a1e9f10691afdee1e6d70bf0f30d4f186a7b4e720d75c982ab15687adca7b4c5b99669afc69b0e663ecc35e83bb2c5b82da675d45596833ec5c962d322a20acb99b0c41af55f37 (by decide +kernel))
     (br 153
      (chk 9 4 2 2 5 19 0xb2bd6522a63af72ba8ec5cb891d3d65288cfc252a990297a7a7e25d292533f8ebbc41d76619ee3d4952325dd76a532c9d0953fd367994961ac47f986a94b9192a5492228a9e6618f78c907aaac73620d4925c3726c63c9761c5cff232f7558b8c74cd23a296cf55435115cbc48a9118c8ffaa8d50d58ea13193fc9fd55064655567d3f1fe66a5c6761afc8e90d3d5ee4351d21a4363af741cac90d7aa9e88d36d255eaa4451d1ee5be6c52a1a4750d3c69a435eb6931e5bab27ad567ed308f2fe2ab4a323d5fe63cd1355ee594a699b150a9952cd8ada5558390725268bd6cefb1f64c565355ea7f86bc54d51153c6ef1722aa9a6915464a6bfd1122aa93455a444b38ee6b9ee50d5e950ef1766c3c53cc0dad657a96b0b1529f59b1619f98269d3cb78a9fe8881f5628cbd48ac4cff0b2bd62a6ab0c7ace6ba1f655c548aa32f55687faaea79154baa7291ea53cf55599625d874d2262ad397f96f5d1625687aa2cd33c572c0d561a1f68120cab156b72fcab8bf9f95684b0d9a152971153052ecb2fc2dd118695268aac45cd13cd5745952c316e14d192ad528bb4e3a2d67ba0cd73ec86a3a2935129b0f7aa12cb2dc22a86b4ccd418de459157dc1d5f370ef44d2e869af09b444838ea1a4aa5de22aa54a2c9f9494b9ee9b5f9f687861a325fc742bc8b0d9baf45ca5286886ca48ea1a89d9d2e6455521ab9ab909465295b8abb23593d5132de92227394762e4e60e8790d17755eb31d23ab591d45eb2c32b25662a86d3e9a2d6970f345d3c5f43c0bf4f45a1eab10db595713106869821e486a5cace64c145a12c316e20d0f659f65ac37d658684abe6e2e48e9a25cadcc31376b23a5ca26a54257b05 (by decide +kernel))
      (br 130
       (chk 7 5 2 2 6 14 0x56459c5cd64a5a68a5aada41862b58eb35d26ed119daeca45ed245cabaca9022ed57b58bd918c394857b0e2f39272a482551f07061d3e9a8eb4c47506a99ae83a5eafb192f1e658d8620c41bcd16afab967575131a647956b3aa49f1aa44da2b708f4b95e22d1dae8a7b0ed75722653d1361cde7f152caac8cad255553c57857dc53e5eb166acfd632ec4fb4e3a58633091167a9a294a130f (by decide +kernel))
       (br 105
        (chk 8 4 2 2 4 17 0x4fbd44ac345654d7a94d86cfc4a5ea869294363253c255ea9dca54916f319f850a6e4dd630d21b191ea86ca672f7131808d54c5eb0f11918652a3278cc4aecec4fd730d6ac84b5ace5b8bf272fb8b96783a9211627caf1759c971498387ad353b78dcc9da5e839ea86da523b18bfcecf58788ce45671e6b79f861becbf2bc7dced0744c60bd66f15186a6a1a8988b3ee77111e67ac24b385297f159b81eb4d8ad253959c3d5078a932a890790cbec6486ae21af12dcf308f8a9aafb22a6ad767e454f58791584d546195d30d160a5275555c9428b9091f14b5d17252a1a9ba32aebdcad1e283957151862e4a545c855220ea52b62e14b17848a51dc868eead2fc52a22296128aa3d3f1d (by decide +kernel))
        (br 135
         (chk 7 3 2 2 4 13 0xff3ec465f64ed328ba522b25bd8d4398a0d2305762e2c53e838c965042a0d234ab54bbbc662f52ce3ecb74d9ae45c525598b917588814cbd42dc2ecfa55ac69a625191f73b1e3312354a2bdab5d2762546d7aab49b9eacd41a4715 (by decide +kernel))
         (chk 9 5 3 3 6 18 0x1494c4989374648cd744dd074d7a993327374ecf186d4486a3b212424bc5b9f72953d5d13f197a88ca0cab4dd1386ce4839e21f65fc1d061066735d86918c348e5e1e34f344a7d253120e5fa46b38bf48e5f550cd83bee4208383bc51522afb9c87ad251d4bd3b848a4bd51d2ac63dea84a3a476425dd179ca0c4a5e29ca4343162a8a430d7b883b45171078aaaa7fbec2b9fe83a4219a83c55f6c357d8c64f364b90d9c94d4746f4e5767baa22e461aec435ea8e99a8aabc77a728ba5ee62728322a908485aa56d35155967232cf3978839dabc6a8c320e2a6be42bb8c92f23a6b94d97c847aa2b393dd099188fc8cef1e277c644da46f70f18b9a2848f147d86af5589546523094d0d4978a472154478acaa8ce4c5a5e35e3255abd09aa92332cf316e5ed961dd072137b61abe6f570c30fac2d763a4e49586834506f13dc1ab1d435e284b0d138c8536ae9b2ac993fcef0b1dd6aef12aeacc242ee3ad1918bd3ddf612e434fb61a86f14245750625d574258689c6468d36116b93ec9b254d178a13237a825c5b3d69eb755cc342455a462ecf55b8c344c84c8d2f190a7bd5213bcad0aec5b372222ca9b3bee2a22c953bd5d20cf30ef62cf18a9eafb28689c64a4906bf1722e5ea79891a274f3ce42b7115899e21e6f12fd72455191dd217d9a2625774eebb6717e8a9e6446c3090833ccb7bbabc5358679a323265da86f1aea124264757aa81428b44e3a7abcca7a26a6a1aab29a0eef53548ec2516c31f62fcf54748b0d54795d8689c5420c7e89abe6f3f (by decide +kernel))
        )
       )
      )
     )
    )
    (br 146
     (br 119
      (chk 7 2 1 1 3 12 0x1175ea2a122bf45cbd2ed9a276c119abb2c54afb0a1335aa26e8dbacbb5e8bd2851d1167baa66ad346aa373d3c54b010cd49a76276fb5e996445622856ef314223d1b16f3726e5bbcc69c454a15666a953a2ec88a5e44536fb26ebf5ec2426dee848c73acc12c458c24bb508609629b425a60b1c8a42d5294c14255713 (by decide +kernel))
      (br 91
       (chk 8 3 2 2 5 15 0x41482aa6bb097d0d8182a22eb1628890997b4ca1a2269c04699af290af2ec43542eb829ea142639dca923da7132121a3292f4ed42632466d2267133361e9d9193ac86b4e5e44e5af713a5e90f3ac3ad7a52aec1bd4b75aa435d633982866afca134e027a88b1d69b20c63936ab7bc8c545ee8e87ac3c89a1ef7658d5c4cbf43da623a97c14169ea37a85d634d0f80c5c829da44c809431d14282cfd47638d2414d3474c71a2508ae34ccc284d34463a34cfe6e14337274d32e5623d4ed3347bb4652f3 (by decide +kernel))
       (br 139
        (chk 8 2 1 1 4 14 0xfb11b759869f1d661cbc61ac51324658d1b7da2687aac1da88bed9a1945cbc4a1759aea7a26a917e3d45f93f6330d3b116618c333556c710651d8e87a367f0c3ac8c79d91b43d56a9029d656b508a69753d1429d5590614cc320cfe444b9414a154abdf646ccb6bd0c5a5f64b5512a3137baae32d2d5461e25f4b5a489d4488cb5d62268e996f735d5743c57bac3c513a58f587a96ba3ed059cc64a596b9d97ea795d8e8829aaeb53c5ad073b4a92f3046aced4f1ef1d4e9da1264593eeb22b3b2771920a7691643c473dd3e83528a5bde26d3 (by decide +kernel))
        (br 155
         (chk 8 3 2 1 4 15 0x48c5ebcd1b43c78a1e889dacb1e6c312375986bf25291aac76a468891179aa4799ee55a1e43c87a1282a857e3dd0f588f35e8f33dd0f5488297a9d9ea84bcd8e13365c3d5e54637191ab545096389327c3fa3e360d73f98f815de7f5f25e949d61ab1d84a32808a51625c98f09405e6212f73ae4614a80bce364a52f879231a49d43ceb2a5153b57ed30f57699a46d56588c12552122c4aae4c71096aac5a65e92326682a1f5934c919a6eb2bf3b548bd57cd31a7294155efb (by decide +kernel))
         (br 105
          (chk 8 3 2 1 3 13 0x4e488953bf99c898b1a4a9a88a46c717e3d4eb3b85da727791a23572ae639f7291625c91e1eb054a84db0d3b549091ea84d2c1fd3e548b963a6d3b7d88327cbf20a4f97e4155277758af89d1c6395f7aad618f29414478af3b7d8bf8b92fca9a39ddd659c8abd4b124680d3c15e88c558f3b20288c75e73f0ea48c86c75295c93221a7697e9b172931da995481a4ee4dc8c26d8e86c7447cec87a1b29559213c4c15286a9dabf2ac63b04a54f84da1e84a3ad543486dac4fbcd62f714d22d8e75a8e79884b1d1e7d8c789884a3ab918ec10d54dac5ee3c50f44e1b2f (by decide +kernel))
          (br 140
           (chk 8 3 2 1 4 17 0x7d91b3460a3ae3a1f6ed94a846689121e84a853b7d8cd7baac4a46aa0b4d4b4cd47542889a2af20ac1111669829ca76305ee789ae0f67bd1d391ea82b2ccd1aa34c746a99b1157a74889da909aa6898213efb43ceb3453abf236799ae0eeeb46d2213e909dc6a8cea3becd75d93a51cd71d66bc4d1b22294c3cfb578cb7b8d148c89c7468ca4ab3dd1b60a941aea3bccfb578424eefb9f8799dcd79994b4bc9197730d3ba3bed1363aae4152d8d90935e1e14d94a3aaebd5eeb10f753d11769aa27eeb2374f829053ec789f682abc7da22bb528c73ce76415118e8f33ecf758aa4418c317666a6d3b7da1e3cdae7b8cd30d7ebd (by decide +kernel))
           (chk 9 4 2 1 5 14 0x26d09246f52a290a1a0f558bc4a528536cb20a91905445234daad131e288965419234bece1e286c8d293d5ae284f54068e48c8990d3c647674a486a1289a37473f92d22b2f2225263ac5cfc9fafca98bd9189fa6d16298a6e058b2cf536b8a51aac0c8eaf0f1574fd4782a52b9c6e86eb1627887769c6accd1b1d6445e296a8f514d866a54c71333ae7e4f491a85ae4ce8f0508ecfceb3ba8f01a1bcc6aa5226c88bc4ab4a67e1d68795e4a4ff432a687a5278a6e5e13683425291ea15ef5a18b2a13114a5234da773f6389546c4990646cff4311b618a5759ea1427f0fe419569b4f8bb50d7a7723630e867aa121da8da52c348c76d0c2ed0644ccd369db1e8efb2264351394957919234265e2c4f1799130a1879f678ca478bcc559e689c8c424f34054278cbd360d5919f6659db0f1d70da1bdc51c7f3b9ae7b83c65ed53b480c1542246f725f055f95615689c8cd546d0d10d605d6a7bc486a2301a8abe28f1b25ea39ae9dbc427650d754d78d0d51059a39ae3c6a24ee872d1aa7897a588d73dd3e63c8de63331108dc552d4ce8e979ef5921e1da3648dee44523a8bac4558e7bcedf6a9 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 130
      (br 161
       (chk 9 4 3 2 4 17 0xed5dc1cfb1f74f28e344ed83a9e8bd5c7d95763296d38c37d96e8fcfc4b93927e9ccf49ca9729619396584b9ae8b15735d5f4b12ed1799573ce0e3d56352d76f10fb32cb77f9075daae79868c1cfb13a2555e5096eff2ae9629a9759c7acf4ed14ba79ea8ebcd1f1654f6ce7aa2afb1772ddfe8e9aeab2ee7f2d12e0fef12e57665ac65fd67167ae88bd74d1555492bb39cab2dfe1a35983c3cafa3e5f92930c2e49b2867296d7d1f7f8c38e87fbecaf2ec7faac94bb41d4d17fda68e18cc317352d2a2957aff6b84a51dacd7cbbab8ff4f47d97a86a3a5fb0c9cb2c579ae78a3aab5262e2ac5d9962eca6d787c6c0cba5906af7fa5e202ff4bdf64fd531e4a545879aa75dab94b4e52f59d0f2a7574b92d1531ba390f6b8bd434f35bbac47d11618794a5d67da3a23aff4ff1622c973aeae8790d46d1f2ae8fbd466eeeabb0e0e3ec971eb0743ece1fe3fdf665a5c2752d4bbac2f5e683a3665854a8567309a2af1d683aee8e14788a3a8dbfd3f47d0f126fb0c3459770720e7d845acf7175af57e2d34712e46dfe7abed1f43d561e2a5a92ae8bf83b0ccb8b85311f445fe4ea52f31d6bb1d6cb2ad6f33 (by decide +kernel))
       (br 140
        (chk 7 2 1 1 4 14 0x2ae898d1424bb2a6367dd1c2a5da4245bbacd3adcfc15313a3a7f150b7759f73325e51c9fbfd154ccebc08ff1b43ae969d4893352a54a7a2aa39ae7d9fe2264ac56c222a99bccfb3feaa4cc4553f3febaaaa55d62dd371e733b2ca44dc6b9f74f8ad34a687dd3e2a8d95535c61c55da1f6eb3b6ca30d65ae8d744d3a4dd5d3d51353e6629e8b4cd7b39 (by decide +kernel))
        (br 84
         (chk 9 4 3 2 5 16 0x147565372ae97a9ea399553ca4a9f474bebe5245fc5d4f699475966f1b29e619a22f74f8d8d1575fe2dcc375cfc57cd322f5bac89ba3f59799ff3314a25c67115174a8a5ce9561a31328563564b976917674aea2e7f4bc38a3e97bcc61ab2aa9a3078e9574cc619a31d0b923e2eeb1170f27e3ae66b59da1e26a98f593ad86f318e23ca5789ab4fa6c549ba7e45d3fb4a030d29e266c37fa0e878ffaf9a63c4ff1333eaaa9d255d7111a64fcd30adbc4d1a4c1c1e28fd269a65bcc8dcdc9fa6e47d3779a2f4f6184aa4443cee4b98ca594b59d8ea3aeca4ac6a7cfc588c35c9222c5794a9db5f7f8bd274ab1494de7e34d1e68bcd170d145e9280c1e3a29f492b2b2d2c83cdc79b1e9bcfc40865435a258a235f10183a7e88b4e261762755676bfc56da7070ed7f9594466ef35bcb49b93f51ca3b4ca3a5c919f63eebf370a5bdc5dd634c65c5e1e0935d8ce4f95e458b8c563ac3838addfc7f53486dad113b5fe17b34e2eeb1114b526ff22e5e94b0122a969a3235bcf45d53fc590186a3645d135766e52c999874d595237f8c0a9f594048b98f711876b29f2f7d88ae2cff1f72346de621a87ccd1514a57503011da919338790186e049b8eb878eb8a93d3b6477122a3ce6e7fa1b4faf8c32044f57245d233cd0f48dc44792b0121f13698eb1876b1867dc8c8b879a473f32cbbafbfc6592a8d8cb255fea51fe8f5894d48c97a2f1308b2354289d6456d4231cbb3ed0d7fd7c4b62680ac6d38389ec5cb19e691bfd132f6af9fe5090f41cf6615aa5ed63331157995669d3d6f39 (by decide +kernel))
         (br 91
          (chk 8 4 2 2 5 18 0x435292ac43596931764a4cba5a7e2ed57130c73b49d2f455cde528685da4d2358e7a292bb22e525768329323848833b45ec0489cdcb1cf4769118babe5ed2e5a34484ac63d62642646bb1234694abdaae7eff0bd22ab1a5aed5dc1cc2a3aa4a7a1022355e4ea4d238b9174544ea4d16eb13f8e84b97b1d9e9235751f15e9726e6395ba58d14252f1d0c75851a4eac65a23b097588322ced8abcc43e1251d2f1028e974a6a7b238b90f25e1aa79073ad1e12e9d5fb4c8494917a52a12aaa3aa6a92bb7f9964748aa2d111da5298e47516d10d18eaf5e61aa9bcb453537a5bfe0e4dc60a225faf4d312e5dc35d608d79ae5073fca126ca393f4b976a7c341fe89dd51ad12b2a50eb2edfe87a0ebd94ccc24cd3879134569e244d34b515768ab20c9344c8aa7ad38b91314b45e26b1ab2a79e77b3ac2ec837f9e68ad7e6739 (by decide +kernel))
          (br 105
           (chk 8 3 2 2 4 17 0x8793922d2a48c25d2b15a6a7a0f183a3675ccd4f1e28db0e1a12a478b648a34d511a619ab0d9690d8e90f10f498953a91d3ad0f45893474fb3318f4f0c78da2245bec2154f4997e8e841bad2f174eae483a2e638bb30d1753d633ad2a45c7dd3ca7c7509458f312375a3e9543420dd71744d2eb110286841a550953d1d2129b5891e9f0fa2352a41ca7c5c8ba9f932f84d9268d29e7d93351e3e9508124d2b1720f0db38711365f124a38be30e9e41e2695053b5a8e8d5889b53c9fa5d390fb83a2e44e7245cc7c997c51e3e88a2e41e27674e8f545c63c2484909b5a22b11ea9d87abc455825797647d1544d2e3d60e28e8f25c8326d3e41c9743cfb2041034d8a9da952262ea521255d1b2e489254ee12ac789a2eab (by decide +kernel))
           (chk 9 4 2 2 5 19 0x10d4a475d751512ea39ae1d7231d64bc551b79a3e7d91d83959474ff22a8d93a8ebcc4f93a3d92345bed8e13cf129e47a7291c546b8796392d8da7c974a8f31fea11169525e661969f31e1e22c9f1aecb3ac7593e87a5e1ab92c23ec86a369343d3ebd292368d623b1b25d264189741d168790f46c4998646cf145c543eec67aca52a4a53d4cc8d92e25e6687b05a2266eb2af1b26668c3d96a5083b1c619971b0c363bec4abad1e3ac3fd86489ec6b43d2e3ecd12fccb3acc31fe75a5468a9452a5d16b116731d1b798eb2964b52b670ee3fd063da85861063d996a159cf399a1e2f49f35c9310650bacc38488e8ee8d98e4b996f31970f18e830f331d373b92eff4591f4f53926f157dabc9782ed2e8f32c84badfe2132f51de67d86ba3b152c27f9ab2d838f355c0e35955d863fa3b078d884bfd2f3454f1ff1f28f1b3ed5e12a6ba2c9712a1f5a248d0d61976ff212eb2af1b2928dbee7e25c83284bb11514286a2b392b250d3586b5c1c4fd1b2f58684bec3b60e7dc8d8e32ceb0cb6ba0e75c8c84884cbd1b5d907532e6759969387847a2af355cbb32c7fa368f97a869dc419425d9f6c71feeb43e664fcf315e79d1c6595e59d7a3ae1a9712a61c1c79b46269b (by decide +kernel))
          )
         )
        )
       )
      )
      (br 122
       (br 148
        (chk 8 3 1 1 4 16 0xc72724bc351515e63bec49c1c3c60e455a222a8fbecff4758e3ae1a9b09728567a69daa39213c5233dc7d9db394ce0e32e3a55cff41e1b430c3284eb869f68f9e3511154aa3a32b07115a6bec7d9e74f11a3de1a4e8f78eccd7211a950c25092e4db1d5a31d564dc8ab1a61ae67892147d8f0747461a3f0d579070ad5362a954752347d0d5db4c759563dd076990d53d1591adc689e6618eb3de462b515434eb698f310261b4d8e3acc312a75b4c7f9d67ba73231a6c74b8a8ccc2dcc769a46f755c4c8399a3ecc33fa1a1eefb48c68d494f5f6559974b4ce8620f155bc5c1f74d554639f645c56962eac0d95311425794a294a15b8fb4355a435a33c5635155dee14f52ecaf745d31554f315a4abee663dceb322788f73c70a3eceda8d35714c67f19 (by decide +kernel))
        (br 139
         (chk 8 3 2 2 4 16 0x5796eeb1f723131ac94a76852df72d4351a27c8f304af27657a46fb8c96e8303c6c7514194d3126aade46ab21a4ca3252aa24c519295f6932a65baa214b96a46f755c4c419562970f3ac8b1d715c494d184182ffa6d2e322dca6a5b4b216a216e8344c424aba9a274b4555e51cd511649883578b75cbad2ecb0b12aea69fe5a8492f0ffa6a3b2d55d098ca2ac30d5565133b4eb226cb96a1a354ed4c456d4633331f6115b1a3249876a2b7f2e516fb87aae29afb2ad1d4669622c45c654b7b8ed0d5aea1b0f25cab48d156590721acb99d0c75a1232d627d92d3ed8652ccd4255e5cca521b4d5c4ed3f84992f7354c49bac879eea5c8d6e2b25755925d968ac3d4b3ee873d (by decide +kernel))
         (br 137
          (chk 7 4 2 2 5 13 0x3cc7fa5c79d1d0712e7595921f4924258a5d2a525214b4ab68a3466a725d8d5409212428a91d46ad3494e48ea1aa9cb5a2b725a4b5aa58c644d9761f6964bc5263a6acb537bd9470c196c74bfac479ced2f8cb1c5667e9ca9e3b5024ec2e4ce83c8d2a2b3334ed076391d232954365ed3096cdc9d2ad4717634d37a3ab22b4b99da549da8e69c35da1ee79c6559588ed4e65f51 (by decide +kernel))
          (br 155
           (chk 7 4 2 1 2 12 0xd31a721424619a67d90d41cfba392157c2ad8ed332e76ed0935650769c749995e1977f2430721b4d10da6a0e7fa8bfc41e5e8e85361eff659d6b720e97a7651d3b769f67f883a84d38ebcc7588abad6e7b90941da7231474eccb76a3a53ced7f8af15f3f618ed455399195d3fceb4cde629e79a2d0923b332a2a6b0d6319 (by decide +kernel))
           (br 140
            (chk 8 4 2 1 4 16 0x55ccd304a518209176a3b795cd8ead076ab58e4094a8f0ab4e85b9870d5090d21b4d275316aa3a434c73fc3de1a12ec75699a2b5224ebb47fc74aea95077f18e20533424a53b47b92e63a2d063b42edfe7bb1c30dfe7b91d75a2d363ccff2ad1f26cbb56d6c6a93a3acf343eb63ec60c8d3b3cd063de3a9f2663fd2f579562b57615abb918090e49f176b8b122ec3930922ad1569d0435da85da3fc8faec913c447b054a1aab2a754d15e34caf52b0cc140a546a93a57982474c1868eb43d3e0f77fa2aa53052acb1ee43d3f7f93f1fe8fd6c1150d41ab479a3d8e4753e47c43ecaff27d2a20d1d3ce7608b7d9e6d54765e1d6fb3dc5dab7554c4a7d2e46b1 (by decide +kernel))
            (chk 9 3 2 1 4 17 0x115a3bec63bfc7fc347fa3a54d1d63c1c22af3a3a3a1e2a6b1dfe3fe1a24cf34760e8d1e6908a9a9a58bfd593b65a4c5e351079becf18aa3a4b4cb525fe12a78c1e3e3c61b430f33fd8e18eff4552e32d5686adc638a998e78a549fa3890ae48b31c5658f1d839ee1eeed27e122b2b9bdd0786b4c286a26093932c998697731d5598890dfd5f0a620d6ebb50ea70f20e90a1a7594314c9335c0d10ba0d6e6bbfcaf926cb3ae1e31c90d4445d0c2b4b187bfca8bcdf608b3de1efb2ec1f6c719c76d7e1eff558b1535e2435078e863ac6fb3acf74748ec345596e7baaf0f69cec579d641cf161a3a3d9963ed0743d36798a4c24f14542692ac121a8388a9e30761a1e7da12b913e3052a4257243d09a4ab45554b839d6879f6af69858cc441da643dda7daab2129a84c7ea226276c3c90bc51d43424e1ecba18eb10983a3ed35bcbc4b82bbac65a5d7256962143073ec86a8eeb12f32dae83c3c658d1759e67fa5c84976619f63ccc33ee5f3f4d8434a5689f6eb21e41d0f7890f6a9555661abb10d7595987da43c576759ab3917661a9e68d2cb28c32edda3fe9e7dcfc4edf6f7a184aa947714a5c95761a6c3b9869f1728aa1a971214250d83aeda62ecf1434ab936d30a5d0daeff3ec5cbdd5618990a62d52943fd767990f55b44c4a5a79d3d6f23 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 134
        (br 161
         (chk 7 3 1 1 3 13 0x2676b16b87a5a68cec8dc7496a46c31639695d15d5cadc998b95b92a9725b4775bfc4aaaa20d112552375a2af10a6a22952151575c0468a7296a324ca6694bdc8892a919172bceb7b9da8088095d8cc3c88ac72d25a87ce5fecb1da58865c465a2fe66ab (by decide +kernel))
         (br 74
          (chk 8 3 2 1 4 17 0x65c3cab4b47fa6c1fe5276a2212e5dae4cd1fe83c465a276659d729605593b61f650ed46858a34a1162ff41e5290dd44ccc3969293561e66a0ec0d5444475c3c4b51a8f0abae8eb43e72cb7fa0f5f16b6a96708b5ccde529792d46e0e809dad320ea89518ba5e8abc4c4ab211b39484d3768594d596bfd07556223fd591f5323ade24b46b987073dcff58aa49f8b17ba76a791719f759819fb0c5d9d661d4c3e84f9c9525da4dfe1aa5462243e52ff3dd9b191d645d3714dfe978c3234d343e0e34d5153de323 (by decide +kernel))
          (br 138
           (chk 5 8 0 0 0 11 0x45c246d54f56280bad2f3b4f127a2ecd31a717b19173b43b5874dac8ed9dc1c619a729 (by decide +kernel))
           (br 105
            (chk 7 2 1 1 5 16 0x26d5d11726e976aa46eb1096ac04f121299845ae47d0775c9d64193c8e89792ceb9ba5c25d72ac8fa76a5e9dce45c8eb47aa48ea729b1072d6abdc8da7e4fdee99a768b8eb21f011da9793b4be6ef73c67a25ed53b6723ac459db3794a149993a4fc3e93645d1d54a72f73adaa1f50f3aced4250a48eab1313d4cd934d9422b697b0d52177095693b07 (by decide +kernel))
            (chk 9 4 2 1 3 19 0x4648c97a6a8bf1ec8f45bfc6aca46ac5c7b88f26c9f4054225a8cbdd7e78b2c15f174a4b7465eeab12d7fa524bd478c8bfa030f55d6ebb0a9167aa9ab0f31dfe78a0213b8797f518390f4245d91651d6147612d53442dc68a3c777fa227545dd623ad52128bbad072ee362fc7b9fe43cffaa9d47f8ff4ca021f49984909b5b54355eeed6589da728dc3d3717255b2c88bc48d9d62f4ad2ae1f5f1722f5e2265173b61ea942a4c8493926daa26ea3bfeaa22d474debe08a57983738c955214215398795eff3dc2fc5c95e8d2deba136f74b8b9c5d299cb548cbb59669cb9b1ca9a5c87a5b3f58c3fd194b8eeeb0ed336aa6a876c3d6f0709b54e1e855da0c45d1d7b92d475111364189b2dca950a32d51aa8509ccdd477fd54f1759514a4ca9f4cd2a32d2fc43d2d7f90f76c24f121e5fc1c429aa3b4d554ae57626e8eb54a8a14a8aaa3a90a5dc24f165ccc5ea5a2859a3c4834dc8d8383daf5d628466c85092fd07119509522a60e285d73708ca22a8a0dfe18e8f8bcb5aa41c83cdceb3c4839071fe6e78d4441de27f9076a90776aa50a08f4b8ff372ab1926f073c42e5420f6bf45d7a46c8f66bac2a6669f84fa9a2f2d3ab0c759564a555878d5445179684a5ff5535425a755da6e35672a12aa97bd9294dd690b1445fe751867692966b0284d54267294ed0aaadd6a22a24bc85391fe3fdab2d554589aa76a5f0f54855666ff2d64a5d6a10bdceea2acaa697a7f0f165355ff2dafc4c55c75d66be585578c883d444b9514ed3784a0261bac97b1d57909572aa769ab295654d0b73b4d17fa0f3d13d83cbe1e43de222ed505dc25d74753c559d63454f5d9e23555554883ab6bb2ad8f3b9685dbad013c40cdb3c869e84bfc89cbe7f23 (by decide +kernel))
           )
          )
         )
        )
        (br 105
         (br 142
          (chk 8 3 2 2 5 18 0x1571dec70972dd4a56ae490a5a3b6ab3712f798c5858d4d4ab929e79a2a479da52cdc23c535c95758aadde4cd2f4541d51556bbd2347d8e26c8f15a47bbc478c723e6e77bcd3f09132284aba79212bcc779a1215257c544f8babbcf38a9ab091d65b9e63cdaa424ea9956c0456926578f34246a9da42a22c71338490124cbf23d0a78cddde4050927e76a12770ef4731c53cc37997f374f8c9a02f354c6c1631577858bbc9f529aa769373560278c5c96890922d523c3b91eab4586ad653e2fc9f9b98e2428bae499136c7142b70b92444fa5daa285654288554ab6028cbdc16f474ed3f28e8f1ab4f11948f169bdfdef131425b962284c72c517459de17e4b26cc72bc4983fadd8f175689b2ed1706aa6cc384a2e4a48f2e9228b529792948d11652c5cad548934b53b07 (by decide +kernel))
          (br 158
           (chk 7 3 2 1 4 15 0x51d37090dc52f98c1c98c5c7da430f0ef176992b66288c043547da8eeb42490b0e22212eb2b37728eacb0e2e45c7da2eeba6856a5d371aa3055a5fc5cf34f830eb275c5e72354ad20f172a488a7d0f15339978c391c547991b4b66225e9f0964dbbe127b852c262e096852ee1eed10187a3e2fdf6b59118b8bf17e77a14b71debb242a9768d5424f13cc8b9e29b9e69f48e2b3b (by decide +kernel))
           (chk 9 5 2 2 4 17 0x29f532ac3ab1ca7cdc9b8a58c8b789bdd1b3ec306b28ca62c31d6848ad48456cb62a0b763c25da454ef11e80b0cb9a78ed14a76adc8ad9e6228e8fa9ec31dea5c64999aa8f91f98c1cf71728fa4301a6bcc83a9e1494f98f0943d4f3c65a3cd093ad132263ce12ad2950f8a83cd36b1a262ee1f0912d7ba273130ddb2323284947404b74262a4548ac264616f0f464bb0a5908ef5d90a8ac24295de51df648def310b77bc4ddb3b113ae818226a94ad1d4c384bb50790aaa29ea5a0f31555214e50f8a89743c87c5476898a76fb4569a3b6bb951da87d544c51376a13651098aabe332f2ee2fe12a784d9d986426265c8b9232eb2327ba66969e3312328793980cee9a2fc879723ecc3a78f1406774d0b9b597e4056f5d0b98094213e2f98d0758858c2532142d557ab4ac8459274d0b152e9aa113ead46df6284ad8794d83a942c4bda069a78a0e17255d355a958a9131378aa629692d5fc249dbeddb170c73b4a50ba7694f45a5c9d942ad0a6d3d73670b2b595a9dcdc4c6d697a3676c5c4d91575875c54ed30d2a9d8b129458bacaf30d3b41c65f618e45ed6a6a6f153b476bde1e26e264cd310958aa634d2760f2925290854cc509ce8a5137212144ee42b4a52ad2c67dae95913f98a26acd94a5a76294d51ab31c89318cd7477894a95378a9529f9134c4c3226a98d90987d55da0fb4db54752fc990eb244a97d9212a60e27e9d96d372a62aad26e2fc752049b2a5aa3eac43a9134c48bbed092adaab99685f0fb4cd7247bac58cec4f95227e76ad14a9dbb531a68eb3c5072bc5594aed44d3b11 (by decide +kernel))
          )
         )
         (br 140
          (br 138
           (chk 6 4 2 2 1 11 0x48ca392ec30ed388c751e5331252eb246a3cec27cc7769aa96a6e3ce765765e32e470907d9a2eb35cc7949db0f (by decide +kernel))
           (br 142
            (chk 7 3 2 1 4 12 0x3fd1128496a7e79cc48b8cb30e5aa7a7f4d1e256c76cb4ae916a79db3f7fa6634463976ef32c759fe75356135515b4dc919764a5d676cfdfe9989ddd55784a948b9da99889cfd33baa12f713a5ea2656a221fe9baa49f34444dee84af4ea17aa6a62f72af094454b65 (by decide +kernel))
            (chk 9 4 3 2 4 17 0x31c999fe4849db2cc4639e69dc24b4a2298953170955298e54847e72eb31d2d8ba9e51e7e1ff9518652d3f75a95f6294a90fb52dde1e1d6a7a7eff1d65f98efb9d8529537b52c969d6fb55c45e8649c3e634d12a25d3921ed14d809355523fc8da84971fe42449c84fb4ba3646cfb9ca947d9fe499113fcd563a6614a2b4cd2e4fd1b45aa586424ff4fd332663abdc595ee3fd65555314bb44c70e232d1a3dcff1ee88a12f3529568b14a294f389a22a95b87da1e7ba743a96e97574a95f826c95909478da945465a94a4287a76a10ea6a94a5faa40c539619aa41a473f13f4a8ab25c96907477f8a598bec27cea28eef32c9f529ab095dbb498a763c497888bb769696551113b21e7dca84ebfcc34b6634d6a90f2969da369b9ee89a9a3bd3b5dd372962ed86aea135f1624ea0c4aabdff2d2624ebb6ca276fb28e9f897778bb2c5fe1deadcb6221ff2d4ce263ecd587cc43fe1e989e699e06aa2ec951e67ba9aaa8a91f72e255217d8d149a5cae8fa449e4a993e3fea2849553467e4251e8352af44ec5dbadf6a7863a5c9f2463456e5faac1f52e4e87faf5f6558c718ef33ed22830f3aa9aa574a95ea365fa4c7b94348d1b7fa122a57a25d6e25c54af6269b28e43caac6c41a473f7f852d7612bb768f309d589773148490c24a922e3e85b12a6ad347fc866284af65aad14f908f12867251e7e20cef176eb7d8fb87a5230cab30afb09555bdd110fb9d9eebbc3dda3fcf7223850a23ed862ad6e3fd295da96ba5847daa4bd1422ec909234d3489d534356a2ff15aeb27e22959685dbbd1315b2e347769211daef2735ba695b5c4ed5ebfc51da37dcbc969133ed0f54dda3ee5f3b0ff849d72310f7fca6aacd (by decide +kernel))
           )
          )
          (br 135
           (chk 9 3 1 1 4 18 0x101444aad747fa46bb4e4485fe3fd09b293e48e5e424ff1ff2320cfe52d0935d392ec84c8d56235217d8b28ff49becaba5e4bcfebb9d8f717b552469d97faec852d89bb44c53b808cb2656b908fb559219eaaa3edda8489796b5478a5224d6320e41d5a66ca53344e2a41cb18939dbed332ac94c4dda252ed29309919fe27631e4255c7fc6d562e626ed16b839e22e30776a47151f6bd468a6aaa97ca446dfe7dc844f6ab11a8824d5a5cbec7fb2c83c4c9daadaa354d7076aaccb46a223b536ff2d63a99a8ac0446d370796d7c90a023fcd54052dafa2a1567fbb41ae53559971791859d074ddf641d771145c4b8f6a88f18b94e663b476951356a6ff1da6acec3ed2e559e311404524af2f5f665901445772d2d675ac64d9ae18e6baecfbafc55262ec7f9db2d41c97c550189aa44cd0945d4a152cb2fc3fd9688c5d33425aa32d8919d6aa9a4cc850119a1a4ab6a9a3232aa15283a2cbd6a8d52ad8e9bc4488c5e5a17f7fa5cab24ca922232a72b28ff484a9529076aaedda0ed2d6afca47935577078aadc7885497afb444f10ff659765b8cb88b567a3ac2fdaa5c93b4c58f1148c63e764995e66c5c78b2e2a15d3c62a6aae2a8a9b1148e420cb9ea0ea6c45233feaa0eb652d63feca4f98d6a95512ad5455620ff66c694dbed8f112a7239688ae2d1b4b426ec622e76fb3dcff769151da29ace4c4ed3351b8bbecff117223157dc044fcff1ff677d91580cb459cc7b1b555743 (by decide +kernel))
           (br 85
            (chk 9 4 2 2 4 18 0x85554a199b3f4f45d45b9762ecc34b95ea516e5498ebfb363b214e4294bf4de3a4ddda2fd773323a17f1d4695245d47529db1b1495963a18f554449545c8e89554c6d9b2d23677aca4a97e9b8639a32191ab4b38779ff2d25b1708b8a8b5907114565b7b638ef14388a2ac3063a198630e5a5de7a454671fd271713a5ca2a456929e97b546534706f1fd87378d94309526e22455118bb355e3549bace2ee8e3be7b2d12d4f59b2112e3458e9ba2cb194718e8b98a4631e88a47435ee9e57ca1c8c5dd1d9a48e771513d63d2161a6f1b9f8286c7af9fe9bc44a1abe29b432a551889fe444254d145537430ff88972a996d1c4595f4451b989ff2999bec4b82148b9bc6c971dac749896aed0611b7691b5692144465cdceb5513777a2e85196a522e6397f8e963237f863a6f1548d2d3fdf70911b22d092953707530eca53d37528a52655aff8e84bbfc7f8ff5ba86c718665d2ca1a3e3bc779437f94e9e3fd7f84cfe460afb19769ebec30e3a9ec6c254a97d84da555b2d2464dcc77d8c78d9fe3fc9596a2e2232c549de5dcef9e9fe26eef50e3b1b23a45495669aaaf0a98a9fec78bc043b9ae4249ba5b1d26ed549852c247f22efb419294044f602949da3b4ff17424425db21a892140496996809df1d549092a4a52056e22e3b4cda8a126719a116d529612b72a35791bdc355ee2371d22f0977abe165779531d255fe3bc25666ff888972de023b4f7406a22a24b4af9991d9faaaff1daf79b88e9de7b9974b0d153d6ebf8b629cfe4713 (by decide +kernel))
            (br 138
             (br 155
              (chk 6 5 3 3 3 13 0xc72529dbed2325290bac83c4cd71094189749897424bf405d691bbc12691d3d7257a7647431d5fa795efb2fd1335d8648caea9b0144dd6a90d584adc2e4a5768a1294eb5b9aacb (by decide +kernel))
              (br 145
               (chk 6 3 2 1 2 14 0xf31424599a12ebdd1d1764df679bac25df6bb17f51cef3cd2e51d773f0be3eced2c51622d3653d7661b1c61c4c979e61d6d554cfb1f6c746c24116eb84a024267e2b58e5d868c2626b7 (by decide +kernel))
               (chk 9 4 2 2 5 20 0xb1a3707222c74ec989d69da9f290c363cfc31c63bb507a3861d3ceb59e5225307458c73ae768d13375a9e16256bcc9b54c84a628363bbca591119c88a2d9a1fc5c962714866235498ca6c64a5d63ae7658d3b3aece3348dd1c5759e9e4a494c846ad55a7d367f431164188b063458a5284ad49c6e871713f88a52a797747d4f63858bae2e344c11726a962712524467e79c868697186b1a7630ccd1295295a8d1c62e15b2919ac79f8b3a533fafabc8da8e88849c5c6aac280a848e9aa2da5c4bc457245c972224baed5a1dab92f22e69aad639472ed825348099aa9c74d523668ac2ed1a2a3953266023ce22898a99ab094045e97af8a6a8f4f4c5632c73b2366696176961799aaa12a66aa5e872d0afbcd075796225d1d7794f45cd12031d2228bd7425d01759ae28eeb4c6ba2ee3aef29a8e8b66b8bb83a6c8ba8e14f8b9e67d26e9a1734d656022be0e8d52bc49da7a889011e68b8c3235634ee0eaaa234d5754a4a85555a66a7a6527e98a369eb1f4754c589725edd66391157c5c9f9d649cedf61865dbb51d4046199d25622b2aa62ee8e9dbec98bc65a3bcf123e7798e1c68ea988b2bcc38bbeccb11d3c5e67592d7dc05134baa4a6ac2a98bb769aa1e70921279952cd354638c718e75848a9336026a96d2eb71f65d8fb3bcb7139079786a86aae696aac1c1269f98a76fb32c7db0dda50cef1f63eea63ed2641aec8891612690a85766b98733212a190661cfd9a3bd3d4bc6184e6ba5ecd8d8fb47cef4ed2f4a5d612e7598c839f6930bb31aa5171269f1de5da0d5abf (by decide +kernel))
              )
             )
             (br 137
              (chk 8 4 2 1 4 14 0xed176ae86aaa65140552106ef1aab7639a31d10976a3b3b1ab171aab114f59eaa23a88d547798e8b8bef22b4bd54c6695a475533ad54445fe959081d63aff4249513f3fde684c453a9723a34466c25011a31d182ed4d9966188319a30cd18e8c176a6ca7907425da528c766aed423fc30eaaa4c746bc24eb17a568b73cd09aa888c852a3cc8ba0ccb4ecb479a2e16cff4dbdd2f2309330d55549076891b3dc4aa0c3f96ecb30dda2dccb30e4620ed555476d449d9a35f0cb90a02a92223a888bcd09aaa5e5b37 (by decide +kernel))
              (br 145
               (chk 9 3 2 2 4 19 0x1d73d474c733490bb422e66cf51d758ed47c75c5dfe972fcb71aa768ed6383acbf909e2d153d073dd018e894a7b393ae2e2dcc755c4f5f6689db3f1e34b88a2c83a22404f74e5aaa7a3a1d6ff68888c854b4e5da9b1113edd6799da234549628b2dc16f17759e6ad9da63cb8bd3acfb1d7113c8ed27b119f84fcebb0a971119a7dc1eaa3fc75354eb3eca79e6758fb565311e6c7b0c46ca31cac8bd909da68c1ceb1597dc5c0ae9b6689b27de231c63bcd014bc452b2d0c725d166053617b6527e7ba956e2e4a4d56a25647f9aa9b17ea5adcaf9061074b5252f2d759f7091e616f09212d575b2c968a518e3acc796af690bfe3a4b5018b92d31d018891d3fc9b3ed51848acafea1a12fb474d73fe7e0bd2c5168d2a413f5f5e83754a6e0ec31da53cfb20eed4a6225e907849093fc76a3b071076a9da32d2e53c95789643fe0e75b0483ca442521b1bec7d8ed4760e3eceb2c91d6093f9ecbc55e0235463beced8390784d45364ed1d3b46bd2cfb3ac4b6aea5a9e7dc068603f7fc75113eced0a13b4bf838c74fd437dcb4a7a5b015494f3accb344195fe52a856ebb (by decide +kernel))
               (br 155
                (chk 8 6 3 3 4 14 0x14aa4abb093dc5fd0141e3a57e13211323be12a3c6c1ab1d54911a8906f10ea6a901548cd356428d8d523488d45e25556519a3be12808b724c3ea2dff7711d446aa4ab5d2f2d0838ba1216263a0c5ca4e221db1b23678a5284b544a643551267f9215559a7fa88af222ed35490c6ebe4ec8ba5caf19a3b5724b55e9354bec2f6128e909109479f6d559666424b779850add5f3bc5b9ab093ed1b23b0145d2623c57101abbbd511df1741baca7a2e888ff8483a97e4f9ab093fdda2125791a7bc751b45d4acb19a768ed336aa528a1424bf3c50141c42501799f683c84336aa76a723b4f396c6c979da20eff3cd2f90a5253e2f514684b5e68dc7465a2e2d6a1839f6d52428ed546aaaa475a2a8c4552c3 (by decide +kernel))
                (br 150
                 (chk 9 4 2 2 5 17 0xc776c24f3025dfebd80ab276a545e8bd1aa544a96184197ec34c9f6ff83b1284a762dddb2118e7995f1de63d1d8950dfe51cc7839317894f332bcac6b4ccced50ca3976a599ac4aaf0917e63c1cea2b4a9274569525cc84778d2bf12176a842a5865dc1c1856f092865b95250a0eb10ef34bc5aa80c743b4af97ec38e95f3c457cedaaa931d1da354edafad3477fa031b16e3bcff2fd0713afb5e87faf51b3ed5a30cbdd6de217ea90b946ddaa8ab6bd2125eab4ea41cc318e9f9075cbec4cd16bf3225c9daad996971725fadc51cbd31df665bbcce996adaa5aa296ff28e9db551b19a7f2023fcd55768eef0c73ae8e7f8cd3fd447795e58899a6cef9087f2bc7d22d3af11de1defb54422df63e9e6ff4e8a8bfc7f3be42970d57d86a9fe7b2c52ea94ac443be667d875bbcb7418a1444cec25962a5863bd592a42b4b9778fb3c553114ac5c3ed2a564ff2a454a5c4a8aa3ed52756685caa2fb2fcb717e7dbbc4cdf6a96a8a91fe4ba543bca97db555a1e6d53b4334ad7fa12544ed7d8d530d7f114047f91130d7e7dc1e4255d432fd1141ca154c30ea653d5a668ef5485dbfcc35f8ff509d63a19aa9bfcf741c52c7988d1c1964a972ff90a02a1152334bd355114994b1fca961afe3765 (by decide +kernel))
                 (chk 9 5 2 2 5 19 0xc34cc52a849ca531727ea38a3af6a7d551b5d996274a546c2e5ab354c758e9a8dccc529de99a37472ba2e69a8dcfebe18eb9abe779311ed6c342b92ecef9895f90a9432d32855494f29626d875f0a5b0d17a6aa477d76024cc9fbbca6aa4a7a664595f47d3354bce2247caa97326677d36524cd5d98bfca7ab2428c72f4ef6ac04b9c5e871d1de9095b484cd2f4ef3463a1aaff2d6afca60e46cb9a436b5751d2160212ea38c383b54152d53358699a16233d0ef9c8a52c6528f9310ff30d2a5cc6d1f29e98aca055225367999a7f1113b19623217687fc5d114ec1173f46e22d5334acc244860e8b95984d2445cbd5354a15a619771b6aa23019ebec998a16197609eff3dd07624a79869ebc63a7d865976ff41d1120e88bedda4cc7f9115353d3ca534b2024cd1745a127b93349bec509097d91d26d0745b0ca199630c80da5739ec6c3ec49a6d3ebb6a86baeceb242475d65da5c889aaef3dc99a3a90c1c8399661c6ca6a7a3b642949073de36fbb285e9368d9a24cd77778eb5b8f1526871d2b69e9f61ab6346d1d5d92999c1c55e369fa421871b485078ec445dbb43fc8d3ac9d99aef2de3a196ef76c26aabf (by decide +kernel))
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

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000020000101080000008000000000000000000, 0x4200000000fe000000000000000000000000000) :=
  (br 139
   (chk 8 4 3 2 4 14 0x5d490a324a58ef5334fd2469bc3511156419a634c6b2ae7e3d69e28d33a18ff3ae6e5c5291da7aa355390dfc559f626729485ea5c5fa3ed49829053de1a1227ea1af76588d2930d415d7470bd4b42f61b754a9952f54a34c53e4e99c2cff0ff99a5a69aac54eba96bac7d9d6305194a8b12949d4794f465421f5127512d465f64dc77465d65f4fb5261644a0c5c8852dca1526baba8b94688d96a460b3920a2f5059ca6290a230115613b4b9c90599a4230cab96919434a97b8ab215de41482986bd34cef14982aa6163d5054bc829deb733482af5d64cc3ae0aa9345971d (by decide +kernel))
   (br 119
    (chk 9 4 2 2 4 18 0x15b09d255da4ccb490a6652d330bb608cf4f8a9152f40e9428a8b92852a870bd2b52a9d0cd4a9db2115376d165a4c56153d391554e5f686dac4ce1b5f69875bed0d091515da8acb4b75593328a99d3cb89aef73cca2bfe3329119695795d8fb4653605ecb67f09798ed948bb86838aecad0bb86ca5a72f2727587106bbfe965b21aeb518a58bd455a24bdda90ab434a5e5b962913cd363cd2f25eeb7d87f96cf31532dbec8697aeb0d13b5467996e9b4186898e58a8c28dfa86d0c3f5a2b755c8c3aa7e2c4b9339331c4f216268a6d3a4e42ae7e98c8cbb0ed98cb44eccdfe8693f53d452c4bd2632d48dee2445f572769c50d2844c9423b6629d6985ddeca2bdd433cc2ae7e759ef230467bb4c69a96431d2322b33f50c4cd21b399a530b68329e97acb190fa7dc8e2a5e852ccd23264ab8ea1b0b08e9635f47e463ad1d97a4e172f7425210ed91a331d17a2f4b94e8ed90cb476a4696c341d65a91a12b79f8254a52f49c2aca32ee5a2ee4e595233ee433fa7890c74475a24c8eb2d3eca5a18a29565e8335c92d5bbb69711 (by decide +kernel))
    (br 144
     (chk 9 3 2 2 5 18 0x1655d53f51443dfe4e8cb9bd1cb08adb28c1469872328e5accb9b9a62ad274de470d27e9b93734c9baca8ac668e30ccb4dd15436462ecd73ce5a9528e26e869ef4735d865696ea90d72ed0f4fddaaa89b8685330c43d366bbb65a26d1f2b4a74dd461658cbb545a39453b45b9da4da3298a73651eea1b0c759368d1511f92a8791a618a330ddb2d91af47a9374e54fbdaa64dd5f1ef4f1eb6754cee8a86094285142328d28a9eaa507f5690a994b491a7256a1a4361e96a344c94a46a75a20c6690b97aa1e769423b62a811727a8ada78fe8d22b450ed45502348af46b343ed867b8d13b5eaaa95f8aa8a5459aa54a8b78a3469877b25a529daa2bdc2aa87a6e5afb5e90d0c21e49d46bd49188d7da1e79a5479c54d363ca4a1852bd44186b32de6b718618cc3799d68d688b750ca70fe5ba9f2328a688d73acb57a2747baf50d2babca2a5294e76c3c619a32d4d899932b71761ad6ef363879d54555459f867ba9d44de0276c54aaa8b2d186f717268936a5548a93ada71d13f4a61a849f66987ba7ea7b0c7bb4d338e8fb8aa330b17a434bd42ccd5687ba38d12663a4750daa8ed2eb235544db450d246ab428ad2dc42d1da2aaabd2467db44ea32cbd23a795554a3232d1f755334aa96e752aaa55483a90b65434c326e7f9a71d638cd1e62f4ed102cd3f8ed54cb4555f655cdc668d261a1686c8d2b11 (by decide +kernel))
     (br 99
      (chk 8 4 2 2 4 18 0x27e3f5519ca032d51d1909b20d1f3326214f6949d5e96b5fe0a4ccb496c7ea699bfc9c8c35265a8a8bb22b314dc939a319a39fef310521c715dcbc689062ae8653ca720d46162bb7d8969dc50d197da0c53a8de7231377d8f50ff3725ec2af6f32baa48b74669643686ff9683153caacb414d36a197614d56fb4be6657549938bb16e18bfd153ec4de5b1911a5ba470d87ca43067294929968538fa4cd0cb724d3a2d92d4fc8fa9e53bd54620cbb1192dd7635cb49695b1579c747fa4e23d091d45da12f3176ff828c3265274bc918fb1aca32ede67fcfcd1969551d5338e84c93b2d86c4447a3e9688f47c7aa44ad94a22d3 (by decide +kernel))
      (br 84
       (chk 8 4 3 2 5 15 0xab3fc4a94a5ec8cac8d1919ff311023dcff58c3491a7298ae30125e87a4ea792330d3349d7a21e9b6154f5144e91a75869a3051337f9eea2bb43fcf3829377687dd54619fe5ba17059f965555453b5055ec642b49147e6642cf32f4d1938f33ae46514ad35d553463298c44204fd7696212aed2c5fe30cb112a8708f26de69d145809aeaa9014ac344ab4622187555147eac4ed13a68a1b11918b71f701163391362e49b80af49cc34d12a2999a30f82cb479a0230d4f4cd7a8687d13a99344bd17ab1a290d2f4b10fa3b9aead186a132c4e95a2868ad10c3344eda490d9795a9b3a89fc0448a02244b1328ea8d21a58a747fb460a23c9b18676a9f494bcaaa6288af47f8cb26e1e75b4468a4d4b1d186879e63b48cc15237d8b91728723d36404fb414669da71558579564c9ac0395e9b23e161dafb415a23b61b15 (by decide +kernel))
       (br 94
        (chk 9 4 3 2 5 21 0x13710d82d144dd867d951768b72349be0d4f187010b92daa62ed0e9b13f60937478874dcd7a9ac4799d6a31ae1db5f79a760b2d05793a575e675cb60b2709b3f4b78287551495424759a27da0305145bdbcc7d8f34ecfe5a2ee1b2f0fd49ceb53d33829fe414415e67fb0cd196ce4175fa80a1e594bb96cc49987b30e4e9786325e9b28c9d2c45d89b2ee7e3decf452a23ad543fe7ebca6e4e83368a565a1d4a8cfdf71124e5d88d4cdd626c878d621d777b7f87b2753715a75a14a5515ee3456d44505235f7291865d8a69789fbecf71587f9aebb0d65da0ceb3f8b114ca754cfb3184e98643d0c3fc88a132d58bcca48bb79953345d72f4d85320a2b65a98a5286a6d1a26c8313768a9f6529e4ea352f5b884a1cf3296ff2a6f71ff3f14e68cdd4723098bf68a10da293f9ccbc93a9e4dca4109be925024054a771f684d4e0a1f6fd3ad4f13675adc9f9455d8d6759494dcbc4267ea995a53d2aa391c2c428ea346f21d6f39b8aa96d4a26e5b266978b13ad01bc8eb9babc609e53f8289b93299af3552024dd8258c149baf268a5288d165a3dceb3cc689e4799363acb460c1479a4d3a1f4c38587fa6cb73f5372a69f97942d7286a6ec30eb4d9faa729285d3e471d1ee829334dd3953ef62529d4dece48d654bc4a68e98a6eed29694a4f050d17e99b39a98b7a6c3e9fa76a1d379f9313b47bca52f111aacfc949e688b465a4b5232667fa730525a48d5f9fc447f9ef2925af3a2894d9c5e52f2d93b534fc619e6a2cde3a4dcf728a8e9ee56a72aacfe1719 (by decide +kernel))
        (br 134
         (chk 9 3 1 1 4 18 0xf543cbb50b343ec147eac44148fa526b9be669d1698798680a346bc2453d7220dea235fa414cb4ea9c4e9ea991ee3dd36274c1469a6ed1fe82a2a21e82a84879768526ead1ea9d94929252eb252d79188aab49d4bd05968d720b2d2b4754687a9fe58a6e8aca672d113a7a8714c83da84c10de3e8ea304d29d8283dc3d3747cd3768c1274214a3d7c9b8795a7aca4879fe75c7d1a3dc7b9feab34c68a124a55a3051a9b20abb588559d7430b975b2e463f65e10a7aa0499c14979fe7e9eeb10f794a6616771fe8284cb349d40820cba76ae291d1476c14998f73ae8a853b9230eead16e9d1fe82ac44e8ad2ecef2d3ac446595982a463fd0f2a6eba1abe5ed0b266eb3dd3621647bdceb6990b3dd3920ac14051a2f69fa46f55150535da31d06ba8ef79486b913278289bcb51f7f87fa9e7a8ba3d4ff58ca4378609846f43dea51e9f059990f1335d93a5cc14fa4a4ff35cad5389b34cf749c6987643eb249c9b3eca5157686522430982ad20a7696253c3cac95a7546860a9f0524e8abb46095a8d25e29ac47f9a675a9e46136b92860235cbb1d7450d75e53761a672d0eb3dece9fa5aab25a75c8e2295 (by decide +kernel))
         (chk 9 4 2 2 4 17 0x30ccb2dc3ed5e5bc143cd96569f6a53ac56ac4415239b85d9e7053f4b13b68a566728107ecc5054de3246672ff1121af3326f194c5da569314fd057f8528aeed1daad2c415dda5895a9591aac30e32205365b887cbcfe4383fa9493936c12ed0a1fe33d44f70c64dabc4daad2a13c99876a98af2de1f0511950df715137829dc7ba4e8abd4fa48d3724715569372ecb70ce6466693a9e91c14b6bd453d3957c54ad36ca45d66219658982fb43e523b4fd91865c3c6bc9e0a848759ff3720a58aac439fb31065c154f2b6bab2ca5398ca34828f33f52aa991a4544cbd505136768f34e5ea9516251a34ad948ed1967dc142c4fe8c96e28cb746ca494ab66e4146ba52953acad0eb35ecea9a7e56c8d572d12d6092359425e9b91bf5623d54a1e687b043cd62f5464ad94a74be8665b8a5acaa2bdca2c9d2db39192dcab2ecfb9f86bb0cb72c496a4e3fc663aa560b1114528a4e5ea7d7f95a0d756aacf332c7abae6e2cef5455052b6523fd051e6b722a759fc16e1e949569b528fd09b588f2f50b17f8cb0510f7f9e675a951a1eab13043f4f54d98276996751823cceb2acafb7a953b1d (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_10 : ClosedState 218 (0x2000000000000000000020000101080000000000000000000000000, 0x4200000000fe000000008000000000000000000) :=
  (br 135
   (br 159
    (br 151
     (chk 7 2 1 1 3 12 0x415012b6aea767919a429aa354b946d423cbec80a0a4392d232ed7daec8d26c4948d9dcfb548f231cfb28443a191b51d3615f1b354c746bcc5f6ba3c9f65694746da23ed1d41552eb0b731c63d9d97598a648d4731d362327aa1a4da1d4ed3 (by decide +kernel))
     (chk 9 3 2 2 5 18 0x17f3cebaa3a96eb3fcfb15179cec63adc4163629841ab4555256ba647f90263a8420dfea55b88ea0c871d66b906b70a60d9e620e467fa18873fc2dc811bddaa110f055488dbfced8caec5b876bfd1d415ae344f70bb304b9254d720e4b057582734754906af799f67b0eb3b976909522ed3b1f6a92369da55da2a48331c5fcee63a560a2ee46d315230a86ccc44c95ee688773f4d1112869a2909a7470f76b9477dcedda46d2d14a3f58e868d131c8698ea146852b450d4e6861dd531d10d3f6cab17f85daa50d1fb091432dd13251397f9d6d1918c712a5291a525fed11423fda24aa242570a68aa60a14ad14ccf7354ed1fe950d77b9f67faa48e9db3b8caac15a8e69947354b9c58439af8b1423fbcc415e7435d85c9ec3f96e6f287a3a588c9473d96e2c5717ec74d508969c155628f2504852550aa68e8ebcd3735e36455654dc8ea36d1236ed424ae8d182cb6b21daf71fb0551ea622aa91428cbb5f6344a4a5a90bb5093ec638b7bfbce761fc5c8a93547f799a6bb1ae33a86ab1e6bfcee46b31ee7aaa6868eb28ed32dcab1eea19291b436666885e92a54c94a388e98f1b43666d38293b5651d12543c6de646c8ecc53b1525ec8496bec56e3a9928e574a98eccdfe3cc96da4c72cc544ee52712bfe8c7e9e70917a18e5ca1b498e90d588b7a9c947e8ff7aa2a3f4f38491d92a66469b0b69da363b505475124763240410609c960a7b7588cacd3b485f62f5fe1fb1b4cca19f6c70ce8096c4092a68bac869d67d86893b432dd06344f6474ed90a348e962475ab195583baaca93ac51cb129533828c176c6da6109759ff054ec4cca97fa427ec74689f6415d6549ec54dfe3ad5382d0c75c8c86add36a7 (by decide +kernel))
    )
    (br 89
     (chk 9 3 2 2 4 19 0xbb3dd4b1da8e9e64e8c73ddea3cd1d54e32a1236ab1214368ea58bda967b16caba98cb16e462a27723af528f0d4847ed4e4a1e67b2ec4e91556a1aa12ada246479a3a6f1e6a723a5db4479a0b43ae91946df73919dafa725243b6be6896f1d1423cc8e862ed1d41491bdcfba9cb46aaa6919053d84ebcd9611253c152332e72344a9d0d4996c9c5fd1b3564231c50d396a92d5ec851b237497992d4849ca1ad5526460fd86a73234651b588b72fec71da539497eb4cd728f078e85fe0f1d484d53eea73b14a55a2a7e852bf4f39295d46d254c8f334d0753925575aa2ac8a9258ed24a5d75621ecbb15d8e9e68d9e4fb5e9750f65d956d13eca5d76b228efb29d09293231e653c74839fa96a2ad19dcc4596428682dab4908b68da1aed23283a9c55996d18e8839216aaaaed17f79aaa69a0f1d0f341e3ab19d8d13b4fb465078a82f63aa3b45078285b3eea7370f568896b4525245da6a85dd742b58e32e6e26c7996d3ad123a414ad2565a92d2476a92fb1a22b4d1a4c6d4234515131275a28c87b46d4f1d212d51056896598af4f23461a544ad46d3741c849630d236c710e63a6da72f25a2767b2f72f769f625ed1928f7868f71217da92ad4350541da63cc3f97ad131cd32b42ad4af70f7075b92524a8ad74094af5293ad113a3dd07a9af632264839e6d1939473cc8a8ed79a1cc72dd0d1a668c142777b48d4307246f70ed7ba2a5ba0b4b2367b91b2de962de4697aa7251a23ecf7568d3214815292a25a655ea0e86a653729 (by decide +kernel))
     (br 85
      (chk 9 5 3 3 4 17 0x10d354609725bcdc8cd0c3f5a208d2eb44931914868ea5bdcfdb386f29c46bf4a491b26cb7a3b06f763c747aa1a4cdda4cc50cb152e7250e6f671a21d4a72167296a66c726ea1a670d0a51da85b2aa63aff041936a1d74d129e3aaccec7b895434a58ee7614a46b4446552f7176fd8e98f53125a1a6e8fa5a999253b533c7875d0cb734d02d194911a52a5ad7688771829b1398ebfd8e3fc75c34d114e639ae68d652a1a31d10d3b912d33ad52183254dcd7176d131ea70514392a764b509286a8bac2c4b65dbfda20eec3a3eb72f343639430bba196ed131ea650c5d98ed124abfc3476c84cb4a85b99676a24638eb295a2769327724a7f0a665a6d53231497b94e24a6ad1d3728f8f54c4dd23b3bfcee09e9ca2a76a952d43525689192bc9b091569254dbdca8bfd8e59d5331c2dcd746b445396e2358e68a6e0a2b4d11f628f0d7ba6c4d8eb26c7b7bb4c2e9ee65c652b29 (by decide +kernel))
      (br 73
       (chk 9 3 2 2 4 17 0x13b5dbb46a9daa74944a57665a6476a2a929397b8eaa515e54cd5438ad9b8bb3b91909e3b9ecfd354de20e9bd4c6ad1c5d919355f729143356a6ff15d909831d132969aa7f419514052f474808a526d0141a0f53829531dc84bac5453132a0e52a42b9107225195792f52a543b8ff2e6a690902a73c8773dd33424fd2671d242d529299a130546af46a84e278b729c31bdd3675a3a3d441a64c1274a71da4c9aa95474bd12a893c8939bc5b996a7139a38872ddfe9b10a9d8283ca1237ae4991d6ad29c6588166a74ee3b4cd274bb1daff29c4151d75a5ea19fe771766594e60a55423fccb0857596e65a9d091824a8eeed46c34414bfacf1d4bd3637879a0e4a3550584866a6c3796ea14c8d541446de7251725e9773317a993b91b2528ea4220dfe9b16d4e46ca7574284fa3fc5b53a129b46b1c8092d4943dd3653d25f62ec24a9d829aaa163876d4c76a2a7da4aa19090119626cf697a3aa1868ad20298aa2a74cc539da3ee2b211d70d31d1aa9 (by decide +kernel))
       (br 77
        (chk 9 5 2 2 5 19 0xfe7b3fd1d252579765bd29759e61e7677fa0c7b8f33fda33baf60df253f52db9bec969fa215ee5791b20f334260a8d17a538ee569621d8528eb1d2153b4cc608f27ecc5fe1da544a557632830c15290aa14b443c544cdff0510a829328d948a54943bc1636d125ab89072152594a5e494ff1ee5b8f5489435d0c6d18e92f11a345258ea528ad264629333236a72d614ebad34bc46a3b0782b1c92a5a7b93948d06468bd2bc57e527fa0c8d1e5a248cfb23492ca58e3fd253449791ac725a9c98f1b1a2919972982a5492a768a83da14954e44e9da2b50a4abde521fea1d94b71ed7a2bd774e48f94347d334e6ce7b82899a3e9ca37053b419461aea7329065266524e63676a1494a5b231db154692507675c141de52ff4ec1dd768a8c723589393ac9ca925e9a646b04a1a66266759ca845e9a73b18d274bb3b8c64cd39496bab18e88731e5f0d25a9292586a5e2132d4e4a7143259190d14f058e8b6a9d5f948d0cbd3b12fbd92d496ca9cca5f614a50d4f1d3ed3b20a4ed01525395ea1b2d2fea1a5b237f94b4e448d4ec74260f531fe1ecff344b11514952da992d4ce1a68c14de6387b9a2ed0ed2b4ea82c75421331d1592060a91c34a53b5a6a92524a4a74244a4a254a86ed4292d3ed713b4ea594cd4345d57a5dbb52a54c68cb5ea54c769e683ca62a54cf351c5565a8696f3ae2aa5ca42a90aaa9eaff18e94aa62151b234c53208d275ea8ab443fda28698e991ea8a9436397aa71a6a98e9294749d9ea8e8bd3fb45151da7aa5469aa54a3b64b21 (by decide +kernel))
        (chk 9 4 2 1 4 16 0x25244c8482895299f75360c6894a3cc6f2ba94a5e4b7d9272dc3455a57a4482a94f2871424e53b5785bc344064650e0a8116f2918e264a528787919295ee77070d156d4b27629d4d6eff5d94326ea18f33b6760ca8d94879ca47abfd62af7d97f20a7991d8c9053ed1aaf75a0c7d8a39dd3b3ee925b8831373b9069dabc3baec4192f46d5e63a561a4ec554f756a0f291db23076d1cef1d90b4c17e0e7d9ae03b978cd23b38908d19497286a844a922793b89489d5e8d14abac3fceefb0a70d0a52550d91a76bb01b5dadd062ec15f373b8f73b4874ac35a67f0fe3f5066983fb450d50850c1d5251c829da34c7150922833b894a1abd34c829f753129689a65e98c5088d264d1465d6345f6799a677176569a249ccd2ed323ed3b212022357244877272eb2ee1a3ada21e68ed1cff4ee42a9578892a50d0ee9107786b4c4e9ae4257a54bad6e7b0ce8d8fb3b93b26676a3b1b4be1a35463a34a526489908bdc150103bc152f63aa463becc618ed30795e9821a286d0cd3464eeeb11979ad6a19fe24b19234fd5ebed0617a68bcc3cd7a4a9a217af3474f5415d641529869dcf6a71fe2785ba3479105378f2af2ecee4c56f11a8aca4f63fc8ea0aaf11ab711a8aca4fe2123d9a2a11dc999aa4ce52791333b9ea2656e68a347a89e2347950d23167a3a86eb3ba9e1a2344a96b46bd5194ec869a28aca45396e2948950c7642cb (by decide +kernel))
       )
      )
     )
    )
   )
   (br 155
    (br 105
     (chk 8 4 2 2 5 15 0x11b28aa595635bdcb5bed2f13b8e9f697d75111d67b929638a73b52a216d5808aa98680c2c80a173b41829cc37aca52f9c9333dc7b9d77b46c9db1e3b0d25e15b153f4a79eeed15b01a490b8684a692d5444ed4365a14f839ef49434ed8eacc8e883a371d4bc53cf78e9f680ace9223af73aca7869071ef1d43511968b33eddaa914f4c952618a5c2c4751985d3d237b8a77588ec357157d5931e6623dda2a4537d8429da61a96f725a2cddafb88cfc425d62ad4b3ac3aaa63a5ac7ba3aeb41e521fdda4b5f620d7f51d014767641d0d424ed3ed2788c844b60e435d67d9db17 (by decide +kernel))
     (br 117
      (chk 8 3 2 2 4 17 0x7aac4c1689274649199ca44a5a284c8c7ac745894991879ac5a22132390849bd63b670999492947523868a5ca4a4c75a37b0af68a1a24629e3b0d09d8eb45295588eb04b943499add2621b1d4a45450b86ae453b350677252213234a61a2cab122a6bca5a24565e3444f404f78ed4c435aa688909a2aac74d546515469237d8994852334556a90932acaf23aa77aae70511d47c5b9629916f334261a404fb48c7dc144ca8d5228b1d11a7991db29564768ab168cfc6099a2d91d4ccfb578d14244ac15465b8b0901a9a3a8695d5555151513054996b09d82a4ca396af4868d12928eab55125290a3b477a953146b7abc55a1b51272bf97f4191d11d8c9133951cfd474248ea7333829053551d23b4b1567dce47ab365b17 (by decide +kernel))
      (br 153
       (chk 8 3 2 2 5 17 0x117475fa08bd0cee5bac29fa0dfeab045e86831bd56b5c2c8bc1c5ba2e53cad50885b44ff435177ea328488ec5c4f46485956ff7a8ab53c8b9174e44f4193f47c2e0a45d1983a8c474a38593947427ab54f0a651c85562422a63aab30cd79fbdc7a9a29096735c8ba3c931dc48561b3bdd56172f75084f2be0acb0a6658b647834521419274332d5efb2226ba0e4751114f3b511b2c84d1525ee3dd11415471b15a37888d0d062331d4a4f53ed4552ca295a46e3b832536b7ba0ec7 (by decide +kernel))
       (br 159
        (chk 8 4 3 2 4 19 0x919870b21660d8b14cd72167f88318d6f4b16d561fb0b59abc828b6344c34255f12b1748d562550d2c51d2b456af44a95aa90fd415a2424d15e9012b5393562e8309d3451782a32b31525e8ab4262e599098ca3e162ca96c14b2a42a117a545525b2a2b2aac55c2dfe23282bfc90a12d788a8ca9a42bfbec47d1e4e4f53562e4b482dde2259e46c7326a59f62988e9524aaac438fba2a32b3478f51aa8e966a148c6194a54e9e8488f6aaad46f716d50c5b8e8b750c5b425278290914693a86169192d415237dbcc3463a888abc19117d89ca235928ca1475e64045487f55c4441622f3476bf1b (by decide +kernel))
        (br 147
         (chk 7 4 2 1 3 11 0x4a48298f53525214447b8f5444aec15e6a996c88c6c798f31e67b922a14665243622cb16e599472311543546618c32a2d116665abc2796668a8e0a45456a0230e730d1053d652acb44598fa68aa5430b (by decide +kernel))
         (br 141
          (chk 7 4 2 1 4 16 0x1510d131e0f431013de3aa912d79bec2a5e62db4f544a895e3faf5866595f51c9c8b6a3ac75495e7ed3c58a867ed856629ea3c1c5351896a3af351da20fed16bc14a79ae4b47ed1d1d82aac2a63a2cb1d4eced55a8a444b31a3056bc349687bb551d1e6769ab770d1afacb0750854c753b23ad7558a935e222a545555f721 (by decide +kernel))
          (chk 9 3 2 2 4 16 0xb71528bb5cd10f56892a54c2c30e428a8b342c669aaa98e83fb44b35888bbfd0b94a84969faa28d13f5152cd091ff21212529fa859febd27c649ca5a30d2a1826593c859567f54da21063793c688de849fd6620f2d54883294799a283cb50b1e7095ec14a491d20b4959c7241d192acd7908d18a9073cc83a0279a85673565b6f23245cbd41482aa65a68b265ad01485090b5c165b936bad245cbd4142054223a40c647f1955141506b383919516164850742c83a8646616b32166ba4280aa62a0d743272cb16745e86837dabc7aa322ca80d752112644587774c65a484416faaca22a70cd53accf308cbf4ac91d8bcb5467d83857b0cb114e4251e8d25a5796d445214557b59aa44b60a91bf445d2911741abe97437d88f2d65b2ba3d4d5596425765af312da88fb4b507455427e88ac1cf53f6334b232a5896454fd4b52351dee7650d56c712654d1ea183d51a4f2cccdb88b2a9331a3a023426aca6722a663cecaf8feb29aa2a6f543468b2e87291aa83c842b61b0b086ace171d508ed1f6b3474c74ee463450b0edb29ea90a845e94a4a98e7aa428d8c8fd23d935ac96a72409663f5392cf424e52d2cd1dc9c34b5b1c5451a8c8cb35727215589531c6898ea112b1923af52868cdbc8590d31d56434f5475428519686a42558952f4d13198f3910d50acd464b54b1da3b50b8ca468d11d359f665a8463aac65a16434fd55942a311d485864b521132a352d56476467db5552f7 (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 70
     (br 134
      (chk 8 5 3 3 5 17 0x1171f4d12c47fd547f86f24d4675ab456672aa9d5011332e46198f391df15949524a45cbfc8158aad2f0de2ae2e1ddda4a569253395fdee4fdd697a165549d9ee61a92cea723fca493ad30b2169dc5d065549cc5d2f15aed216b13a8c345e02d318616f9dbfcef0d261aac5bc2c859df27518f54fd514b543758575c57f2dc77405a613655d3c42bfd8e3545cab4d7276859d6bd172ed40553232a62bc93987732ae72a49491d72d2ae7e2ac7f28d0b34cff3ae0242d2d35d271825e92a68a8c1275b939567f16ec7272a4b4c9392953a7e96851ec3398bbad061d63f8d358ce4518f236a548d9019ca5a58aa496b1cd13ac14274c175a364291b3f9171073346d7a46da20b339548ab63a5e554eb918539d67ba6690bbc5767e771d67ba66639df3924280a0a58aa5a71d (by decide +kernel))
      (br 94
       (chk 8 3 2 2 5 16 0x556523aa2e809e66acb49cae21d6cabaa1226c61936c70994d95a68a12a31a284bac3eeaa4aa135915b2996860a6ceb3dc53a0e7b860a6d8e3453aa38e8ad0adb2c85296ac8c41e4e276468d9533cd2f48cd7619513ad273e92f5d62e9994935ceb46d338e9490c21bd867d9a2f315e4eb5c52553c79f6bc94943c065a3eceb1fc8f31c4e91e63a93510fa4b51d578d14cd4623c9d9397c5798e31e6693add062745bbce12186d731c9c9d693923328fe830b751b465305060aa293a7f553de468b8f329f534bc9092142502d50cdaa9af29968d115e574d12f96e83126d7828c32726b95e99c145691e753de3b19 (by decide +kernel))
       (br 130
        (chk 9 3 2 2 4 16 0x14a9125a999758d96e2dd0217cb742d562c4ab2de3aa325a49d1b1465ba06527f92d559fcb68ff79919172fd1fa93cb67213a7514e91237076984796c6b1199ca46ff12d35c1d463cca98777f9e71b14646d4b799397f9ad263cc7fa8e51d3f7982f1951e8fbec41d2746672799ad0625a61a32ff2ff070ff5b946751335b93983a8e7da0d36464cd9a61ff8f3d6966b25e69c6c509a26087d29e0e69a6e3a46cc9a373f47c999334e4fda4ace4765a4767e4a646ff34d56c7042d194199632d5e3051999875d855397d767249cd396842d56a36894951d39272fb34c50c1d8e1145195e4cdd67f9f6559ae1165b395b4114f5969d442d334b6725b632834052b1722e9392f79922266919dc897ea0e2e453cfd174e8f34e4ae9e6a51e62675d9c9f4508fa8ba1668a46325752f4e446547489e69ccfe2a4cd494e48ce043e91b2ad1e65ac491a66d11fe63b4a859335ca463a2c5172b248d44918b19fbcd1d18ea990e48956d196896a72b945e02a9 (by decide +kernel))
        (br 142
         (chk 8 3 2 2 4 14 0x115574aebbd172a4569db213d43aeb2d1142778ad33477bf501aaa2a7a9a2ab156528b1345de274ef759ee18f42e7e7ba8c518ee58aaceb1ee9d1dab95487e9dea3053d95fe7baac7e93a668fd4294f5e6aa9b4558f231078d8f7948fd55883a9cf72ad175c9073f4988857b96d79142f52668b93222a745b9de7ba464ec858e46c5cc845b42c47a949d3b552d30a57b946575395889fbada22173f2c4d11de4c5559fa955226248aa5293bc77e162e4cd8e2c5713cdeb19 (by decide +kernel))
         (chk 9 4 2 1 5 19 0x15af70ff552ba56c84859a263a8e978c2c5e7284bf46097268a2e12979b34ed908758495a808aa9ab2942501152fd1aaad7d9624243a8efaa91784a42ed22eb11aa555db2955cb4426421b4b79d9312132d405593f4b116e7ea962e3f52d5553997a161de2bea5bde8e96aaaed94b4c45d5a798c784a7217254d54ad18696c8496c25daac861a127ed95555289ca6355106839522a4ea96d94a5588798f31735576a7256cb6524a5210b7519094a4ed30d36485094044194c9b55cb4fd66c8c4e5865589cbdceb919392c4c354c9d2ae5a23e51d657b8ad99ca4a1ac49d93953c7f30c0f642a9ab6a11f668aad27948a9ce6b32d2969394755692d309b3ce5b2f638b128c9c8753cc69abcbeae6ca9695b21081968f351cad15a7f336520833fca562c725afd4a8af2929cb543fe5a69a5e58b1c2dd2d76962d19f9474852d8bbd45494b1a220d2b5d555865686895234546a53555514aaf5b8d1142611af27658549d42bde69516e548ed3cd219d8f397a2ed50953b6aa6aca4186425092aad968273217f9e62a74b49ccd94b1c79a728b95a3fd293ccad63a55ea3bd6525555091aaaa443ab5fa12d8bca484922529ea63a5efd58c64295d628c94a5e85ac4cd236c18c867424fb969293ed2d46d56162fb296539daa349e46175394bc35672b915ab148da64a52342c932acfe3d49da32d51a63ecd37a87ab4c83568ad41cf54d8713d55610ead334f58cca446542698f3ae87aca52b2f05699b933cdf6465fb23639231293c8feb9304ed18234e4e61a8e19e0e15afb76a547da0e6ab1e4231ced1e69098f3b1da3b632909a707122fd0fb9fa5a699e723404ae9073bc799f73f6a8fd58c2d5315 (by decide +kernel))
        )
       )
      )
     )
     (br 85
      (br 159
       (br 150
        (chk 7 3 2 1 4 14 0x50d8f232aaed20a91b5c416ca76bfc4e5017b8ad6b96c5b8eb304c7474d1a597f555093ed0d668d1549053fd1d9c8b72c5233fd056ba747b91d3dcfb1aeed918fb3dcd79d91d7f85d946ad2e49d2554b8890d2ec8ea22ff3ed0154c845b8a2c750948dee829f664daeb320a1d71d35c92adea654cd7918b123ad549676414ad476b21f6d556469c167317 (by decide +kernel))
        (chk 9 3 2 2 6 18 0x159434b77ba02d51ee3564a53acc4cc844cc99484a92cca17ba1a53a742cdfa1529130c5bd7c92a774b7bbb4ae9da15b314945196f5f28e56a774b7b8a780c4498a3e3de9e28cfd6195599c2c8d8759775f50ca397676c951f88a161db472ec4468ed131e663b50b909250a97b98f3342e769c9213b5fefb28ec98a3c35d65d8fd2cd0d6b8b18e84e9fb4714786bacff42c75c766626cd350ca94344961aeb29f1514e929f68abf6730528e769fa3ac6b91d54dd7254248ecce0a0d652e1629dd6b71fa90a8da7170f73ae3a928f734dda4760a18ea18b7930a735e86eb34c85962638c777a8d0a51cc735c75a4a63d0c7b9254150935d3a56a42b7a58b3c94a74746892a4951d42dbc68a4a84d2dfa50c86a429524292a1b11294ed2431d0eda8c5c63acd9a5850d1a70b3ec5b9ded78a8c70a6518a32c8fb414fd48d1c2c90b3f6aa688ff509153ae0b1d20a8ea2f011d62dccd2c546d754868a0c2b4d7a1c54d34250b109859fe75adc3b98e548ad6890b2a4d34ac85762b51d23b2519b5524b0524a90a749289b42d8653aaa7dbf42756252b4673231fe3acbb7798e24aa2bdcc759971494599442e9ee59a0c69946578c2891668f166aea4a817692514ad1236b331e0a3bc6195f472b4a3aec639a259977054a88bb345b2b51d19a56a36b31fe9d0b33463b0b888599faad11746d1d82a75621d492933575257d9feed2ba928898e902a523b4514a449257692a58bf49993a9c9d64e5fa8e9112054b051da8e99a8f5484ebac928834e53a56bec75a16ef176ed18f0922e7d91799a128f6a882b1caf2ec539e428e46ef34c76b5c82c2e2b19 (by decide +kernel))
       )
       (br 153
        (chk 8 3 2 2 4 13 0x2ed39554859eed31ef191ee6bcb496a327d8fb858fb7faa45a51d7b8d73fd4f2ec7b9af291ef3b969435443bbfd0b82c343ac692c68e0bb7da4284d1e3247e5a1767731eff42e0ad119a7aa42176569a290c44ae8f54555b297d890c749111da59524756eff9684e89d215365bbfe0a53cff4151d8f8f526da6c71fa8e9a27a9aa638ed3f52a3f44a96ea59dca329da61d71d5244a91250e3339829594ed7f1fad75265b17 (by decide +kernel))
        (br 139
         (chk 7 3 1 1 4 13 0xfb48c47ab2b09974b2472121a6aa421fb518c9217d8545fa84c2cf769ceca992192a3b312469289d1fa75a94529de7eb4e3a1ef1d6a8d51fa3d1ab1924aa1588cd4765286ce45858e69886c75d6a7c149d95320abb98675a522a5634b6b9051ab755fd311eb3b8e82e5de8cb544aca45bc7463c147ba96669aaaf2a6eb9c93952d234ec51bbc82a3aeb69cb48e905484c19c95e9498f43 (by decide +kernel))
         (br 150
          (chk 8 5 3 3 3 13 0x202a5861b06c71da4cace3a35c54c74ed9d91d35c7dce54b2049ca92a2ace52146c757d6f1532191bdc52499a78d17e95f21b43475594c622a58f72dd3918e7b8f78ea445bae4a59ee8db5e763dc3fabeeb16cd31ee639aea39191559c9da8aa5a72f729f0d94bbc758a4c14d352d8ebb96e2bcef48482c6c4abadaf1f1367d8954c84d96ea1ca47bc8e92247451874b4ec8ca54a292a88aa64227646e3aed23afd779294ee1aff (by decide +kernel))
          (chk 9 3 2 1 4 16 0x75c6cfd222fb4848da4675c7d4f1fa608eb7da9e8dbbc475ee1db472ec84abf1f1fa7bc75de296ef3de423bc6b9ff4b34c59d8e77bde463ddf655451d6176c84ff44428e9669c8c779fe88b1ca5c76333b1f63bc77aec859ff21a58fb2927f9196bb45213bc8ca9e3628f151dc4da549d435215790b6990d0d17a9a6829f7471ea869f71f758d72b47d9252334524721a384aab48335e764663aef29690a467da3251cfb46523a299ab3435ee3eca5946f74347b91b66aba911fe7d9233edee33636ad1477dc549091b7da2a77a1abb08cd2dee7fa0b1d63ca4599ee34529759763dc3f68f4502daedfa75b44a4acc475d63bca9345463fd772191835d1d27a42f70b77792a8d8957b8d154a8c52ddeeb2123f5de356423bca93469675a36bb8c888c6cff186688ef3fe8684868d2d6f231de669fa8a8f78ec658e51c5168e4563a1dd76ef1664d89177b1c524ef7ba0285a5431cef8eaa42b4ed29532448ed4a90b4ec85a7312965993b30ca71dea3986a118f4b8eaaa53c495ee1ef47778efa7c76327d8579ef1d7f91b1fa8e8a8bae1b472cc8d966d7828f5484929ea9d18f0552c7aa167ba0ad31ead1948c32ccc71d6525213f58651e4af711d90bfd1f1fa162fd35d0b3ad159295a7dbbc5293a7e8fda8b464739 (by decide +kernel))
         )
        )
       )
      )
      (br 105
       (br 139
        (chk 8 3 1 1 4 17 0xfb3f50d14628cd59fa5e42e9f7f0fb4c64a525214a6ba3eceb588fb618fb7ed1ca7b0a29f25435716a8890ea434fd85a0e4fd2f2e5f6951d6598eb51a1493a5e9992f7da760a267052d2fd29248a8e29ca34a90aeb07720e0a6a94efb408495fb050fd82d64ad09dac959b5cb69628452cfb82a74d55290d4b6533920a7ec047798e598a59d6d51dea51ee99a15422cc5b3aca91462d9d653a153a1fb0b4b4c73bceb14b2b54f6a98ea94890b3ac96ca485a9696a74c74cc74b48b74bdda1eed50d5bece64a162fd3b546868d51ab39968ad4b4b798e8ca5b4f1527bd2e3b3b (by decide +kernel))
        (br 144
         (chk 8 3 2 2 5 14 0x2ca8aab50d212538c34ee1b231238693b48ca9465ee8d9f6ed1761d44fd333aa6cb756832aaad55c8ad4c83cbb4aac954b1121a3dd5da389512a4198e9915eb70af4c96ea15682b566992043ed0b33a3683a543d902a15d83b5664aab477ccc5dcec3dddaaed1d4a12aad9cca42ecad28daa1aa4aaed5d948a91aabb918ef76a032d28e4b4d556a163b47aa16d524694cb4769aa4a9323ed0742d0651ced3a8f6963b44ca22ad548ed20d0b10b3d8dead9386aca5239ca7430ca76a8ef768769d47f29c41a8536548769073dc5eb32a4839de599768318e7f4c8a73b47f1767bbbca95295f20e63d2d392a53b1d (by decide +kernel))
         (br 159
          (chk 9 4 2 2 4 17 0x494bb1337da3e939dea91428cacc7ba4a7ecc4a8a927e8b931e6646e724e5d625b774e4eb436b3051721c49d588a7489595a61a1a49952c6b183adbbc1ee96c18994daccadc35ee3044ebbd47758ed0a292a329683ed7542f716f0525b0154c744cd317d82c4eda8c94eb49d2d82877262eb8e8d5262c9a368689b2ee4b1d77d7c779ee4c9860b37698e61952f71de63892fb988eb1193b5ee2e5d7470b78ea4f5f928ed2b4bb15ac7434435195498f1d9987d9768eb547d23a7da74999f6ad96c444b5f67b947244ad2dcbbb28c751d3914f0d11e3d96e2744d94a96d755286bde3a644c8925b39de31cb747bdd1b1f67ba032d88cec8e8c347e724a9663f47bbec7ba2aa998847b0c992ce4e47409d1e3ba1a3de3aa999c2c5189da9675a8c435d6b72ee4a1155ba4f0b4ee9e4ed7f76c8c3eceb147599869104f2cdf686aec15caf7dce50e4950b30caf3ae4e1f50d2b4779669c9fa2a55afb539333ad6e3f5254cd8f2f (by decide +kernel))
          (br 156
           (chk 7 3 2 2 4 13 0x3b966d504cebac7a3ab23ae1b051477d8b38698f2f15986bbc7e8c5ac496d2505929872315ac2ae2409ee83a5a162bbbbd2f3ac5dc14f74b61a1770520a86a7486cb453ab6bb2916e918489d4b10b192cedee29d664cd5929d0723250ae2acd3dde4ec9b119588857ebbd051ee53acc82a16a9ae8b74bcc14161b1d0fd7da0ea5 (by decide +kernel))
           (chk 9 5 3 3 4 19 0xa7a4aef52492c2d053b4355de1de41c9ceb4e8ef08dd55aa7a9148a9ea955688dd3d233dd2734ec8a968395d1aa58d15ee275d63b64eef15d46df6494f57bb1e8f290f556a0a08747beeba20561274d50f73d9462ee0e454929daf7b59153b6bf2977ccca39474a5625c8589c5763f4ed9184653a3e94792b55153f58e4a4bb16776d1c7ec8c7ba0e594f7a3a36494ed91d24948f7afa175d11556c9d6731080d769699a0aa4876acc4cd49839eb559487ed542ccefaad250191cb4159b597680911afa9f27a283bc45052ee662ec77cb6462be524ad2eeab3394c344a49498f49a395d52cad1db4746c6aa8e0ea63d1d0e9b28e3b6127ea3c929234a6ca6aa9c4291b1d47b5fd5b0d2ba7eaedde858f53b50d1df234c47e982588aeca5315a52363d1d017bcec7e9da414fd26d232eeaa46d07a39093f4ed5695d5fc59d07aa87d49d774514f3b24a849fb492d65d9d63ad09264fdae884bb4fda4d1dde56cada127ebbd8e254872dc23d8e5994e8596ead86cbc34a96358a323c9b9d8a7346bbadea7a46f74ed4714f1b25b2f296265362658348d4728b3b7ba36c7a4945524a3cc52d25af741c22ab13dcfdc8ae34f2ba538afa9f5d7bccc48d8e5168e64dee5dcedde14f1b2bf3329f2913363cbe1b1d0bb8298ea49077790d2b64676856d7482c34ed3bc53dde86c747bc2e6624a75a364560eef26693d2477c3443459aaa32c4491a2aa2a4ab453a0a83c765e1da8ebbd1542d011724958e86aa2f718f1b9d88ca2aad27485a0e5255a574ef4e8ef52c76621defb20e77aed0d1334bcb71bc9948daaad12382c044ed07779013dd31a4c765aa9 (by decide +kernel))
          )
         )
        )
       )
       (br 145
        (br 117
         (chk 8 4 2 1 5 14 0x928d14e94b1d08ea7493c35a2b11de5ca1ad510d45562608d14364a5bca42dd510debd2a2a99fa5e525254b52f84c144fcc1509062b51568a4284c645d92a5295a2dd0d929aa84a64438d10ce8e115a38bd7bd0cd3a3e18cee2bcbd3665bec182a12f4cb26d1f279de26df6204c10ce86bbd27419050c1278ce8316c6b16ecb3b8b12f5052dd4305198283828c120cb950c9441bee7ea706a962a128e9ca5b0525aad518a120c82ce4868a3829f7532c54f17 (by decide +kernel))
         (br 123
          (chk 7 4 2 1 5 13 0x4abf4ed2f450aa43ce96ada860dc409723b8fe6b0362b51d35c2c85a1d4216d0b3167f21df6b3035c2d1959adc4951d85a4e2762ddaa949ac4255b0b0ed35a1725166639531d50a8c20c793b8a64052124296bb47a9831d0a5adcc3c89da8ec944268a7aa4a3be3aa524a4756677ac4909daa39e64e551524f392ca542494929da7d8c150bbc9297a8ecfc76c8450aa6329b (by decide +kernel))
          (chk 9 4 2 2 4 17 0x4e496a732f53c21277a99e747253070de253073fd427dc8426c7727884c1cd14a4ff1063f9668aa1305a48831dd47a996f1e62ddfea7a0ea190d2c85a424b5216aa1a2a50b48479bfd0d4387daa250bcd2fa3882a1a7f9fc716b8ff2a4812946aa1a7fc156e3b4fb4554542c9796e4492ad528aff8ccfc284b92d8ee53b2643986a190d2a483bf479a0ea7aa7191074b507431e72f20e8faa60fea197dec2c8a1a187e24351087432dde616e837fcfd762e4244829fde659d4f83aee96166bb3ec2ee0ea19e65b88cc1cff50cef2dd427da0c41d062d9f6a71665da1e7649477986549a31d4a4618ff68c8515424688c329e0f052123049125484ab483a75063548150c64284561f9fea3bed36c7186929e63d5da1eb4b31e521fcef2dd3218cb3344a98e8d131c814950d58860c2cf3404d78a828b3f7f9ea176ff96bb48b94e568a76196ed51da619aa4da163fcd59d8ef2de5a990ff42e961dacd3d577299089b13a86ac4c78492d107969077ea0441d47a584eb5cb73550b29e7eb314729d0b9f9a2a910b9f97641e5a3cd2d84af49fa0e2d93612a4db0ca77fb1c619af0d05bb5d093f69663a0f1782953296ef297092724268f151de83c842f5daff24b1708ba75159ca53051de609393b6422c612a10ed51539243517fa128a89d3fdae1a2b785cfe32a305b2c546243075d8fd3b6b635c146832a96e3f96779a0ebb16220c7f6ba0e1af3f54d774b82883a8c355e63bd071627f359874b0ed409724be0e7987a92b2d43562bb5090d3cc8b89d4be1280a1aa165883455294e432cb3424fe68986415094050751a861727 (by decide +kernel))
         )
        )
        (br 130
         (br 153
          (chk 8 3 2 2 4 13 0x1dd071512ea728353c42d07b392949d1f3fee23ec7dca4ffa38ff8e8bb8db4416e4fbd8ee21ca19dc8ed9c59dea5dc9dd659d2f85c34839493fcc4ada28f5e83a6c4b4188f2ec43aa4a7a3234ace9b7d89b5250759ca3bee96c708ca1c9611e8728ec72bd363d85dd1d5f2bd064b5fe8e947545490b71ecde1771950aa45da5a8eaf5d6454565776710647ade173f2922e4eb4b63a225192928cbacff41e7317 (by decide +kernel))
          (br 156
           (chk 9 5 3 3 5 15 0x30d4f17767494579fe75d449291941e4e96a0c7d92f96a4e23a96a852f17a8ac64831619695e7dbf4c697a7ea5a97d448dc9ea6c714750edea594b51e9e2a5473f50716e7ec758e41d4f1fb4747496a3a545d6835e8fb31d732dd0b97d246b94e2848342c5089d4195f59449ea28483336a710692b5e8e2ce9e978c77fc348594ab39fe25b5942cd73fca5508a9c9d2f2872dae875d44b11fa24eeb35e8ea9a0c8e97352dd66ba864a56475977472a692aa28ca36c71478da5e59e5ab37d91b23641becd723254a2a939fea10de56eba92a8c8ea322a50d929f6eb53842d8653d65775cd5317d96acefb14b0ad1dacaeeb9aa6a32a67dbfc8e927858c3d4dfeb992d7da869f3f1f64758e978599fccb9385ed8f6f20e16f5157d2ccb9696f51c47a8493a7ea591e8308f286a697a4dd641d274b4d514ccb29685a8492a5a5851941e16832c2cda9644896d848941bad4717 (by decide +kernel))
           (br 84
            (chk 7 3 2 1 4 13 0xfb3f451ea2545497d8bd2a2a9a227b31ea32ed1d759fb3f2363ac7e9d7473ba2e544b751486a32a8c6c8cc55432f11992a2a40479c650b434eba28b941caf95e799da83a54d51e69d50c9c9fa5e7fa0e54488cfcd143507c68d106fa5a867fa3e3b65f4916268a233f7985c84389444204debd80863a03a13463b2d (by decide +kernel))
            (chk 9 4 2 2 5 17 0x1af5194c6d0952d45286a2a17272864964eeb1f6202fb75a0f2f196978aebce8a294955d442b062a4bc608a3d2c93aee2b29176939e61f6bb97d15027f9451f624e4dbb543291af2f2b31d287258db44a58d18d9667594720e688d12f4ff43085344a752c8e65a6c294b38da97153ae5228b091363ce8e6bc6c7dbae5f491a720459d76528d94b46cd74749786bd2d1b7989d8eaccc894326cb7798b18eaf42557b013ae9235c43893a55ae8eb44b3a4e12abb3adae49e0226e3abda9cb446dae1bcfb1af4b109a59faaf0de849faa323a6ba12bb598832dc2cd3629d5efb474fd176d75e951445d613b25514a2906bd15f8db44688babd92a5e8b344b5c92bac8ac2e4e46cfd1fa8e842bed3a539e435cfb76853c9d3a8ea84162875da022ec5dc6549474f2bd0f3a2865292a2ace36d19789b1f67fa026ba1c5b1e68ea745ba4e4aa8c5d9674d9fa53c4eb5e4e5b9093b4d751acc7daa6d196cfc2e8c1546a6888b7798a8ad67fc6c8ca9e28ab7db62b4794852cfa61d245dd6723679bee962de9eff2028e91d3fd6e7ecfe5a2ec80a8e9b08323ba196bfe3e12d51e975d147a5ae73f34e8312280ace96c1e4e4645da337341e5ec7051ea251e22a1bad0b929533ad439492742e5e106a784f75c9e8a31cd749d4f49454e7eeb3465b0d0fd30c7f1fb7724eb12de962b27596f2d524a5c967e978eb0d17e9d685d242f49d96d663a8087594b5196725a38a349e8717 (by decide +kernel))
           )
          )
         )
         (br 140
          (br 142
           (chk 8 3 2 1 6 14 0xb331cbd1666397a53c449998d1bd767b98e930bd529a22ecaf31c98af55a9b18ec10d59f9827b95eb10da2f5467b8ad294f71e5661e58e8f1eea5a2e518f72b8d17f86695a6b26d8e514f5217333f5762ec51976b306236b1d1e911de25b4b57566608a72957a2960dacdee2cc99af5175785b136bd13957a4d8e18f112229166a744e4bb77bac2ba5d916e2275073fda23d4d56389cdc4d1598356729ddc552a1 (by decide +kernel))
           (br 139
            (chk 7 2 1 1 3 13 0x25298acd7f3ac2c4da989fb4725b390b37da721aaf52f4fd166b8ce58e51c6b9ee6aa16b33ed5e2f4f72bd390b62458e2955eb3568c70ad3b5665ed4c7e9eac3498f7296a53d47e97b3dd5a9c9ac4b27277b5492c2d463d4c175a0c93a4a2b4ae96a5e2b496ce49c93996a0daa3dca8bd4d54b4d7496524b4a8ca57157562a1 (by decide +kernel))
            (br 159
             (chk 7 3 1 1 4 15 0x59bb453c5154f18c44a53dd36378c73dc76c852d4bd66ad2be63aed3912f5995a2cd8e4d8ff3b52f5da7249461bb5ef47090d86967d86a9ecfbc49763bcfb9d8af2ecaacb4eb19a6b95af78885e9db210fbb7cb476a8c28ddaf77f87d9093ee76d5446168325a5552162525a38fb3d4bb978aabfcf53ed719d8fb12156a8e5f672ff2670b095becbdaaa1 (by decide +kernel))
             (chk 9 4 2 2 5 18 0x8726ceb2ec2b4bb94a775f2ca7e9ea08efe9cbdc768c79da529c9ea0bb1e536c721e5aff28a59d6b88849bde669c89b3fe764b49da8a31e66ef0c2f794d3c1e6d13bece1debfab4f325abb3ccbc529525990954cd14e4fd3b90e2746d4a44dae2b29ab33638d124ac74e6363343be6292bb53928a92abb297bd1c4ea36345863ee86a995311e8daecaf978ef7f8a9cb44bd652557692bbcadaa68ac86763ec18f617995ab8bbc799fe14eff9d8ad85c844b5fe31c96bfd7142dde2b4cd90ce5aa3d492aba54ca9a5f7b2667badc104f697acddeed15ad5948bb24aaac6cff23c2555ed524a35d5e4897509b5d9d71535525515df2952843ab4569254e856c552551bbc5b9fe1dea36a8d52b48f1669d94b1ca38ad94d7562a11aed3a0ea18a98f6ff42d4528e83b55114a4779214952934539a3929a199ede25b6511c33a3c9496e50962810ef51e52d120f21999474a5071fa1772927553839fed126617a9dbce8e4ec9d92a68d2dff215787b42d531314a69699d1c3b4d54a696252a399c4f3566688bbc49477cb539276fda5818bbd3999af43568e5e92d83c849d85e93e9653bfd4609e3a92aed13a7ec95390949dafba3a7209e9b23cfb16e96ef13a7fc85ee25242d293de96ef485d62742b4efa3a0e30cb7cb5fe285334b652d528e6a8ad4cd2d3dcf5948f73f5feb114e4b4fd51e963ec90cede6b895357483cce52bd2767b9252cb2d28f33ae9a3116395d4544e95b1151c66a2251ddaef13b210cd3d652c7112798af2ecc78885d94af64e83 (by decide +kernel))
            )
           )
          )
          (br 125
           (br 139
            (chk 5 4 2 2 1 10 0xed4a5313f41ea7e96d66499d77f0589aaa115150ca5317b9fb4711212d58bf6b2b8a5290ce501 (by decide +kernel))
            (br 151
             (chk 7 3 2 1 5 13 0x14342ca99f9a2bb2845e8bb928f27abac5daaa77a722b5012ec889e4a1758b32ed2515a5dd54f31fa96c05399f8bd344799113cd3a4b5773f0f254a73331aa9c9a2eb3bd9ca493377a862f5fa266ed3f6d2544ef424f53f5011d7311db49133769eb293c933425390ef75a3659ca543470fd599523ccb32a55ea7 (by decide +kernel))
             (chk 9 4 2 2 4 18 0x1653b68b111db5317356eca3128da85da18ef3213470ef449368388aa72521222aacd55699f93f3f432bddda3dcc724c3ae4aa915f929da9b1255e9ee768ef2ecf7344c74da0e221459fbde163b5fe0c766c44fd1da7eaf5153ccc488875a374742c50bdcaa9773f92876c6ceb1017ba0c31d9a791ef0b1d7471daff98d0c6a8eda88ed40552a19de3ccbb2425993f4db349f9ded506963966575aaad15a6aaa4a1866bfe4268dac3ccbd2b5dea893f41d66232d1ea9891e6449fcc68e8089fd2cf745479c947bcb453a971f57858bbd51109485dea1a0c90bfc4195253966495631163cec539a2166ed1629d6a8aaa6cef5e8a731cbb0d18d98f478a91b31cbb554bd4548ad0e4229c4955134723477594b245ee3d48abbc6aaccbd2ee7adf48a97a90915b2d555a242c750c63aec8a8f746dda53cf7aed1ca19771db1b1eaeba3a74a2953909ea63a36162c7163478a95d6aab54250c2c5eaae9de6a8f58fa2ac72f652d3b18eefaad9ca2bde5b291ee2ee6aaec7b32d1ba3945344908d5344bda28bb9293f96a6ca2a8ea9889432a4d12f5213d49dcb5fe484d10b92ed2618e5dd851e53bbc438ee2858e2bd7f50d474189d3d4ed34522285ee9b13baa8ed355423fe5a2f48abbc96a2ad1286a7ae2aac8536ad948a29ea7fa1cf72be17330ef6a8b1578c75a492ad31ba39012c5fe2b46a86abd53abeaba3d4d556a84569aa7fd54a98d58acb65250c5b29277d2c90d3c90cfe1739 (by decide +kernel))
            )
           )
           (chk 9 4 2 2 5 16 0xb917659c2468bd431dea868f33ad07c8b543ddae7987bb4b0977965908b33bca99f8799db591e676d847b95b2141dab3b0b33292a31c95998d73cc5da54799767bbbc3cdeb212363cdee41d76b37685bccc7d1e62cd2aa2bdc909da355670715a758b3aa9e6f54c84aaec3b52141c1cf73d44859a7b9eaf31e65ba742dc9d2cc954556568aba61ce503291da1de59d3dee60a022cd86406ba548d5334cb20ebeb0d332ba54bb6424a48aab49d68861c846393ad1121ae9a2b37ac745ba920c728c853977901548f5152d512a77bb6a61eaed9d91d2426abbc56c349095e954c9393b4bb0f576ced023bd4517260a542dd024cddc4c98f1d594c394bfcb0a522ccd114659bbca98e92a3b5ae9288690294ac2d549673171ea238eb41daa0fa56bd454dea6aa1b1521a6d948638b79fbcc7aa1b299d8bb1769cc35fe3d42756ec71aa4eace3a24b3935c68c762eb1 (by decide +kernel))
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
private theorem sub_11 : ClosedState 218 (0x2000000000000000008000000101080000000000000000000000000, 0x4200200000fe000000000000000000000000000) :=
  (br 133
   (br 159
    (chk 9 4 2 2 6 17 0x34c9185b69d24b90f569a9691aec988d1a4b0c8297a23ab727c8ebdc34522299ea5b5f96b23a4f9d6798eb3ceaa29b1d828a12fe2ad120a334b74ca12bd4187994c3b08f25e3abf12a09897528d15095e831e65ad1b5f91e9f6189930c2b55261afc8369cdc7892a2f4bf435aa344f134d4b7a8b0d3cc3a28869a3591864dda22ed7b2915d584c3a7a6f4582c7c548fa2aad352d464343d5025b8d328ede53b18bb9195547586444a2af5213466220c7983b424d12fd77053c47a929829e2d38f8f73ac688530d113e0d235f88ab44952a542a311e4f9e63cccd5ac2f52f05418a91db0c8aa1ad39bd9c344a923c474d5489ea3d5458fa76bf518f12fc9bd144766e97d55860fdac9595a54694aba75c7461a02aad1447ce60a112b0b0c4f97e2fd8635532a917f2169d6c5d9e645d23414c3c885d9a78f5c8bdd2cb4a96d31e323a498751469c355e2fcad20a4197ec320a8a94ad115d0ada235a845099a10ea12646f2fccd11a8c2963a8ab4c61bdc2493e1a305264d351abe6e1ef811e2af2c478929828f157d2cbf4ec439225455e9db4eb632617ea33de6eaa8573c4f7a5a462964fcdd018290548d765c4916988c849e268ceeceb3 (by decide +kernel))
    (br 89
     (chk 9 4 3 2 5 19 0x1154851d45c45d09808bd838d5475ea46c9d92afca4a2e5c501b3b4ca99214747ab45e24850d3c5a75b2a680901909ee7a90143486d3cf57890d2451d5f8f73d44190e489eabf928b9a0d8752c20dee3fafd874515e61892d650124a8a88479508f76988d95f1d23a4555a4ea85a22bb1d45415ead2963ad33c452aaa54ab34d2ba61a1278b5692435114057a21cc35ed4f264669875d09d2f4fe51a2ad11a67bd4cae98668a128ad257f371aa6b9594e8a6a95a25e8cb8be8db45012babd8e9098a959a2a2f0521aa990d59eb230c5295a7bb44aaaf69aa8907212d545692474913d41ce1a43692c3a2c8ca6a022dc2af09446aa13a57d65694464aa8b44344f38ed266f0f1493d4bf2f69eae91d3f4acc356b1aabd9b8fd9d8ac95f1d14b054542fe1a5eabb3b689211aa3c55e3c9ef3761a2f2908ac5e962ab0114d92a92a1879210a1274da839fc92a42bb14b5556e5d90f426b3495f87ac95091ef211770d45da61af0d41c61d1480d2c30e1a84d26472f2a2a4a42214bd485127a894a3a5ebc44764a7ac3c3c60e9bc8da23f4a7852d3d6128d4241c14f124ad38b9053dcaf26f7b08719c8e41a843f9374155e8d9bc90c8d873913a4246aa74fd5369211e7f28d7a29a7ea2ad1354619a2bd789371ea9d5443f66e78a52d18787aa6492a75a61a6788bf3c57a495322332d159092f29af124a8ab4e2f31 (by decide +kernel))
     (br 139
      (chk 6 2 1 1 3 10 0x263337aa02cb24a21ac34944969e86b2e7299c14809469993382899a5e1ebf2b299a624c47aa628ad9d4f51bc4b392e4050225d3ed3 (by decide +kernel))
      (br 79
       (chk 8 3 2 1 4 17 0x3d495294b1988a12c4bf8ad345fc445f9e21e2a330e6e20e7aa96731d29248d465d9451e287a949bc463a17ea366af44dd232a4b1519d6618eb3d46890f231d67bb0c58c557e2ec5f9968eb0c3e8e24495a8f830cfa5690e6e2ee5e994b91d10a2f65f232051a2ec8eb0d430d11e61b4c5f8b12b6d62a76b5ea122f4bf2850f21a889e6475ea28d118acdc919e2aca225ea2b3121a7aa3b396888ab450d11f86d14455a33114a5ea4669ce586830a52ab598eaa2978bf2e479123ac8bb2e441c8c894ab0cd18693754d093457b05159475536882e75d436b2a9b44bd82842af4cd2764ca9240a8d531d661946835f95346c66c34a950882a54bf69c94578952aabd86a2a335398e95b2224454d78a470d1971504b5f9969dc753222315475394c5a219a8ac8cd323ad152a1243cbf21e69c464b21 (by decide +kernel))
       (chk 9 4 2 1 5 18 0x7aac469a3cbf3341d4d720e662c4419aec3278c11da5c6a81ee0f535552530d062a6d580976a115e8d8d727a641ed6e578b1554cb35d252fc99418b72fcea9d08399a4a274a32c44fb389713c619bc54d02acabc40a8c3eab292a760a5a41aa41a4b539c876b3cdc3d50647d075dc1447e9f01508aa8fa9728caf788d70bb28ea7332644f1625d946c391a544751e8f955406ce18669946a9af68acdc999867e91d80d557e2b4aa9a6236031d5091d7884f51454c76a2d3c5da3a6b99733918c323a27d9c1473792a8a99d4c4cea6bb82aa43f44eafc52adc30de2af1e29ba3e65906508f515e60a0e1aae8fd4357ea309d4187ea45154342953a849e31d3cd4630c833cd0f43d9c9e20c732bd23095a694d4351a569392b56213af54963a52a8c5fbac3d57e8793b4c529b9a3ebb16e878af2ec5dafe662eccb918bf418eea60775348c86aa6a33ccc30aca963a7aa0e86886d555926f5d948175965fd4d0d92ccc1968727cbe0ad123a799861ecc36b8a4bce3e1ecbb0f661886a5cb71ec76d747ece1323d8975db5d07a98f154d1e06727b0ca9a8d7e5745195e1daa6254919d67993d324e45d9d70d2531d998af61d54879e240507aa884987857ea9409f0d54de21ec27a8cc35fd1430e529c9372e4a8afe6630e8b050895fa0a28ea72541af420d8752de643672182a3918976ba1e28e3e1e6a32dd1d47d0f1314bb5c2ee0e4b9236b8d7998d78484b90f233c5863bb389922a689a64ca8c87a1aa2c7c8694ad7a988eb54d121a5ca546ba9e5496e5d94d4cd31b3c8c8a9130f658b93349d14620ca34ca1261af488a3a13c8eb0e8a2b62aa910d5eb457e34cbf21279a9e3b2fa84d4e4b21 (by decide +kernel))
      )
     )
    )
   )
   (br 89
    (br 135
     (chk 7 3 2 1 3 16 0x39c349517e4f9514356f84aec978bd4247f5d87aa9d179db5c5ca2e316834749929e46142a7297179db2c62cbb9ea722ecd10a7a5ac65de6294a5e9cd9d3b9086898f4b4eeba1ed392f2222cb9297647511355254cc847898ed1a18bd2dca72a45da963c9024cb1c68a4af12aa8a99b29a485c57360d67a596c63a433b25b499bbcc4bc91a3a2dd4e446035b45d379da0ed3 (by decide +kernel))
     (br 130
      (chk 7 4 2 2 5 15 0xbb296b1a5e4b69e0fea568d74619ea52d7311d9eadf67929473d52a35e033f14a52d239fd0c2c91d51ad66392a4e86888e379fc68a8e961b4c7aeace65cdc5dace2bca8947372550112abec967ebd0c30a39f98e6b27e7ba5996830c72bcd129c2e61a7e97a2854e285a3538d850aa29ba9e965dc1d17 (by decide +kernel))
      (chk 9 3 2 1 4 20 0x47496bcccb3f47ebdc489a21e76f4b5621de83d563a3cd7b091de294af31cf73d51579c944957a528839df3b16d5b91a9c52e4614a928c2cb77c5c474bd799fa6ba2e91a0ec312d8a83dc1e9a4346a8d5454f3539a2254d54c94b1b29a3dd79a98a7455626a9874b1e6cb91853c6ccb1378dc948694a91bdc92af2f314a80c563a4050d2368ea92839a2f320f239d84cdad230954e4ef2463634677073d49ead6f794890d2ccb48d1b4350720e79a2a4647b418b6a71624e91d30d7a3dd4a4762a99044d2d3b485e6435df25888a1a769cdcc4a94b6123a88a2498a724050d51886c6e86356772314a9292d91bde2ef11329191d4f52f1fca49a33b14ec5a767b1a2bb0d19d8994753d5dc8cc3839154dd23044bcd076a95b1d12f48e0e568ad4963aa58089d8b14e9722771d14b259bbcc8c9724ea6e969ea32253a6f553d60f238492521cb924a56c048686b6a8a730cd12f2a7cdc77cb63b071aa8ea7aa495af3068dde3a2950d456468cc263651525121529778da467ac75ee48c5c9470d2370925aa1a46f78b9230d19d91d35c912b63648cd15dc1c8ead686bdc5c9ef1794a8424449cec5899a39a131711d84c4484a1c969378e8ef1871da2bdcd72a668a7630d27070738b8ce439332f0d183a9e8b8993dc7321ddeadca636515570d142692514d59b866c5dde30def1b21a4a5a2b39df3b292419ea3f5a2bb91afc8e922979118491152a522b4d54a69627d019182c63aa6a46889212429eaa71d2a32f48e124754f4f52353d2c7893953a4686a1227b0929e3b1b83883884bd4f74b7b9011228494b1b3de2e4351721c9142420c8f8ea9676d3 (by decide +kernel))
     )
    )
    (br 141
     (br 159
      (chk 8 4 2 2 4 14 0x1e38748c548f678dcc5d9a6578d32bde31f1514058e3fa3e6b8b98f246c14a124682b5c82c7d473711d86a028c86f2548e88780a9c80a1a5ca3da623aa329c8e9730d1e7095091928d76405e2ef21a41482a2268a9d1f61a021af051ae86a033d1df450a353cded620a8091e6b9df531af472a73b92bac78861c16d62f4a3c753b929a2246436d692b4c4c9538ea5291a8dde5dafcadc5c638f67588ca8cf37783f63c333acc3a1976ff (by decide +kernel))
      (br 105
       (chk 8 3 2 1 4 19 0x1152e24c539a9d3c4cdac91ad62474f4456b56c05253b45d8a14dc875293b5653d56c244e9aa27650a9d095c98229c6b1ec8758945889da212ad5d90720e56c74ed4bc2a5018ea0a76d143b5df3ba98c354c4252660976ef3ac50c7c4e9de569da30e228fc79533ac53987234ed2f3b52b0d0d5808ad849019c9395553720284d3e3a54cbc93a5c66ea5a5b1d2e28eca456cc41d553828c394ce428d4b4c54f2383b1c27b054451fad97eb9886ad69d93292bac912948893b4f63b097798e9f2aa4894f1da84cde3a285329e84cab4476770923b11c2bcc5554f276a726ea52763a2031d3cd2f6aa4a2ec3ad09beb54779d63bceb568a74953b1d28a6acbe1a2b48f079a7a4a84bbc8a85e4e8a391c1d8e18f1d2ecc394d244f488c052520278c7484a0298a5a60a8c8490d60a228097e9f15a5a57296a4c6096280ce5df17 (by decide +kernel))
       (br 155
        (chk 7 4 2 2 4 15 0xf3063c74bd45484b55463f5963dcc761c8caaa4688911354b5a4a75ac4b977915a489f79bc4868cb30daa3dc869a2a2a2a2c4cb779eea324a68bac31ca93460e75b0e3a3dc7bb0dda0c78ea770179a84688d54254627d961cd8617148a5aa320e6b9ee1cd8665a7ceb8e89f1aa60d2351bbcc388afc31e72578af284bf4f831c76c32bd4630d8f61d6b495d705 (by decide +kernel))
        (br 95
         (chk 8 3 2 2 4 20 0x32ca717a6a891538ff49d244c925a18c32060e7b87ea0aa32c44ea52828eda256c539c49d49428ce24e8a335c7b75856bad0e3b5ed4c474d1398cd2449194520286c8e9ec18a168c74aa95b2914e68c44ff0ff9e955a2dac8ea630951873202cb438cd42484c4466ca484bfc2e53a35542cb498a2adf5592bbc68a8650cc348c919865ea4b0112530e1a47c15d62f4549ce0e49880c3486c1449a46889a284ad6ef085454d18e90182c1d462356b0d1389df45297257ba7c474ad27c932526aa2291425464f5114347f18623c9fa5a5b257b9ae25a9ea8dfe19651cf52d82c5c5c9254252d2c5114a5de415a2bb (by decide +kernel))
         (br 80
          (chk 8 4 2 2 5 18 0x47525274247078e9e37b14e23ca7608a32756256891578a74986199ceb1da4b5312d768a75c8ed5684e8ff45646a323c51c65621e2b949bbc829071deb13a9a22e475b45014163a0ef31a8d5b0d03b7693a41cb129cc177a9241458986753b61a951a221ab12e5de298a4c1cf717257c35863d88cbbde6245490fe53c345b20eef2b5269f24677a4a1ee7fb0cf33bdda1a2c32b46abc4769a32d8e9071d63ad8657c360aa915e20aeb50d3e478ff1294ab04ef2a4ad3343fe7a929deb1518539d6c399cd723d861e282a1237dcd4b0a728c8f82b04ad296c349c5c9190d4051f6a886c1cf3829194165225a7fc1cf33bd238e89c86323e9248d4315c1cf36186aa0ea92e428e0e79c144f9e71949b1c0adb1c75156392d19a2fc8e1a54c8fb1dfe6b9e61d4ed4a5de2e268a1a3f50c86c1438ca632bb (by decide +kernel))
          (chk 9 4 2 2 4 16 0xd11ae3bd494255a1f4b1529aa20284b5cc78a92920ebd31d2aa304a9cc4aa8c6f21e0ec31fe778fd1f5621728ebbd3e1464cbbd0ecb095518518ec6b32c80c5dfe6b85ec05d631cad2c5de3bde6a70bd44477a2ed53450d4a8fd4a4d58a931524952e54a143a7c052d4e50d8e8ef4345b19a5eb0c8a9fa3fe3a86b44172cb779e74faa82c5de68c54aa95945e8694a731d2224aa2b0d2ab51538329aabd11e75996b10ef8ec342f5ab490ef6a8fd588d54563a9f9e8a72d29ea731d3ce4af12464e58e578d723c9ca8aafa54a7518ed5d84394f2357c018ed198c752d433a8bece529a8a8ea628c8fa3ca70932991f51976c7344619a3430674994650c9147539538c35cd1f177f93914649cf4c3146ad93d40455e7aa3a8a9fa8a9c5ed0c2d8d737c95d679c144b57a2ab11868a7345de3cc2fa9c86b0d255894750d39272aa89529cd151c1cd73ac579d63acd737c360a21a0a9e26aaa4cd29468a0a86b047ea0a86ac4589e675ab45195aaf1deb892a94a0a1d4d76190979af486996779073bdaa4bd7a7984ec34bd82a7cbc8ef488954f89f6185779b1d1b19 (by decide +kernel))
         )
        )
       )
      )
     )
     (br 105
      (br 139
       (chk 6 3 1 1 3 10 0x1011720fd254b5232ceabcce1aeb2ae84a020b6b14f97249cec405de568ed14ed543d159dafc77a0256a0b4f (by decide +kernel))
       (br 159
        (chk 7 4 2 1 4 13 0x2de4a61c75231de4853992891aaaef47d4f3b2ed151765c95a9ba3e0d74b0f75b7ba1a2e4f30875f90d5dbbe760ad5fbdcf13cdd6204873c54f1109f5491d14e46aa57e79c144747d5091d2bd324ed4e474475aa8aa6491a3aa7569234a8a73ce0b01 (by decide +kernel))
        (br 157
         (chk 8 3 2 2 5 16 0x2dc3509296848f7548a927c88bae1a87afc2d65b539762953e17e48d192d92aa70e63da7c4f94abbcb860d4e4fc350122252c2486a1252aeeb644525434eb252bb1e623e1280e5d061018ea4a76a4486a66b9176a50e64f91d52a4b09c5bbc7a8ad1730d15b0977b1c7bace4f9d61765fc956156d551d676c34979da86a4b091ab011063d9725d90d2e509479555a547c5dadde0ed84972ef63dcc758bb18229577193c5de3bc78c35532230143d521def33b52a4750f4250d2ba929228494a578a55dc453e16ef5212ef63c7c7b90f4fa3e54901495d63dc965bd511e653c3d8e10e5c896c712641aaebf10655d7e1d9829f77848c3c84bbceb2dea9c36923dc4b404eb2a62d98e2584b4fa9c4fbbc9e9eb611de7aafe4337 (by decide +kernel))
         (chk 9 5 2 2 4 16 0x4742e5aa529daef3dc4bd052dd118384365297c1d8e435094bddf332522de1e80878a03532b6b9c1499c444066f23548aba9c8f56d1f4152a474aba3e889635b48d3e4a4f74044a51d86a035b21b2312948e1b3377bac4bd53839074a52f2029bd751f54cd63054531e305da6abcc3cdda832bb0122aeb1d653529445aa768ed849ec535476aa5276cf4425da3b447c2484ae4f675cb4b3a2a80a132577d2c107331ae0e7985361e4bd1156c1c1897e4faa6b9a6e94bac6b8694520229ceda2d2d37155a59d69ccbc41a66758ad80d1c5c90d75a9729089c8a9ef377dac94929b3a221030747c8fa561e41e464f8b4ae4a793e27dda92dac5c91152945768ed92a534b14a589da94a4a8eccc76a530d77aec14b07a59d6296799eceba386ac1c5cbbc2ceef5397eeb0f33bdaa769d74b919394cd6b29a3be134b3ac425de879d6bf97856cf7073dcf31de8abac75c3d4b94883d2d0f1333aeb6ef0f6a59d6538eb1ed7ea91d67ba9e9b92377a7e3a3b424d724254aef04cab4a5838a57797ea90531acef799673be52919da9554c295de9f5d85c9338397ed50ea31c759d52e3bd26ad1093ad5a991095c8c354a948fa1a2fd0d97a6e9f21aa58993d8bf92a762321 (by decide +kernel))
        )
       )
      )
      (br 130
       (chk 9 6 3 3 5 18 0x46460a5a534b7375acbb2c64a6f64dd8e16f4531d37af9195bd1f8e8bd9ae639375153d4fd2d062ba768972a462cb08525d9627d773d1972f16b658b6a8d16ced10d111e2dcb123abd31d065651d13ec72a4d737a588f58d773f10d26e96a72aba8e0e45c769864e62eff27cd121e97bcc9bd4d964fc4b90f8baa6cb2cec341e962533d4bc2f60e6592f35dda20cd761c34438976b987534fc9793e2a75b32da29fafc79c25772310e08941a955e1950a498a13f868d9c9e95ea6c5cd51179caaa80d4c80a1a68a9d0220d0f15e1b90e53c3487a7232c5d2a11a5f94e731a27f22ea35498527c878c11e49e4fd9de64f5ae52c869463451d406a62bd1d4062e45cd154b2d3f1470728a9fad6f3358ed29d533ccf641d29574ad92a5cc35534fd77431019691d18250e3a895387948c609725ed4c4b88e8debd255824f10a4e8c1276f29f0862fe5a6089c976b1106328daa129d2a54c91b053ec3868878b9304b0942b14fcf49ecbc888b1126bd4742359647a9a9f9ea324f65ed718243d1d35d7a3049d4fa9c8c9192a296b5ea7398b96f17251902a12dc54cb96096ed713a5ca72a712a3049d4497f0d09eb054e6b9515f8832fd534eaf64a02dac8bda2c3465c5c4e46194f5328a9f86a2e4325e13f0d45d4e45cb92f4bf92a755223cbf0831f883ae8a34a98630d3ea711e475125fc9428d7e5756b224ae9124f27d4e13abf4dc5193e5ba9e4abd08d4748ec957e28d1d1ed011869f5393aa928e51a3a2e691a0d536bc5e7eeb1e6a989531c66d8e9cc1cbd3ccf69185f839c1ece28ca12fc830bfbdbfe1a63041a1f0d83b1ca897f535d85b96254d9d968b8c12ec9d28e9c976a91065d9477aa548eab71709d41976c788ea9ea68baf5d733 (by decide +kernel))
       (br 135
        (chk 9 4 3 2 4 18 0x25c3c4fa44922a747c7aa4abf21a50d4e2fa468f9ae2fcb7355ea29dfe9d1725f85523b1713c9f539e46ba9a7fa032d0ad4c87ab45774752e92a2e59c544f5b9a03575ac8a89f435391d48c88a463f4fa0c7aa5e8891d4a48fd9c88a7d4e3c4bf0834ba4a4f11d5397e9f4c9ec7f9ea3fd8216e9d5444abd5016b88314e809ea7fd4e6e9323e20e836389f494a5897b3cdc8e8de4b8bd2e49bb445ed250649a9dd62ce2c6d74b4ec9da5a9f47cb64ecaf25c639e29495220e9690c1c4e8a630444a76af21cb912a6aab49dc7d079084bd8ea5c1d673ac9dc7e92a73dbcc4fa027f83d4d5d1a7c7f29468a847a94a5c90926562830978ec9586a52424f5a9b5c50899285a23ad3e1db2d54afe46287492e4639a25309363a522e4c72fa85e6bb2ce9b91f26ea1d2e924eda223a4bd2efd3d4948764258e1265c92b0d25f49294f20aa44c34d150c1c2e5e688c7c59e5e889066bd0c58952162972a47320da2bf5dccc3cee6b1a6627297dcd332967598e9212e5fc75151765794e633f6ce25c10653c75e6919d6631ea8a9fa4694b58d33aedef1e1d69d56529286a38469ab671fe469da5e94a04aa8a17fa027eaa61a35c793453329cbf07abfd62bb97e3d5a275a0c7e9ea2855293172978b84bac6a19e6d5445290a72bd294453ad123a3ccff265176aaa4a191d2dcaf6889754926a5908d5117534a79189197cbf4191749bd5011ea1aaaf304b929642f34f90d099869176a9a2f53f486a764351153686b18a791bfcf30bb6aa1a64dea94c852acb (by decide +kernel))
        (br 146
         (chk 8 3 1 1 4 16 0x1113cd9a43488bacf34e8a728c8352adc8e89f2951579a3e8b9d6b92862232131de68babc436226a91579ac47799a8a8eb86d348aa2229d9a7e8a7c84d152a2ec3276434f7274a5a029913a4fbc4889695e9e24353b1d3d5d640487424fd12d52d7a2035327f438ea5eeb3b5de25e768ed5dbbcc33ac7bc466629677cee2ebf0cd7b9fa27457af477a9418e90d357b093d4f74547b8a3305de908ef4f8b1a99538bb2c63a423b5217ba2ec319676a22bb1eeeb418849db3323af745ceb19675c457f1909d4061a354a94849b8f568a42484d13d53f0979909454d54348097e8689d75976296331d779da3cc588d554a123acf34fc748ebb5197b82651d75c35010eb7bb0e2ea1 (by decide +kernel))
         (br 117
          (br 139
           (chk 6 7 4 4 0 10 0x2924aa2b0d4c46161a32d0d9e9290f260b2dea2dcf58ac8c2b43a95aa9205fe27f1d4e5115282b5fed54a89529a9f7ac64668ad2e49ca1a8eb2daa6b8a3ac4b7355ea13da3c362b2d (by decide +kernel))
           (chk 9 3 2 2 5 19 0x4a477b541e5aac33442ecbd17ad1a68bf2f5ee0aa6596e4dc475ed34aea66a58cb25f57574e856a3ca72fcbd608ef5756754d1905a3deac5eb06871d2a21e55a5da8e11d7a554a135461c669a3fd430bd27e8af710a5eb045ebc41ecea264a71ff45a1aae9d8e8b3a0cc132c6aa9ca1a742fe66a1bbc51c9f5ebc6461329d30466a3aff1a213abf48dde85354f79493330c546aa8d1825394d355df193dc14eff3de322ecef91a844fbc52b0d0c1aa8529525eb0c27d82a78ec04668cd2a5866896726e8c93331a7427b063a30ca350c99bbcb3af69c9de545aa94cdcf1869593c4bd2fe031f19a5554319b6b53886d9e6647d8628a86c75a23bca29a277c648ca1a66afdee287332026baab6712a809ee9f123869aa8fc86a2246246a7574d1aac3491b54434ef4c919434799ff551fea56883b3cc9f53c753b111aa35ca713a63562d14e4bb14e95948793063a27261c9d53c74d54f8cb4752923af727532f523a3545f973298698615b11799a24a5eb152028885da52ff2865fc449f1768093e78c8e1a028f7b41ac4bb7aca5151e686c451d688bd1421eb533fcef9492930cd591c343be526ac54b39de7f9550ec9f3bc95869673be631117a86a8a4ac05332d1526a847b0c68d763a15cf72fcf148c7fa7223a7fcde9a48eb22849d94b444a5497a9de9188ecdd1f23cb5bbd423bc58ad6f5254d512a4f8da42a851a246c35ade2998687bad6bf1ee47a3ec31ae7790d5fb46222f4a29435d80856b554526e59d5da1a731d0cd35633111feae9de13ea148daa3456b1e27fa168a284f14ac345f911b5c0423da2b5bd54f3f (by decide +kernel))
          )
          (br 153
           (chk 8 3 2 1 3 14 0x3dcef1ee8c98e42493779112331f3bcb73b1de8aa0e425219da2220f2123f3b789ec3be1288cdc9789bbcd0620c6a952ff2a2f33dcad943799ef1915341d7a8f9fe20e1abf3db0c2528e93ca6a3b373c61a2e4bf28a35e1a3f62b290d786cbc4897e868b93f5393c52f2317e27ab986a2b1d779e63bc77c74d509dc75debf0c128dde7ba85238491951d39060a94d58c90d25e46ef8b90d474d111976a2af30ed1788b2c6588ec2529305de2529dc35211474761258982ef41877c250720f295082c4589ea76a85070732e460770714258876474b17fb44769623b4ea428633463a20d2f182a5ca4b14762a21a8cb068aef246b19de7faa57ebb (by decide +kernel))
           (br 157
            (chk 8 4 2 1 3 15 0xa1418d12fd3f0722a8388eb1c68b5d427793f345e23bc4a60eaea7a80a7ea13c65a31c8d538bb1066086aa5aff44509638ed5dbbc768ca68a13218c93d334ed13ef535468bc52d145908f5516cf190834f9ee51884bd52d464d563a866ef31465d876d4e32918ed29d095084f7b9474e4bb29d2a6b85f9ee798f13fcf7bd93c2949cbb4bb7fd4da20b949b5468d142fcd15894b5c8bf216127f21273119769625faec0b260aee3291a95de1fc3447eaeeaaa294a6a8ceef4f8d10b768a468d284579e6a72fd5248d11424548f57888d91bfc3569691bbc68bdc445097b9fe7797e3cd3f3709cd4dfe2eddf1990b2c1ff3d406e67794d4f4ef1df3927d1d35e322fc77c646bcf65a4064717 (by decide +kernel))
            (br 93
             (chk 7 4 2 2 3 11 0x3b5014341ed1d0eaad27dde3bd961deff8f8cd1d48e96276a531513276a548fbd5420c6953bc59ddf4b50c3bdfe162ffb5a0ea1a8632f30fe4852e18c475da52a85fe55545295211a2425629784a8cd61a0d8e21a6b31d3ea1838a10a91dd9c86a7c848b168952ff4fd7e4642561a9498daf23 (by decide +kernel))
             (chk 9 5 2 2 4 18 0x434c1485093fcf710d8387e2d95109d094dcf716d475314a54859425460b284b5545295ee9f14e7bc5ca194316dff4b094c866e68901292f12aa7a92160c644791da4cb58e53cd74dc28e464b909688a163a2b491098c92e6ba6e0ec7f508d778c853e41c994a491b168ca5c68a84a6a52464cd48d7a58a0dde5654d212f52462e7094550661b5c7ad0c8aa464bbbe7e5843c63aacc04f53dc2f61280a223351d788d53d54d24309508c7486333721228532234c72c506ef2dbcc132b1779ee30e1a4e458bbcd78e8d13b48ec354b1466095254e1aff47cf70b93fe1a7bc448ec5d7e20ca32bc68c7539091474a95f95e47d4d475075313a6094b20d5f8f1ea20d4a576a63d672f727cd78c8f12fd194442363a5face175430d07f7f8bf1cdda17eff4cbbcd7252889ae90aa68cbde6e4445ca028a8fd4063aef16794a5e889df0d21a3be223de5e2fcff8eaa480a1a9f9694d4f49d2427794f12eef354909de9523a8aaa69648686444af4fc6450909515da6a8f14a511909eb3722277cb5e627cb72a4b916e7f076d3d3e418f11db191830d4054618230632fd404609730d4b90143532ef16e475011024a8839bc8460bbd0951bfc6094a8097e52483405fe4e46ac05114352f1791b2c6394f212a19af218c861c85e23c48f9f911424a129e45545249153b4ea2c5426ac65de475012736747d8f27c2a4e613ebf768bf4cbbc265de8cc84619438c8b177a9296bcd967b (by decide +kernel))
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
private theorem sub_12 : ClosedState 218 (0x2000000000000000000000000101080000000000000000000000000, 0x4280200000fe000000000000000000000000000) :=
  (br 133
   (br 159
    (br 155
     (br 138
      (chk 8 4 3 2 5 16 0x43a0c41a7c3456e5697e0dc4fa736117f7b0814445bd4d235f82a63b53479ad8ba785b2726093e56a0c7a94282a3d0ea317e2969e5161a23cfb549ead326645d7e48cb9779f6ab23a2bab6af64a6cb1d23a3f94709528d3162248dd723f4fb6685c88d571f6cd11651c250eb311a6693325d31418a53d4cd42497414536db178e91d19a9912e8ba947dae2815ac78c453e1a6fb435052a48dace72c32724f8f5474f12ada22c61a88a8a3454f4cdf6548a6d3c3c6868d946d11faad28a84c6566af (by decide +kernel))
      (br 162
       (chk 8 5 3 3 4 16 0x222bf1a62fd3353d169d0b9458669aa8b5fb2eef1e244562bdaf47897a57a7c56d7e3ccfda791199986a92ba5245a5e254ded5ba785295d41a0a8b6194357acc799a62bccd215664fa665e8fd54ab44cccd86ae22fd7a52552425662c3333ed09aa9093ed4f30e84a8d3e23a88ccd092ccfb56c8c56eba3acf3619e2425f71f4c44c986cbac23047f34f26a78b291d27e474f1e68ecccb097eb8dad522fcb32acaf17f331436b30d9a07d549834f14655ccd0956c6c436d2ae899d3d5dbbb02be8512c55319 (by decide +kernel))
       (br 89
        (chk 8 4 2 2 4 16 0x45d5d1468797269d350d23a869fb650a32861269abb550f15899a8c9728493928cd32e69a868ab9624255728cfda68b169c753923a86c46aa3f4f71167b88c7e9242963a869fb4db2d3c8c92946dfa2e61a8711da786897e8cc74788f146cf3528919dcb75ca134f2128745853d4b1d51c141dc87829e61178ebc4548d22f63684c1466a370d4590d7bb0c4e529a786aa94a98e82955b8e93994bc4fb618c38484ebc4fb8888dc1632af (by decide +kernel))
        (br 130
         (chk 8 4 2 2 5 17 0x2665eafc4766691a0c119869a2a12f445d165ea948fabe3a475190af8ea323454a8d1fd3e4cceb2bc972f6521dcbd2e51722ef12d64392e4362e5e93e8f9cb0c61a9e1065ba2d0f9491d5ebcc9cbec8c8bf8e8af2349568820d1668c750146caece61a21b3348e9e0318ed6440b45234353eab2126191722c952f484909439fad1418d1162619a3171621ba2c5898643a7cbd4790922f4f30c5e942973ad7ea32022accbb0c91d25011871f26655a3c3acfda4ab2a38e8a33acfb9c91d4e632a9 (by decide +kernel))
         (chk 9 4 3 2 6 18 0x575391e6998a12febaef1e651af41eeefa795a2fd7b49044d75de28d7a8f050a2ca37788b45d3347aa47985eab5332fc799a655a2f4f8e9014748ea02ef15aa7af6720f6123c4ef2f6325248bc65534d3227b92956494a935d465628888daa34f45e7223cbfbfa030d23a5694357868a1ebf2bd160af8ba0d3348df6284bf1425fc3448eded10a56096e8fce460ab44757e4395e9f518834a4a3798ae93e8b23b3369bd45f8ff5e92a669aa77a1a266ab53cd30f12853a66a2c578ab2bd82184f14797ed10fa428a6d3cd12b2855faa47e94657a7c7891e5faf4999a25e8bd2fd0a3dd333c4bd52bbe3a4cc788ebaca931d2e3293ec605f7399187885cc3666295a31d4a4d588851c746990e7591d29f3199afc5ea1a434fd0ee66b5a3e376505f96eeb12d4f99810d06a792ceb79878ddc52d25872935d4ce8608eb11332ad09a79d6bf0d15b962a151858adc2456ea927ca56995e3cd650a334c999a2799be3a53e1b590bd47a96366047aad23d4efa7a02a4c75094e6462123fda2579e31d1a331889437dd54888af5ea2e1a28b0b129516579dc5355c48e8651afd1f14aac9175ed0d3fd33a6aae8f7a952142cd14ad10eebd2a6ca0bd689531d1f6f57983c6b27fa2207a2ba95a2548434eef15ec74525098ea2323aa9171ea8897a22ef13dd068f8a534d1f1d047c75e27bc353e2f50d17a86a3d1f3ec8f93e579466083de52a528da2f51878e95d7ad9491d5672c3 (by decide +kernel))
        )
       )
      )
     )
     (br 139
      (chk 8 3 2 2 6 16 0xdd3320c4f91d27c7ad6c97d2d05acb0c355055ba36d316352d195584a8b7c29aaf11fb4b698afa18295d71961a0b1f15e4c4d64c4b886b5ca7c7885b14d2e4f8975cce58630d1f1437aabd7f2627aa7d3b41853c4bb0ec74354d7b5fc9d95ebda0d561214a6c6bb93141d0cd313b69cbd16fb12a8084f902f54e5218ca0a1fa84a434b09f205eb192867ec55055fa8c414b4c76727aa969085cc15150f143ca15296f1d16ea7c868653df6455394365e4748e9eaf134c56bed0f949051f6832864869e958c88ccbc578bf4663a87ca521ad8428a5244f71aaa978a0256d497ac743c69f1523aac9f6c398acc23e4b7d97e828fba9b0620d5b1ee75c65055193156c4263282c7c9cbed8699821d3c9da626198354c82ae498a1b5b8ea028b105a7a971b105a7a8d668f (by decide +kernel))
      (br 143
       (chk 8 3 2 2 4 15 0x3545add64b8fb47af4515f6ef262908ef5dd5725d32514f57dd4d0d30e61e9e68a9a7d86697a8e929a7bc68a3edeaf31631a31d405e28788e9ead146672264977998743d5d41d0c6a9ea28a8ec24f58ca8c13b4cc74fb5493b86b4c5d9a6948f39091d4e4d342479c852e484fd2bc90a5288c650e3d6aec31863c4f530da27da1b052ae2a5fa2ce5260b1d2fea7b46f5689491012e69aa4af612615a31e2669aa7ad3d094c85d9a75723a9ca12972c69c97651a1d865fdf6061ae6ae5ba934f3aca4973093ee8b23 (by decide +kernel))
       (br 119
        (chk 9 6 4 3 5 19 0x669aaac9d688cc5094ec4761a6aae2346fa43623211aa88cbd1b1761052e4845f8cd295764dc742cebf21a9b8e90e664a49c97652aea2ee8680c749989990c3506214d510e6f0bf20cf78ed745ec918ea1a9959bc4fb11d4bc59d3d164756999879ca4cd7d94f242fb424a1a3733aad143c4fb118fb3c47f28ece474ad03788d4a5dbc56e2e6ae1317d9555696c8ed5d2f152ae4252e7b90d2f44db548ed14a2dae6647454e9e84d1486a548eb54a29612456e40ccd461396ab35098a91d354f71534ee3b3308e7b88325d33aba8c949ab15528fb2765dd15092627da13154342fd171d59c642fd66518b3246322325fc750dae87709b52a52294b3a7bc53250d192b5a2466124a54d7d8a30f18ea1222c6f4f26c51a5e2aab23290866d55392ecf30b6a30b9424b6978a9ef4b1468d8971623b92f434645bd24a4a1a255aa2e5e28dc044745994b155ba45162b54326c9123a86bfc51b353250c7b92ecd3fc335ef457d8518ef1d688b1c348cd15150ef1d2446b5198ea2c5256e831fe334f71fa8e6723 (by decide +kernel))
        (br 71
         (chk 8 3 2 2 4 19 0x1f6798bfa7a62f50fb7897e82af49c87bbeca6d2dea3edaa3d60ab31770d1e6618c386a024cd01829294c49f1eea330c5c9eb331599986f61947670bd346635b5f8f334cbf0bcb159cf543486aae2949bad852af505b3d7478a1a7a94a34d754ed29aea643baaed12aec3425671d0d55f89d554d34bd2986a024a4f77dc44698d326eae5fc6c2ccd11a2f55baae4ccf1868bf17ea5acc3f47d549a24f90916ea9346aa26c97a5cc44beab0db39f71517a1dace17b3334cc3418eb277673deb620cf77d861c14d52f45497abf3ed362b4f74a8d5274c796f554345baae7bd6c3ed0e8e89661a0c7b90e61a556719 (by decide +kernel))
         (br 173
          (chk 8 5 3 3 4 15 0x3ccd352e9ea94343c47ad766284a9286acc68a1f213ec2cd718ea23191aa7acbc276a92f5194a52f5f85f8bd98c75294c93126cbd058cc50d4ed16b30b159a1b290b326e3a3ec64a5c869e1e68ca0b4f1ea3c4ab8eafda2515191a65fe9ed6b72ca8eae28695d5ac4d956618c31faccb2a3abf98ab22ac2f52efb1a290afc6456543986b3948b196c699e608b87accc334c468720aeb16e9b978ab1eea29eabf2127e8252f145d74a35bace776714628d2e559292d2aac350f2ba84c0466cd33d69e418f13decf1959a8757 (by decide +kernel))
          (br 89
           (chk 9 5 3 3 5 19 0xa7b543cde27eca51b23690b4c79c14a1a428dce4485f6829a68dcbc53e4269a5e94c3494c3c17ed534e8a3c61b11106a194f50d2b191058e95a4a50548d0922ab8a8a91d25ea3cc2ae96b4d2478ae6628c88ea9f2364d4511d68a9f294451923331106b59e680c84669ea5290f150ee4da970f31e90a8e86b71e2554f1aca228c8b70fb4259d6694f4257214acd2b4a2af6ca334d5426228711910c46354ee28d6e9b9083ba6c8716ea1ae45ca32f5918bf5acd348c40972879dc48d0f3b96e9b9784bdea5c93666a9e410cd4c62b1119a5690579d16522dc888f35c891bc4bf344a35ba129b8e92f14b2125e98c447d9a7291471922a888bf464d14249b232a38e95a7995d80ade762631d445094bc3ce865fc852346437a468761d9c84868aed7b46de255894aac618f13f4aba7c8d0f21f5da185cc8c87d242ae9eae98743b383c5eb4f6994957543809451876d25461906f58cd5c9899a6187da972291923133291234654b397a94b26c30d72a494952dea8cd3d098e87dc8d213cd1da29191694663a56d3e1af7 (by decide +kernel))
           (br 134
            (chk 8 4 2 1 5 15 0x11d1028c88b132b73df367711547539485e21fe778ca5c59cd1c3c8c5baba6192e1ff1d2b666ab133454862d8de5ad1b618b388b30c86b903531dab90d61c38f15bc047f9e349918f163494a3a6adb6321731d27c91bfc5bbdc78d25015588eac6f1237394a4b6cce0b4f156259a65d93e2ecfa25c87169a7969a2adab3a531d2b4a8a43559995512e7bc75865fc4d9a6b71faa330c56dac8cad2aa84ebc6429493382a4743419231154a5eabb2b49dabb5529e7a9ef1da4811a7eade469dd3c75a6602bf (by decide +kernel))
            (chk 9 5 3 2 5 17 0x11aa69ee9c8a7ce57d2ede22754da58bb4e64729272fd129295ea568a52ce584ad4d97f291434d9f75343861d0eaf1509f296324a478a1c43d5d86235eb05149a184197743b38789767544471524ab2934f5b87f08ceb07546add7f1d21e3c51568868bc4f761844e1d199985fe626893e80c74a1d148ea9a1d4950cd61d572ec864fc7603231e266c644754a4693f15a7878c4488a2c45852ae6ce25511132cd2952f157d94d27480a62be9ef671ef432028c88ecc519b3945356867db3466a3a46c5488888b3488c76ce7ba7cd15fc842fe4204697f233c69e9b4e6027d8bf3ec97db5098c85f94320ca356ca491ce5fa16e55cf121c8c80cc519001d8de291a32203635252e2c6c3a728325c2b55d4197299c3c3c497a6a72a4c8d193bd0c5c9aa3a85b4b9ee50c48d3ec33bafd7b8e8799fb432fc3c6522dea9a62a7c859a7ebec4bdaa7ea3755090ae5e31d29e5f8a4bddf72309b3356daaa3b19a285297691ac25fca494beca4c0464e873917e2871d53e662476784c660abd2ba999ee119619e6919dc82a3291a1e569498ed9d2e186d50ffb392f1d508c30c2975589752c17a8eae6ce4b9ef3117f255e27fc8c3551d789ef191574cd7f8ea728cc148ad269e2cf4f524888ab8aa373322b2f17a7bc845e83796f1d2c5fa595ef3120a8ac657e27c30ca6bf92a3b3fc98a42d595f770ad1e6619a7314e62a4564259e465dc1fd9d2a971aa829fa771fa98a4690d24f77d8fb272fd29f050912669e1053c6aebb9334f4dc7602a9 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 144
     (br 146
      (chk 7 3 2 2 4 13 0x11921ea123250aac699535163250c54879522fd9a8c840a94a9a69191354d5090f2325fd34879a65f9b6aa3be1a2ccd32ac2ae3269d5443d02a121ebf4eb545953668a322ab013dc815f9673dc832328bd34bf7daf45e8eb5ae9a156811deb7a5943285654bcd5878a5455a654c55ad621eab4d7da64a68cd17299a1cf77d90f554cd35450e1e4fa757e3ed4d43d33595561aa9d295a711 (by decide +kernel))
      (br 138
       (chk 9 4 2 1 4 19 0x972146510726e3a2de625caa448e8683a9a86a8425d552acca355111727ddad555490f27294a46d550b34c11de68a522147dced2f4ce2241c50a32ef6a8d53bcfb8bab4aa9e2688d18c8d1107419df191e4ba246ef45cd741e3a35d190ef3ee9e8caceba464d766868972f1172d31e3231a30f13383aee77bed0e4741b5f655d54f1428813c4a291d78acca7a0eb90b939ab53e534cd2ba8ebc45860efb0d1459f70f21e6baad364745e5f6ad246d71f687b2c569f66bc6416ccd4599654a6d2e4cc2049b789e65361f43103191454ee52fb0d733545a69aa3295a8ec1d42a521e1deab2e4812863341a9d9f6334ada28cd61ca54a3a84a6ba6d27668a66ad116beb362248e1a9514ba78eb4748ed3e66ab8fb61c3ed9b3352e0e878f3535499d852bc4d33ed0f2873b8b84aa950d16ebf19a3c68723186d31ab0f978f13566299075ae4c14c5de65877c8cfb34c789969e14a4fd3d314760e2acf10c379a1ed58c95741c8c9313aec2f30f36a9d491c7445c3c75a0e9f4d92923ab193e8b3557e14494a548eae2a917e9923a4ca7d5a8d (by decide +kernel))
       (br 162
        (chk 8 3 2 1 4 14 0x14d237394042ede257b350d0e62ee46598f15f94b69cbc2e9a62757e28698bc59a8c95586d7441d4f47d7a46d1f669551741bca183a3ecd9ca1a1969752c9ca1a66c8c86b4c66a02bf978950adbc60e5fb354947e52c31022a71f4ed9a8684bc34cd978cd5546aca4a5cec669ab2f5f84aa9459a74f1698ff20e5fb350d19156d9a86b0e46992764ee329194f48e5eaac2486a86a7907a59072fac3576aa616471d23e978bd2736344498a728b5d8a6a232f4ed5efb (by decide +kernel))
        (br 142
         (chk 8 4 2 2 6 16 0x29aef296bf30c3391743c26d4a8ba0286acb5d4a5e2a494fa5cec152d55b9fe3557d50e1e17f4faa8ff46d4f50d07a58f72877d5554b0f33de76576961e24495ab31a29b32d330f5285c97e59b54296234ed66a569cc48da960bd4da34bb2260e599de2deb1aecd352d322a4b32e4aa90a6aaf4cd0b32a69abea95861d4aaa9ab2a9441ab5a3231e6a18689773150de20d4d1918d56988b936d5a58d750ca1a9e224b94dbc5071723b9074d92365a3494861c8e0ea152ce451814b651969f3150d363559614d98a865d9435cbbeaa5d59d46c6bae2a9d547786bbfeaa6a877b3a6b92f4f3de634d4e64606e4b96535523a6a52aed3d3b09759cd7aaaba26cd55de9a9dcc477d0d7e3fd17a59a733 (by decide +kernel))
         (chk 9 4 2 1 5 18 0x186eb23f4f2323acf72a6bb918eb8f91f87861c8ca51961e69d2a499c2bc519a18bbacf0f2ce5bc7c4cbbd07a5cc4878d32cd5a262cd3ad863c4d35fc64707575ee9e3c50fae8659664d1668fab61222eb748cc310f4b977095fcbc2cd1f619858b84ac6555a79195695d4a57150ce4809095fa6265a3e2b477c5c5d9a679d9c84a2f578c917294997885bc7cb33be973b1232fcf7a78569a7232aa91aa6f11e656a8456976bf8390720f6353c5553665bc456afdde2aa79c1e961d6a7d554ba1ccc3368675a3653cd73ae662dcad274eb16ea37f9550b8ccd49aaa72bd0bf20d7a4cd35e2544b69ff5515a54b563215a6aa9a8cafcf13787fa9f3346c3790af115a102555ec651a4bd1b15b3308366c64f15093310a66bc4d5465563bc1c59a0d2ff55d4fa6aa20dd5559c7f9e3575cccc2ecabd569f2f15799a5f49918ff4ec9993b88a4637bc45ca5e54a32b692378a34669e28ca84999e27ba32ab4a8ef1d4a13dd192bc6a9766ba32789bc7f97e8c9ee788f73ab0c999e28c8ef40539464549d43fe9e77aed366b8446aa91a1450b542a666755fa2c918b09e35519a42c8e663356d97a652e47c4bd556a9551a52961d3c8cceda70d (by decide +kernel))
        )
       )
      )
     )
     (br 139
      (br 153
       (chk 9 3 2 2 4 17 0x12952c649c99a82a324e4d72bd196193969c1ca88ab1ae87a0e535fc879af8ba48f152ec223a6bc35074187aa0b518cafc86a32a58f168d6e3354b46546ef0a9b5d0f9497a8ea724e6963d6a2476b24760a2dc2bd06a14147e9aa8283b14d4aab15a5fa0ed330c4e5ab5290241d5e61a8c3d63a87a72a495b59a69052b46aa325fc7477b5c3062ac49aa82a3aa8bd428dea56a529cd66bb3721e35d3b8c887d25534742fe1e8ed34a48f54e9823d6a23d6b35d9b847632ef26efd4149dd2672cb0ef3c54a9b9375acf123aa58a91d7a8d75c56943cf5a48839ea5699b1547537acaa21e29bc750930e878ab4a9a2f5a6cc435d394758325d4a106bf4e4d71eb37ac89ba0d5e2730543c7aa624563a970b141ac2b7186bf23a476bb196590514a509de5b8ef4897ecac744aa0a65905509318cce452ab5463d4345497a9e23f60a3f4f1ae9294e4f1415035923278a0a46d3722a9cc14f1aca948aa0ac09a2949025dd6158d4b20d4b4d1e2b0add5743 (by decide +kernel))
       (br 152
        (chk 8 3 2 2 6 17 0xf1b1a32f5196429ab392e30917e4f86a95d7dd351d0b9528f568d6eaba18d73ec4f83c5eb4d47557434bec60a5a19fc287753de3a276a1d754d7a9cc7893b4dcb9244f78e858d742167697a94797aa2d670f0b9286c3336b37894f9bc6c566722fc5f93ecb14da1aac3ecab39a5e50cbd4a42fe5e9b99516b38784054a669515fcde372517e2cca98ca688abb1a95e24a458878a94b1a1a5f590839da875d15d526ea3c516b387c549c971475438ca4a06f5f97a59c745f9664754aaccde36a31e246672849632c683172bbb2cb1aae1e97106609373dc5cb3487c549bab6b22b68328ed63c4a35b8d727c5495ad50f5b5a5632eb1324e8a52ad4d2757212e55ae4bf5482963aad4f88788ed24827b93722552a52445293a7bae56646483a522a55b154a84063aa693ad54564ad3 (by decide +kernel))
        (br 81
         (chk 8 4 2 2 4 15 0x689665b8fd4269241cf5ac91f20c8f22b7f758d529559698a5d64d58dc7446d4a4091d8a9ea9f2128a9ea57855c751952ab2ad1ea52d095291b0f55f9431da48a7a12284bfa4c762a09f8ea0c20c8b9bacda627c66a3b098ccec2ccbf6991b296475fa7ac14f7a1a324746889dbe99d80aa31b3ae6e50e2b251a68a9053548f9b8af1e2831bca15993765937778a53c537a191d254a53550121aa1959619d705286669d62955961cdc8e840b566e5ac8182a846193b59b4e361ef4f41d430ef20dd669cde3220aab34c698d341a24d11de669ef1908f6a9a24e99aa1929371625b97a6abc43463a58dde92bae3f39322524b1ab31d788f11a2be96f159b93752c78b4468d8469c1ca59e266a86724dd5d8c82f5fa8d9df4b4655b29 (by decide +kernel))
         (br 156
          (chk 9 3 2 2 6 21 0x12f08d1dd165095a8f9011f66b0d71d4ed5ed350c868d52555e878910a57895e48c7492ceda60fe83a031b202d323a86bc46995ef7202929ef0f5093743cf711d789eea18c8fd464acc95297d91b2361fcea48ae4548589bd3a5754249471449231d0416ba3a24b4f69852c75435982acc29542237154345cc14579ef1d59847d257da94565671d69a7c8f94aa6a522e43454a2251934522b31727e9df1f8e91d404fd172ef3ec69c7e764348eae4b113ac39054768737159a9a96449a28cc3c43dfa80abdae21ab34dcfb21e6ba3e7d9dc1e2a55995f1966859a449f26e87a34295aa8aa847bbec7bc655aab1054650f559f67b81e91b3dd3a730579cd2a6f28566232f72b24740352c6ea62bc534fb2c9b9ad599962d88fbc5259d9ae414fb8a857a6eb329aa1b2c5ae4a9b8d1225fa80b5c78cee1e3f4869173747c9f0b7789f73b699193ecef50d297ba0c1828daadde475a655d3711fabaac3beae9f41bac2ba78c1455cf758e5e8fd369e6b9d68e86a88d3c51952d357163d0247c2adfa8abec8eb027e89534e4b053442e54a68bc42960a759a337ac85654d3391d46cf73acee34c5b45a95424749b8a5224d192d6492a042bdfb1f418fb34c7d8cdac8fb4dd1552a3468bc49b9f678a8652c3082bacf7469f6b18a8ac74b27d831e27dbdd062331d0ce2b5571b598a5c142acf12866ea5c6d868f2967bab212ac394a320c346a942e5a6a19f6f123aeb8f87d9e2c09cdde3ac9b9f6c3478f1414b9186759dc2850f8eab4b59fa8916e75a0b194188ca3af745454c3d9697 (by decide +kernel))
          (chk 9 4 3 2 5 18 0x16e5fd56658bfbaccb21f5360d0604254b4d47bad860d75b99657c3d665245fa12a4c54b4855c5692a5565a71d0d1a594b5982d373b8d3c52b4d6130c8ea964254b61d66931b23751169404809a5aa3d49bc2501529692345991a68adca5b546894b354b32866ea50a56ab4c4de370da4817eb723caf9ba1258caf34ceb425070eb46e6e83a96931d8acecb192e759a61a73756a1e1aeb7df55955e92a8cbc5666e56430cc12cc61bd6b22ad6f4b2c68096f3b8ea5e2c6aba96acc742bec6879972f8ad0c2ccbf55c8f8e8b0a5e52bacbb8d55b94a97d2d5723a4beaf3b849ee35ccb0eb3c50669cdd2f2b66465e9bace1e3dc3c66e97c3e8626f712d626f0f35d4a0de52ad70f6ad350d16e75a5f05a8c641aa753dccb8790f20aa99ee87a2c7ba1e7f5f8346b22b3755254b05089528d7a59621a2d7a986bc1501a6c3c5361e8fa966babd5620c6a99b0f54ca9abdf656459afc8fa1ed3978c09a230468982759b69634d8bae8aea9b6958c3c30258acca7b4dfa2fddf1b20aa988ea96fa43ebaa6c04698fd2fc65aee3555ef5106eb87882b5d018dd466e09e831aab5b2e419348eb448e89e428275255116eba66a948eb4ca4ac63546ac3e868ebdc3457d20266b0cd3ac868d64416b2a4a96871b0a526486cbeb315508bec6ceb22a7bbec52636bf1f65990144a9e2e57ed39d8a98d30e73750e9a5aea30f8cc943c473b18f143da623287b5d661af4b1af0f04ba3dd66586bc3c97a9a0c13a57c755987acc35e96c30d5495078eb4e6e2c68ec555714d8ebc477868c75e31b2962fd193c63a97186f7a18475a6608d357c54f51f6a5a3669cbc2fd19599568dd0d5b29 (by decide +kernel))
         )
        )
       )
      )
      (br 89
       (br 151
        (chk 7 3 2 1 3 13 0x15d3f4ac9aa3f4f75565291d247bbbc92925355de689ea236ef59d0f8a9153d49b9f6ef52652a11fa87a3650931919152f511689292ecfb3ddde79236132ad27e6e91a025dc344261e43e5247a3652c1b6128da84791768da1f29a494f1e4d186c14424d1436de4dc4e9335d25284a6f493561e51482a1a1fd0f9bd24ef8dafc9b90563555356527a90921e5cbf49d3de4a1774f21e46494f52be1ad3 (by decide +kernel))
        (br 135
         (chk 8 4 2 2 5 16 0x11d0a58eced2323a9497e568f78ccdc92ce45bc454ea362fb59466a6274bd2b31d464ac92515b598e91d8c91d8ad74aca321253995f598ea128ad4e6e2bb1d46e7626c5dd4d11546464748aa3aad23a929ea9d2f48e91d9ba775d9c9553ed19494d74148a9f692a0b5323a8ad9e52d108b5c9ee8e93a2549d5091b1ee7ea757e236218d139916d71eb5711d2a54ab75591d3d446cd3284b9162ab8ec955d3ee723d4aeb5d1b9da524748d95e47677a313a699ee197053dd5e1a3933de535d17e29b732fe0b093ee6f492b28ea226b5119d8b73ce96454fd2871d9b8b7b5cf126c871e6a1a22b4aa2476b337171a19e74bb3884dfc5bdaf3b0baa12b8dcd235b9e63de374b1ea8e846dae3cc754d528f152eb24951d5bd0c594f78ecdc528d38e8d156c569331 (by decide +kernel))
         (br 152
          (chk 7 3 2 1 5 12 0x464d73bd0948cb39ae3c47735d19a1883d3e474b024afd196b894bf468986bf8384e97e8b4256b2477b212a79431fa5ea2d7e565e3499bc6c4391b52c52b460e35491335454544c9a31b9b89da9f3741c83c6cbb5f88dbbd093443cd39779a28ecde32a31254a53a535fa5684de3aa57789d2dcb38f1a1bd45ba4668a12ada4bdc83a362731d35456c550946c84c8e6ed3 (by decide +kernel))
          (br 157
           (chk 7 2 1 1 4 14 0x35c3bde292d5ca78379a307789252ae6bd4c6bc36331b139789065fa8c50a8a8a8559ccef30eb99e68b115a4b44ab9aa8ac24a4d14acc9637373ecaba0e34441c4b68cdd4618592bbe3628b371425191b5fc749b9df291af25a4d2c34652454a9c755d4a494a3a46d2983a0284a85259b9ae29f070814460f0d8c9377dabc5c95e40484c6d293ee92d3 (by decide +kernel))
           (chk 9 4 2 2 5 19 0x7ea2ab397a48d1b465eed717e8daae559eeef232524fd8e8a797e5e8c32661aa4c74f3a2841c6486afca114552a1a5ec74f392911404aaaaeb4d64a8a0213359405562cb515a57e22cf750c95152cb19222133712c51d4f8998095b450b18ea322225097f1d566121cc4f3dd32334d792bbc5f824997652af232deabd669e12458a8aabd66d620a8ac75a222b235ac52a8a91d6613498d850c251514dae909929095163224aef0a158d269f4b11692a122f71d62e9222e1b1b2367891b406128724a4950914a92a1250d3e3a43bdd4614f92ae45c89d355155b8fd52852c2636425159191d86d25a615a514df0d1a25284cb548da95421bd09107c0a9b4b8289969c7468854c6e0a5e9f669c948d9a71111da4a1a4364a476a7152124253e495056b888d35458ec655f372a61a2a4c6c53de28cd5e0e2fcf524a7ac8cf17b835e9279bde9629f1b55c4569f4b778a1dad4f15b233ec79a3af71e28da32919674764aae9f6ef2ae779ee2fe362b4bb91af68a21aa6d454b1a28694b8e9e72523a7e9eea34543f50d8eb4ca78a1455ae7e868a934b454c38e88ec1cfb3f55aaf9bca48ca3a77a0a475053c477a0b2950824b7352e9f053bc8e8a4987078290559632a18d8619a31d236689866f0d1868a53463a1a35914b5d54e4a29f1d4962a3dd1522a7ba8e52a12b2b290d275255091d54e970514a50a3a52cc3345e22be2a8dc666e204a5232435197b886b0cef4966e68c6d5629eb92bd4946da630d257d8418fd7b91d9bb4424af7ab8d13ee6f4926e7dbbe4739 (by decide +kernel))
          )
         )
        )
       )
       (br 79
        (chk 9 3 2 2 4 17 0x58a9a156b17e95a2c4a58fa37314640a578cbe9b1515b1120e55622aea922a70747ca1c3e620bb0f35d07107ab9ae8fc8e731d1e28cc144c51f7e9391393465f054c48ca12cd21e789a2a49493c4d19c8f143c6ba5e631d528556a64b8f120f1b43e3b3123a415793c5873923e9c93947693459191b88af478a324654a17f073dd4522a7dd0c5fcee6211b79a871597898c763e0d7a7c74b399b2f3ee464551d22b233ee72ef11654d1b595457e91b116618a391af43c54ad114f8d8c34457a21e78a94fd68868a9f1b426475517e2374f1e70977d163a46d0f1e28da9446a37192328da3a4753959d5391af60a1fb1d14a5fa3e97c3c9cbddea474fd2225763297abc2395e438e70f14d60ab482c6ca9a46439ae28cfb20d5a66bbcd38acdc918534e986292c30a95ca6e4ec8c9bc457a286f74ddde2f4b1bdd4620afd1fa9d3bd562e55747c3ee1e51d4ca197e439ee081879565155428dfa7bd9c5597f539bb447b9567dbbc8a915335de3bd7a2caa9b461f1913680953918536bab3cdda305419a62371d2548a9762ed9aef2a54325153a7a0e5663e61d1f50e3a1078f97a8abc51d46676514d134c9ca8a18668d660a5ec6c4e545b5a0b190d358c54c09864ca9e3dd1e688cd2b4f525c766e35d453dca79a223a6695b455451f4291947d2b37889150b14c8fa7e87f618d768c6c971868fb4e461de7e9697ba233729ea18c328e6e5a5eebf1fa4ab4c9b89d559a675c142c4f73b99aa1928a4c8c2b3494e5451b89e3fb0c61b2c6697a45582454f28daec4d93741d86af06bcdc9761bdc889ea57b4e5f0d (by decide +kernel))
        (br 119
         (br 153
          (chk 9 5 3 3 5 17 0x139162948b73559a29f29163395682e4cdb3a5df64c48d2e5e229e78ca559354fbae8eb20cfba68ad15a2b487592046a95a835fc5446d55759ae8c8f1464d70d78c97f4f1294e6333b5b88aa52eb334aacec78a728ca071e7fc3412e9b20ca79f6cd1f74d8a96711b2ddae25d2956a6e1a4bd0d65c8c294b766a9a5e9ee4c4eb17454ab46a9f691b344895a33523aa9e6a58aa360bd98ca43554f98bcd398c8ad849235551986d14334bd949aa1ef677d8bb1aa58c654f163233443ab05422aa55506912ed7f2514f5b88b1bece1694d9774f59c354bd5890b432d30d7888b25d9b494ba9d4b3aaf3b0eb3912e45b547ba9e78d16322369b10b4328a53d45379452b52f195282fe9ba6cc40dcd725d374f3dc65d9e471d06ba73192b543285d62b43b50cb0a2c238e25ea0c23d06fb0ad8e9aaf34b90d4742e5aa86a3a972df1b6584c4a1669231d16b56a0c43b2d7f37115465aa92854c8325c86b708b5657e8a95a8ca463a41c8da3af10bf66c8b20c895bc64976696741c26d6e4bb369615b8b29e5e96ecd9b86a9075153741d547b99a26c86bd915355231d10e7ba0f3913666ab64614b3c51a9bc549d534bd2329192a5e95acd4945ec91345e21e28cac4ad4688a8f3312c4912652f1d5294505bd373116f98943a75bc751b21a475e2436472923b5752c25e3a474a594cddfe514b124abd28a8d9febf23a475425fcde12a3 (by decide +kernel))
          (chk 9 7 4 4 5 18 0x46d193c43c50945d14a2bdc23af18d84469f15a58a7c56ae3c54b9d8ab2fc7b8f152d7f4322afb4ec7dd768b291192ecbf839ae172f18e878c76760bf2ba4c9a2a57899a2edf715536862fc668f13ee2a8dd0e8b31212a29f619b45a5c7c5bd7b68a9e799293de962ae8da8d5384957404759165ec248ea1223a8bc9a8d43236f33ee8a2ac5ccbfae8f26891d84bad1b12966a1a2dccd3563a60a8c5588ea0d4375a3650ca925546ad8acdc798bb04752bccbf4de2a8685552e2edab758f3a5c568622c970bf1cd767b9d743424f3a2cbc6ba8a9785299b37515434a54628d7e56cd75592f115b1aab45a589bd542b5d68ec54f7689637dc8c274e650d4b51879aed6b28e323cd539b84662a5eab49d6886aa6ef323b6315651d0c6a87b9473794a335d34516163159193719af722abb7dce49b9d6425762729b2edf62c5373acbb1ee5daa7190bb8dbcc588eb5bc8d42514669363349d48c8d011378e9d6832ed7e162d50d175cdc95424cd123b39ee10cf74066ebf24615da2c766e3accd9cc65461ee3dd224e5d71d1d74d0912a4a32ee3a65982a52148e91d7b8b135c918d891a5a123dd0d9ca746b90d5da555725 (by decide +kernel))
         )
         (br 134
          (br 151
           (chk 7 2 1 1 4 13 0x8d97ec34cd231ae414f1b383bae4d710d7e267070a6c32bda61429b2fc61d254324a8ca86a4d9c68dee46bb16e32d769ba3e6b8b195ec34ccee4dc4691e4d9d4bb45ce44dd86919371cd2317ebb26eaf4590555ecf012464cc509a6bb26677b3ab4949112468f9237eaecada29ee4151934d1f9c8af15745982fd3c62a1398ca46d717e659ae82aecb3d0c48d55b3ab66632d452b49998691aec56c553297 (by decide +kernel))
           (br 146
            (chk 7 3 2 2 4 13 0x30d3348ca295382c7c9486ac6d393f6029988b3ad331514e63699a5499af4a8a7299a760a0c345a871b4548e9af331fa80a36a35f91d46c63d06a7913392d6668cca2e370150cdcb4afa608c36b8cbc457d186d72d339559392ce7550bdc588a311154a3c3b9628fa85aa4e494a03373dd2a26ef75548fce53ad3 (by decide +kernel))
            (br 156
             (chk 8 5 3 3 5 15 0xb12a4d11fed512aa29a261906bd23f4d23e8d847c7441ca5423d4d58c9192ac99ae6d11562bd1b618c3b99def61a299c7455a32a7b55550c1999d715a9cdc61a9a255455357a30d7d2dcbd13ad18ebc447cb741c9bac4ee47cc7cdd6313d864a42a683b596f3799b4c2da6e4de3a13b1d2f45e9824a93a8326e41a3a6ba363223a8cac412d019bb55424cc9ba871d35d2e232172f74649547a373735d56464d58a8c3a66bdaa6aea0c345066b8ff50aae521aa23d598e90a3562a2ba61a0e53374eda68b15661854d55a7a671b2fb1d8388b4cccb91ebec751b1d611eb5b0e37599b96b4cd0753e5305 (by decide +kernel))
             (chk 9 5 3 3 5 19 0xab9ee82aaa75d44a998653d5a6a8d150c34d233b8adb0cd145d54b7a8683861a2ca9414f1a7854d3d6b4cd24b295a68c66361aeb5ca51b7e86bca4fd47d1daecdc75976619ae7a8ad1ea5d9ae15b0735e47510f507669ab51db2cdc5dc146b95a6aa3282d7652054d6e91d3e0f193fc4ddfe2ecd7b68ff5c99a0c9d5d538e99a56cdcd7ae971baca6aa48c35e0ea7895474d51a651ab66e346ab2912329e688f29d2b6cb11a687f96e8b4642234d5555d9bc75670f55fa32bb2225b883c44b7b3ab6861eaab4145c9ea3fd762fdaf551376bc6c7a853cff4a9830732d762ecab23465a5daf232464dd553d6a62468dac4a13bab693331190a7a8767948ada98d315b53a6cce0e2a6a49a2f50af58b5cc08a9346a6ad9b8284d194962f51337aab3070b799a328daec46b5d171517944450b34559a6222589d5174f1165499a78d763a11f46d234c9dd5a2ae56c74fd46c8fc145f9a71180882923454a7961b7dc55559d77074dc17e8b34d0529eff9bc743bb020fa45c453a3c5195ebdcaaa6e7f869a331123aa11365d9a6b112f233bab6674515146e6e788ab8a88fbc4a9cde9e35d1f3c5114555516f1dae98f3fd4f2367bbc6663c480aa6a30bf8aa3ad111da2a2b5d0bfaaccd42554d1157949a31508b2ae5f8decd0deaf83ccd458c880a3a7ba2d1f4cda73b (by decide +kernel))
            )
           )
          )
          (br 94
           (chk 9 4 2 2 5 19 0x9b2869bc644252948e967592999cc448e130108f9bce494a13492965dace1e63ea4a1e55448cfbaad4d75574baaab49b88b921e2e8fb5ca5447e1e61a6e2edf6a50a37b91e2eca30eefb0ce8b5293b2b4bb42d4e521364de6658d4f94d4c52d267229612fd15a4e8a35ba222870f2629988b43d3334bc54a35d0714a8fbc429696ff21e99ca4275063a94d44529aacdece554d509ebb3ac27a8c78ab65ca02a51ef333fd2324646c99d35fe3460e4cd1b6a88da9affb293346d4b3117e91aae87d0c68a1e6a8d58c841c654a53de33911e7595a148ef37a98d11fa328ffaed550921268a9411d4f98a6e1464753d6e7bafca7a1e2cb1b9b88d9c90f4e54b23a4c742ee465f95594a36081295717895b2946dfa9c89ba46bf8e8ad13978c1c999ee84933a7aaf2346c3fd1b6a8d59c9ef1915b8ca0f1d14f789f6536629d94f4263a4a55b1fa9d148f91fa9aaea78bbb3819107531867dc7e8a878a1ca4344c394d265e21f29465671ae878d12c5238ed24759f684a335323b459b94f1a2465e72f4755343cb3a123ce92556a687cde6623483a6e4de672343d1d26641e9e3ae6f539cc144ea6e5b94626cb728eba2fd2915e2b96e3ad09274ee30ceb28ecf37418998a6a6d1f5c81ecee43a6d3b0f10a2dc814585bda55521532172d7475315488324640a6d3a3dd46bf2127eb0a8f9ee5f906fba495514afb4145b5367d9d7431af390a33ed0f32887c760b1f2674f1467dcdea725 (by decide +kernel))
           (br 86
            (chk 6 5 2 2 3 11 0x4c441d063f6922de6e4cd0f1af231093f5565195f37123a4906a1883998ab9b9d6aa41c2be6e83877558c12c51a7352c74157372dd4f41c28e0e2dca39b89ea715 (by decide +kernel))
            (br 142
             (chk 9 4 3 2 6 20 0x162651e44d96f0f267053c49b96794a7260a8428c912666e9c93753e66af061abe6e988b101177dacd0c26cd745d2d6e26d635d1d64dd4e1e304c329f4321f315e5118a8449dc8a8ae8b16f670cbac9d75318651a3e1243c60a12ab20e849e6a126e8fbc67611930515ab89e8790f4655f373fc4d8a32bca1c3e0a4de12555feab28630d16f10eb22d8232d5e1865796f3732d22a19991913665a854f2ac4dbc4509e2284f1369594895944d767235d5b41ccb8d9554e4ff4248da2a84a846595e2bd422aab71dca1425563fca12ad370f0ab09155996af28c65c6e6e92c1422c836196e4c53651c8e92a52669c91b055adcff30d32651375b9624cecf59426aa1630f28c879e28b163acccc5090f4cd626597f537a8a58c12c4a987cdd1b0a348c7946c8b9bcce0a1374327694aaf63304415fac6c6c3d5057ea8c7ace413d427ec269222c54e72eb06196f3726d63459473307720ccb5b9370f0b723d059bab7091971b10963636212b73061e9cd254a8d1e2518ab3a90f468ab26d554ec919fe94ccd6260a723c491aa4a5a8c7895251ccc09bc3ece77aaa0eb1305fa12cab23435d364e5098ca1eb13c54a1eaa544441aa6508832866e8cac55e9d (by decide +kernel))
             (chk 8 5 2 2 5 15 0xd70eb2bd225d89bd349d7bd2cb79e2544f1469495d69b3311a235534be364de1e53d6712cf52bcacd76670509d2c6b2a68d72a6aad2d33949378f8f1536ba2c65dd4d1f1332ed0faa88d8fac5fa8dcc4556128d8a9abb3346d1a5752b19444a689badcbb94a1e8f8ff47dfb3903d50a724cc8790f4a66737828a346c23eab4de0a957e89bd74f71052ae6e8cb1a415554a4daa5a683054a1dd62652ba94a8487bf53a3f5051fa595057a9d62c50599a523f6730f1faa78fd7aa629dc7c0e69d878bf7594629b5d274fd2a55e3f67337a9c942845da669a286520b14e66f4d2526d153508f3231564cbf51107d46d2f48daf054a835d2b053d50a4446195e5bca482d4c8388b59dae54d299c9091365baba8b20f5359cdb4d20e2be0a2a74d9c8c12dc45aa75d879f54b15 (by decide +kernel))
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
   (br 139
    (br 153
     (chk 9 5 2 2 5 18 0xa9544254d73d69a4e4a94a562ff1197a952f735496a423549b9e2f51ea78a3e1a7b847cdd0d84937829091aa529fe78a0b3723a22d635395a6bd6d6e414f70d578a0b5b549294744f63b093c4f71ef110ceabb399bc1632eb15e49882cdcd75490535c2955e5887fbf54e2d2b5a62ff35cd55f85faa4d73f4f747d6d5620a569825fa6e2fd054dc6ba2c4b7e8d756c6354c1cf751c6c7a97a48a0a3ad5b1d68f19cf741cd74183d21a4294a6aa0a11bb6bfd0d8ed6d522acd71ae8ed6c5591686a0c6bcf4b1a8e2fc41b5d3945c1c475eaf77e93747c82ce4f751d0735e32c312a232d52b51f1de1282898ce5091862af8b569319cc6d4b8387ecde1e22deed31fe84a2a2e5592f45ea5e8ac747bce52e3c478a3b0d4254e21af148c8e96e5ca5c29a32ada12a74590d42434922970a778a5a84af4c14193b1dc6322a86a5c7e92e8e93b25cbfc5a2c5add610d9dac54e4257e836986bd6c56e473d1ab3720f392f6d352d460d38d9d64256f150767597a51a945e95ba9a5e9549bbc8a9ea464ab86a227e87abaca88ef1ea77db6932d52c3d5d7374c44c5ef192628cc468e27a6aa63190ef8a9fa98cb43b4d5849ea7ecde3a3f44a9ab1948e724653d0fd46a3a8cbd42a29cd9d5b5361a29af5a4a761ab1d4b4f5988812fcb72bcb3a4c2f92d3b9ebde1e4645ba84c11eb4726e5ad8156567a8ce60acb26e47478ce6962728ed2d37558d7839ee1ab1520e4558650cdcab17e356852c5af0f8d93743c87b5c4c4d787bd4252f57bc65962fc9ca3aab41c4f539273477fa3b1b32e0b43 (by decide +kernel))
     (br 161
      (br 141
       (chk 9 3 2 2 5 19 0x1da32cb130ccd529696acf461c3451c542354e29e961aefd3dd0d4748aa3a869ee7959857b5c57a248695e951aea3a3ab30a58e8c38a92386a345e91543646a59e546f12ea30c4f94e569973148c38cfc5c9165395a65ce62a56c4591557b2cad0c640547454f2a79e82b59a4ea94768ed38af31515afd498296b30151e4afb27a7f8fd4351d17a889aa7959879242354e67d8f2af2cc9f658ff4c4a9acccb475270f1fa80911474ed3b876ae51625292bf4789155298731077b994e56b347699a56d3c454fd618ad66cf5f63f43c62a6aae4406626b9faa52f33b2629c9631d7789c9e31d4043f6528890f8ea94957faac565de7d8f1296adbbd0f3edaa1f74752c98d862b370ff6a830da23be3b59296d59287fc74d5989252a2d54761a2971d20e8ea1ad52d3255667a21abad242f465aca3a475e3252d26acf43fe3b315890d8895919a6ad8cfb2b283a3a51d1c4de3aad23ad7263118a94f3fc92a2a6ad8c7fa971d24ad71aa8ea2aad94afc3edda53d496a90752cff43cf18e848dab4949487bde1ab08ad20291a8e7fb54a526e87c767221b593b51d26e9cc1c2c6b276bee2a21ea5bdc8ebfc30ca5484a391c1c6a9da7fbec7d9feb19e8f10c3a7bec3c63aff1f692bde52a10526c6adc766e125a590a4f69ec37d9ae23af152cb1137a5b2c8e9fa9e91aab8795b5cdfe1f64d474c31f687cfc4ea6e9ea942e5f68e9634743f952a54fdfeab1619ea3a5f51d3fd619f91d4dd4a5f6c686a867305 (by decide +kernel))
       (br 157
        (chk 7 4 2 2 5 16 0x8311190a5e731ea7f94a4e51a9e9fa8b0be6a916238af2e5194c506c73369ba5e90931246eba31fe1febf474c15650acb2b6559af2315d445fe23465232837d89bbed233fd56b1116b310d45525919df571315890a48589418854984853e14e1e8b07acbd252032139a4c929fb39121b398ea3ab659cc745b26837d946f70851ead198e31d06d529ab1879ee4e64a2f54d22a7aa7e4363 (by decide +kernel))
        (br 123
         (chk 8 4 3 2 4 14 0x203254847acc49fa5e8ca5290a5c6389580922af0f54952939d1c9e89f92ce42fcb97aa0243ccd57931bb8fd4f69e53d29566728b24a2369aa98af5657151d2912aad7a89493a5c9ce9e3b4f54947697e8b98a4c22c398ac2b572408fc30ce6774f878bd42b5ea7eca5214b92610f2f8eef557a0c7a81fe1d671daacce5213d4e643c4c6aec33eeb618643deab3a59ff2328ea79194046ac3e4a7f8485aa86b170f9790f0bf25e1ed5464ed989813ee523fc3b662acbec98c64acca672cb (by decide +kernel))
         (chk 9 7 4 4 5 18 0x4f53927bfc971fa24b01a79672b49cbc5fe31e0f231fa97a52b89374bd9a4f52f18729a79fe4a5eafb1394a55e639e28396677d5c163254f55e7f8b1989532c44867af54c458a7298bfc8c9fe4c4acabcff24ab139bed1d5587fa14869a2431314e5fec596b3f5ae9d1aa979e44145cac468c755626291bfd4e6727c7f88e94a6aaac8ea4297a344bdae7f9e4e64f89526e5cbfd211fefb41abc39a629765883306b59fa17519c6cdc851519b8795ad4d98bfc172ed7a979578a6cc5fefb11a588b155c8d163d5312a6ff0a53b5ea7fabc2a445952ff8e93e26e7ab5e5ecb498829fa979623f66ecb54d670f16b7a81cd62ab22428942589aa9f3347e99a618a722de23d642c70ca829e25cd725656b368acb0cc72c542af9284690a53488a9a9d22d716a8d55c54d58c3cc3988bed6531486721e27ed2d5122a7e956ad51c2be2a929ff3994d8c9091556cfd22a9fb19535643f62a929ab299c8a9ab6531fcac9da22261943159094d3f652334af30d2992d8d562bc850ba55a7c2952a2e543011725795966ce487a02ff0ab4dc4497e37b19314a5fe634581757254cb127c879055e3a96361bd41867f236c73126294bfd0654c80a2c3f5567dbfd0f35e46519673f (by decide +kernel))
        )
       )
      )
      (br 74
       (br 140
        (chk 9 5 3 3 6 18 0xc124c6095ed320e1bcc77dacc63bfc769fe5295e3fe4669aac579eecb16266bac1150d6a9fe528b1156d5619825e9da16291bdca3284d3599d49d8ff234d515efd7d851cecf76587fd352591858b55d61fed52c5312f586831fe2bca59f669a0c5dd076f75c14779961ea9c94a7352cc308f41b1c3dce6a599661a5df61f731698833fca332caf1fad39dd1c2f6a5bf5212da9fae2f50c7398c369cc5f615e5e98e7abecef9d93f14669cecf53dc6a9eb3191891cfd314848294e789de8fa1a7b99b3975a7c5286925a7fa05774bdda5346393194878bd562fb34c66b0c7acee8e4dc8f1fab10d32856657bb441d9b114f8eb1fe4ddd676ce54782a4425c9f39a7657873294cd55ae60f2419cc58b1c7aabd661ea41a62f7498529df3b698f53fc41dab21252fd1eb0d918868836aa22b12bdd6ad018d565b5675fcab4ed069792f14d16fb4dea62c497a9caf31d3769857bacb1658c13c4bd152559a69793ea717a63a0c94b2d264bd3f05f29c5893a57cbdf73b12f7dcc5670f (by decide +kernel))
        (br 130
         (chk 8 4 2 2 5 15 0x28cff30c4f89ca3cd79bbac35dd6839663ad87231ea04e7a9d46f27d6230c932c55efb0c15c5f62c51b7f892a46fb5c4a7a0f393fc5789728e46293638da45860de92cb5374bd156bbf451d3996a5e4b52f7d8acc6d2f12d48e7297c1d868792d4fc3bd252f75b4c27cc34e58e57813efbcaab32d4363630cff4354d918c7246cb8792311b7f94b4e4ff619376bcb55d7e9394351f40441ca79ca02c343da615e7891e41cb4304b196c34d3758fb48d6d0b1285f680b0cd73ae2a8d1073c572528fb2e42860e295fe5c9d67230c4e586fb2362c65a88bfc83d652241cc3236ff808cb46e1e30c879221d4913b8af44dcdd6a9 (by decide +kernel))
         (br 105
          (chk 8 3 2 2 4 15 0x3ec7b9f6b92bc5c8f786a1e57bac194ab2bd7263cec9c9ee15a9722df61de87acc8b9d8778efbac343ed5ab0a1f15758fb3f50f1dd5e0ee7bbf586b124a496da53cfa30dfa8a8fb3ad5a9923e47f2a0a69bbed0f11f7da1f598a9aa53c89122b4bf64aa51534bdf6484a1529eeed0b94550d7598630ca3bec7b9f6759dd221ef73878af3dcef56ca427480d343c5f72d6a8948a956bed018a9db310b3578ee4989bd652961856c566224c96a9ec3262618b930eb215e499874fa6c54d57d8d5a59150fd435319cae48340498b0d1707 (by decide +kernel))
          (br 84
           (chk 8 5 3 3 3 15 0x28ceb3fc6a9fa3343354b15274ad3f4cafb22a988aec5622245aaf11fa78a1a4366e162fb4c5013c62a8d1598a8d176915434ad75a5c489f61257d9d4d7769e2a10c72bc48a2ce62acaf59911498fb1397d9468d4bcd50a3aadab118d85995e9cb55962228db55862ac8d3c444636d72b5321aa914e47da228a9ab1b15e59ced632d08922df6116496b26abecd70eb5898ea60cb7315ead0f1286e656c6d660cb73658888ee44dccad49c3c86a220c7973c4c4d3456a1f0d25a86cfdaa7e8d554d4d564ef3f64a4fd811e286b54689df2524afd4c8913acd54c4ff0fad75883bd9b2524afd3b54a53ceb1fac314a768ca8d1fa52ac446ab62b23 (by decide +kernel))
           (br 119
            (chk 8 4 2 2 4 14 0x11afb4341b46b758b92c4a147b2c7f25a5089f2845cbecfe2b4f14795d3c47e94a79285eeb30e67d8793c5d6a7122528b123dd63acf7296362e4b11d67b94c8f788b34caac4c972172eb46cf24a5111666d41d3a26488a52f1132ab4290d284fb2ccfe9326213e8f24c49ab44eaadd659a0c7d849a465355996478bbce4d71432f244bbbdd6629d8229e3fcee83ce5628b1d620d826592d06f48e72a59fa9bc6c3791619ac79ac8b91acde21aeb350956a31163ac659392b537759cea64e53753d4b919464549ba96bd18f478cefb32d0697 (by decide +kernel))
            (chk 9 4 2 2 4 18 0xa341b54d727c2cdaa404f1929251e4579d6a186c6c25caf18c83a229f1da6aa4a752650629e83b55251624fa4294bd4af335663b526fb07aa4ab37da372f1f6758fb4c65a28cb3928eb2ce1a3eceb2223ecb33ccb441c9475c353e41cf71fefb3ac9758c8c13ed54a4af264b17db0c6a896a53477a85cbd4af768f52f6423d4ed5699511f94ce478a36d70fb7a8a176a42837f827d06458f14855efb28c769ab1b838356629bc84f1162658cb9ba92f5878ab30cf726f398089692d7a9e2babac78a5b1b0a735dd67ac3c87a36969e32310f58982586724ba46cb86a342e4a73986395e8093b4b539b1922252f521e7bd8d732e26746d56731e231cafaca9a26e92ac54d4f94d265294551a2c50f3dc5887e33a0eafa989bcb549494a4a4b3925aa4a0292a73539da0df617a92827e972d4547ac968e294b148a029788d495294b672fb619372a654dee1fca4bde961ef3b3d5168d8f72bc5c95e7d25b4da7bec46d4a5395ec3498af2ad3730d46194ed29e58ca4488f32f0fb3b64a4565e3ed2f94c6c4a4f2558cac31167ba1e578f5264af3693b35e36162fb61cb566495392c49118e4ba0c14e731fe367b91622d2ec30ad668c79d9ea435377fa1e405eeab1fe619e24b956419eea311b4e430e373f7d9463d5ee3d61eb3919714e44e69e92bdc8b2bc96c3c7688d2a659ac65a8fcec4ddf63ed377692d94c6ca39fe87c8d96fd (by decide +kernel))
           )
          )
         )
        )
       )
       (br 101
        (br 156
         (chk 8 3 2 2 5 15 0x60b0c928ed186d55d69e3552598bdcb9c3cff12596a2a53dee87abcb992d2a257cdd211f696a3369a98f73ec92d452da587dc647dc941071943dff1d4554a5ccc094a5c4c19ec64b72eeac871c18975182bac7da1e53daa96a1a434d54e9614c4829aa7f95f4f43d3729e9bd1ef627cab24cb3166609153fe9e3ecffa5cb486cddde03494a6d9ea5b053b43ae0a9f344acaea6ac3414255cf52d4be0a3550586aa6a31b24a529fa455d620d5e59915355498787f95ed53f51d0eb7dc947fc36323b4b6a3a92a1ad54565b3b2021aaff406367588520a9f3443eceb82aa6a215d0f7e83fdd7513f56e22c54983054946198292a42769faa38c88c9de96bad2f23 (by decide +kernel))
         (chk 9 3 2 1 4 19 0xef28e7abed1920a8cbac35602202fb1f7194f9ae8ec84455095add71f08cd6c7aa3b4b10943542469f7155448ec85d621b7123b5929efb51c475861530542546eb8dcdc8e8ff9ba322a2f746cfd46454dea75a0df72917e14b82d4c528b74660a46c75d6809ee355f72f202101a9c6d2113e7bacdde1018dc54f7548fb3ae6e1ea6ba3aeb8c8d5abcc4b990d416a6416962362a28509455058e8812745bc168e434eb3fc54a0a8ac74769aa8e9fe6b9d7478d86a8b33573eb59ccc31fb1b111466da306b34b0ef75d75151aa30cff35636a97dcb44de321ea732e6a94dd4b3f44de3a4f87eb5d514c5531b5993726f194c45b8a98d9671d2967da372f14a549fa9f11dad95b4c5378d9f6304b9252fb1fa54c6ee68d49c3ca39de405ee2a63a3d486c6caf2127fbae6e45449aa697a42f7202af7d9474dd1b47d1d7e8b716f3127c3f63a8889ba3686c747da7c5bcbd11b9a4c8a9fa3d4fd6bace1e27c499d6b70d575bbd151de50b5c2dc93456e659c3c28ef558bf45c95e6ba1e8a9faa911e689de549fb1d9689f0e630acc52a4c23d062971d44526eb28e8e9fa28eff6a8fd92abcab91613f093fdd6a313e879fa5363a43e1aa98ccec4ecb977aa220aff6b87eb0e8e51c9e96223546419824596eef29b191ae90d45d610254bfc82905a392d4253eeb22e963fd3b17d4351a0a52e5aaaccf50d779fb1b8095146498bfeae1d6abb54a59ae75a3454a74414d74296e17e53956ff35d53511295367afd87c8c54a5e9486f96aba908a3a024f49f24e9ec3186f5a587387896a528cb0d313bd0627b5355d4b414c197241c3c87890bdd524dd6e15e5ba365a82d1dd626220b51a3bad01105a3d5c5bc3e4620a1eea58cb0c43493a9ade3a97 (by decide +kernel))
        )
        (br 157
         (br 105
          (chk 8 4 2 2 5 13 0x6ac242028b849018acdc8e9092e45ca0429a7daa116b992bdc45926eb13f1f162809aa11b6ac34c17597321a9ee0480a3a569227929a86dad7252e122cc59d1ca10b3769ee6aab445956499d45395a6aa7c8d93d4657584a431d52bbc2166e42521808d522cf127dd67e86f28c3cd9dee27c84afc671162950933ad6b310d84a722b4a77eac5de8314e6089314e298b3b5b549d3f4356d67ec9572465250989fed6b110648ac3530fd45566549823555a9f0b32e4ce9fa9ca9a4d4a3f4ad14d5897e5cb5525978ad494a51894b62a929da27cb329dac87cbd5efb (by decide +kernel))
          (chk 9 4 3 2 5 16 0x14f23a8494a424b9296a6ef43cff0f14b5de7fa4c8e9aa19c8b2c3017888b245095f90921a8ec04ed5093d3f65a1aaef1ab5122a455aaf11e2544b96aa2aa11e27ea960e272a587acc78a5a3c485294fd4b60e24aa97b8a19ba8c428fd4b5fe7b8d71feb127c5baa2f72a290aced514a494d529636ef558c70a931daa2853f5113efd296a78793f450a953e4f562ef1eb0f59c8c52a2a928a324c86d45ea3c42353e50896c343b3fd572312586a5a937785bad652a4ca90d529525445dea8c8d4e14ad70f15e886c8d62ef41855906ef0b72accd2e61a7fbc4a74791d2f5113fc869debf85354c8e3e14ea691ef5354868795391e8b2f4908a3b44a55888b334f16ad4486aa42b64641bfc86bbd259bbac588c7599de9f8a723ac12c49ba3c11f84ac42599aa5a6a7b230a15391e4b5097a95b52a8c5295e5ba4c295374363a5a4c1a1e32b5487c7562830ff43dab11495d7190794f97e2fe1e1e48d7585699d5621e56a7255c64ef538f71ee6394e6708d63a2cefb18a892563a7e47ec6a7919bf99d0791898a937f1527e8a952cbc22cb162e5f19152172fd244a9589512e447bf507a988f335078cb1c485eaa692f4b5257e856b54b125e58bf551548a3c944bc8fcba9e333f5993d16636b54ed03465a90d8dea4b5e280a3496a4a49451d1ef563a1e25a8f7bbf44784faf4b175bbc6384fa72c714f0fa990f11ea3ad6f5598b175c650611f7ece5114844194e15c64598ab7ec54b59da97ada8cc955e4b51551c4b515bfae223e229f4e423d3e97a722032f17a9fc192d4c52f406a6f70f12d64c8fd52bd65e2154b4f87929519a9c3c9793e2e64a13e97bf5513fabd26fb (by decide +kernel))
         )
         (br 156
          (br 145
           (chk 8 4 2 1 4 18 0x13f232c718e9727e830834593725d4268882bed4b3f54ec329663c96bbe3641a8c9b9fa948fd58aac7d9255c96e46521a68ef9491f5e93d2a62a30ca52a4c12a254a9cb9829050a8a8ea9c15299e915a6e056320abd9b8536428ab552d56bac7fa0e2e49ea1e7dbac7596ea3119a6ae294b0cb19feab5392d4541cd3477ca48ca95422aca34a4a556b344dcc73ed1f2c5aa584838fb6ad4e7a969493b64b3117a4de0a56925988a50a377a0e7dd4d9a5fd1b16252aa498a7b071f683c7c5ce0a69cdd87591052dd563054643d059290f4188c97b053c5075891b405074f91517b5146586d726e4dd5a8381e273a9a94bdac8ef29677d65ae152d52f47d9014645f9eac692a943edaa92ae478b5e623ed070fb41eb2fd46586b3 (by decide +kernel))
           (br 130
            (chk 8 3 2 2 4 16 0x8d963435ae41baca59625ea7ea9a5e2a5634bd539b8b98a324e6eeb3fcb1d3e375134c508ffa888d94b53c75a70704ec760e43ea2b30a15ee6ea99517f966a5822cfe54d45d6c329efd0c1354a12a65a4065e1a71b1fa6991e930d3469fab091b42d65864dc92972d37587d7f82a6a6a6a2cab24c969aa7eb0d2525a4dd1a92bac3ead676cbea2fb1f62c453907371252adae978a92066ea514b9ba5eb4b067da35d719 (by decide +kernel))
            (chk 9 3 2 2 4 18 0x4be2aef41c63850c54fd459ee789571d30c9e859c84a59a68f859d6586fd6157523e296b38c9215d552cd528c74c441ea6cd0cda7abc76ab2485595497d7ea942e6b296a62b18a8ed2b456a94144f10a3157eb0cff94878a2ab31a634d66b9089598f143cb152876c55733108396a02ff14fbfa5e4b6a27f97f5492d4f632c36a94d18630d9b153c4b6876ac26199b4f8acb419a8d76c846982e5a715405aa47e9a58cc47e99a456622c65b590af69aa20faa50fd5c8e2295234f619ff29b18b59de485da58cc42da69a7b692854a76d652992bec8c9527792da98b108b5895256a5b194a5f63c61e20c23cef298d62a6a330e96ff162fb9b88d1ee69962ef8691f4b4348fe15b372995141bfcf729afbb19371e254d639bbfcf710690a52fb52858dd53752cfb1696aa1e7db4c699ee7f9f6a9429633ec9ed4c5ba1a779ef1d0fb52d6435e1e7d8fb9e9a3292f64a2c4b596b9e99a68858bbca9568d5334a947becb78abac589593b48a99a6adf5560935662a80bed0f4691d1bc7a5f51d1ab49968354b13b51a55a0290bec6ac3c24cc32ae2b2dbd83b5f678c943c61a92dd49b9495c4a97d8a959b56a21aa94962b329c459268d23a6a91d4357a5c90d49562f112d519f6498b935d66172fb1d67ba1b2d406a6524a7ab30d4066e404ffa5aadde3bc46c552517ba9ae23ecff539de1f74f47566d52b2468d51f775495deb122a3be4a83ac29eca492a95422e4205865c966fb4750f404579d622b078e95935562355019fab43bd078e9729d22a4560e92a1f2915eed1598a912569e2908b3949da4a4285671d8393d87a95a71b (by decide +kernel))
           )
          )
          (br 152
           (chk 9 4 2 2 4 17 0xb1a9ea499af732a0bd78d45196ad34a7aa2978cd9089987cf429f4757622a9a9a769e228f11534edb196b87cb442446c0516558ef7b8d32ce1e7d89143c879de69e5e5a0992770266c84bd23288aa67a212d33dc59c3c2acd3a99aaed1de2ce1e2ada73d3ed4a1db2143d0b231ae7b93f8797e565de2fb0743da65254f9b88099a76b5559202ba8bad6d5391bbc6a8d59197e166d587aa4528c32fc80da490a35aa3eddad39e8b91de699534dcc7970b9b19fe87dae5b1b21e66861aa6aba36ff3dc8f92e66a6e5257277cb43c4fb4248ca349a22e522355a485722f4b93be5b4d2364650f48dfe20d727b8ff535213dd5b3d29a56896c453e54e3a8f6abacaca9a949aabaa7a28f492baa6d8d5b4bcfe1ee87d749fdc456c86321535bdee460fe236b2b14a48e9ae12691d353f1914e35612b775bd47b8ed2932318658d3a2e53e4c8f558becd71ae7d8deeb0eb4bcb187adea21d69ba8e5fd8c2b34f8dc047dc45de3dc78bad1140487a6e9f8bf77975a8bec809f66a8acc6ddf23548bf08362ebaa3947a492d54bec5997ef116688bb51d242aec05a72512f28d378d8b48d55ad59a4c6ceb1f747b18608cefb19aeb28c3eec72d17337a984b51da48a5b883ee9e5fb47719bc6d6614eb91164fa94ed14aad0e217f7d2b6e2a4c6c25cca9e95aeb13d1fcad1331b22d4a5cacda622d535b85c89143d9a9eb5459972a50bf6690f9e8fa991aab11725397e58a345f9562c6fb6a9a62d2fb34cf11a67d528bf34c6a99afb14b0146c6c19a9eb55f6eb1a62e5f675ab55315 (by decide +kernel))
           (br 146
            (chk 9 3 2 2 4 17 0x80a2ca7acc24c834867a465512de7e13f4b4fc78a1a2865e8eadc3348ebd505a9b0719232a96b8a98f8a335c86a3c29547a8a42acaa45a5ea1270f4fc8fb9882a4ca3b1adc334c1a99062a4d782c64d39b9eeeb040d355d4b4b995f3f8c9fa24cf5334c1126bd7585290aa8932fd334eb0eb97962a934eb215269d4c27ceba89fa69d2c7e9ea7596b69cfc699fa16294bf5eb37b18fd4dc29cc3186a57e9a7598087ba3c31d1e2a3294fe32465faf509f638a5a0afd2a51e69d64698d35444994ed6eba3bec559fa3d537759197d98b334eb87a9e55cd33c4fd1d67dcb57f2ae7ecfc9f9a675adc5bcdec631c8c8c34f6b2b1bdcd32ae69a32eb4f86f4dd3f53e0252d511ab5593eeb6b8c120b3747d59232f51ea59bdd472321e51d1d53e7a94861946bd3551d29f295f8ed0d24a5851633d61d65f60d17ec74692c45deb659a3a54d632c55291aadae30d0d354bd20a5c8a8d6d4e479aea9758294d56197287a02fb0fb3aca9aca973753da71b0bd758eb97a6e2ad0d6b95935c6bcf52f808fb35c6a9825ebacd3a383ed633ad9af719a75a8cd30ab6b9f67ba0275c6d2248c6097aeb35c559d6a334c35e7a94a931b52835e5a9e94a142d759c6cab34e9e07ed3eb3373ae3aef (by decide +kernel))
            (br 141
             (br 138
              (chk 8 4 2 2 4 17 0x54cfd1deb4a8f5934d3f23a14b1d779fa13f699e3713f58913f05b691d14b2d688a476fa7ac2ef3f461bee7b370d39ecbc5698677a0f291663ed7266a226ba1a1871d2e5a72d0c32e4d335e7a62477a8f1d414779aa82ac33d9b91d97876becc12ad0d11d5c986d3969071de7d9fa9fd2416f1eb1d86528d07d95f634fee258d6161d69a38415a280a234f5867a1de3bcad35eb33d9193d34e5e5aca35ecc334cbd8a4d3d5930e8efb1ae8ebbcd11aa8eab47789135d1d2aa0a8f96aa46982c5df5355e7a4f4a9a38a95866eeb (by decide +kernel))
              (chk 9 5 2 2 4 18 0x2e35b17a87dbcc7e545ebbcfd0d33c9a25483cc05aa7e8a8b54ed3f6ea3be234f105354ffa9bac759ae618d73acc3428c33ad535917a8e877aa36f12380a0e69a3b4b2a30f6a9f72127ab08d1a4835d626097ea223ab36985cd24d3308adaa23fcb3a39a70778851967074f4b1a3b4909f2b6d751cbf5128ed3a594743caf4748f1fe9d3b4a48ff78ad288a7ab9548414b9a8ab74719a8e9de3351d3bd6651d1d34cc35f8a1488a8a7d1d415215c883c750d56d247f92134e8e878ef75cf5ab2d11d23ad39e91d3bc4b5de50cf42b692a5ab7516aca49692d206923ecd33ad0f4767a34ceb27afb82cbc3545ca97234be7a3ae1a2963fceb2fdaabacf475c351a4bcfb5d5fa0ff3f69e6b9d6accf4758fb6acbc8e9ab2154875a0afb2434f69cfc167598e8b10c6c3186a35492da89110acd452d46b0df6849ae0c64e956b38788d25af127e7d91ea97583c4cda8cb44251d3342cca7a7b4cfb0c645b0e0f492b65aca9a78cd7da1f3d156246a930cd353bac172476df4f3ae7a0b9b7d3d1d3ae92ef6acdc5a551ac9fe5e8b129e83a345c9fefd29ed31f6599d6a9828699b5a58888d21ed53347d97260bbc7d8b946aa477a46879f6d321e6999a8ea864241c6bbf4eb2a2bda9e7eaa43f4c3839d71d42454c4484a023bd2144480c74eb9eb566e0a7a6f056b99a75cf4335f67fa3afd2428e8479673d4760a2cdaaa90fb9b921a7b4e7e3acef5646b9a67d859c3cfb21ed3ca859c05ab3d0a934e0b114865e3ecd7474619de83a1e9e8c328d0f46846cf55634b3d91bf55121e77a3a20f1d59b4e52a5 (by decide +kernel))
             )
             (br 151
              (chk 8 5 2 2 4 14 0x93294b3564b7a2cf71598e999485162446b779ef6314f7ba7e0a7399511aa5395f194f5660fe27632ed2655949bd61e5454b5660282bec464d34463e779f6545294741025bcb5a647586d59b838bee7e47ca53d47ac3c7abee921ae711aaef25a8ea526acdc2b5aa7ad24c31197da96d358e9a212d73bc2ddea6a9875b0d53d6a6fb9e8812a487858c66a6b1b5cfb828535de6bc25050d33d6971f12d9bcf62aeb (by decide +kernel))
              (br 159
               (chk 9 3 2 1 4 17 0x52716ab1ae415371aec31fab155bfc9ebdc59887dac4b48cbf91e8b292b37a82be5a94d8c96d1d8651d0f30e7a2fe8fc559a23e3dd5a87ca53d27b231291fdeb21416a220c4b529a3b0c90a1eaf12d18ed64b51eff53e3217fb1a8e908c32c7935599d6b186334de3554f2c4feb30cd59a3c2c6cd3fcce4b51e8b54bec9684bdadf6a9a4652cfb61a1e8eb4c58ca3ac68f08f96dfd862b49f232ff5ec3d68e7fb0cbf91f63418bf91e83458fd2e4c34dc3d5fa8ccb427dea669872159d6cb0a9a3d505ae99a20cc3a888326ed32323eda626ed7a994ed63d46b9172334d6e3c4545ea57612426231f416ae344424821829f204ea4162254b5c468a53555d2161288c7c84a227b91f68a6e5e952ad18635523848c38299a4295241622415fea7519290c27887a98582c185fe6e8fc7587191fc4651f51aa4609866bcb445add1eeb (by decide +kernel))
               (br 148
                (chk 8 3 2 2 3 16 0x15af529445bdcef0813bdee3dd0f4bae48794ad71ee28efd465226bb0c77a1e1eaabd2deeb31ea7b9fa23c4655152dea61bdc59986c714ab3aa223d6352d3d0d0d26a28cb1ca8a5dea4b5fe83a382868e538ab54e6ec725aff0937baa25f58eb9569155444566e9eab55e2961efb1f68698e4894b14a6aa45868eb4c4dcfb87a1a3dcfb5c90d3dc45bed424751e43cf73ec3fe7a8f9f7471f737528d73dca3bedea4351d23a86b4d0a2c46bc34d1146b0b4c7aade2aeb (by decide +kernel))
                (br 117
                 (chk 9 4 2 1 4 16 0x3d4b74255b1aaef1725849d699a22dd213c56121b5b1f64ca3b15345de0b186add153bdaf490bd435aa0ab5cb55de14bcbb550d69c7c6bc6451e2a52ca5c55ae7d95b52c7dc3c3bdaa8aab491ab747222d71aabd90814d5ad53ed0f3d50514748d5382b5cb5905455ae77d665a2dcd38e87fa3a7aa8c3fd6ba59f747069d1e127ad5e3f3d1210fa8b0a58ea42a75b8498812b5622054b4d8c8ef05347e12789f6d329b2330c5cd63b5a0c2b6428c8912b6122b5f7616a89695358dab6b2464356b585de11d7aac28b2a54eb78a8399268e96248d4eb75ac45a3b1982868bd4ad10359474d51aa42a2a8b15aef15abd2b24ca3a14f093bdaa51c91d362b0d0d62f4a956897538ef29d1248cad22506ff0a75b88518241cb5154597a54c15473716e778d78ca7a2eb3d22b491aa6badea64245bab6a591554d34829aa3451a355de8e9632a6975bcb46a986568b130cf54152f199b8355df63475191861dc81232f54552f3723a7dcf451aa63e8f (by decide +kernel))
                 (chk 8 5 2 2 5 19 0xd5205014f4579aa3f65a2dc939e88aa42b352c74808fd2c6a7b566e2df1d96a2c969214dd2d84bbc9ebdc5262a354508b12adaa7ab1c2a4ef479a633a5c4e91a2ad428aabc7e9519b87aa9a5ed651152d861eac720a54a2aaf5ca7cb19864988a9aa8f058d45197a9fe832d6ab18654a32b3638c315324e9e61bd5ee0ea499874f69d1c66859b34ff8888cd74c2a6eab24c26acdea2ac93152cd3d62aad0fd7a8535ea6adae6e15649bd4cda3c3e5a30cd34dc7a8f57ba2a69d1d0143e7a3b4f520287aea19a8093f71a796b7acf43fa332d90bec535fe7b9157794b2961acab84ae5a641d473dcd7618565de7ad24a5d3c5693ea39af07598f77d8a6a0b07156d39b94b1513f52d8294a7baacfb149a69aa43cf75994b7ebd43fcd741d474f29683b4ca98c3699513d5ee7dd667b23 (by decide +kernel))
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
    (br 159
     (br 127
      (br 141
       (chk 9 4 2 2 4 16 0x1054d882a7aa723d16fb10e5cdae77aec4388290594b1df647863ca5de405294f68e20b736bbcc6b8bb789d64a48899a76d15f63f692525555bcbb2a60a3bd5b1774f30e77c75119eccc298853b5457d8fb31d4f53aae18efb3cc82b5cfd4d84d94f6baaf5146577231394a49b3b929a3882a628cd2d236b848c6463d2c1aa6326d224092a5ebecd711d3eeb66bc854e4152355ca723ac3aae53cc452d4ead92b19136fba7b0c909056b854bb4cd1db2163df619a712544d94f4b63e9e21eab98f5b1f64dd3e66b9863bed210533598f4f1366baaea9918fb3ac769527eb1cd777aac639ae47454a0b011df3d918d715a508aba7a12ef15c77a54af8c8d71097792b194785b272a135c8ea666bc143f5458ca0a416021ac9b35c669aaef9ec8d4ea3080d158ebb84598c534d899ddd5724699b45d6246afa6cfb1235388b4d92329dae71618b113aa755c768ed3f44459a7ea754e4d8a2a9e3ac70619624e9ddae639f6a92463c7366bbbd5628a7ec8cab4750514e559aeed4cd4743 (by decide +kernel))
       (br 145
        (chk 8 3 2 2 4 19 0x405369e8d69db5c80bbc3554b4b8b0c34a1a89e28c8a30f5a4a1280a66a7adc2545754e1a54e7b51464569e2a96baec26e66eb292ab8254a9a4a8d57465aec30a34b4950ee5baa484c04d10d1a5a033d465ae4748ed3c6094ba7a8ddeab06b1bd674d96729e87a8ab75593375a9c42484a8c834e451d5dd628cb74e4a7c046ba0aa9559e73729e071a7a6c6ba58b7a9e8b64ca31ae29dda35e9e77d2d5622de65256f4352975d0cc894e27b397894f4b60a8092d14f198493d4b44da4296c25e6354f14152d40686fb (by decide +kernel))
        (chk 9 3 2 2 5 19 0xa9153419e6ed3d6423ce522636b137732c79759e5afb1d6445675b482a6d1d968b29a2eb1d65e87da9dab1198d0cd721e9088e9ea6ba589ec752950d6b484ef5b85e9fc58bbc8792911196af5213be961a34badadd060a1a2c8fa5c74545164b8e254c458622c0509fd5b68d0cef8ea4283156689868f23a848c32a60aa28d1a1c64345878ea1e08e43a0e0b292865496e20cc3344a98c8b7908a1a031d9890d16ecd26652a775854a4294c3c186bd968a91532d6693d6ac45f62f4ef2b484cf4869eea8c648ec8461e3a48ca416eb6cb6967582de971d50bcd47370b7234d723e6e778efbd94f262f1414add0d0f4d8ef50cf62b73d4c5110a78ea23052632d26214f05948d796d0c86a42adaf647cdd8627a6a9ae6694a7ac74bd886a229716e485df9ba7cb44a56e96c3d055d93d4444a69f054b443652416234315150d1a54cdc8e90f4b552bb558a6bbd05252344a7252a129aab8ea1282cdc2dcef9b9372d1e657d37157314463a26cef96d0dd625b4d0a996c3c969ab1125a8f09b5362294d0c2a49b458eaa8c15f7331ae35c98acea7cb4f117aa29ea76bec6ba8e423ac759f698c3cf3948558d57dcb4cd40475c362217a47a9c77bacd760c9b2acbb28e333b (by decide +kernel))
       )
      )
      (br 157
       (br 123
        (chk 7 3 2 1 3 13 0xa9435a6bf35c8e95b88b167ea1ea78a8b271143df647434cfb5f9af11425d733156698fdabb2624a809deb73ee932311135d0143d36f310d53da621288a14a9202d791a8c8e8b931e227e90f7d8d33ee666b9e72f (by decide +kernel))
        (chk 9 3 2 2 4 20 0x2dca7a127aaccd70f51eb3329d25868d12a25b9192e55fb3c25115fbac19a789475252992a66b786bbc8c8c7558fe69bf4928b94e5a65d9568c9234cdaeb785cb4cb335d4e2e51d446ae2deb3849117997324699ad6ef1df093cdd61af1d5ac8748c4791d6390eabb4c258ea489aeab7ec6c5b9e66890dbfa120b73f5a71d445294cd4e11b999671d44523076d26465ae66f50ed59bf5ae21b1b48c2992346506eb1664da46d35fc3c0a763aaf5b699d62ccbf1fa14aed4a557699a288a12998bf42576ef1deeb8d863c3de72f10691899344fd558ed2530d27c29cb77693299a46f569899a36d309294e9b69911465770d177097788c90977dcc46623332cea3b4c77c8dd648c29e33094454622a8e8b792aa2b0bc44d89ba3a370f79c7c419a62bcd379ad648cf384876b4c832cd234a6324852d15696bb459a628c9e72906f989217691994e5cb19637691911eed69c7c69abe92a42878549a696c54a7c65da5650f3b653330ab418ad425513bde7236382ac9b99b1d231fc79b2e5fc3c4cd0f79c243d54d295aa5b52d94a4719a3866a4b193bc5ea254f119928a557e2a9f28e2e4bf6989b172d34cd0664d6664cb314e46d513e98aaa0caaad762a17b25a6891133c8b4d2396ac4aacbe22267152f4ef4851f267192a62430f44acaed2324d8d5465124fc44888eb8fad6d323298a52b326688a1e90887a2c8f21ea11e5672f1d6116832af272353bec14f8eb5de6475a65f8d52f4576631d52e3e1365ed3c2854a5ec9478c7c2b6124963e6bbac9691d6995658d3992bbc559e64e4f392a12d5918af14e799d7237d8bd878fb24a7dbcd1d2de5e3ac3edd69f35455ad71b17e699f71f1d67da3b2d1f72f1aa96c3e2301 (by decide +kernel))
       )
       (br 151
        (br 105
         (chk 7 3 1 1 3 15 0x1335cc116a799bd46a8a71ab192a7214a5057abec21e43e42f57dbdc7abcc3f50d99a4abb9233cd5d496c6ef06195f2d5ed33485f613daaaa495485491fa7da92ef0c32a5f6bf8d91d868b958e4624afb434fd7bd1476a8a8a83550e4dbec43bcd638795b7b8a9252f14763210fafb54ed1aa77d2d1546e23310fb548475de90b547dab62224a7abecbf1eab78c88d3ee0aeb (by decide +kernel))
         (br 121
          (chk 7 3 1 1 4 12 0x1151168d88d5ec1451d36405532d1e28dc8c4395bb79762b9018d973405525fcfe30eae90f48ea29b3cacc3452143ace4b84748666149a3c6c3fc952124aaca8b23a8898c3d055492110f2ba6cc3afbec7da4a15de26a96626c98a1c761e58e48c3b35d6f3ec969aeb38291d8092331c971016bd2e2b4324a8d88aa4a3ee8b094065a3ee46ef (by decide +kernel))
          (br 117
           (chk 8 2 1 1 4 17 0x80c3c829eefb212ef0a13ee1f2524aad9f6bf09699b11153057d9ae52e122f4c12dc2de22ef9297e17a58877b387e9b55cb70ee779f6bf458a8959b3beca9b5d772324214d2502f5a2774dc8de27b9f65c8bb6a9212f42bd0efb3bcf70d5335f6475a27917f2e4ef3bafe2217311476021f711475234943bafc3ed23b396ea982d0c54549919aa28efb2dd433de224f446afcb717ebd50e0b3311a10f67828a8d1ca1d562242466a1282becb3a87235f8fb47b0c78aaa294fb4459a568b3becef6a9ea55c9c976872de0b19 (by decide +kernel))
           (chk 9 4 3 2 5 18 0x4246697aacc8c564cd78ccc5d93a5ca9620a7ec24ed8dacc4ccc62fd66404bf31d1b1e646a1bbc8da1e2a4976a8a98290f15928b8753a2ca3aed0e17643d2540484a1f674d9dc5de365d8426325f952bbb982b263192a4ee870878f65d5ec272b93daf76743a2c43d011e50ea728ab58775fc3baa4a29735cd9d0e4a5054047ea027953abd661e290a32878a9485768725a8ca1e4a6429b252f515e4450fb3aee59c4b5d83d65a9759d3653a190f15a22d9a4448b5ca6c484ef848ef2a68abb3d484896a38bf484ef12e3f16d362ed6726d5e5399911232f551509092c661266aec2ca8ab39454254e465eab3125a383fd1c9724b198492d5151b464a39255ea430966848b350915a97539052cd19485ea9b91bec3d63233551888f5444c1416aa153454644d9a30929a8ccb484acf215d93d464988a9a2d542a50e8ca42bb8d8a94844155290aec3ac6cfe5fc768ca78d54a75782bc9776a9b1941672c310f21e29a6e8616c5e952774e5864a55325ab2ad3472b487a227910f7aa12a128e80aba84d15662a2929252b50122e223d632fb13d525191ea9d7da86b31e2d718635cc3a19df4b918c5a46d717743d7f4dbee66f7 (by decide +kernel))
          )
         )
        )
        (br 141
         (br 121
          (chk 8 3 1 1 4 16 0x2a49b15261937053c494929b995156529bf909cb9454453148c3b5864fb4c1dd8623a127f6384dc24cd0a931d0f7f13797a3bec3eea2549a6445314e430da72948c509054453154acd8e34c872cd23abd3c4455240488894d3da6619093fbed8e26c66933849254a68afba3a3c94891c95015089d7889edcc4960b6d4d8a144552d709cc158ea39056b843d3cd74c50f4d823b1d4726cd78a89193284b5cfb21d2180845652a3bec82b5d1e8d2a2aca52253736b9291054dc3c94b4eae415152db2516155d83b688f69e1e8f1f0874a5774c58e1256b90f238088ab1c98b4cbd4762284bbc8e87f1da58bbc44523a8abe9f459d64f45cc456d34d5f475862a4ef11d46b0ceb18680b4d1e43c78a463b6224450554d448891d50bbd5f5990108daf91f2cd530534c59abe6994f77c8c69c454737 (by decide +kernel))
          (br 117
           (chk 8 4 2 2 6 16 0x14330c2a6a28ca13254cc9098668a661e3715550f4250d6aa0b1115a619a2aca12525334255982951152ada290d415733ec3ef0397266d720268a8ab9cde7a2af654254592c8ca8a32849199bab2998aa9ab214c6222e280b173d4944851180ae256b17970b8c04adc0901accde476f1469189ec25059990961977262692664a24ac31869eb444461b33788bd49486a12d50f15f8ef699469d2b677947210a578a0ad7b7905405091a6acdbcacbc441501a19a77720a7790d416675f9b9555657d24b0f1735fa6e2395924b4953c1499bbc52c05531d15b35d4e65df650e4a202929a33735e462f4f14363b392e2435aa436b23ee8a878b914efb43d0130e224452530d0f4063acd22282a462a3234cf1614c8d10592a22415119eaa4d17d909414fb4748eadb25ad8f18fd1c4952334e1e8c9252be4dc74d724b39829df29 (by decide +kernel))
           (br 97
            (chk 7 3 2 1 4 13 0x17627ecb234c476ca448ee2bfa4b8f19ab3155918a19e925455118492948d5f11e671dc1de4694ace8b471da88a6231e4622449463c8e8a98aa52213e47a4566a72461db454957721040a6d76aaa8e49492d1d292edda2ec5d9229eddd47176cd888912ec425fa6692a76d1ca791a1c4da7a31e0a2d705a7a63391099197d88836abf0548cf1075acabe91a4b554f8a7c167337 (by decide +kernel))
            (chk 9 4 3 2 5 18 0x1092a51920a94aac4f57aa2925177314865276bec7ea3a4e90e76bbc2a4fd8eaa23f6b2545391367ec7573a98a8953454949b53d3928a21d5253858aa66e152afb36424f633111da9cd1df62b252d3c1fd563198f3726cbf57c3eeee8ca8a8eabe2b57757cfb908fb4666311778b943d3124a15ac751df69b14298bbc1054f16dae7d95afd15a878c729df651e8a82c6652b319a80a0a494ed41556495392b276c76a62ec22e22a9a525dddc2ecc79884068a8acc5214dc459153cdde228298df621c56bf4688b32ed4a8697e1aeab9bc745dd765585cbecc657d671177d0cbb976b5aa69488888b43ddd374144dd1df62fcfb778fd2f50d4a44597631ca76a8bb31d6211187a9c23aed0e27b110665492a4720a894dbec47576ef3190d21ccc829fa8c88ab1d36414fd4545e95a7ea2a5922a8d438b3539513f44394e9b1528a8ba599763f66f4f13ea3976568b34de9e2ecc729d37455c8bd21d110bbb28c729d37450888a68b26cab63d3c2ee8e63a9e2cca72ae6f596689b0bd22d8e9bb3492949555612b4d7a7b020c78e95b4f35eb235d36b318e2fc45cdcc7a79aeab1da6aa222ccfd8e84db1d371dab356d15de4745264a76ab343544c5c261f232027e94a94a2248c92a669b24aacc051544453892a9cc74daeefd0b3a7cde3a16d829fac74dc2ee5288929569331da4fa2b114a4bb57d15f62fcfd878a7454f143c879764750f7e9e32940487a031198b4cbb9a68693634c6bcdc5b2ee699366fac8d3528fd768a508d2fd4e9b1666388710da4a334fb9b345894255b5e462645fa2c6bc3426d7f098891d35e52a3 (by decide +kernel))
           )
          )
         )
         (br 153
          (br 135
           (chk 7 3 1 1 4 13 0xf75f545192ff291db4718e3c59b43043b1da720c88a52af7d846a5254bed1615cd12f5294dbcc8c90a8a92d868c1c7ca716e42c34a692d88a32a98e853c74b92feb5a6c47572528c74daa662d30a93552934de626c4356ed33ec7d9e6b5d363e10e639aaf3a18f53ecd15faec86866c75e27aa52d70f34d90e16e7bdecbb57d516b87baac8b2ed7f23 (by decide +kernel))
           (chk 9 4 2 2 5 17 0x5da1aeb3f50518553eb2a88974dda234e9bd657af32c64b5775316e23b0dab85460a7aa3284d5c3a95ab79b8cd25494abef516e42c25ae177098f8a7a6d371ae9bc25e626c78952bfbadde5fdfb230f603f6bc365226d1931c3d9370d23254bf63a08b2acb78ec354769877c756363c832b547425d630cab17b4d8c755c24eb918d74dde6f717629b458289b53cd791a6e26f7b09b5ed525bbccadb0c91a6e1e725b4d443d9361af2d4dd87437b8a927a868d72cf69a8abf232b61736756d6ea1cb5057589528a4745ed149ba949561852b5dd648d5af74163215a45a1a2ae6ef73cc1dc8f4dde71f69c44a8afe28b234b4ef1474d98f2579848ae3290a95d8fd4184dca4f669dfca7ae2bf8f79310eb188709bbfae2c7136d194a3c484c9a8b7fbbd0c0ae8758d2e5d8bba3947a68f510ea7976ad2ce2c4ad43a858e4a54d9084bb346ad145cc8d52f38a86a9da6714a7aae275ca42ecad495ea33456bd5da2ee47478c95123ed32ba539565dc64564bb23a9e91a6c12f1947d1a47dead10bb26c835894e26c835caf44252e5e92a5ca94a4a9ec0ae2a9232a392a96a5291bae0a1ecf31e76708b47afea39620f69098d232d275ac6bea91725d956759222ec4b52ef31e75f5c482d65522e56f0bd5bcc7bbaec63a441d65fdb15cdde5ab4ab4ab4dd0c589722e5055a576568f1a3d441068fa38afd1e62a79d60cd2968f454f55b19162496621ed7215ab963a42d388921424bd0ed8ca123ceb212b454262b051e6a7a0a8c8639a315465da5c6b3291fa4a642688b154a9431c33a1aa28c9a615a79a6cd32a6ca26c890ce8aab4a7a44f6176eb3cd0958c455efb (by decide +kernel))
          )
          (br 145
           (br 125
            (chk 8 3 2 2 5 17 0x1453ad163ad0642442517554151f7e8f71764593e878c8fd232bd2cd8611655b34b18b63f976c354884a32c322cc58b67a86641883149299069761d9c22d2f8727245906a70c344505ac84fb0c8b15ab9a291984b1c284ad8c952bb0ed61b56abc999c669556a9258c876d84d1465ea31c5bd15638afc566f552aabf8d54d8d58c863aee2aad18e75937710eb4deaa5dc168a4e53d3563b8d57b9e3112beb3939778cd0bb11a1d53151152f59b01acd0c25d7b8aabe8891518e96a7b65ac8a1c55ea28e9b24aacb3f51848ed27d2d26d052ca5968e4f98f1509ba8c268af31e284a320cdde2ad670c72ad675c854dc5554f8667aa2c5cacebba18ed15188b35054243c50e22a87669ea84d9de6bf8f15fe6f4f (by decide +kernel))
            (chk 9 4 2 2 5 19 0x1eb2542478a524c9a29b54c788d116f0d2e4ed8e8f53c6b243612bb20a2ed3d92ab2b1a027692540612ab17e1478b252d72326882feceb724aa3c5acd3635cbfa1e7e8958cbb449559b3a121666728d01565096be2d56a58a2c948cab34b3b686f720a1465bc345b8b7b9aaf670a38693e28d0ad78490d55c8ec655110d1aef5464f74468621af54b5091ea56aab4514f1dabe8c869ea8ca2257d432354b2a4f1465116be1da22644cc452910e6ba54d51e266a74516866ba9c41686296a2d457e37af45e9654450da1b445e90e7b85bbc4f7285ae3dc80af4852757e1aef1414bf53aa4c09ee6b9e268c664aeb1118e9464391928b090d751e2d5650d51464a90a642c2420e1a829096b8853d55b874042028ed0c78adc5bb5e1a50c86a8b514e5195496550cbf5ec95d73710d7aab221d662ac4064aeb9bb4cba925426a634454d8d0d5d5562ae9b699432a309494bebc4a2a4a43dea255e2d129678a86bd1674764b010bb8e97aa69aa619a2a975c7c21d7614a63c74f50d747d3647577051366b9d7116889b35c6bbacbb84887a0c4d96e5eaa4d1032a8a9ba19a78faee4a1660da86d7a5bcc42536405e26982ecc7a1905426a2b3a5d3c8686ba8cf366d4b336c6438fd47d1121a435aa4051121abf09d88af5498e911304bd292bfb1bac0bdb4914c71a68cd55395263aa5e2c435012fcc1759013dcb36baae4a0d74b97e55c45156891dac915434871fad111d345378b10d3555392bae8a12269a22808d726d1d1465b9af0155e2c669ae5ba3288d2c88bce9eef (by decide +kernel))
           )
           (br 135
            (chk 9 4 2 2 5 14 0x9b86a4249552d72b2a3afc2595fb1a96830d729d4a5955b24a63a9abe2955f575257ad0c57e5a09ca8a74b73564a50d4e23aa98df25063a9cb4a191d41cdd7a4dc58d1d92d0d5305296b184864af1354809e25ae4268a0c809eea6a0a58e5a53a1c443c64a7b8a5af50d3dcb5abf6341ca4b58b1a12d3afeb388ae6a992d3543f47eb1cd12feb3b1ae731948bea2a9ecc5193ad2115e909373ad21b1937136c798ab36ba1bec54d7e4e450c963a56c92bde524a64226d114042fe4b055496b3ac9281fa4b6b2d67b98c4453966ed7db4cafab21737d98a1225c3ba1d63a389691a90b1d092a29ea7296df492bc69a4442a58ea38fe23aa93babc3c47d9dd525b8b745d8c545f682ab6262a9b38a92dcee87599093ecbdc548aa7aadc94599f623abd454ae0ee8ad0c76f14d89b3d4eb322335e3111ab1d29a889431eca3bec78a6d52688ec788a6418ae5656e3ad6ba1e9e3e3b48e9d6d120c59eb6b331c8a9a69ebee5252d634a42e56e43a86830ad3d5f65bab6d30a97d84a5432a49525d2d16b33ae6ef3 (by decide +kernel))
            (chk 9 4 3 2 5 21 0x3f4ef54c548c70d157a9e618d1b1a445ca62ad94c541a6837ac843c65a92853152a1a4b6b57d5e162ef848b59e72d5452524b4d1ee96d6509618ef3cd2924351a7856d557d4b4f722b0928654b0d25989211c46aabea92435166c4494a024e4549a72d12ea12631914a14afd98a9e51cbb7a98729425011452acc37e823a0cc34da3249452ea61ed2e3396330d5e9f404a8a32bb5e8bb4552d3f457d8da216257cb5256991954468a2a3f67b5951d530517d6186466257b4ca3b0e2a14ad37894d1876b90c45f68e9ae4dcd156d47137b1a9625aef464a5519870908fb18bf4b54669c0477ac669a33293ec779a65f4a897d1e68a5f5479eb5454b35f627a66bee320c3b5bec92c069711759252b31d4e48e91d9ba5aef14a88c043071dac902f5a18973bcd31734d27d212864b8d55857a2c4d1548acd3c5db4468af5e23c62b052e2829713563a3c539ac88edc5055668a51490a8afb4969b010efbea0a294bd34c954a5e2689250d3b1bed87908cd2f5d71112d5190e618c3698b1a4b11415f675cdde71f (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 144
      (br 148
       (br 82
        (chk 8 3 2 1 4 17 0xc32b49ec3d3b4443ecf31af913c8fb4dc54d16599aaaeced4d35e1e2b653c3cef34d118dbb4789568d82367b073b478c464629c76a549987b348f955838618ad2ed9a68c1c8d9daff14376bde4623e48cc383b35e20cb11285f74520e9e90f3eddabd11a34cfb5989d2728b4cd7224678a2d6e2349d2dc6bacc954d9232cd763ec9556bd4878d14e4bb43c87a6c5dd3d4526f3b0d343e76a2ab5f63b4ad7a86bd3c6b9750f21ecd0ef4c9f64a9a2ad13343d72668cd61a360f150a332cef3ccb79b879ace6bbb5872ba68cde1e8a861b4c8dc3e0f1d (by decide +kernel))
        (br 94
         (chk 7 4 2 1 4 15 0x9b9377b9375aec668c3d4309b7fc7c87cbca29e25167a3c6871b166d089ca1e8b27a68d4dd73b10f46a7aa2a8630cd15fc1c4452a6a95541cd72b57e20cbb46d1178ccc57cc386a7a768bb4345d907999d75515f83a1b6543d9a4dc9c9d66bb0d4f2cd721fe61a9a5fc1d1ba2c8c4d861abcb90c33490746e8a43cad5ca6e5afb26e46d7b1e287a3630d334da15457f887a1a9b2ddeea18cd43e0f1d (by decide +kernel))
         (br 86
          (chk 8 4 2 2 4 16 0x26e661e72faaa3ed31ee5bcbb2343bda65fa645db460e11a8eccd3b7f86acccf388cb43ce234b26677a0e59507799ff3711d1a6954f4c72973779c3c9d93716ea89a30f79acc7a9aaa99ae234ef11b0745496c46662ac519a6ef11a5c99ac71fe60a554e20e8abd4a79decd29f453fd3268c8c5391a8e9a22bcd7335322665fc75fe7688fbb4b59da8fa646892aa7878a2bb4d550e231b28aba91b7f8957a8348ed7aa8b6743ca2a8487cee2a1ff45166f51662355f154c877bfe7a2ee5afb (by decide +kernel))
          (br 74
           (chk 8 3 2 2 4 15 0x6897251cf14e51a4e9762cc41ae4a128a50d3463a75ab0709b99aaa4ce6e83907698ff41ca3b0cef3b64648d2d6b8c33546a8eb34e46f55dc3440942559234cc798bb3cddea10f361a360e1aea2c1e36cd1da4dc46ce496b5c61aee1a799e27d84d95ef1236d328a5dbed0d83c7c20d43669235351f4dd435583fe6697cb46abc441976789e7234b8c37dc447684c91af53b545509821df230833cdea8d4457216386c8d9b150ed3451a5ca0e47c769830d2e486c553657d076688aa1a9b41da70f (by decide +kernel))
           (chk 9 3 2 1 4 18 0x186fb23a19cc7a78ca18e79c1d0d40937272788b730da23c53963c1c4748383c543fa2b0d50878c1d0d20e2fd1686a8532f50c33bcf7475423acf72ed1d4ca2a2cc50d5491b02f347469d3c8e95ebb1174583a22d51553ccbb1fdea3dd1d454599e65da3b076a93d26f1d26ef547c1167bb0cb34197648d7f0d3022edf6979e71514e5f9768e8b33cd1d6ac1d423cc7d8651fd0679a34798df1d0f7475073ce6ea586f2873d53e46d55c8ff4351d21a8aa3a6f08d559558285079bd66e4b54f8d86b85966e5fa5b3335dee7fbd41949975d5450dea779816bc8e1a1a67996e5f8851c58e789a28d1665796e6386753a04598b72fc85458f6991396990b0d83857bcc69d3d336a96d514b93b4f388a7457dd6aaa464742fcfb7fa2a857689ba2c9bc749ebb56b0b734c79ace7a8fa1a63cedab0f07fa0e8b328ff040a6d166542a5a41d1a5742060e15f0746b0c41d1aa70bb77a3a7985798ef33bcd72ee0f330f3aa945409ab1b10730d02469e715236ed5093d28ad0c754d47c14eb34ce362bcb779c1c96aca6ac44aa86b0d4e89bc75453d49b8bb3cc5da853799c1c79cbc7798679c7c75a0e41d1a5b94e779e66b85d9e7073acef4dc8c5d8854d91a7fa8a88c6d3229c9920431d3276a6c83a361ecd (by decide +kernel))
          )
         )
        )
       )
       (br 136
        (br 74
         (chk 8 3 2 2 3 14 0x575452f4929fc59bbc79a969b13a6a94a2957a8a9e426cef4c8f39294b99a0c868ea79aa49d97a28654b34bd328cd1ee7fa3e9b3bd060fe779523ccb4ed5696530c789749bdee2afb1da8a93e6a99a1e4831af554b54d23641e9642d44fe24b2f4ec409e263c545dd069d8f32d4d878c54d55452d54c3c2770d7f8eb3ecff8d8548f246de30d1f696c95ee3ec7daa4ef50d4b8f8ad59475aca38a7e1e46c38952fb2c2a2aa2f71530f186ff9baac2e4f222e8a539063b49ba5ecd1df157d86aced078787598eef137b2bed0f3dd561365597626d06fb61c8c789fe79a963ddf632cf10c3969dafb9793325efb8f8a51c4a928af735d1f0feff1f6ef17a76bce6e4bc354cd96d0c335f665cdd1f878778cd9bd8d435154f22a7699afb25e25b437b95286b0e4697 (by decide +kernel))
         (br 75
          (chk 8 3 2 2 5 15 0xd2fb13a2b8d14254f8ec8c918eb3dcef56cbc26f5fbba5f1f2462a491c355a21e91c757a3ed0d97d548491d2b4eb17f2310656d0dee29d09246a1bde1e0a978a5b3343d377f84faa4ad3b5de4249ba86f71d6ef23eff26ed34eb549790f3de860ff0f798f33dc7b955a89fc5c97e56bbe46998ff5545f5552ae7a86c8ca798697a66f119a76a5f0f4d8a88bd3c68acd7da1487a4648e660cacd215f678c54359233fdde4cc87334ff4dd7e48d2f3ad336890d1dea1aec54af5ae1d679d154d8f876bbcf73fc998e3431d6a8a9b1f4d89b12f4de8acd26f1528aed7d9d41a5f6698a8ccc3f952579ee3b4cdb2bec7db4e6e3ecf122b3750d3d8f8a9544792aaa895665cdcf18794726ea1bdd091a30f16e65bbc9b9eefb9187bb4c7bd0d1f18666bee5ea5 (by decide +kernel))
          (br 82
           (chk 8 4 2 2 4 15 0x20f2f4947b8f792a0f3314e92a2b1f1715467ac89093c9e20f34332d1b978793c54d1ab1f5453d9dc3c76a2a30c78b344cede87a77150f2f7078a64ef254d8aacf53b24a66cbcfe22af154bec4752579a3633492a36ef13ea97d83cd44fb1e2a91169dadc54b2e1f371de2d8cac2879424d13c61e335154ec99d353d555f7232868e8fb50e663ee7a3fcfbaa87da1ef15564a32254bdcff0aefb152c39baac8d9232b683c74d5aa96156cfb9790799a763bcb90f28920c5da7e3e474ed2b53d08a43d1d59912a90f122d72939b89d3b4894f64ad3 (by decide +kernel))
           (br 78
            (chk 8 3 2 1 5 15 0x690eb4c9ff0d15d3463a7daf441e3a86cbc3888b3ecba34c41425322464ca1a55c74f30af8ea12ed44844c74ad2a4548f37697a8ecb4645818e97b552ad1443cd3969e2116f1388b33b4f234c839ef431feb2aa337d090929e84abb1d3b4dad523a968f73acd33ec848f2434bfb5cb46a434a9334868a7a6f6b1e742a6cb49bdf6ca52d9d6a84cd3d093ec7da3a1ce123edff371727d9d72faa8f353c66bec66a65e2750a75763aa89a2157558691d21b2f788a7d555d1723c5d70d2b4cd0f2ed1a8712aa2f4e31d1ff0d136f144a143c63e23eeb3a89ea3e4d9defb34de617afb25e6a99af14f8bf29c9b1d68493444a121d72d3c5376b878ab5743ae1e55cb5a212f75bed0d356ab25 (by decide +kernel))
            (br 86
             (chk 8 3 2 1 5 16 0x999ee8fbac5394699c6c84acc7b9e63b499a88833aca75b91b548b929ced4548498e7fa0d370f0553b4af849d6354af3ad154f9073ad46424833bcbf3ad265c8ef10997c1d0d1331f4d8790f3153554e126d520f1599b4c3aeaa474eb336ca1954597a2a34ced3454f4f8d320cb93bd363ccbf34d4e1d49f3bc44b4c8751c8c4da7a26c992168a09f5c9e55529e9d99b378a8b9172a95e9915f53b76bec3f90d3ec759f6669ff454c9451aa769433a9327f1d6335f6834d8650fe51852289d5263ec3c8513ad151227a96a46ef236ff3eeaa14f638a87d9da1467a9dbbd5114363b1a6ba6d0aab (by decide +kernel))
             (chk 9 5 2 2 4 16 0x194af29c4f94f0f2fc1b4658ea8a13f0d3dc8ec1c5ca3a32a6da6126b932c9f26d56a90fb329d679822cc6654993e1166a994619fe5589b3cdf6811b55278836a6cfb2fd8d455454cb346192d3c5e6548a1a9ef14b63a1531d15d4ca9ef13ecca16e932eca31769b26e32aa5aa3ad1b48c50ca7cdd3d8e9079799443d374bd0778aa4879fe30de6810a92068afbaa84cc241ee812a5d6bf27a2fd52176992a536fb92af47f9e62fd1d4be8a31c20e8afb109759f6bf92a24558eb92a3a2e666475da2ed333b5251da2e64afb5e851a0ebf21efb668a91662e4a91a654d1c92d55362a4b351b5459843458b92f46697b4735caac3d372f015554795ca7d024743ed525b966152bf1764fa0d36bd44879b5d090e23c496a6e8a8ab3532750bd8d8d53bd07a58efaa8ff555d62a47ba968d9d619479baaaabd1eed50eb5eae646194b69526aa861ff1b3ceaa5c54fa2af5e213e3faf49924a6a9daa910976aaa92d44aaaba3ce4a31dda8aa6e1e097a6cbf4f6fa0a6aa1e5dabd7d88695459936a923aed265560e33d5445186320cfb2eca34549443cf320d362ac3aa6de2b90fe8e9e226a659a85 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 142
         (br 153
          (chk 8 4 2 2 4 17 0x1fe32cbb77a36bd9e248c46d7eef3d4f1a794f29e7797b3beaa3bceb6ac8cf7a69573c6ba9cc3432ca31aeabc6dde2ddee1374f0f126ee35b0f52a5e252db42ee9e539ae34571528d5c4adab71a756dd6799723c576ef7f82654d26cb77fd56133d0bfad8ab14e31c7b5cd3c3ccea45d6c7895696db536146bb29cc71aab9778d510a8d1ab2d3424c91aa5548c75c46ba9ebd3b45db54539a22ede2a518e5e9de52a656f312b630cf351aae8d8f7658f735462d39619d67994e6abfd5222c53bacd5075e8dfe84c8d6e0a324e7b1b4e475bfc8dc25df372b6247552ec919265da6dde3bdd646c77b1d779b8a51b52d1debb52e12d31da75d0d15 (by decide +kernel))
          (br 105
           (chk 9 4 2 2 5 16 0x1092ac97a5ca72dc7a8a29f05cbbc9f498499a5714d9234b8a4a6f454e5da75246419262ac93458555395a43c750af26e1e778ec55a36a376a84a79e24347545453e2a86a9d095688abb5821ea84ab50d3060e32eaa8f51cdc45150a343b62aaa88394ed51ee77a2aed4992f4552e1ee4de1e8a8b926e0ed523516a908b53e9622c426769b9d49da6e6d0a73ae1223536ad166f53b4a7a6f15918f73ccef0fe7ba8e4987f29c7b5691b072971597816a12930bb8494ead27aed0bf6194e2ab09569db818d9314f4bb1099ea63815341ab81849eb071526395e355153d7033787a648d876a9f2324cb93adde7b85fbb4235eaa7045bd4e654a733787846a9e0e13c7353453c1d329d25e3ccef3ae6e2ed4b9e897a7aa794f59d2c61a36778b2a2cef97a62bb051285173909b28aa60e1174b51d538a841bb4f74c479a12a713e548f759cdcc0c1e1ea5 (by decide +kernel))
           (br 82
            (chk 9 3 2 2 4 15 0x79b4479bb4658d13b4cab726222c41328cb5b4a29b1722889f1ae4fcf5da50c51ae9e4116ff3dc57b2c53bad6e3dceb0fe599ef0f4daac4c9a20ca831e4bd5b94f405092dcf750c539e65c996a1c3cab4da5c2a9ae53e0e808ff3dceb27a68b04f5186799d7431438d906a98cb7f9730f4d84b95e991e6b35ba84a78d1878f326e87b454f4043452387a02a75b8a72bb0f246add0d010eb46eaa7acbc8dd3c25ec3809ea87bdd3616e91c3cf38abc49d865c6e9e3ad2332c78ae4bb7f9377b937838a2aae12ef06b9dcef26cae995fe8aa023beaa2e2b91a25c8ef9bbfcb34546884589ad159c3c347424ca5e9da2a87a6de232cb8ae44e8ea9b4baa4c48eb7f956838c30d19ea72ff3d50920e75a127f9dea320e5b9def70eb4d9de7b9968aa5e4613676b04a118232cca41cfed117244a7e1e304ad20f433bc10982b913683996a1c3c8390743ee2a185ca7cad4d9dea12be8491677aae362dc4b8b73acaf4593ea71d65cbbc3cd16a793e688f761a6de248c68c3d154045ca028abbc7b94687c1d528d (by decide +kernel))
            (br 157
             (chk 8 3 2 1 4 16 0xd1424a1c6c106ed345662e4af538ed3449b2c6a7ad8b7286c3a8e5fa9dd650c43567231a2f146dae8498b56c7a9aa79a645bb44469e6a71ab0965c3d4f19646ca2a37433d50943c84addd628b0908329dea6ac3d1b798ae9a2eb0a1569a2f354cdc3d4cb2a6be14f8d9e69b246b73c9371e665d74ed14984c8d1bc0bdc3ccf1436ba68a120a74261ef33af421664da12f376884bad6e35ccb16ef10d753d26a17bcbc31ca716363aaccb3ae467b848dab4f5760251612574ed594a7c048dc266eef (by decide +kernel))
             (br 161
              (chk 8 3 2 1 5 21 0x3cd070c17596665a1a839e649a747a96f8399643e7b5551515101176c58bb4e555abc1d1535e46c31d65bde63ccf516fafade622dcd19cd744d9a226d265b849b55552dd1578891d6cbf52e0e4350135d07a3a9c5c94e46d3c3acd153e46ef0f387a0e28f0f51479c1d15688405d723619475f57135cf3aecdc799e23cd5a3ac8d3cdeaa2a2a86947344f3436ba1153561e80bcd4ea78f33ad8616ea388d688d553c3cef435972f2021425e8cd4688d4db0e0e87861a1545538a14f69e2bf4f3450d778554d5619a229e8553c1c618f1aa9aaeba38c334461972a114e4c9a286bbd0f49c6c558a713a9ba2cbb26de68da1aed (by decide +kernel))
              (br 84
               (chk 9 4 3 2 5 17 0x41c3fd07a4c8c689da3b5ee41c8b5d887c1c319da87bdc48d55a79a276bbc78db6373d0c7c39eea79de688ff3dd0709aa71e26a9566697ec343cd18d8f71450fa3cc4668f16a9238a91b0eb23123839de65a3443e62f11ee86a5c3be46bf28891c350120f45457132f17a3c5aa1aa87a8f3104f509a287c1ca241c77a8b49c4cb4498f7595861450f4055657cef2ad01a28c33bcd75188b2dc2fc8d83b0c809eeab3fc30cd7bca9e68a8e463dc87c6de610f8d9e6d56586abdcc7a9cdc4f4d5514768d55d9a2a2c8d377f8ff574ad1aed13b5157988d08d91d3cbf83d2c8a8ad68865c8d5b46d86224d1515151d4d525e65b0e6e52c733cc3fd479ea631b1559e9a261c8cb8aba3ce72c489330e3668cdd4eeb0d59891a2b6028aa1a1fe80bbcf718668cc636186eb3dc77aae7bc8c5195661996ff15af34566e18668afcf3838d12f75520ed50f3aaa8e8d9ab311a2b6cf45d9a2aaa632320e79c561e3dd0f4349d344569e2a7a5c7598665a350724687a0ebf978bd28a9bbfcf717e799ab0720e98aca3ac3e5a99 (by decide +kernel))
               (chk 9 4 2 2 5 18 0xc8982bb1768390798859424c196a8c51a0ec710d68a12eb2aec09da84bdc539ae7ba0f390b3839566584eb2dd61a33d4b53179c3c4b5da7890d3c4878f15d9a486a6450b1c84986f791931405d72f20e989494e4a7cbd4253de24c468a734f559074b52f5f876cc50d65c6c9c8ad13a56a4c9cbb4689da9c9d63646ced3cc971dabf9794b2124bd1b5e9ea7596db4848bbad99675a8e4f50712ead4550d3d48698e6894bafa623460f4f1462b5a22867298a9ea7075524d5419725560309918a995d29cd687a72eb2cc53957425071eb89a595741d89ad9893ae8af307990f31a2cb34eb2e6e0995097f0732cf7153458d584a027bbae5eb70ad272935553118656a629c9d4ed8d9e6284ed2fceb978b91a49f2b44dced2b50917e3734e043c67aae8c12635b289e43ca646692d84883c6cc3a78ad275a27529aab8b7cc6362bcc71e75732c79c6e6e26e4b636a6bae8e3ae5e32e1e2f461a36b7a1414ec7619e6cd83d54aaa7298a9e29f398d8ad996eb46e8e4e4f330e0f7503ad7ed12e6467989b434eb1730f4f89bd6d8ef526e79a0f15af90f28c7731cf72961a28b56e0e4d94ef321253bac274b97ab2c79a0f155ba342ae62a295b9c841e7298d6ec64e4d1759ee3b4cd3dd0714f1ab2dafacb4929e53de253d236a85fd5c64c839af23b29aabbd3eab3d1235f8cd3b65b4516f41cd191a1b398d859c6ccb25cf71667ba372d14ebf246f112e5f9e2bb20284bae5e1726bc6c7690931b024354f91acc406364bbcc28581849ae46ccd91884c6de67fa8c51612919e6cb12f46ec691bae6eef (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 151
          (br 145
           (chk 9 4 2 2 5 16 0x41d012c6abd34a689727d022ccbf4e90d2cd5b092fac590740597a789d434ad84a9c3d60e779d64b4f52a9e209d29e13073bc77d3ceba6ccc1ee9f4043caee0e75b0ca7aa2a685d967652b52d2ca56bde12868d510d4b692f558e1eed1665d87326d33799ee7589998e3c57707868619775f2967da374f3acaaaf6c8ac2a8d8e5a3dd0f3eddabd13161a1e354eb969da107234eba6899a974996b54858482ed0f425ab4d212758c3b1cb59a42431d866b977073bc50a1e77b361a2fcad2cc5997e87b4d4321e34d6656a1aed2ddea99139205865b94f424da4c4a69ef0943dda0f743cb3768f5552146d7a8f51eab72e4699f6b34e82369ad52aaf5212973ec76945891765ba655a43c4050f425ab4d668fb43d7aa518663979136c36a94b668a7b34a4b0c6194ab95d9473ddea3d4ad1da3b537510d583a6ed315a7a9eeb78485eaecd33be1b450a55c99aa29d6799435561f15 (by decide +kernel))
           (br 82
            (chk 7 3 1 1 5 14 0x3c5255347b9e646c8fb54f51e677d2c515ab3729b25698798f73becaed1aa56d346ac96330914d79c54a299a31aa6ab47b8c3425a65166ef314ba6ccdab07092ae62a8487a821536123d64af323292badaa18d6aacc9b769398d91b15b9da36a70edada6d0769c3c928b346c4eccd579868dce4ad2ec1375359a770f515dafb24a43c4e8fb426caa2a5cb295a3f96e79769e2bd (by decide +kernel))
            (chk 9 3 2 2 5 19 0x4b5152770d087a05e683a9ca4aa2a2879a34971d97f090f17b915425e63c60ec3101789ea87a325fc9453a4a8491914256944efa3afa21a61d3ca73cd0f4263612d8791a8ab2cef7585c97e404e6cb2ecb33ce7621acb29cef455071debf99d946b966659de2b46095a15b1947cef99a5c8d9459b93b46cf340a86125fa2a4254324c8b30440a6eb326c26ef34250db2c6e1eed1e24b878a6d192ccbf24a6d409254996e177073ac1528cd1e5af3496ca3cc7990aa2a5cbf76af496a4a32c57632f347c639669bc3cb1a1243e3686919436676521f252ee5fa5b4521f1576e24405ee878a5c24196d58ca028aa5cb2a624c52e66896c24cd46c3c35502a10d240a8a4c5455ebc5e6464988d5a1c3cc5d2c77a1e5fb2e76354a141c41daaf11debf9990f42415b1943e128ab55d74d0ad79a3647e1a8a909126a3d8c849472ecadb2a9b4b14ba7a124269b3383845c1d0912d5c98656a6dee276f5424ad2ccbf117078789b2cc538d556942f347c3bcb327def0d4544d831cbb0d5245f967379dc3c43d09b28efa2c6ddad316596a4a2bcc3624811392b4569e53af5494bb1666690a334c10423c8f759ea69d4dc9b982bbabdeb0f515dafb0cb3ce6e8a8ad1df0d3b51541c7b93383a372d6a90726680a2a2351541efad5625e21de50c24769e71f0ed3cd01969e2f74b8598a941daa768769ed4e4dbcc4d94e6bc6c3f9524da36759aebb11acb87843636ef35ceb5f8ef21287bac759665dcec41cbfa3ccc7b976eda692d494166f5a4aa2ed535f61ea7526e759eed50f36396677ab449c9413a9312640d954d2127accdab071377aa4a3d5072fdaa41de615b094ed770f0498da46b560e7ac55a699 (by decide +kernel))
           )
          )
          (br 157
           (br 94
            (chk 8 3 2 1 3 14 0x63ab65993d6a89b3d92d4fbcc798f35b8f32ecb33f9e44191f25a9b29de68d0d587a36969ee27b1b43dfe86bc4d08adacf655d4a2cb5d64993676afc849432ecf34d9ae1e43ae1a135aa8d5396535cf1598a6a7b0f404eb35c6bbdd3e3dc27a96a36ca2153eeb2cd7f2311f17e4a9e2a38d9372d65991aa74cc4266ea1cb43fca542506ed495e620cf36bc645152d339375153d4951f29de61952d50ca9295da28a92b1c5299a92a9e322336527e46fb (by decide +kernel))
            (br 166
             (chk 8 3 2 2 4 17 0x10d266788b33ae128a8eb80d1c99d3c2b4bb6a932a29515ee122fcd72ac8d12a6a876a8cafabb2c6abccb3862eb17675b36323bca99836a8eb66c6696335e235451daa355e67595b19334994065aff0a98d15fd2dfe79c7c212d545516598eb54c84aba9e99af32ca52c8c529194f4598edaaa9bb6b614e9eb36c4abaf3a18ed6b8f354e3f0f05fc3ca317ef16aa4a2870f768d51db434950196bdc3fdd6699233fd250b3879de43d1fa9bb42b5da46a46995385b51464e3296d4c3b5155693e99638a52b5eefb (by decide +kernel))
             (chk 9 3 2 2 5 19 0x7f46d090c732d565b94256bd4689526699695056c6477c267aae9f63ee1ea526ea18c72fd3787a1b15065d7d513be461e6a89a67bc8c91d2e1296a2a7d8ad2ec5d95e56af6a52e240a54abce47f8d35297692bbc52d577fb5c778bb32dff478c8668de7bd253d2ae63a8e2cd4731e322ceda4e52d606bf5b166d787857e6242696a29ee86bbc2b5fe84a8e7bd3c2adfe799ee96b5c59c3e3648d152ff0f17f8aa1ed32d6a5aae59ab6f321e9190d69c64659de79c6e6f65119638508bb4e597192c646daf2d272fb7f82c94a4dbec2339f39ac65995d52726605a68da86c755cd7878a1aaf0f2cd194350935cff32e6e254a946c87a728da2cc717efb7bd4c5781968dd7d4b1968319679a85da2b45b52cf30662da96a11d68353c64a78cb53efe4351975876c66632d17677916bf14ea399679cddfe21aa2bfc53a1a8d1e6d32ac45afc265965ccb4758a2c6de73725a7fbde120bf7f9667799c6590d4f666b71fe84b1c59dfe868812942694a8d21aa12a87fe0546a714777d3c10b45849de146ad7f8eb3fe7b371314de12f791a2a3bc9ebc537136a1853c7da62b53d4966ef30a728cbb34e1a8ac8e024b5511524e97e56d5aed1e63acf39b909575434dc919e566212f348d9648cff5f8ec7fbc42ed962467fa2c9f5f84fbccc78f8a924663b4d669914a569522a45ca2d5331ca5469813356b508adde509142ed1da84a624d0a1799276b1da9e1ed5 (by decide +kernel))
            )
           )
           (br 145
            (br 138
             (chk 6 2 1 1 3 10 0x99a6e7a986fb43c604a3ccdd6769861e4cda7a8ad5186a78f14f5377d9ea3461ea5086d8d4f779ea3be7a31cef3ae6e3361e99 (by decide +kernel))
             (br 76
              (chk 9 4 2 1 5 23 0x3dd367799610687a2d4b1dcab1314dbbc30e9628d0a9f142975f84d1de6393e8d5389b3d5091df0d598268d3134eb2d2147ac3576212b3313374ccdad509f3cc9ba86123be1a0feff3ed765c4ff35cb1cb50987bb4194d32360e759ee8798176a1aa92aaa2830e5a468f35487a98699cb576d583a021daf55161a3d53187a546aa0e7a876bd53187846afcb38490f3bca2d361a1d56e9d07f559a62629b3fc5361287bb47fc358e1ab3113af513709599455b83fe9e4b906d521a87bb459c2576ad2fa7f9658d93d4ce9a8786bc1c7f826d1b5f2dd4383cc50f968ff768d73ae1a1fc3fcfe54b0cb710d789f69b0f186bae8a3ac851769b514328f246d44b784af47995a558a93acff618ff3bd7e424a7a667d8838ea8d2de129ed550fa68619e6a7d544d0a246b028514f3ee0e86d144b50f3eeaa26a557a2847ab02a2935da424fb3fd0d4f4730fb53e0e87d0c2fca1839d67da1e9b17ab75db349e9e255945236619314ccf120d76d52f60e2ecb726e5baccbd8483f95307424f53b5f61873d80859976ed1ea68cc61ea5 (by decide +kernel))
              (br 167
               (chk 8 4 2 2 4 15 0x99c3427d66a596f073fc289ea7fab44f96e8095a2b5fe289e4569a67fa1280a942fd166384094ad3464ad83aec458b77fa127784d94a54aecef0f2ad998849ff454366e09b011e4ad15256aee7b8908db5c9ea63671525f9dcef31c2a4c75d852d9556ad7fbb44ce7a20f552ec84a0e5d9a41e2bb83cb4b18ad5dcf42b60e7f977336a86baae3b98e778ab56bfddb4d15a6386bc6d0d618c73c4d75d97153430d764fc64b8d0c968aba3251a7cafc05868d83af49e88dac6ff27dda9693d1769bbb52d2e3435e9eafb (by decide +kernel))
               (br 94
                (chk 8 3 2 2 6 16 0x27d531aeab9469710753bc461acc998eb53afc2eaad0e612998c3344619d6bf968ff3ae1a41c83b0ceb9ea34848f34d8878ce79b5d2e3cd1a4cc9e96651d6c759ee87d9d7f511658692d676626b832cb5a21d6d52954e35d5b0a3279ef0799adc9c85f91b0759cb8de5870cd4b60e4b61b5f2375161896a7aff15560e0ea8d3571998bf4b5daa909b7993d43479d146a8c72ed86519e68321a46c659ea360e14e6192b07598549fec32cd7e19b5d9e68329dae2fdef1910d12d4e54d83d1426cbb83cc586435a2435db433023acc333475a0f81b29093fceb6a8eb3fc9f30c6193f711194b97e2b6cad53368a232a88ebbcb0cd10ff3aecb339e8ff3cd1b76cdc799767fa32295454dd655367a29b19515334ddda7b9071ef435465afb (by decide +kernel))
                (chk 9 5 2 2 5 16 0x555472cc9f4dda14c426ec72ccd2ad08ba695a63b422dc41969459ba744f89b8390d7f85c967073dd523fd453d47f8f32d1ff395085da5a54a6307a18c3c1cf71fe80cc47fce52a51dd627aff514437023c8b92a67b874266ec32fa3fd633d4348be2e44ebd54531aab6532f899e8f5534839fe54cf4ad9d73961838a74b984856b4cc7212f33fc569060decac4bae6ea727a31d3755c3ad06ad51e1a3cc79a6c8146c41b0e0e30c8b31c839fe81144f2274f331e12435813cc424f2c0ab7121e630cc72dd370728eadc3486cf43bd0734ab466956bf212cba683c53654c1ccb5dccc22d0f428bf3a8755189f5d828a6d4e1fe57dea27d9a2154523287b36e33d4245d9a2869df33508ab18e4f8f3a8c247f9391fed5b2c6440d2469c3c7fc353a5146b97eff17e525df330bb8cce50f1766ba633d14e3d632fb5682b4bba6840d96725bd510f3639ef4d7dc652d1030f1df0d4a93d60cd71194f5fecd21b45548b8a852d4c545436865447fa1b65326b7a1a7fd148da333d9bbb41ff3d08c9433d2360e595474de36c3098d34f52760f336a8ef3d435e364e5311af1b5d982ff7682acd534cbb7a9fe23672ed878b3a92ed07976d347ad547a9a29d1db334de1214e5bb543fe1e84bb476aec1ab4d848f57d93168acd5a0bb1360ec32125ba754d14ead19632c69cde12a19deed3ee8a26f093ec426a221eed355361feed35632bb084b5666b71f641ceb1f6eda6846c1ceb3eced1f7199eb0c41f2a759f676d159aa5 (by decide +kernel))
               )
              )
             )
            )
            (br 94
             (chk 8 3 2 2 5 15 0x2973d4c45b9e221b655f8bfd455fa3cdca69e31f26e5447f2dec611b1fa5cb4b2856c650f6a94f0d7a7d965aa284ad94ad8ef3d25b45a3c6c59632668f126e8da1e98c6475d0c8798684b367a41c8cb0d092b68d9ae20ec3574d19ba136596875d951f9288329cd11664f52d848eb4e53d539194f49b92c3c8c90f539a292c7e9af31431e45954a92c643fd1f4190f4dd2f2d0c73fe1f4d79bb435453ecb0d7f89b4f45b543a6ac625b4d4f5ff07435e27684265a92bcd0d8c8839d63acaaae4a32dd068d8a96b841bad5aff5fccc20287a9e7a46d1f177314cd377691b43d3717654bb65a2332d4f4ed43e9a4953126256d3d83d0c87c7c969fea8abe8fccde6fb (by decide +kernel))
             (br 82
              (chk 8 3 1 1 4 15 0x4647da627bd353915a66892a2b3d4e6de7f93d152465439ca629e845cc53d19666a63254269af354daa272a185db55093fe8ef334ddb0f21e3cd0941e8ea98eb7f8769e74d7d843ccda69daf354c51ced79b4e620ed5361e7dbce4a43c769fe83dc47d91534d0f3ede63fcfb76d36731f1f643c848b65991965bcc34e1e32dfeeda3cdc41c11ab1b551535e0f4d7982ee9a9bb55fe3ec7dbcc535da92bbcd184ccc5697678a1e4e533142879f73d515da3ad3d5150927aff05492ac2c65fe56e1228b099bbb68f1b (by decide +kernel))
              (chk 9 4 2 2 5 16 0x50e5a9ea6f0727b1b16654a2a8084e9424ac3ecb250aebd53187a0e236c7569439ea9c7a8cdb39ef3314e43d6616719234974e9730926e83a66ef1314195d494495194f596eb3361e0b953baccd13158d87074063e2cd4b848619728499a50c1d1599d34a5ab6a3879d8d4b9697e21aeb53a9ea9a1230c2ecad8ccf496d1498976bf12d4f4cb8c9e25f93d53a13478d875d1d3d54d1b27a5b91684a36cb2fe1e26cef0a7255524ebc42ed165ba3677afc51cf383d2c61a3647ca7a93475365a30d7ea19993921eeb2dccb196778a930d0975877bae67479bbfc56cfb7989cbee96a184f52d2ec9bada3f4707b9c8b33ec599f73d79d2c1764dbd68f438788cce4688852ed5256cf44e5534518e6ba1f2d0cad953d7fa8a5161a51613478d92d065bd50934d2d7bd1d151aa51e36ff1aa8fd2ca6bee6655c54becd532c7fa66266d3558f73fd9614584bccf78dd1e6eed2663de1a8aa1e2130f8d9374250f15a87d4c87a1a66d346192a0a141b0c78952bb6a92d76ccc4aa8a4dddafb131968a99e9334f68e3eca92350f27b4776c6dfe3354521f251653bcb44b478cc60e8097187a54a1b1c54936b313d8d9ee759973719a69bbc96a6e2cd2d47d434de1e4951f4f6368abb5e699 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 153
       (br 119
        (br 131
         (chk 8 4 2 2 4 13 0x2333b13152d098c9235088a9db194b50648e6e8b1153c94a4b4f7948791e69ba53154b4f14368a22a8b1aa79a2a274fd2e6529b14e1e71560972a59894d232a5a9612d31fe918753355a3fe7219b23258bda9af33fc8ca367897e69ca44c6c6bfa72699e7234da96246acc6c6994d4a51a58bcd16162a6a5266bcc50c6c2fcb18dbfcf6a3232589e22771919b8ca5b293fd065345cca50d699193fc38a2a5890b295f8b3a52d30ce66afe5ebb (by decide +kernel))
         (br 145
          (chk 8 3 1 1 4 15 0x4b97e2fe3231cd51378d98c66973394581d4ad639ef1b4d84b9d68a99d061d71997bec56d3b26f1b23a4acbdfad30ed98a7a928a78a751d36b920e2af304dbb6527e8a75ec9c92e50a6c832be29b31c3a3e9bbae3aff2be59d371bc8b2ceb7a8e2748b1f8ee948973045a9b5bafe4a458bac97ad31d699070d1161e6b94652e8d8b7465370a9294c18a8f29746dfa0a94b96e9db5c22e331d0871bd1e1acb14a4de368f8a746d3725cad2dc6994e8aa365ba6c65a36a58e937668a7b5d1d0c16bb2cd3868a123ac735dfe1164e536509071d798afc6deea3 (by decide +kernel))
          (chk 9 4 2 2 4 20 0x57d4f2bec78aa6efb0bf34e322949899ac734c2ee63197da1210e298bba7887569362b54f1517a6a6631921246509b29ab2d79d1d1b1f628b534369a0d596bc5098da8eff1714dc5bcc53919a8fa623caedfe2e35735cb9262bb2b2a1bf5372af0d8d91f0bb8dcc62a32dee274a92c458a1aeb1622bf455d9d71f3ce323fc669ab39295594548d91b53e1a7985bbadff372731908c9e34523278a373986bdd424c443612a3a8698d5498a8e78aec54d0d21af15193154d0dabc6cf70cb849598da2a18d3d54d4d515437fcdc2453a4692575c657e3fd092621e6759765ccc5fe8ca13550ed688f13fd7b450f33ae62d529b15968c73b42855b09454abbf453d26479d7371095f95211e9b3ad26acbdc849da86c7c84d1c7ba3651936459153f48b5c91b5da95a71d0bb10963b4c69cb63619ac759df629639a94ab9199299a96c25e62855f2fdfe34cf33fc849f67f976c78f90d212aba8e7bb4c9eda47eaae86d552d18e768d752c663b3b14a5f91a4a9476995a2c46a93658981a2a62b90b1a3baca2ab4a3976584d17597256a9458976355d6274a3ac4bd2ed4a56c65f61197b94e6b8d39dd3c5c8fb465ee18efb53d7c53e3296abe7bd5e3618f4f16da3cc44ed4b1946de61aef1284bf1f6a4cb463d1429d7e5e9421ed3175a5a798b8bae6e3c5771d7f8a3106a7cdd2d35d19126b5ab42fd2d4189692b555dbfe1b291291525ba7719232f112ebb8695f4552528a5083cbb596515d61e6ad334ed5dcb6124652d46dfa4a45d929758eb9da8f1923692c25f60c13f54b192e51509356c349ea4a2d296a96c176c24849e24888ad74a943547589594355553d3d5cc748c8fb47d6353d2e58e8e86aeda6354eb42454df65250dabc6d7f2f (by decide +kernel))
         )
        )
        (br 99
         (br 161
          (chk 7 3 2 1 4 14 0x9bd255d1aa8aa9c879ee7f8d188dac456921a35d59c87a4b5b4654e7b1117f9ee8aa1a4560e2baa4a6cf33dcad9e70796886c1e6e0b141bdcadc1e32c31112228325ec5c3ca29a31925297a860ebb23a47d1d5265aab1ea53d115143c519a38cda694d7aaaa445ab2dae94d26e9228e8cc44a3aed551eb493b529929290c17699a6a89994894bd69a4a55f49444888a94468e57a6f5d8abec88a0ea49ff1b (by decide +kernel))
          (br 155
           (chk 7 2 1 1 3 13 0x46672aa90d2c69ca1b29445a679c1c7a9e634d1e8390d52d6b9cbdcaea92b59091eab921cb72c6a769c3c1cdee2f98653aac8f94e579074150957d1624af320e87ca5116995255bec8e9eea3a0a889053cc828c32ae46a956479b4e931b (by decide +kernel))
           (br 143
            (chk 8 4 2 2 4 16 0x46d2d0d188bec524aca7668c45f6545094c4a496f3b2771169905446370f15b4d95b2ce9b8792521ec89a3111494dc8c84a224264b057d8b71053b4f6fb5595b48d862a6fb8dd8c88a361ab1120f237d9492e51122b314261e82887d24aea1286d147d9ab31b1dc43ee5a88857536fb14d4696eab56bfc30e464152fa4891d4df64c461d255d22298a1b717fa1e0fbb188a8da6c8f1feab2855225eb3c8d11414559a2508d54dbfd6e222fb20a98dc50f8caec3fc8c90d7fb54b19d925456463b65f3929a416ba8684dab64b6dac30b72e53654aedff1d (by decide +kernel))
            (br 125
             (chk 8 4 2 2 4 17 0x3d46a99a3d4d5aec5457aa254857c56ba8ccb4578555834741d362bcd3548a4a636d57c5695654d1d1a176f513698a9f533442bc239ec54c1c8f53ea73b8c8549155c97f55d1c43ea6456bb3b96bb4a3a2a7b8a39a69b57c5bd6d53d61a3c65ea8787695a5895f46c55723b469a33153dc22b5376a5aaec3d5f292525b5294dabe54bfc5c876ae45ccc6527f866a5315a4c6c4c6322f4cd3b68a41e9a9692d46d092a6923fda2524f38ac8ca99492b2afa2a327a8c7d3ca8a9eaaa5aa496f68c24274a12c6ba76bd68e4a496a7229d4dfe524aaa9ea4bfd672beb991c148aa76848f734ebf9e694a327bd3d1529a3fcf745a764659b31aec444d9da9189b14e57bd5a62daa8a323d5319490982a4747a987aa334722a8cca45fc8f4d9a68cc4458c16bb25 (by decide +kernel))
             (chk 9 5 2 2 4 21 0x4b4f123a56b4c94a3aab15d55c450923a4b4a15d9235591d46ca8c8cf198bfc4ca0aa5a5e8891256de66898643cd330c418b969dac578b93bd2d26524455115ca12d3232c347894a1e88ae5314256e54d0d20a8ca234b51869a1f2921b11050b54f521a7aa55a71515b1db39618ed79c65163471559d199d9392848790f949aa4650f2534d1724e9524569a93a99294bc753561a88b4d362b297decf3153a69aa86b4c5897a66c645cadc868c298a120ee41a4494a933961a6ca7acf3b9195b0e3492744dd8c9190d1a69b23d46ad10534ea686a47392630f8d826d6e38c8d0f1aa66a1f511ea43e1a48c569370f4156e79129414b74d952a12da5b586349aa43511454d5123a4c3c58a85055ba0c8493b2132330c9d965a2a0e1b195dc1c45a12a4ab220a415368310da89394650d45b4c54bcd1183a8e3d5310a98abcc4192924d593d93b17da64dd6e1e5244260e79b4c234ad26441b0e0e9b29e83cee465ad5620a465234152213ad35690587c1c98bce36524a90cd8e841c8d1147536c321a26e3a91aac9191d98c6dfea7 (by decide +kernel))
            )
           )
          )
         )
         (br 94
          (br 140
           (chk 8 4 2 2 4 16 0x35eaa8b2bc1459192676d4d2f4588357ce441a464ecd74244ae1c3c9532386aec82a8e1da751263c97e56d4e3647c918d141d9d76a30a7a8b8b50c9294ad72473928a56ea71d61bdc14a837e9293b4d183c3c2be8a52e7678884c8ced10791a3e6acc4a8ca415eed4a60e53cec41c14a38f751e529d8a52cb09554cd91d14162bb3368e87c96a6fb111515057d91161a3a1eea3a5efb474c3416a75d2729e91da288b56e6e26d375164a788a2c1426ea587a0a97c7488cc4fb35ebaf3 (by decide +kernel))
           (br 130
            (chk 8 3 2 2 4 15 0xa199d1b1e29b9074dd161371f476ba25e9196f3d2da51d23a896e48d172d49692f308dc1cce2a2f320e9ba871b4969286ce44dd77458b62465794a88a2e0e8f90757492a465bd25e68323a8492d4f454a86b11ed2f566930f12e19cd14347fa1aa196e43511a2a0c7f9e60e09a971e44bd23a29fe84d2491a5e8ec34a8d4e3ebb0b7031a6d06a4d0dfe978f119ca4a46835f84696ea723aa9a928dafe6eeb1378484256257d44a949543a484ad1457aa621cde4ba6c92aa47f9168f5d9371a29bc8cff41c4dc4426d771f14e8fa3506fb (by decide +kernel))
            (chk 9 3 2 2 5 17 0x793b47f91a7e9db094e50d1e31128a5b89b30cd71fe6b9d6bb86aba3fc2636b3edfebb3cd11878bb3f478c355b4dcd1524f31f6ed8dcb461a1a78ab214b4905d3ca5a7992d29286a54a53be3e9a2ed1b136fb3c6a6584a735cbf21e6bd4c769e7679dc7c5d9aa798792134943484a1ad52fe3612d6ac247dbf50d8f8f709b7d97ed188cbc1468dc1ea608ba9c1e7229b655d43b6a247c7ebeea745848bb26268d7c2e4832fd1f3dd0fa9bf4a69a259636f196a2228a7f91b2debe78bad0712a4195a7fa8c3f5867589b2dceb35d2ebb0d55b9527ec3e1b23212a49da7e9112221870d6ba36f75550f5f8cd424fd21e84a764264753445f72525a1752d2e2aaa2e763f6624ecd13ec7ecc5761e2fd107a29d6fb1af3107d9e2954b47dd1478a95fb498d9392b4b75247ba0ea4c6c6bc3e4643d55928b78888b0315fa46830f75fa46eb2b46b9d6bb16d1f5ae669ff0f8685fa0e56c34f12ecfb1f72515a7dc6e872913d47d0d59dae7995343456d0fa9a1aa721b4321aa9c7de23c455c6b94eab96f312b73d7f9d67bd4c23eebaf9e30d9195b52c86bdd1f1ee8f886c8cff4c4c7c7ebe1e30d5b8ffa1bac4f5fe8795f50e1b1b5f8eb08398d4d43968619d68fbfc263552234532887bccc34454ad1ae8bf4f4d127294c345bc24435ff431d6435524351fa1b0c4690f59ceb3ba5af30f154a1ea1c6e6f1d (by decide +kernel))
           )
          )
          (br 134
           (br 142
            (chk 8 4 2 1 4 15 0x30ca3bad1b1ff0f1ee91a36659dc759ee87a2c53dfe236f73fcf5878ff82849a75e36d19623eabc8dd60ed9cbd46199745146509628b7bc64919fe3dd2f23d1b61891a3f19758b920ac11eeb1658466468fbac25d0fafa72ff68876a1475c14769e2750ed7ba1f191ee918a37fa6d168d0b12649347e1e658b6ab73775878a326592e82abea3bac759766abfe460373a9da6ab2deeb7116137554eeff46d4768c4dcbf1d5117fa2dd6b3a1f431d6a98231d65594c839b89ba790f14243d4e2dd7e47cdc5bd3d16d327a8da228f919878516466868eeb829da0b19be04bb43cd1445fe29b112845a55d9290af1465eea9 (by decide +kernel))
            (br 136
             (chk 7 3 2 1 4 16 0x28665a7675bdc4dc1c8f8a7a543c52a42a6ced465ee2560ed720a17282a6c8f24ca326506215053557e6983bc7dd68daec2a52a4284a9ef4747c3c9a29d7588f8d77bbac4ac1d9a11e3cbdd233b496b5d0712d459da75a4abb0d3839e27bd35727511f3557620c6b8cd9e89ba7aeceb968d79bbfc9485d9532d3454d3a82a912770af6994668c1c5dbfe8a4f52d6a8f73ac179564ccb53748d2aad (by decide +kernel))
             (br 148
              (chk 8 4 3 2 5 17 0x50d671ea66cdd1911b390b12e51a4155b4d84d8fc8f61bfc5b432bfccd4e5167bc1c32d5e6198158896986ab4aa4a1469b838ab28dfed708d25492bddaf0f25a83a1e3fc4ac3c83a1f2da884acb5fa2fe861aa61c1e0a5b52d3f4ff4156e3354f35e321ae5fc1e5e75aec28497d3c3b1722ed428383a1ed31fea8a3225e8e32e1e162eb32dae0d775ab6a3d5ccb5581aa7ea6d1934d62155424cc1ccb3ad762ecc32f645bfd463fd073acd72ed6e52465554839d761232a11335166c8c23cd3838b97b9fe34c43cd35dc1cff2bf231eaf74a9a2ad (by decide +kernel))
              (chk 9 4 2 2 5 17 0x1452ca9cc642a441aed398ca369bc1c8ca370f15232c9441d1f23e84a72a88d71dd4c41d7669a2e1e2370faf8579ae8dc1cd38ccec1aaeb4b63eff1ea3d4d15566e35cf520cbb2160e1ead73ac7aaedfe3fc9d3d47ab2e1e2ecd31fed13ad5a21e8398c5cd5443cf1839ae54996bb20f194a8a955478d153d3d4848b75d95665c3ca99e27a916eba68a343c8d1965da9a558ff2aea625d864f50f41d1b5118630cbba88bb55ca37faa42768356eaa4ac64d37685bc1cf13d4a8bf4a9986116bb8387e96ebb32e1e41cff1ff455487fd4cbb22dd74d21e26d7665bb5324eccd17687bfd091723fe1ea395a7aa844253b839ea4b55560483d46ca3d5095469a2b496aedfeb1132548eba385ba0cad5094da88eb3d47ad954d58d85ab230c1699fe0a2d56a28c96f2347d0f233070c187b4d0630c87986ff21ed315117e4dc6e8e7fbac75c64ea2c4ed514eb3d4a2a36305ea5887d3d5ab51142f10d33d4ff83869c1c1ea3b49563511fe813c536951d7195d9371625c906a3976a6c1d0f3fe73051ea7684f57f6769a0a2fc4657e508b16a97b43c5b90f5b9189582aec60a72585aa5354f514ad2dd6b58b4e0e2b50f27a879a6ed535ef2f (by decide +kernel))
             )
            )
           )
           (chk 9 4 2 2 5 20 0xa19290f8fbd42fd7626ca57d9ae2fe5e928c341cbb3ccfb1ae4ecbe321f683cbe3e26d2d4bcaf3ccbb35e1e5bca2907a9a5e65c54455f687c7d251f63ed07a9c667628ef741d0f20e7bcee36ed26e536a60c47dc1d1f4645dc6c55c3caaa5a53c9d584ab4decb677ea9223565568fb3d4fd43e2a13145c1d0f3ec20f3135d3b8ca1e8ad9ca8d2487bd5da16783a1efd236769ea2b2f587cb47a9fb2504dbd5f7154c8c34943ee9a76a1f1521243d094dbd54b230bb7e9318fa3684bfc4b63e8c951465233c9062344b61f0930e6e7889bb0cbb8d8418971d4835897e8d17691bd44bd76aaabc4891926e12a391f7aa95f61194aa36bb294a32aa798954551924c8ca968a20eb2c3162f5838a515191a1287a3609abb5548343ea654ebb3d7fc14276fbaaaba4649b4dc768bbbb633072de2a9288c9eb072331591868e324dbb5498d8ed46dfe46c23555489e65da5b0720ef53ec8dbfc16eed4b60e7a9feaf828d7176555fe3dd07466764ecbb5bbb5054c61e2766bc3c5dc1c2ee1f5d5354512b1b27657a6e4dcb7839af1556ca45160a4dd29584b49e683a33311863ccf73ed5fa3d150f7693718687c15151e67a30c8387d6b9f687bb65a2fd3a2dced568b09771f4bcd73ac4a5da82c3c2957594aca2968af717694bfc5fa745d9f68a962adaec44788ad3c5295d8c121ef1444658ad17e1e8fcdc52e1f2921288d148c8f18fa6e7a9374a44ed37b18f2b72ec52ab61e516235d7984be8a48e6e28b19a9c24f5759253ae364dc46b0cbb26ea794f5da3675ce47e84d5d9d73111a52de2156a53d66e3c4ad7589d798b1194f5878ad5d8b782d75ff1d (by decide +kernel))
          )
         )
        )
       )
       (br 157
        (br 125
         (chk 9 3 2 2 4 18 0xf71361b65a42873a5ae492ac5aa0eb4a52d5c962d556c445c9e29299a28b11425a71f17e494cd25ed353a8f190b12fe0e8892d07326d1655bb4ad3f61e43dd62ad114a4bf0fead26e41d164fa230f8a90f32d191964391947d4a4a55b152328fa5efd57b442966e1eaeda988ca5aed20e9bca55e3b44d9a629d372be53a8e7b1fb2f2c61f294252548e9225a84cdddeb321eb38a39ee54bbc4a8ed3dea66ac3e5a2bd5327a889da833cc77a127ed163e28f0f02160e5d51e1efd1d687b54aea2277a0f2d9492d42496909a494377bde4615e779fb0914a28a41a7c9329dd711928539694a54b47d2d87acf533be32bd2de599a6354ed51de68884fc44549aa4d89b1a64daab11878b7cc5554de2a446135d0733fd55425594de1f5317a9bbbe5a0d514baad94ed546a679bfcd141c272b8dbcb334ea7318c843e2a8cd4cd529b113fc43c1fdaec6ab111a2a723b66242443d15a5ac6ed23ea68314e2455e47919989153b622d38f854dfa96abb0f163111657ea22852234535478bd47f8ed1a2af2e6a19a69b4a9aa7ac64aa95a68a3298aba17257b4d439ba0f150fd838a98f70f2a73757883c3d367aacc5561e8f9de554d5aece652454ff27279a86ef109a29da8ad26461eb09444849df23084a46223d465212a1a3a731f4664ac7 (by decide +kernel))
         (br 105
          (chk 9 4 2 2 4 19 0x2028889cc072667222f31ee77d24eb434bf847612b78695364cf324618a530d2a42dc7ea12c786aa63d4ed16f234a69248d2d4a6aeb328ebfadc3c1262626f8e93c47926672cc14cb34e4cf4f2f6494ed53c5caed6612f16166ed494406e254c75291db114354f5723a2e61a799574362284b1dde87c6c143092c63a1fa8b3b6523b4fd252a4bcca70fd8e554849dafd4056608b84a4a80c34b3919de29c3990d4f91e3549f23c93439092385ca4cab63bbc08f1d48dde538f363d248e972439094953eb31da3f4f3a4c3e3737086a8a9ca227ee5d4ebd90e47531445096390d425559b8c111d60bd4fd2c421b194c5295395d56d0d212b39bb1e1eb39250daaea4aef43ca9455e64f4d54a48da4a5bd5b63bcc2dd2959929638594f32dab53d3d66e3d57f0fa49d63cc5c95b63c74355252f6a2c75df1143ca2a122b4b72c5458ea1e252ef9cc35ef2f26e8d96e15e7aa1aed4247a9394496f5d63952247672cf377590d2364761ac751ca3875c75591db11ae97651e963b633090b953c0446d1e27cddde4dde71f (by decide +kernel))
          (br 145
           (chk 9 4 2 2 5 18 0x52e12f31fa25a58d5e0e4fa3a8aa3e79a12bb11f57e127fbac6b99a2c53e45a3a5eced46ca79325b9524a858ac71b50a2c3456346d425fa7d7614619b099bafc66a3a214cd848cd254a996a84458bd68bc56634421e6e5b8a8aab3753c245ebc44265ab1856555abc25639ba3f6710e53a0292a121cc4f8fa329f0a297a6ac7551849794260220de28b758d727ab7aecab47c688ed9e93d9485eb4529264ed6ba3ab323a789522e51d425761eaa7425d68b1a23451d4f56647d4375a7e1e55c51cdc95084a8eae25a7ed5c9f670a787a0250d094b5d61523aa028d2c55625a87b548717ab15d965a2a2dff0d0f32ae1e7f9e29492976a4a3c62a4749289b2de3b5f535518485563b1b20e16f093fdd6bf11b7999a76c3c8e93ebb2a268bc57a50c5390f46d07496beb3d8c50dda8da9e66875a7ca7a2e13511099b85dc24f1839097fd161a0b9d469e68c6cf31e67a84ec7515688d176c3c8ec048e90d516a3091092fd671a2f18391b87d2d67491613f69e2ccce2ac9e2cc2cde6659fcab6b8b7a4a76acc769facb24a86a8a7eaae6e27280a2c9b2fcf1839014354b28f4517a8e9672b2aad14acc6d2986a3325345d6ef17e83a22535453b5251da92b46924051b345de3f488adc60bb556f708e9dabb8393655a2a26c688cd4250fad92a424ed5caec212b1509aa26d5687bfe1a22296a2c475a24591da19398daadde41c558f13ccfda7bbc8e9077693268c34284bb869e70930f0f598f72227987eaaca1c2bbd0923b0d928f33bc425e68d1a2435dea11faab43c7791b59d56669aa51a1aff538ed514849075d9a246c5ed8d4baa9096a851c1e8b1d29ea295158e1e4690f2ad457f9df0d1aa86ca479a1b2521a92bc487c5692c7 (by decide +kernel))
           (br 117
            (chk 8 3 1 1 3 17 0x21a8b5ac8685d9de99969e3294242a4d711a50e1aa48fe2fca754a7ca18b750e1a21ab7a490d344a754a2e3a13945c365a1261a2f5539435fc76a6344bf151418d1106f7b99e68b1a27bd4e530f14624cbf3c5961a2869af0f3c6e63c4937784761a8ab44435e325a190d3bd6b4965b1b1095e931a18f1434d15490d14577c2484a9e360bd87a034959de654ccd7f90992886aba3c50d5bc3cef456533711a8a87abce1e2ede21268d5e9013c5de2234346d7f2f0a386879b5ca7549013cc146d778942a921a8d4f90d2f6afa97477784a4ff51a867993e6e1de19caf23468ce50ef114b27cdecf1f0f5878c0c3e1288a362a6a5444445fe3fd3a78c35156891d2123fd0649a9cd1778285aaa291a94c35151dea53d5021838699aff3d4f33452a43c931df113cc799df2f4f88895b0d45443daa88a3aa73cd5246e4b19 (by decide +kernel))
            (br 135
             (chk 8 3 2 2 4 16 0x9cc744e63ab33dc76b5c68896962a6ac6ff29cd714e68ca47bc75164f966cb2123547bac7294546bc75164a5664a4ff6893e16284cdd1126f291377a894a2d0952c748e9eb1f05f116a7a18d13d45b916599532d16f299bb1de75d0d142468aee0e7b8bcaccf7658c714a41d66334ad2f44996e8d11aa9639691a2f55566f1d2ab1b22b1f7993d7f8d11a23fcf722ad165a2cf311579b1c33515345e68dace5218e549a31d2a2adca450e3b3747ddb4927a949da4d852c74ed6ba121da3f4ed59b5d761fb1d47d293dd5753 (by decide +kernel))
             (chk 9 4 2 2 5 18 0x1aa79c6d3913d20e10b657e9aa8ad3cd18d8ef88ca41faa5445ae14b537ba8e689e71d1ae869ee1536bbf65279c9421b11404f37ba0e21af735cf38dcbc778d179953345154950d3be362bd4728d0720e9663c7c4351f425fe978a3b45095f4a9d2c5ead72924a849962fb1d83a96438ab9cd4b53bbc6688b54d7a549a2ff23a4c5aa6899a4757a2ae96f78dafc509a21fa8fc35094c5fe598937784961278c751147de60a71bd427ed2456bb4f1222223092657e29f1d50a4a66ddaef28e7b8bda86a3d24f7509ae78a22a306ba2e1a434f13f51110d6aafddecb24a49742a485cc74995ed4921286a924345bd4f8e9cc8e475ae63acc5c95a2b4b32398e9320286d0ddeab0efa4a1278bce373724a3460e80a2a78843516435427697e9287d2fc6ba035343576ef1e2a9a528ebdcf38d8ef2228690d40542f72fc94a02868a12fd0d345ef1b6589331c30b1d4e5ee3f58e55cbb3dd016b8d786bbd56252ed2f42addb7b3545e9aa76d4d6b0d577c442ad113553250a130d7fcb441c56afd731de86a8526a18ad142a1b1d572ca285da2b4a52f6530735c50c3546344ed434868aabb4a743542789fa84a22ef5982128695c63d4d293551159846976c74dd2678bbd5628a97c252518258a124b52550a2225aa6bfd091fe3fe5aa5a6e830876aa858e103093fd76ef7985ba36ed2524b509abc3414a4ad4c27aae937f86f2fd3721ad78dbbc84bcd9719 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 151
         (br 117
          (chk 8 3 2 2 4 13 0x162cb1658c91b093c426e46494579831d1e6b7a4627a9698ea6b187bd51108187a86233093c54b1514584a2aad12d32cb17da3a8099a14b4e4cb6abee322031d3ecd5928a13356b8a8ad46d2523647d1b5268a34ccb2dcbb528a54ec7612ef17e0b75fbc4f78e9f612d91a3b1b43e028f848c9750e8a5ed5d24e5afb474bdaba7bb46224c48f9f7491018ea63654f43ecbfa485fc75de3eea248d6f4521ea58495d2aa8dbec6bcdc48d6b1767a5468e9bafc87a8a7dd0c424796b98646cb9255f630c58903232dc7dd0d7f4982862c99a390977a929b17680cf4919a2474fba9891c26922154982afe4abd (by decide +kernel))
          (br 125
           (chk 9 4 2 2 4 19 0xa8c24a8a9e84cf44f636aca12878cd425332d29f294c48495551e37451318ca3628f1baa92d80a1e43e534b296464a5de49721d0fa3aec8c90f94a0a5dabc87a6e5797f252a228f055665a415472ecf320b519ea5225acd8793756c80d2e3e2ec7ec6d6f43e623dd4741484cf494afd1f928a72a2afb0c13d4e9b2b2a2bdc972ee47492523f66284931426228f864d4782a531b28e3d5097b92e5dc8e922364ba9694919425774720e8dce48ca375528e8ca128fa465dd3c23f4b4ba6c272c391a1ea63cd31162f58790746cad2328da935543c465db3957b44a1a36a9a02a6a929ca46405111ee404835f222f1203531e35d5268a22ced2367eac4bd232bb1da1d4f1526368fae445aee7b89ca965fbb478a72d58c86aaa7191ab018f8a4aa71b9191b576224464a9b988515fa9ea7296c6c349e2918aa94663196692534d1b24b1154e12ef09b34612a292d087a9c24799eaa1b44a9879de24b0969d9c3dcbba89fa13729c76b9c14cd26efd8d8f5878f5769473f452c3e52136d54150f80929838a7c14cd424589daf72ee463f476c4446e234f0d5464a58db3488c241faa933636848fd426924667331232809094466e23284bde8e1cd4f4b2edde1046d2a2b0a6226e9277aec778ef339513be122b5ee8520e4c61e79a74879511ee9ba4a2c94aa64663677afc8c94f388c24a4cd988d5889e57a4a4814e45268e9bc6c26ca58291b7ec24294bf76cc4a4bd47ea627ac3da2334f3080d260a79c6c4090568c645691968a0ea4a1f2919a3ce125ea33250cab3c455eb3 (by decide +kernel))
           (br 161
            (chk 7 4 2 1 4 15 0xa714f5b2ec7991d35c515e76f58d76b5878c3d962ecac89d4d90e494f598c3cd7aeb4423abb41e1f5316f62c57b1e3a40a6e1a28790f76c75259690f78a3e4b5512b66b9e64757996868aecc378d2e463d4b793787a02f33c5974925a2ed694b6df0d0d1798a113192bcd293f50130ccba488b2cccba990143e1af710d7b9e663a4644483d2696ef (by decide +kernel))
            (br 145
             (chk 9 3 2 2 4 16 0x56c5faf619a84cb545b7c344b5aa5352a4b509568ad8eb4c598d3435673989614eb62f7452c2c5ab64fd4d3656c5ee8b0d5db1c69d2cad9da68886a6cb72f454536376b8a9a1b7b52c9e95586a6c54a1a5b868a6cf246d42d75989cc1c92909496b29ec35a626c974f5970f27aa88c72ee1231cf19cbcc619da41565689074352dac8c398896c1e8a26cb31da51586a5966c709b5d98ef320e35cf11ae78aa576435964747959c3c17c9b5389b59c6ebe404bb31d4b495312630743c3ce4b09109415e745a8816d3665acca9aec4d8a1a58d621a78c3c639a34b5dc1d6e1768edec4b63aaab1c66d4b84acc53b3e43ab27a8f5424849eb0d109829eab946d662130763c3c83bcda74904dd3d7b8da0e20ea95243c61a839fa9b152a4a944dab68d90e14f1ba7ae48da0e88cc5a6475314e4811730d41c668ed29e369692580a0ea12f68dafd661fd961a6fd404cb1e669a328aa037b2034926311a5bbc4c5a68ca36688344d68b35d4b46cc734cef14269876a3aa1212d352eca7a931a2acea6166879e7073bc6b8d38393934c1e61eb3459df5b07934d07ad8f16b9de9b0c36b87934d6677d2d1b0ad30daa5990a4ac0692f7 (by decide +kernel))
             (chk 9 4 3 2 5 18 0x14a5ba9f074949baa62b414e278ed3d6b83a22c724a8c87bbdaa64c5114260e46454ec7098f909a4bbc2af0977a1e4b55d414f13449727b0f17258c55161376747cef15d77a5c3b4ad4752584b4d764244761243cf14e4f6a72ec8e8c74761226e1e9bb444b5058ea3e18e92cb51f18e92a5b0fafb1226284c3d1fa88a743da74911da48d10afd254d8e925989ed4e9b883c64d31a29b232bb8483d976d1524639a2f19cd9c10e9b2ed5131e1e8095184884a0ad18c84a6a30f20a2f50568c64f2b3063c76ca101aa9ab1d96a3eefad92d13753c3d1511949612788a787b4431c3dcaf879054065aa98e91d424f19283cc1da7491a6426324ba5222a929b55f24a99aea02a4bbe96f315b9ea722b73d4e50126e3cc356613d84c35a653d554c509084cdcc0a2345869fb1d14f3b63b39132199ae63a12869a6bb21a9890d206121d53253833aa75721d7e53c993b5090b926e1b1d4a542b3778465da87a02a11199babe6aa8a464d7a9b0dee1a73d51501799511724de8e8d23a9686bd1c934760a4de12a112d4f5594c57af120ad313268894a05664c4426a33779882c247ecc5a70f162a29aa26d0d789fa87bdca28964c4abafcaaa8aa14996534de617f459491d53c5fc04f33ddaaef0a89530543de63ccf15e83f5314de3a6ab4cf1778a59525988d8e9e25ebccef68a96931b0d5548f22ec4ea0a4ddea3d6630f3dc92a325163a26e9243ecf096885c9774b405de14a86a127310e17e871dcf15c94a549769311d84a5a80acc969e2356028c90d88bdc59a127bc3e36cb (by decide +kernel))
            )
           )
          )
         )
         (br 148
          (br 135
           (chk 9 3 1 1 3 18 0x3ed1b2bb1d234a5a0d370f61fd064c4469fa837dd8c7e9372fd6b13d4dabf053ddd6495f641d4cb59fe7ba8e4151d4648ca9c82ac4475dabb1377fa624b5394c6fa4dca5c7531a4adc6096e9b95d8ea5aad7994720aa3a4a9896f96d44a5d7c295964da62b711da388fab7474def61e73757cfb3b85bbcceb4597356ceb3ed5fa5d744c56d79d9ec656d373dc4e5d61c5771b22afb1368ca3a2ecbd3ddd6455f65b9cc83a9b4422e6e838f341d1f8d87690b477d87e95d5cd8c465f6838b74666ef31271b98b1cad96e8c9fe346c656d5329ca9a6ef72c6ffa3a3f0d2a2788ad5d8b77f9d69890515375c94ed5e9314951f63868bfd5932ceb4961b2320e799153cc8fd751b48e624951f48e1ad31a2ad868a4b6d3f4d39e90734e7251c8eb46925449ed8c349aacd918b7475e656e6e4f54913d6bc8cb197731e3266bce964dc68a6f5b0a52dd5158eba92d2c68c8cd31233ce4b1b9889b0fd5ea2b49345f6b3 (by decide +kernel))
           (br 155
            (chk 8 3 1 1 4 16 0x86911435ee519deff49435d397aa4a575494650d13986c145f9a24b63b557fa2aeb068d45117b8d13be2a41672444ef66d5b63c8c7e9eeadc1c32ceb68a9250d1941511a5859a3f4931e5a3555d77bcc9c95359e2a8892d5e907444afa4a8fbd45562a7bcc58e455474c4bd7e9313f5660eb8aa94ff778545ef07068d2553a19fa59c55251a2a798eef1fb1f0cba79ff11488c73c5e63bc5ca63153fd1f22a7b95f0756bec778f541d393bc83acc579dead495117d9118f8ef86855bdcef3c4eb3cd3945646d3 (by decide +kernel))
            (br 134
             (chk 6 2 1 1 3 14 0x3bc1a261bd4ef96bad0704aac4d3354a8bfd76559de61ca8a8ea19d67faecd7618eb50da21a6a7aecef3fdfa1a2c39deeb53e2a66d5b3bc7d11a779fefd157151fed13b55b23 (by decide +kernel))
             (br 94
              (chk 8 3 2 2 6 14 0x39b0d5551cb32ec40aa2791166ba73531ee2cc3eaec7fce48eb456b778599a261d7c61a9f571ff47a4bc4a9a3a7e8afb0c39aa2ff82a3256a342760a9287fbc46ba0e7b8d7a9a2c82c963a28d5abf28e63aa68c8f277839a9ec3233311451e4974a936af0fd4952aa58f8a3a6277c6c579e497a191105f3c58e9294b58d0710a83a6c8f5dc7d06464516a277afb1b1fa1de8758e3743182589fa5ca2283cb55afb0bf928cd3bd397f9ee7da223bc574bf4b63a88bfe3eeb107599fe222f741c5ccb4839eeb36b8833dcd112eed4967251df617eff077b1d364b9eefb2366bacd5a4b43fa4a2b305968388fe5bc1c1e60e7da7b1b78d2498a3f535d858c445da8e8dd247dd4dd723 (by decide +kernel))
              (br 145
               (chk 9 3 1 1 4 17 0x20eed444fb454eb1d68323688a2a7dbcc7b9a6162d528af7465f63f69f47115789428c8b7798eb446ab2511176a2ad71da3ec7eaaa9b8aa3e83ce482a3e28a4ec6e0e323432dd197b9d64f446cb4fb0a5789762ed6f071aebea7b1ba49253c5051767d9ef2d0317ace6ce3fc7fafdde2868cbecef8ab44969aa262bb29cf541438b0c5dbb60e8a91b23682d45f6464fb26cf322246e0ea3136bb6888d9db073edde0d198d4d633d4cd116545f68dd25ee335fab30fd526368f85dc6cfd163556932d0a1a29a3398384abf4d57b83b672aac1c3f4ed53d66ef3cc2cd4d3b60f4966830d9a76d14f70ed77ce47695f828cd77cb4fd7f8515866a9538dbb4f149476a3688b34fd107669da7eaee620aca8afd3be72799770744476aa6829faa4c6c46c40bb51f4452a51d5382cb453d457d879d3c9b77c5572c71f6a59ee46cf735c8dd3d56296a496495519a63b4699e65da934f15576bfc8d9eea4cc428ddea4b358e5547fb05452ed156888ad24ef1defb0eda49de9920e8ab4566ad (by decide +kernel))
               (br 143
                (chk 8 3 2 1 3 13 0x1531f74b2ed253ad5d11a529eaf123a7dd9c11b46bccfb8295a59dea3ed074652a75cb47dabb392860716bbf63628aa9c6e32798a9a9ceb7d8a9bec1c57654e327dc6e963eceb3c6223f45d8bb8d9e331272eb475a63b4d11da668fd3ee36953565aef14541458aed071537a9faf116d4d9a620cb5aacb9a38b11de8ca544db55772d2627692d839fe88ab5397d8409dafb29692d24ef19a889da335497eab4828d153d564950550aed398d8fd46686c7 (by decide +kernel))
                (chk 9 5 2 2 4 18 0x8aa84f12b68311976ad6106ed5ae925dac67ba224b4852ecf14e4b7c547bd4cb1d25a2fb20a12a8b33469a94a107ed3d729899abb0bf45932d70d326e9f1d83947545e617e7dbf5ee14e83d548cb5c88aec5c6325f9e3571e2929f63ed7d699e634eeb49176668d7929aa55c85355e2664d5475111a6edaa94f7dcf4669aa454fba492b2d19a5ca22335fe20ed34b63a4b4d3232968ed83a227fd5d763ede74508a2a7314b5aeaf8d7232f37f8f3889557d8b37bd2c50907789a67d878c1ea61daffa5ce452d661f48e3dd7e3ddf60bf789f6fd92847272fb4954e4e4c12edda23aed3fd4b1fef12fd2514efb3dd421ae76d5c76bfd113ed57437791d464fb1192be0e6b9077bd4c5fb1e6591d58861cb43ea352a286789455b5228ec1ea7050fb8c8ff77a74829473c632415ae16cb35f53da49de92898bb4ef8a9159c88aaa7058ea95a230d4f0cda2c1cf710583d8c6191583a967b94b7f99b491155ed07768ff668cd6abbc455721ff05a499af31f6355053c86199a9555919132cd50aec274b1a48990c383a154b51cf3699a220aff3dd56454cd3dcff4152550c746a87fbeee21f6ed354cdbd830d1a50a3a275a666c1c8ad1cf7a9ce58e25a476f6b8d3ccd29e475a34516f53c593467a1f6fd4570b4b0d3839fe45697390ff7d8fb0b3a79b47db470b431ae66b0a50d393dd427d9512a2668fd4648b71172669b58e20f19454a73dda35309996915a587ec5485638a535515598d31a6afa5afdb591d68d241db513bd7d7da9218e8ac1cef69868d14a2bbccd8ca555b1b (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 143
           (br 119
            (chk 8 4 2 2 3 15 0x11531c262b1a8a9b2e58efb434cb1aa14ea321363a68c72ec4b57665898b1c9739d4c4b98e425374f539b1a0df6514515db2d0ad4d9763c5473d8dbfc51c58a8e83b19151c54d274ed6986a93aeb464514ff78a33572fa176d320c977d8a2bad1b7fd2e7a18e830ed496122e662d312ecb132789a692a8e6f11096a7379496ae32e6e2ed563452551c4bcdca75189bc25a617a809579b94a88a629ca8c84b4eb71d0a2b4ec6ab9573fe369b95b34c7da3a3fd32bb46e5af3068a1b1d9ca2228b1123b0d2ecfd9e8ab4050d4942763acb444ed46e6e3f4ff3b51b969e74328a7d996988809f66730672969012033913d11435631964961b45a3868a8e6e4e49cc952d264d1a18b71fe5bded433ed8e3ad371da7ea6e989e7451d676cb4589225ca0339698ab3acd145431e4b011da8aa02cb12580d0c8a996b74469723 (by decide +kernel))
            (br 99
             (chk 8 5 2 2 4 20 0x57caca322a763153b1d2d4f40458d4b3d551a9b3347292a9a0f4529651cbb7e95951ea34d828a4c14ed0a4dae0a3b7435316354e974d7fbec518c311dc49729b5d905534ed435561fa418835b80cd2536bb838a8d25f669c8cac85dc1e470f1470acd258657d4c57c9da4c1d0f186a9bfe0a3456176c6c42622698a5aaebb25a8c96b52dfeaca9ab1a46fb474d314d55d4b919158ec1ea628eed444aba0e7dc8da21aabd30c5665a58e9a92c8cd328e41e4669bb48a9ff1da48d134cfb8792d3b48d446373114b2c62335d21f4976963477d9154947da0e8e8957f8d578d26463fe37392226452d2930f46c8a9faa28b1d1509689eb05445f68ea473725aad95640507a5a1e2a54941e3743 (by decide +kernel))
             (br 105
              (chk 6 4 2 2 1 11 0x43c5da1e355d63ad05a2c8c41ceb2a6c353e4643e3646dda41e233d1458e96278a0240a1f371e339 (by decide +kernel))
              (br 141
               (chk 7 4 2 1 3 15 0x7eab213f5957ca3abe8d9694549686424d75666f050accb4fd4968e1fe53ebe6bab32d2daaccf4aca7b453273782af428c5194f346b230d472ee7aafc160e75c3451ced345f630cd753c5ca92d52c2ed7f85d997053ed590bb51df6519ae2926baec8cab5fe15afb28ddabd3370d1567ea1a839f70f9e861bfc32dfe5cd0f5e90f86cf4acc968646425b7d6a9dabd98d4d11 (by decide +kernel))
               (chk 9 4 3 2 5 17 0xab20a8ea72475e284aec4e95a5291d4693d2b5238caa248cae9199ea6ea57fbac6593d3d60a7f9193d5d611e27c9ea5b5358d2f05a59190ea659cc63768ed17f399764885db2e970557bec414ff3c57627223d395da63637dc1c3b492ac73d52d314e4849e2eb41e467dc3c295e24f441597378783c61e518ff7aa0f1d534ed9c89b41c7a95abb43ceb96bcc788eb125625e38f27c3cf1e4fcde1e7e8af3ad397f8a8c3cc341ea64dd054b5151fe52bc4fd23a61c1ca2a0a879e27690592bce934310f8c94baf8ed45662929154666e4256e425152128acc482c94a1c3ebb111194b5aa27c51aa49b15e87a3213a57aa48d9bd6e3a8885363a534d5568a8d351a3c51554bac5b9961e2a332cc3759fe3ad0f5dcf5250f1545d64f4ff30e0a55c4daa2eb43dab2d91880d34d527a566725653968de2a2a031d24a80c444dd2dc7aa67ebfe86212d5345054f4c383c3426e9cc75e22ed0f96847536f1b390126e584ff4dec705272ad8974dec6f113678a6f0fa492d3fc969feaf3b426eff13a9bc152e41d5f4b43c768af20a79a565a38a7a9bb4482a7a989fe2b2a6cb525579253b61e4044b92d5da0305a5d25f62930f0f39694a0ee9b132d17893e4648294998c25254193143d094b4f2061d4eaeb1bfcf34baeca5868a1a3b2f618d5a4abfd760a95d9374979a8c838ce3c9064bbee4652cab8c3a49aebb2228789f26e66c3d63a4bce86404790d1264eef11117fafc3ce1e7f8ff43d2d5f8ff7d911788295a2f128a68cb49690a92afe3a4347da12b1294d1084a8cf3a48d186d7cafd0c50c7e799f678a7e469b23a80878d15254e61aa912a0d596c8d4d4e51d86a35d6bd (by decide +kernel))
              )
             )
            )
           )
           (br 146
            (br 155
             (chk 8 4 2 1 4 16 0x232a1bac16ceb8c8b154bcc1d747798528a94ebcd478ed7450cb9b54b193958d09a3c75d70d0b5a0b5d45b1c2fd522dc9cd0d198ed4c79b4c19a425aa408cd254d54cc34a50a584b45052129caf5d6639193455b7b882d45393bde72320aae888a46ef574f39e8b1415533b5157abec8285ec14d520a0d537c8ea2a911d918bfc7b474323ad3759397b8d1d8d4f31c509e2aaa4d7d29e21cebac9aea2c8dde3451d3bd23415db1b (by decide +kernel))
             (br 125
              (chk 7 3 2 2 4 14 0xb187a12c4a9af3414a18b1a38255528c936cd19a9d888305da58d1d4ba4951a98c1525058db1cef159425638d8c111b3dd664057ecd166588a544552a9cc5de5d509136426a2c4d8c63bbceb2a2f7a4c8ca18cea6d19418a9465e621347a4aa67686096f82a128c9323cd434f693478d9de3ad4331c41b3482a32a920a8ca1259aec969438daa6b3a32ef15184d2646bd (by decide +kernel))
              (chk 9 6 3 3 5 18 0x50d7358c8b52c3b9eb31296a191945a9c42432d4a5ec75d62f4b328482bc5e63d5094c58e1e743156a598f112c6559e24158f470659d6a52f6863c68f1daeb447a9ee50d05759da0f5476869ea62a8acc989a2f10bba1a3a5b91647696c71d6414ed418c718f1d3c6963c450ac68ea779d245cd630419dc4f97abf16eb5a6c54906a782d0dd70d2a2ad85593a9b2fcbda1a962aa295a25ed0d198ed4c63b4ca484dcf5392925ed0c68aa254612b6d6ea60a53b4f15e6869cd4d0d8e90d13d3f63a76d6da6050c3ebe869e31d7b9431ae96a87532a22252a5652d4ed1c9695351ea2a1af4a3a1a0d15568f0d2f686a49a71d7584b68e4b4f7a7d7cd379c6c5651d27475a195254ea21ea9eac51daf90941498a13676983c516b1aa296a370f35d4f425e6172589e284e051b7b855a0aed0912a566a521e8da8af310930d4aeb1dab3bdc8da223d4ed878ed7b9fa950b17a8a554aa23d478abf1d2c5364b6128c884c76227ea75a21da79a3ab353ca710f212f7b98f768a9e212a1bdd36262a1c3d4f49273536389b2dc68bcceb18e7587994b49354c71675387a0c1730f57c82a1351a4880baced53cfda9afd7a2cf510b1ac8b7a3c3cac8e260501b389b4383ba6cbf5b901604f14754e2a28aa6d1d634f1a3d0e1b2316329eb398a7a2767230afd2033d514a7ce5a6564a4a1aaaabe772029ea8aa18a149a9c9ebdd7e52d4951453eaa5651580a96799eea114575a367bafc52d4775a8a7e9aeab0f1869ee222ed274bd6b9153c50166cb4a99595945e9ab538092d2f4d510135d637bd9e22788614bd80d3d493de3b3117a8e9ae17a63236a51566aa3b6754e0234de63b5fb3d2be8a9197e855bdcd38ece646ef (by decide +kernel))
             )
            )
            (br 152
             (br 135
              (chk 8 4 3 2 4 16 0x3cd1b0a5a1a965dc752325a172f334e3a84a364b646b308ebad0732e4632e2214f1d1398eb2caabac4e646bb7f8a3a732346461e3a46d0de22aab69433af471d32b11a58f5187589432a63a7ec8c8eb2d11558c395b7996665c7475cb66e0bed952d91bd4fd1fe4e8ffa3ade2b6b7cb4fdaa98db296f2fab2e34b7a8f8752c76921637aadf1d5645de3b4b16550ceb5556f8ecdeba1e2eb3ee2ad12864b54d22b4b88a6ea492d45454a2b49222a6c1c849a21a2bba18cac7515a5acc476966aa8e152a1e2e2aa716b4595d7dcdde61f6a38f6f3698555073f63ad19192347636c7 (by decide +kernel))
              (br 136
               (chk 8 3 1 1 4 16 0x14b7ba13233fc7fa125fae26981e5e6c73dc5aec6ab2fe9e4543b53d4e94a5e95cbba66962fc2cd369d12ea2a36b90fb5489d2c4b94ab546a879166ab8d9a6a5162eb0ea51d017592e46d8ebd1ee8d94f6a9634b918b2a7afb2c65d8bf2ae5b85171b7879968d5a58f3a2c8d07a18b93cd1d4042e4d776a3af74243edda83a3b152d6b0a12689a68c8d55f9154b54d0e649d3c58b45f62eed33fccba588dbb51d91dec84a476717e8485fc6d23bdacebd9bbbd5d (by decide +kernel))
               (br 138
                (chk 6 3 2 2 4 13 0xfb25aa59a683cdc69907654a1aa66995f54dfa7989b2cc5f838a5558d376bbc83b443befa4055679b1e371d (by decide +kernel))
                (br 155
                 (chk 7 3 2 1 5 13 0xf125a689ee83c642b655d361210776a12b3272bdb45ee41d5b11d78accf3186519deab63c8c7694691b2c3ce3a41c7e9daef21277a0eb391b4c15b35565aeaf4aab463a17b094750191bac2c5ea29b513f57184bec8cae280a922fc8095fb2d3cd13f45f932449ae2ce0e7e9da3b55b68bbe3b1b (by decide +kernel))
                 (br 161
                  (chk 8 3 2 2 4 13 0xeb0d175946bd3bca59fa9689dabb1c2f65aa5c04254a57f8ff55c5f8c730df6f73aea71907bbec7a9867dd24459762965dbd51da494ed129e79bbe46053dbdf7538cc1c514fd838a2a5ad53f5fe11b233c63a3fdda20e7fa32ed29559107b7c75a226c8b2ec7f9e496a3a7ea34ab63863becbf1fa808b8c1cc735c79a78fd689db2320e7e965a98fdb88a5615da3c5a31d7792d1ab1d10791e1c969fafb1fe8eb46931b (by decide +kernel))
                  (chk 9 6 3 3 5 17 0x51c24c312d84b4d390a2f11628e95134ddaf73cc7aa12fb21229757212a7aeceb7f8eb7d884d5e0e4b4eb3ec46adc16f455348d848a2c24ff4065a3adf6405e35f28b51a4af49c9d6a587ebfc55ddaf728d4b3ae324b4b294fa6aaeb11eea58488b1869509d45a8e0e14f7f9ee3dd07a8bf43ddfe83d2c839e67b8ff3f5db390bb4acb49cbac969ea7fc26ce4b496c251d12d84a6c83aa44265ab7a4b44045a6d877b52e0e4248b4051d09b3b6f6a5c1d6641e9e594b1a72b9aab6f2df4f7d8951869b52cbb0d384a0eb31e67fa9c808ff41e134f0cdafa02fb15996bc6922ce2c6b653bf429d2daac750968b1c34ced969a25bc699e2809db4b4e4d18383ddda5ea54d519aeb34ca69ab34cf7768eda7d2e322f4769a6fd1d65297a34e9e589a319a2bbc2b5da588ad6a8ad939b2bb53d4b42f4c76ac05097d819cbb4b5aabd788912c435e5aa29fabd3457e65c4f93d594d546c1d5735c969457e9078cafc232d59ea5af117eeb2024a966698b334cb14c9da1633aea6fb1da7ea9680d7d077b8ed6b9193553935d01166a29da7db345ed016a9fa465da8b53bbc83a5aacacaaaa03492caad9019ca9640446bfe9e516ae426921da3ce9f193f5dec72b69e8a2a54cb7ea12969073f42f4ab76a5b530fdaa94b9b2c5dea4b464641c5beaa2e254d55aa092bf3c59a2acb12cc2fb4c59bc54aef0a72b54622d5778a9255cb35faf455955107b69fa7599abf2ae55d165949eafe0e75d4d7ac315541cffb8bb45694e2e54927cfd3bd361da489877d698ef0efa7c044ebfd56c70be1fb5741e920fd5fd254f3a8ef186f12ad4952b463b1b (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 156
              (br 145
               (chk 9 4 2 2 5 21 0x3ec236fb7f9457bc6432f1b7da1f5525a7e8d5ac9653f515a28c38ed0c7e882ac680c6c45bf5fe2aa46eb7052b47ebb68a3f59a46d191868dd6e3b0720eac9f666cfbb1cdc25e86236abd0d870a37e8aca8a8eb0e52c6cfd379070711af725a7b92d4772abcb5ceb61896a86ff43c83bf420d865dc65da3b4aca3a22d07073dd6623aeb1d6adaaac32c6ed61e6ebd29a157976063a4de8a514d547482a3aeb5e882a1eb9294d7599ea1e25dbfcd73ad3720e3e90552c0466aab2d17652c74476865e587404f12ab2d83b1c284f18dacc41e3af7619454540ec7421f154b502b32c2bd545da40482a5aff5151522a968a9a29eab37dd246753d3df2ab28adc1cfb56465a6e83bfdfa2bf3d18f434dc5188d8dc1caba6eeb8e841d3db2c761e43d073f5ea1fac0ab26b9d7653d43fcf341d6f20f83c38f576c74545fb55b389ba0ea123483965879d6a53d6923f45663af5968535d6a28eb46e6efb35e2ad111b6aa028aa0e2024dd754b49e9371b2b2c78a8c72ceeb142cd8cb55f64f4bec54d758d2d11b456e31d76858c6cc75145ec05070ed4f5fea2c66aa1638a8ab8c9458ebb43eec64d956334ffa5a9c8e9dad37e831ecaa697a6b9d7191d68da0e7ec7475cb47ec55a2ef (by decide +kernel))
               (chk 9 5 2 2 5 22 0x1a35343c51da277bcc87b4d0516b106c3574a6d14ef345feeb2ca3ad0d2f5079b8a9905a1bac51ea6fb344ac9a269bb4285ea3d5a2828bbb1d375b692f387cb4464ad5e5d627a56bad7a50cf37782b4bda2aba60bac1fcad2f5d67aabda2524c757cb8aa45bd5ba1aa737165a1a1aa993720a6a9fa52d0d53aea96a716e4dd532acbb2cccb14260bd4ea3ccc99521d654d0cf3adaa75d52b44608a726da234566ed8794b1a231c7fcb6867ba9e5b66f493be0e2965761a599df3769c743ee5a3b4f350c3b6923ada31d8788ebacd341ca7a0a759eab6bee6f15161465077d9ee4650743e1a43ca2bb4afb0c5491b4f2d65148d2bea8a86ca8ed27e8a5d9aec383a1e28e9b93751ef261bad072034553945564699866ba3e9f0d0afae4d751d5124434d4757d66a5a78c32f48697b53a294775a1f492bea3bec5268e55457d8657cdc5f69f492f6698b0aa260bb437af5865154f57d4e0e87b1e0a56c37a962db0c2d93aed1ee1bd5f519774f11a29ca91da5e9468d11aa182a021f653c150120a8ca868a22cc317280a6e5ac70ea4ab44968234a735ea6a1b0cafaa2a3d3e0a878d506f5e84da44b996c158e68d25fe5a44126c5953d828c74162a3ee5b477988c9192e5779ea5ad55c4b119a968ea6abb5de3450d1d4ed0b3839073ac915488f51cc1162a7c3483a1abdb1d1b0525a878afc1d6d26d4320e79a9d8e35cf73cc54ada7bd3d6631d0f3447fcb6a650cd529f053ad0f86a84689ee869fe53bbc9ba1e28a87c35ee7f9a21db0d3fddeab11e5d94a1df0d21abd45882c34ff618ef21a7795326e5c77a3ca5539a2f1107569aa78a0a529e641c86a4c63d1ca514a799df4f5390d76852c1ceb61b4e3b1b (by decide +kernel))
              )
              (br 155
               (br 145
                (chk 9 3 2 2 4 20 0x544f516668ab67dd4ca8a8a425f749212ab286ef142425f63450953a1a5f8b919a5c95a8e9cc8b10d459da7d8a1435192fe8aef344344873cd52a19ee779f684d2566424868fd8ebbcd765901514fb07f516c77b4646b99a82a13491da6b9330d55850ca983c74416a33d1594f6df0d61c6c2a2ada2cab8490923a84a2cf52adee659431a2ef1a2a51557790d415a253b5c5bddea4aaecd0d183a1ac310d46a33098d884c3454e12f73fdfaa317e618a8ade1278905101abadca1845d7d43aa8619a2a9a4c6cef8e82a4c3bc9f6779a31b9e8a8c253d344ef8c8b750c84a0a9d3343fa125bd1ca89fe2de1242483d1d541a2b1849eaad21aa1a3a849a227a8695b79344fb549095bd247dbbe8aeb19a404b29a27dd2561464a79aa8ea933d1da5c8fe8ed14b79a2a377822e12bcd34d527aa292e65bbc14b091e69a8eb4446cd17787f21b7f585525bd8dd6099a69ab0dabc544ea125150975853bac83a54a956a024f8a53c4fd454ada36b93b5de3b5491daa4a942b61a7bc248d9ee77ae566d323a778733dc873bef60be39c1cef2a677d6da6798a4d15f647477b350d045b34b92f8cda78a93350eb314966a12a30a75c90e84b4e3654c419095160e51deca2bec34e0e84c6c2a4d327e3678c358646c51a92a2bdc7bbbd5647434d7266c6cab14950e8afb4262ac7 (by decide +kernel))
                (br 140
                 (chk 7 3 2 1 4 13 0x3debb4b25aef41c31cf55ad1665c3c3553d0cda29ae77c4461c161b1b08b43c5ae1e7bc35fe6b83dd0f45bfcc779a0e8dd0caba5b5323a79a1e3be36d314da2a5aa5852b46860b168aff4535459e8aa75684ed15e614ed5212aea7a68a5b1d3ce1e82a36eb (by decide +kernel))
                 (br 138
                  (chk 7 3 2 2 4 13 0xd341d1b212a994753c52b448d34cc73ac8490157c48943093454a2cd0117259c1cc74997176bbe371d23aa38a3aa543598619735f2bd8e515472a72d425f66b9d7051d669882bacfb969e280c3c7d9091e2516d63eeca18eabd152daf8ad2ccbf1af013c4fbb8c6d6741ddf11 (by decide +kernel))
                  (chk 9 6 3 3 5 19 0xf52a254bfcd12862fea65ba9a545434260a68bacb334c162f57d9d653484beceba4bcc3ad4782a9a7fb2c868a74356e6057120b5356d4b2b6a9d74c3ab92d212ef43457e135b52e9a0bda49df453dd520bd295df092a54b6885bd2c2a5d6d13bde61424b95e96bacfd0b8bada34b55c29d793bdd701a190d1a3a995d3057a29cd12d37b58c3c49986a4d5263caed4c576ca54dea8290553d2686eb1822bb4b56cb88b1d94ebacab74314a53aa5a2f316e2db1c0974317d770c7bbadde6b38788290f21ea145d260e06addc8b8487e9ad8ea9d2c56c53d4dd70f3bda71d1d6b2868986eb41c4f6d2acd94c0b5483d155261d01a18ad2aad517953d5a4ea4da650c31d52a1b0c8e95ea30af61a8f5128a9ea3a30d4353bac75b5e0a2e268d64a89a73d0c3549ef457689330ca530e849a2a12fc618932960253ecb5f0fe1fd7e609a747083b55527ea8af713d29e1a84bac75af6b2c3c53cd1af9512b2b5abea92bf43618af53c96b0d45518d129cb9a384fbf543213475955f7da1e6b8afb0d432127dad6bd75c144b6be5a482aca416bea98e9053553da3856c75a6f3a49593c451966559276f4b4b294a5658f5f21aed0edb799a5bccd3a90a2854b091eebb8a976a12c0d145161242542f314aac89329692789494268ad177c6c21496a7a6aaa54550ca7986f18d8f323a475ae699e657c869aaf11f69e2ab1d10d8eaacd34c855dc4b8d16122e5095fc6c79bfc2094596a127fbedde50c2fddf1b3ec8d90786a0a0832b68a84beece43cef4acb5a311 (by decide +kernel))
                 )
                )
               )
               (br 150
                (br 135
                 (chk 8 5 2 2 4 14 0xb33ae47092863f5897f8f59191b0975897b23ac991828c78e88a97ac1285db49109b7a1a8e9e675a3635d0558c82c351d46686474a3943918ed7db1c7592a8298eb79f6ab17679891c15ae75c6e921d682c35492468293a56aaca4c6e7ad10f31e6a49a355464564bda4d8df63550dad8d12b70d65905545011e6b323a4451d41556b6b443460b0d1ea44426e227ad8c88db5f68eb1e875d17a6897e768d18d9f61eed1574ed232466ca30460af5da68bee8e3ac5bccd3a8bdb6b265490543460db5d6ff48c3ad0568a331da18d15244269280a9a76c8c8dadb433ed66345091ea7b9d7230b98da8691bb42c50da8bfe7b53 (by decide +kernel))
                 (br 145
                  (br 104
                   (chk 7 2 1 1 5 18 0x50d517dd1cd71e67892e7d9523c4815e9da3c4f33edea2dcf53b551a288496ef57b8849eb07aad24bf8655fc788f17aaab492b2849e24ed6e0e6b86bd65ee65d9c55d435d91b1ea84d1543adc34a49366bbbc20e1aa4aa2a18f57b94b77bac7d9528d9daa79df152228a949839ee1e254c1dae77943455d62c4fd26d53455ea95 (by decide +kernel))
                   (chk 9 4 2 2 5 18 0x3fc3fd2ac33ac2de1278a0a35d0508db2b0d091a65569e6192b59838bb3374f425feb12923fea220e50d855161a1241d5b1ff0946ceb58b541d6bb619a68dc443c93283845ae5a63fd11a591122a889eeb93048ad25da1aa56c55433fcf746df613ea9bb4d53ecf123b494368a1566a8ed434d588ae4c14abbc5448ea660e34d517690761a1251cf77d8fb3b48391176c74768a3bb5ee69ae45253699222a7b5dde35ccd2e45bd6309116c3222ef86acc889da1567dc068e3ed85a28545f67bd1d4ba986696e8d2ed5134cb0aa260a6cad98d61bc44755a82c043ce0a83bec3fdaa8a91b7d8c176bbe923b511474a3a3b671613fd458da3b5323a789da8ad26863545995957cacd26c6a196f2eeab07222ef1574786b1c66911868ab32dfe7988e99aef3cc41cb777a2eaa354d3474a121a6abfc59bcd7618ea6bbd0d7e85da1cb33f469942406ab4909b63bfcf7619051028ad84a4d44aaa0f11769430cdaca9f490ed2e58eef18678c1ca9a8677bfc6abddf6a91ae5c9fe2ecc7176a3176ff619d6234ff3ae1230c792c286a022ee9e2ed8660d7c8694f82d448e9ff430ff8ea1a75d56925255161c7ebdceb203092362edae5fd3c84acea61d62c6128340480d4c5daaaa8a03490f22c69e54de2954c8839d6c320e84a9e7faec5d9d67b90d84a9f531762edfe7b9d61d6c34260a18c792652a546ab49b3859a8cf31f5de172fd525095445cc45da51c4d966b9334ff1473ddfa5a551808bb1d7478294784d4c28b05a8a863caaa77d25f6bd (by decide +kernel))
                  )
                  (chk 8 3 1 1 4 16 0x6a8d118e7fa863a78d24514f5525a2fb434618c9987653543cd0c56cf455d15ee1aea3d3e0a232ed3eca7a8a50caf9aeedc295f86c45de1f719232d51867dc1440bb453e0b0d20a53d69544a90a97f9d705a9c046b9f6768eb35e22ef1d67daa2116ff51e0a6a8889d6c38687fbedde3bd0576ae57a17705165a7bbd4752c608fb3bcfd405fe3fe0b5302a5f623bfea686d0d8e3ec2faa705444ef3acf3689472ae639f62f4839a62e5f74f3468e28aa1b0d4717a31d86a1bfebe2c6bfb06af89ba3c1eb22f5d7050565aa2f60afb34e8e2cebe77bce9220ea29326ad251122343286ed09daf823543493b5de0cd80ab24558288d3ced4d883d2511a1b1c644ef83a86445da3555361acc57e22ac88b35545306921ff4956450d5fa4ab288afcf161af415a5e8a3a360a8ac1ceb3ce9288b463b1b (by decide +kernel))
                 )
                )
                (chk 9 5 2 2 5 20 0x43c4da3a8d89b22cb35cc1ca3b2c2cca987b5c55636a289f34c5cab6bb839aec3147a2a3a87bb4aa986519fa475a62cd5b544b95dd3c3b4fda8861bae8aff079789da3fc55e4cacae28384072e83d3ced8e8ed615fe8b166cd5390d404cd19af12adae1171d107406368a85e54f1b515734f3b5a63fcd717e88bb4d8a0246e234f2025ca2a6b99af1a590d4651b52d15445d6ef1862c4699512a69ea3c6e0e7f94546d4b092668793ccab53a0e23a79295a6456974f7791b52d151de3ce2a1aa792ede2416a34f14aa8b0d6657d1b51d0711d4eace1e5fc58d42a8acddb492368386597f153351b77bec3c45991b1625baad4e5d90d2a2ed54eb6d7878cb59df623af53c46588ad9e86a98fb54d1dd6235533b4f10cb2dcad7e9e2bb0bb47519b3d2c2963aeb1054754f1b7f90f414759634561ea2a975f1636261e8aadc8d9e351a488ea231b3c452c54fd77b44a89aeafa8679966163afc150d1fe75a3b43445a25449f445da3bc8e9e683a8ea30ef41de25faccbb30e47559a1a32545492ed1d465fe51dd6c31d646551a9a9277b44868d72a3533bcf2ed8d8ff3c4eb1194463675bbc78a1eb19d68ea035320e8d852d3e0246e3a43dd749a5837c1cf320ea3afc51ca1b0d4e50cef68bac799fe3bdd654d49a58ff435a2f1a290753d472a349344ef236a3a32779e288d15f6bd19a14b0146480d25115e84768a8dac28cbbc60d25da404136cd8dbbd497d911514f53f5a2f7 (by decide +kernel))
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

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 154
   (br 147
    (br 145
     (br 101
      (chk 8 3 2 2 6 18 0x10d1823c44294b0b688d12c4d5295de1863fb052aa32e41a2f1518fe848619a30b3ce0ab312a7694a2550d34542bb0824494a8d878a8cbb68889294d1759ae799372851b35e12778b32ed32434bb46ca335dda9f2163a8859e6c1264d5122a15d895354ed424859e6a15c85cc351d405de23495344ef212fd52a5c4aa36404f141446ac4c1758eb899e63acf34ba9c7794211a50ac4c31de9f6b9573f60227cd53acc34b9139cc5c8d88d28459dfe6ba2667518b3264fe3545ca34a1202f34f8414d5a8b0d2e434f335e5aa905a5d843c2ceb1fe319d76768828e168d3b4d54f846ee696bf5528b891122a1404fd2027ea7c7eac5debf (by decide +kernel))
      (chk 9 4 2 2 5 18 0x13e5ebcc5e5053dcf3217095192ed13b484b0c4b4f7759173dcf34749b9eeb13354646ceb45c3ace6bd2927bac475ae53e27e1613f011732f46c8d94676bdd1761b5c59d2f7591715a608c7509e31b236809fb4b1a22b636b122e68d6d463448b9e24c962a353ced20cf34fbbca79de31c8d9daf61faef56c50c35378d9376191d485314dcaba364749f7892f0d27a59d5330e6f05151306f30175a9c8d90d75a9ead8b91731d27c8729e4ca2e9cc04f777b4c2371d40539859ae799010ce3fa030b3cc7a8a73d5e709509373452f3d46728d01236344a74fbce0a40478a3a2b501476130b699593f44fa02a59fa58a8e2e28d0145c949eaa123ad37bacc5493e2f99a45d2f25e118bda4ae69fc2d57619371fe86af45487f5152f5e99ac32e2a29829fa9cabccdd62b677d3475cbc75d5c9788e9630c61a123bdfea3186758eb5686aa8c738ea9c3bcf7399869f8d90b52c9727d173dc4093e3ad37b096f97a363f187576982f1df73236699df2f28d575991d1a2999578ebacd52c4759de43b4c699737591b77a7c30a2a8ea0cb39dafc31d466a9661ae79b451714f345470b202b8d6ec21094c561aa9ee15a59c2e02a37e868a168b9868131c8bb55933ce7234cd70d34b9670b3ae5f1325a858eb4cd063f9468d87ac25293451b2130559ab621276b5cf31da1d72f3cd454a6bf051ea829da35e5e79a847ea1276a0e2653d13698eb1a2832cd0b4bc599a2769d77325f4f23a8dd6d7ebb (by decide +kernel))
     )
     (br 130
      sub_0
      sub_1
     )
    )
    (br 149
     (br 141
      sub_2
      sub_3
     )
     (br 153
      sub_4
      sub_5
     )
    )
   )
   (br 149
    (br 147
     (br 89
      (chk 9 5 3 3 5 19 0x10153c30d7949461ab31d8091583bcc92861c96a28a8a8b0e0f11080c94d179cec4b5aa8494a29483b56764569a565374b496c24f522a9bb2b0721a96a1241a6ef78ea84494f53c5153546aa85e6494f38ec64474aca3b0d23a4765a8ca8478a3a8ca9a837bc5c9f865c94c3a5a6e1a261d7c618f2254f5508a53d4b64fd06574f53785b20d3a7f1ea488d52858668b1c808a61ec9f20d86af798ca90abcb1c35542af3460e2749686ac952da38b9584cb9ea6ef384a2f05202494d1574fe327594f88326e7f13a345ee3558b57decbce4de245d092b33f2d6a7a7ea9b26af829454fd770b11d848671eab716f0541e162ceb741dee20abb202889778e9014164a3d51d416130b05291d8486e16f74788f5ac5789d4364a2061220e2f0b46d3ed31ae489a21a737406228298619a5ec754d515ee4944e91d495154890945d9a7f15ad31a682aecc385afcc590545c889ed62416a634505839aa45c9ec14ab9ea9f698f54142e577510fe9d16ed31063db06af0ce3d9375b95a6f24a7a939828375ca7e170f (by decide +kernel))
      sub_6
     )
     (br 89
      sub_7
      sub_8
     )
    )
    (br 137
     (br 75
      sub_9
      sub_10
     )
     (br 147
      sub_11
      sub_12
     )
    )
   )
  )

end OMA.W315R1H1R1H1R1H2R1H1R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.W315R1H1R1H1R1H2R1H1R1H1.closed_to_H1
    OMA.W315R1H1R1H1R1H2R1H1R1H1.init_r_bits
    OMA.W315R1H1R1H1R1H2R1H1R1H1.init_b_bits
    OMA.W315R1H1R1H1R1H2R1H1R1H1.main_closed
