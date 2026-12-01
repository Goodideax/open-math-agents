import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1

-- Step ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H3.R1.H1:
-- hypothesis H1 of reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H3.R1.
-- Credit: @Goodideax.
-- Reused code: this hypothesis states the exact same centralizer-6-and-10 exclusion as
-- sibling step ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2, proved by
-- @Narden91 in proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean.
/-!
# Elimination of centralisers of orders `6` and `10` (`R2.H2`)

We prove `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H2`:
in a minimal solvable `{2, 3, 5}`-ah-group of order divisible by `3600`, no element has
centraliser of order `6` or `10`.

- For `|C_G(x)| = 10`, we pass to the last derived layer containing `y = x ^ 2` (order `5`)
  and use a trace identity over `ZMod 5` on the elementary abelian `5`-subgroup `V` with
  `1`-dimensional fixed space `C_V(t) = ⟨y⟩` (`t = x ^ 5`), obtaining `2 = 3` in `ZMod 5`.
- For `|C_G(x)| = 6`, we establish `5 ∤ |C_G(y)|` and `5 ∤ |C_G(t)|`, pass to `G ⧸ O_2(G)`,
  preserve `5 ∤ |C_{Ḡ}(t̄)|` via Sylow/Frattini, and analyse `F(Ḡ) = O_3(Ḡ) × O_5(Ḡ)`:
  either `C_{O_3(Ḡ)}(t̄) = 1` (forcing a rational quotient `S_3 × C_2` or `Q_8 ⋊ S_3` acting
  on `O_5(Ḡ) ≠ 1` via the `A_4` fixed-point lemma) or `ȳ ∈ O_3(Ḡ)` (forcing `O_5(Ḡ) = 1`
  and a rational quotient `Ḡ ⧸ O_3(Ḡ)` of order divisible by `25` with an involution of
  centraliser order `4`, contradicting `16 ∣ |H|` for elements of order `10`).
-/

namespace OMA.ConjugacyClassSizesR2H2

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

section Rationality

/-- A finite group `Q` is rational if every element is conjugate to all powers coprime to its
order. -/
private abbrev IsRational (Q : Type*) [Group Q] : Prop :=
  ∀ (x : Q) (k : ℕ), k.Coprime (orderOf x) → IsConj x (x ^ k)

private theorem isRational_of_ah {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) : IsRational G :=
  fun x _ hk => isConj_pow_of_coprime h x hk

private theorem isConj_inv_of_rational {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (x : Q) : IsConj x x⁻¹ := by
  by_cases hx : x = 1
  · subst hx; simp
  have hpos : 0 < orderOf x := orderOf_pos x
  have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have hcop : (orderOf x - 1).Coprime (orderOf x) := by
    rw [Nat.coprime_comm]
    have heq : orderOf x = (orderOf x - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hpow : x ^ (orderOf x - 1) = x⁻¹ := by
    apply mul_right_cancel (b := x)
    rw [← pow_succ, show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one,
      inv_mul_cancel]
  exact hpow ▸ hr x (orderOf x - 1) hcop

private theorem isRational_quotient {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (K : Subgroup Q) [K.Normal] : IsRational (Q ⧸ K) := by
  classical
  intro q k hk
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
  let f := QuotientGroup.mk' K
  let d := orderOf (f x)
  let n := orderOf x
  have hd_pos : 0 < d := orderOf_pos (f x)
  have hn_pos : 0 < n := orderOf_pos x
  have hdn : d ∣ n := orderOf_map_dvd f x
  let S := n.primeFactors.filter (fun p => ¬ p ∣ d)
  let m := ∏ p ∈ S, p
  have hcop_dm : d.Coprime m := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).1
    have hnd := (Finset.mem_filter.mp hp).2
    exact (Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hnd |>.symm
  let r := Nat.chineseRemainder hcop_dm k 1
  have hr_mod_d : r.1 ≡ k [MOD d] := r.2.1
  have hr_mod_m : r.1 ≡ 1 [MOD m] := r.2.2
  have hcop_rn : r.1.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpr : p ∣ r.1 := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _)
    by_cases hpd' : p ∣ d
    · have hpk : p ∣ k := (Nat.ModEq.dvd_iff (hr_mod_d.of_dvd hpd') dvd_rfl).mp hpr
      have hgd : p ∣ k.gcd d := Nat.dvd_gcd hpk hpd'
      rw [hk] at hgd
      exact hp.not_dvd_one hgd
    · have hpS : p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩, hpd'⟩
      have hpm : p ∣ m := Finset.dvd_prod_of_mem id hpS
      have hp1 : p ∣ 1 := (Nat.ModEq.dvd_iff (hr_mod_m.of_dvd hpm) dvd_rfl).mp hpr
      exact hp.not_dvd_one hp1
  have hconj := f.map_isConj (hr x r.1 hcop_rn)
  rw [map_pow] at hconj
  have hpow : (f x) ^ r.1 = (f x) ^ k := pow_eq_pow_iff_modEq.mpr hr_mod_d
  exact hpow ▸ hconj

private theorem isConj_of_zpowers_eq_of_rational {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) {x y : Q} (hxy : Subgroup.zpowers x = Subgroup.zpowers y) :
    IsConj x y := by
  have hyx : y ∈ Subgroup.zpowers x := hxy ▸ Subgroup.mem_zpowers y
  have hxy' : x ∈ Subgroup.zpowers y := hxy.symm ▸ Subgroup.mem_zpowers x
  obtain ⟨i, hi⟩ := hyx
  have hpos : 0 < orderOf x := orderOf_pos x
  let k : ℕ := (i % (orderOf x : ℤ)).toNat
  have hk_eq : x ^ k = y := by
    rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]
    exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf x))
  obtain ⟨j, hj⟩ := hxy'
  have hposy : 0 < orderOf y := orderOf_pos y
  let l : ℕ := (j % (orderOf y : ℤ)).toNat
  have hl_eq : y ^ l = x := by
    rw [← hj, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))]
    exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq j (orderOf y))
  have hkl : x ^ (k * l) = x ^ 1 := by
    rw [pow_mul, hk_eq, hl_eq, pow_one]
  have hmod : k * l ≡ 1 [MOD orderOf x] := pow_eq_pow_iff_modEq.mp hkl
  have hcop : k.Coprime (orderOf x) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd k (orderOf x) ∣ k * l :=
      (Nat.gcd_dvd_left k (orderOf x)).trans (dvd_mul_right k l)
    exact (Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.gcd_dvd_right k (orderOf x))) dvd_rfl).mp h1
  exact hk_eq ▸ hr x k hcop

private theorem normalizer_zpowers_surjective_of_rational {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (x : Q) :
    Function.Surjective (Subgroup.zpowers x).normalizerMonoidHom := by
  let A := Subgroup.zpowers x
  let a : A := ⟨x, Subgroup.mem_zpowers x⟩
  have gen (y : A) : ∃ i : ℤ, a ^ i = y := by
    obtain ⟨i, hi⟩ := y.2
    exact ⟨i, Subtype.ext hi⟩
  intro e
  let z : Q := e a
  have hgen : Subgroup.zpowers z = A := by
    refine le_antisymm (Subgroup.zpowers_le.mpr (e a).2) ?_
    intro y hy
    obtain ⟨i, hi⟩ := gen (e.symm ⟨y, hy⟩)
    exact ⟨i, congrArg Subtype.val (show (e a) ^ i = ⟨y, hy⟩ by
      rw [← map_zpow, hi, e.apply_symm_apply])⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_zpowers_eq_of_rational hr hgen.symm)
  have hgN : g ∈ Subgroup.normalizer (A : Set Q) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = A
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (g * x * g⁻¹) = A
    rwa [hg]
  refine ⟨⟨g, hgN⟩, ?_⟩
  apply MulEquiv.ext
  intro y
  obtain ⟨i, rfl⟩ := gen y
  simp only [map_zpow]
  exact congrArg (fun b : A => b ^ i) (Subtype.ext hg)

private theorem orderOf_mul_totient_dvd_card_of_rational {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (x : Q) :
    orderOf x * (orderOf x).totient ∣ Nat.card Q := by
  let A := Subgroup.zpowers x
  let N := Subgroup.normalizer (A : Set Q)
  let f := A.normalizerMonoidHom
  have hker : A.subgroupOf N ≤ f.ker := by
    change A.subgroupOf N ≤ A.normalizerMonoidHom.ker
    rw [Subgroup.normalizerMonoidHom_ker]
    intro y hy
    exact A.le_centralizer hy
  have hi : f.ker.index = (orderOf x).totient := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (normalizer_zpowers_surjective_of_rational hr x),
      Subgroup.card_top, IsCyclic.card_mulAut, Nat.card_zpowers]
  have htot : (orderOf x).totient ∣ A.index := by
    rw [← hi]
    exact (Subgroup.index_dvd_of_le hker).trans (Subgroup.relIndex_dvd_index_of_le A.le_normalizer)
  rw [← A.card_mul_index, Nat.card_zpowers]
  exact Nat.mul_dvd_mul_left _ htot

private theorem card_sylow_two_le_eight_of_cyclic_index_two_of_rational {Q : Type*} [Group Q]
    [Finite Q] (hr : IsRational Q) (P : Sylow 2 Q) (A : Subgroup P) [IsCyclic A]
    (hi : A.index = 2) : Nat.card P ≤ 8 := by
  have hpc := A.card_mul_index
  rw [hi] at hpc
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  obtain ⟨n, hn⟩ := (P.isPGroup'.to_subgroup A).exists_card_eq
  obtain _ | n := n
  · rw [← hpc, hn]; decide
  have hd := orderOf_mul_totient_dvd_card_of_rational hr ((x : P) : Q)
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hx, hn, Nat.totient_prime_pow_succ Nat.prime_two,
    show 2 - 1 = 1 by rfl, Nat.mul_one, ← pow_add] at hd
  have h := Nat.le_of_dvd (Nat.card_pos (α := P)) (P.pow_dvd_card_of_pow_dvd_card hd)
  rw [← hpc, hn, ← pow_succ] at h
  have hle : n + 1 + n ≤ n + 1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have : n ≤ 1 := by omega
  interval_cases n <;> rw [← hpc, hn] <;> decide

private theorem center_card_two_of_small_centralizer_aux {P : Type*} [Group P] [Fintype P]
    (hp : IsPGroup 2 P) {x : P} (hP : 4 < Nat.card P)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) :
    Nat.card (Subgroup.center P) = 2 := by
  let C := Subgroup.centralizer ({x} : Set P)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have htwo := (Subgroup.center P).one_lt_card_iff_ne_bot.mpr hp.bot_lt_center.ne'
  have hle : Subgroup.center P ≤ C := Subgroup.center_le_centralizer _
  have hlt : Nat.card (Subgroup.center P) < 4 := by
    by_contra! hZ
    have heq := Subgroup.eq_of_le_of_card_ge hle (hc.trans hZ)
    have hx : x ∈ Subgroup.center P := heq ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have htop : C = ⊤ := Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx)
    change Nat.card C ≤ 4 at hc
    rw [htop, Subgroup.card_top] at hc
    omega
  rcases (hp.to_subgroup (Subgroup.center P)).card_eq_or_dvd with h | h <;> omega

private theorem lift_order_through_center_two_aux {P : Type*} [Group P] [Fintype P]
    (hZ : Nat.card (Subgroup.center P) = 2) (a : P) {d : ℕ} (hd : 0 < d)
    (hq : orderOf (QuotientGroup.mk' (Subgroup.center P) a) = 4 * d)
    (hN : (Subgroup.zpowers (QuotientGroup.mk' (Subgroup.center P) a)).Normal) :
    orderOf a = 8 * d := by
  let Z := Subgroup.center P
  let f := QuotientGroup.mk' Z
  have hs (z : P) (hz : z ∈ Z) : z ^ 2 = 1 := by
    have he := pow_card_eq_one' (x := (⟨z, hz⟩ : Z))
    change Nat.card Z = 2 at hZ
    rw [hZ] at he
    exact congrArg Subtype.val he
  let w := a ^ (2 * d)
  have hw : f w ≠ 1 := by
    intro hw
    change f (a ^ (2 * d)) = 1 at hw
    rw [map_pow] at hw
    have hdiv := orderOf_dvd_of_pow_eq_one hw
    rw [show orderOf (f a) = 4 * d from hq] at hdiv
    have := Nat.le_of_dvd (by omega : 0 < 2 * d) hdiv
    omega
  have hn : a ^ (4 * d) ≠ 1 := by
    intro ha
    have hw1 : w ≠ 1 := fun h => hw (h ▸ f.map_one)
    have hww : w ^ 2 = 1 := by
      change (a ^ (2 * d)) ^ 2 = 1
      rw [← pow_mul, show 2 * d * 2 = 4 * d by omega, ha]
    have hw2 : orderOf w = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (orderOf_dvd_of_pow_eq_one hww)).resolve_left (fun h => hw1 (orderOf_eq_one_iff.mp h))
    have hZmem : w ∈ Z := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      have hmem := hN.conj_mem (f a) (Subgroup.mem_zpowers _) (f g)
      obtain ⟨j, hj⟩ := hmem
      change f a ^ j = f g * f a * (f g)⁻¹ at hj
      let z := (a ^ j)⁻¹ * (g * a * g⁻¹)
      have hz : z ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
        change f ((a ^ j)⁻¹ * (g * a * g⁻¹)) = 1
        simp only [map_mul, map_inv, map_zpow, hj, inv_mul_cancel])
      have hact : g * a * g⁻¹ = a ^ j * z := by dsimp [z]; group
      have hcomm : Commute (a ^ j) z := Subgroup.mem_center_iff.mp hz _
      have he : g * w * g⁻¹ = w ^ j := by
        change g * a ^ (2 * d) * g⁻¹ = (a ^ (2 * d)) ^ j
        rw [← conj_pow, hact, hcomm.mul_pow, pow_mul z, hs z hz, one_pow, mul_one]
        rw [← zpow_natCast (a ^ j), ← zpow_mul, ← zpow_natCast a, ← zpow_mul, mul_comm]
      have he' : g * w * g⁻¹ ≠ 1 := by
        intro hh
        apply hw1
        calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
          _ = 1 := by rw [hh]; group
      have hh := eq_one_or_eq_of_mem_of_card_eq_two
        (Nat.card_zpowers (a := w) |>.trans hw2) (Subgroup.mem_zpowers w) hw1
        (show g * w * g⁻¹ ∈ Subgroup.zpowers w from ⟨j, he.symm⟩)
      exact mul_inv_eq_iff_eq_mul.mp (hh.resolve_left he')
    exact hw ((QuotientGroup.eq_one_iff _).mpr hZmem)
  have ham : a ^ (4 * d) ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
    change f (a ^ (4 * d)) = 1
    rw [map_pow, ← hq]
    exact pow_orderOf_eq_one _)
  have hal : orderOf a ∣ (4 * d) * 2 := orderOf_dvd_of_pow_eq_one (by
    rw [pow_mul]; exact hs _ ham)
  have hqa := orderOf_map_dvd f a
  rw [show orderOf (f a) = 4 * d from hq] at hqa
  obtain ⟨r, hr⟩ := hqa
  rw [hr] at hal
  have hr2 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4 * d) hal
  rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with h | h
  · rw [h, mul_one] at hr
    exact False.elim (hn (hr ▸ pow_orderOf_eq_one a))
  · rw [hr, h]; omega

private theorem exists_order_four_of_card_eight_aux {P : Type*} [Group P] [Fintype P]
    (hP : Nat.card P = 8) {x : P} (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) :
    ∃ a : P, orderOf a = 4 := by
  have hex : ∃ y : P, y ^ 2 ≠ 1 := by
    by_contra! hinv
    have hr (y : P) : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hinv y)
    have htop : Subgroup.centralizer ({x} : Set P) = ⊤ := top_unique fun y _ =>
      Subgroup.mem_centralizer_singleton_iff.mpr (by
        have he := hr (x * y)
        rwa [mul_inv_rev, hr y, hr x] at he)
    rw [htop, Subgroup.card_top, hP] at hc
    omega
  obtain ⟨y, hy⟩ := hex
  have hd := orderOf_dvd_natCard y
  rw [hP] at hd
  obtain ⟨i, hil, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
  interval_cases i
  · have := pow_orderOf_eq_one y
    simp only [hi, pow_zero, pow_one] at this
    exact False.elim (hy (by simp [this]))
  · exact False.elim (hy (by simpa only [hi, pow_one] using pow_orderOf_eq_one y))
  · exact ⟨y, hi⟩
  · exact ⟨y ^ 2, by rw [orderOf_pow, hi]; decide⟩

private theorem exists_half_order_of_small_centralizer_aux (n : ℕ) :
    ∀ {P : Type*} [Group P] [Fintype P], IsPGroup 2 P → Nat.card P = 2 ^ (n + 3) →
      ∀ x : P, Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4 →
        ∃ a : P, orderOf a = 2 ^ (n + 2) := by
  induction n with
  | zero =>
    intro P _ _ _ hP x hc
    exact exists_order_four_of_card_eight_aux hP hc
  | succ n ih =>
    intro P _ _ hp hP x hc
    classical
    let Z := Subgroup.center P
    let f := QuotientGroup.mk' Z
    have hPgt : 4 < Nat.card P := by
      rw [hP]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 < n + 1 + 3)
    have hZ : Nat.card Z = 2 := center_card_two_of_small_centralizer_aux hp hPgt hc
    let : Fintype (P ⧸ Z) := Fintype.ofFinite _
    have hqcard : Nat.card (P ⧸ Z) = 2 ^ (n + 3) := by
      have he := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hP, hZ, show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ] at he
      omega
    obtain ⟨q, hq⟩ := ih (hp.to_quotient Z) hqcard (f x) ((card_centralizer_quotient_le Z x).trans hc)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z q
    have hA : (Subgroup.zpowers (f a)).index = 2 := by
      have he := (Subgroup.zpowers (f a)).card_mul_index
      rw [Nat.card_zpowers, hq, hqcard, show n + 3 = (n + 2) + 1 by omega, pow_succ] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity) he
    have h4d : orderOf (f a) = 4 * 2 ^ n := by rw [hq, pow_add]; ring
    refine ⟨a, ?_⟩
    have ha := lift_order_through_center_two_aux hZ a (by positivity : 0 < 2 ^ n) h4d
      (Subgroup.normal_of_index_eq_two hA)
    rw [ha, show n + 1 + 2 = n + 3 by omega, pow_add]; ring

private theorem card_sylow_two_le_eight_of_small_centralizer_of_rational {Q : Type*} [Group Q]
    [Fintype Q] (hr : IsRational Q) (P : Sylow 2 Q) (x : P)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ 4) : Nat.card P ≤ 8 := by
  classical
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  rcases n with _ | _ | _ | n
  · rw [hn]; decide
  · rw [hn]; decide
  · rw [hn]; decide
  obtain ⟨a, ha⟩ := exists_half_order_of_small_centralizer_aux n P.isPGroup' hn x hc
  have hA : (Subgroup.zpowers a).index = 2 := by
    have he := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, hn, show n + 3 = (n + 2) + 1 by omega, pow_succ] at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  exact card_sylow_two_le_eight_of_cyclic_index_two_of_rational hr P _ hA

private theorem exists_quotient_order_multiple_prime_sub_one_of_rational {Q : Type*} [Group Q]
    [Fintype Q] (hr : IsRational Q) (N : Subgroup Q) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
    {z : Q} (hz : orderOf z = p) (hcent : N ≤ Subgroup.centralizer ({z} : Set Q)) :
    ∃ q : Q ⧸ N, p - 1 ∣ orderOf q := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hu
  let r := (u : ZMod p).val
  have hcop : r.Coprime (orderOf z) := hz ▸ ZMod.val_coe_unit_coprime u
  obtain ⟨g, hg⟩ := isConj_iff.mp (hr z r hcop)
  have iter (i : ℕ) : g ^ i * z * (g ^ i)⁻¹ = z ^ (r ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = g ^ i * (g * z * g⁻¹) * (g ^ i)⁻¹ := by rw [pow_succ]; group
        _ = (g ^ i * z * (g ^ i)⁻¹) ^ r := by rw [hg, conj_pow]
        _ = _ := by rw [ih, ← pow_mul, pow_succ]
  let q := QuotientGroup.mk' N g
  refine ⟨q, ?_⟩
  have hgN : g ^ orderOf q ∈ N := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' N (g ^ orderOf q) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one q)
  have hcomm := Subgroup.mem_centralizer_singleton_iff.mp (hcent hgN)
  have he : z ^ (r ^ orderOf q) = z ^ (1 : ℕ) := by
    rw [← iter, hcomm, mul_inv_cancel_right, pow_one]
  have hmod := pow_eq_pow_iff_modEq.mp he
  rw [hz] at hmod
  rw [← hu]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Nat.cast_pow, r, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_pow_eq_pow_val,
    Units.val_one] using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod)

private theorem exists_quotient_order_multiple_of_normal_pGroup_of_rational {Q : Type*} [Group Q]
    [Fintype Q] (hr : IsRational Q) (N : Subgroup Q) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
    (hN : IsPGroup p N) (hne : N ≠ ⊥) : ∃ q : Q ⧸ N, p - 1 ∣ orderOf q := by
  have := N.nontrivial_iff_ne_bot.mpr hne
  have := hN.center_nontrivial
  have hpZ := hN.to_subgroup (Subgroup.center N)
  obtain ⟨a, ha, hcard⟩ := hpZ.nontrivial_iff_card.mp inferInstance
  have hd : p ∣ Nat.card (Subgroup.center N) := by
    rw [hcard]
    exact dvd_pow_self p ha.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  apply exists_quotient_order_multiple_prime_sub_one_of_rational hr N (z := ((z : N) : Q))
  · simpa only [Subgroup.orderOf_coe] using hz
  · intro b hb
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property (⟨b, hb⟩ : N))

private theorem sixteen_dvd_card_of_orderOf_eq_ten_of_rational {Q : Type*} [Group Q] [Fintype Q]
    (hr : IsRational Q) {x : Q} (hx : orderOf x = 10) : 16 ∣ Nat.card Q := by
  classical
  let A := Subgroup.zpowers x
  let N := Subgroup.normalizer (A : Set Q)
  let a : A := ⟨x, Subgroup.mem_zpowers x⟩
  obtain ⟨b, hb⟩ := isConj_iff.mp (hr x 3 (by rw [hx]; decide))
  have hgen : Subgroup.zpowers (x ^ 3) = A := by
    apply le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x 3))
    apply Subgroup.zpowers_le.mpr
    have h7 : (x ^ 3) ^ 7 = x := by
      rw [← pow_mul, show 3 * 7 = 10 * 2 + 1 by rfl, pow_add, pow_mul,
        show x ^ 10 = 1 from hx ▸ pow_orderOf_eq_one x, one_pow, one_mul, pow_one]
    exact ⟨7, by simpa using h7⟩
  have hbN : b ∈ N := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.zpowers x).map (MulAut.conj b).toMonoidHom = A
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (b * x * b⁻¹) = A
    rwa [hb]
  let D := Subgroup.centralizer ({b} : Set Q) ⊓ N
  let f := A.normalizerMonoidHom.comp (Subgroup.inclusion (show D ≤ N from inf_le_right))
  let u : D := ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr rfl, hbN⟩
  have hua : f u a = a ^ 3 := Subtype.ext hb
  have hf2 : (f u) ^ 2 ≠ 1 := by
    intro he
    have hu : f u (f u a) = a := by
      change ((f u) ^ 2) a = a
      rw [he]; rfl
    rw [hua, map_pow, hua, ← pow_mul] at hu
    have hx9 : x ^ 9 = x := congrArg Subtype.val hu
    have hx8 : x ^ 8 = 1 :=
      mul_right_cancel (b := x) (by simpa only [← pow_succ, one_mul] using hx9)
    have hd := orderOf_dvd_of_pow_eq_one hx8
    rw [hx] at hd; omega
  have haf : Nat.card (MulAut A) = 4 := by rw [IsCyclic.card_mulAut, Nat.card_zpowers, hx]; decide
  have hfu : orderOf (f u) = 4 := by
    have hd := orderOf_dvd_natCard (f u)
    rw [haf] at hd
    have hn : ¬ orderOf (f u) ∣ 2 := fun hh => hf2 (orderOf_dvd_iff_pow_eq_one.mp hh)
    have hp := orderOf_pos (f u)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases n : orderOf (f u) <;> omega
  have hr4 : 4 ∣ Nat.card f.range := by
    let v : f.range := ⟨f u, u, rfl⟩
    rw [← hfu, ← show orderOf v = orderOf (f u) from Subgroup.orderOf_mk _ _]
    exact orderOf_dvd_natCard v
  let t := x ^ 5
  have ht2 : orderOf t = 2 := by
    rw [orderOf_pow_of_dvd (by decide : (5 : ℕ) ≠ 0) (hx ▸ (by decide : 5 ∣ 10)), hx]
  have hbt : b * t * b⁻¹ = t := by
    have he := congrArg (fun v : Q => v ^ 5) hb
    simp only [conj_pow, ← pow_mul] at he
    have h15 : x ^ (3 * 5) = x ^ 10 * x ^ 5 := pow_add x 10 5
    have hx10 : x ^ 10 = 1 := hx ▸ pow_orderOf_eq_one x
    simpa only [h15, hx10, one_mul] using he
  have htA : t ∈ A := Subgroup.npow_mem_zpowers x 5
  let v : D := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hbt).symm,
    A.le_normalizer htA⟩
  have hv : v ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    ext z
    change t * z.1 * t⁻¹ = z.1
    exact mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (mul_comm' (⟨t, htA⟩ : A) z))
  have hk2 : 2 ∣ Nat.card f.ker := by
    have he := orderOf_dvd_natCard (⟨v, hv⟩ : f.ker)
    rw [Subgroup.orderOf_mk, show orderOf v = orderOf t from Subgroup.orderOf_mk _ _, ht2] at he
    exact he
  have h8 := Nat.mul_dvd_mul hk2 hr4
  rw [← Subgroup.index_ker, f.ker.card_mul_index] at h8
  have hC8 := h8.trans
    (Subgroup.card_dvd_of_le (show D ≤ Subgroup.centralizer ({b} : Set Q) from inf_le_left))
  have hb2 : b ^ 2 ≠ 1 := by
    intro he
    apply hf2
    rw [← map_pow]
    have hu2 : u ^ 2 = 1 := Subtype.ext he
    rw [hu2, map_one]
  have hc2 := two_dvd_conjClassCard_of_isConj_inv (isConj_inv_of_rational hr b) hb2
  rw [← conjClassCard_mk_mul_card_centralizer b]
  exact Nat.mul_dvd_mul hc2 hC8

private theorem eight_dvd_quotient_card_of_five_image_of_rational {Q : Type*} [Group Q] [Fintype Q]
    (hr : IsRational Q) (K : Subgroup Q) [K.Normal] {x : Q} (hx : orderOf x = 5)
    (hu : orderOf (QuotientGroup.mk' K x) = 5) : 8 ∣ Nat.card (Q ⧸ K) := by
  classical
  let f := QuotientGroup.mk' K
  let q := f x
  obtain ⟨b, hb⟩ := isConj_iff.mp (hr x 2 (by rw [hx]; decide))
  let c := f b
  have hact : c * q * c⁻¹ = q ^ 2 := by
    simpa only [map_mul, map_inv, map_pow] using congrArg f hb
  have iter (i : ℕ) : c ^ i * q * (c ^ i)⁻¹ = q ^ (2 ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = c ^ i * (c * q * c⁻¹) * (c ^ i)⁻¹ := by rw [pow_succ]; group
        _ = (c ^ i * q * (c ^ i)⁻¹) ^ 2 := by rw [hact, conj_pow]
        _ = _ := by rw [ih, ← pow_mul, pow_succ]
  have he : q ^ (2 ^ orderOf c) = q ^ (1 : ℕ) := by
    rw [← iter, pow_orderOf_eq_one]; simp
  have hm := pow_eq_pow_iff_modEq.mp he
  rw [show orderOf q = 5 from hu] at hm
  let v := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  have ho : orderOf v = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hv : v ^ orderOf c = 1 := by
    apply Units.ext
    change (2 : ZMod 5) ^ orderOf c = 1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm)
  have hc4 := orderOf_dvd_of_pow_eq_one hv
  rw [ho] at hc4
  have hrc : IsConj c c⁻¹ := by
    simpa only [map_inv] using f.map_isConj (isConj_inv_of_rational hr b)
  have hrl := two_dvd_conjClassCard_of_isConj_inv hrc (fun he => by
    have hbad := hc4.trans (orderOf_dvd_of_pow_eq_one he)
    omega)
  have hC := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
    (show c ∈ Subgroup.centralizer ({c} : Set (Q ⧸ K)) from
      Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rw [Nat.card_zpowers] at hC
  exact conjClassCard_mk_mul_card_centralizer c ▸ Nat.mul_dvd_mul hrl (hc4.trans hC)

private theorem involution_inverts_five_aux {Q : Type*} [Group Q]
    (hn : ∀ q : Q, orderOf q ≠ 10) (A : Subgroup Q) [A.Normal] [IsMulCommutative A]
    (s : Q) (hs : orderOf s = 2) (v : A) (hv : v ^ 5 = 1) :
    MulAut.conjNormal s v = v⁻¹ := by
  let a : MulAut A := MulAut.conjNormal s
  let w := v * a v
  have h5 : w ^ 5 = 1 := by
    change (v * a v) ^ 5 = 1
    rw [(show Commute v (a v) from mul_comm' _ _).mul_pow, ← map_pow, hv, map_one, mul_one]
  have hwc : a w = w := by
    have ha2 : a (a v) = v := by
      change ((MulAut.conjNormal (H := A) s * MulAut.conjNormal s : MulAut A)) v = v
      rw [← map_mul, ← pow_two, ← hs, pow_orderOf_eq_one, map_one]; rfl
    change a (v * a v) = v * a v
    rw [map_mul, ha2, mul_comm']
  by_contra hne
  have hw1 : w ≠ 1 := fun h => hne (mul_eq_one_iff_inv_eq.mp h).symm
  have ho : orderOf w = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    (orderOf_dvd_of_pow_eq_one h5)).resolve_left fun h => hw1 (orderOf_eq_one_iff.mp h)
  have hwo : orderOf (w : Q) = 5 := (Subgroup.orderOf_coe w).trans ho
  have hc : Commute s (w : Q) := mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hwc)
  apply hn (s * w)
  rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hc (by rw [hs, hwo]; decide), hs, hwo]

private theorem no_five_of_small_involution_centralizer_of_rational {Q : Type*} [Group Q]
    [Fintype Q] [Group.IsSolvable Q] (hr : IsRational Q) {t : Q} (ht : orderOf t = 2)
    (hct : Nat.card (Subgroup.centralizer ({t} : Set Q)) ≤ 4) : ¬ 5 ∣ Nat.card Q := by
  classical
  intro h5
  have hpt : IsPGroup 2 (Subgroup.zpowers t) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])
  obtain ⟨P, hP⟩ := hpt.exists_le_sylow
  let tP : P := ⟨t, hP (Subgroup.mem_zpowers t)⟩
  have hctP : Nat.card (Subgroup.centralizer ({tP} : Set P)) ≤ 4 := by
    let emb : Subgroup.centralizer ({tP} : Set P) → Subgroup.centralizer ({t} : Set Q) :=
      fun u => ⟨u.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))⟩
    have hinj : Function.Injective emb := fun a b he => by
      have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext hval)
    exact (Nat.card_le_card_of_injective emb hinj).trans hct
  have hPle : Nat.card (P : Subgroup Q) ≤ 8 :=
    card_sylow_two_le_eight_of_small_centralizer_of_rational hr P tP hctP
  have hn16 : ¬ 16 ∣ Nat.card Q := fun h16 => by
    have hd : 16 ∣ Nat.card (P : Subgroup Q) := P.pow_dvd_card_of_pow_dvd_card (n := 4) h16
    have hl : 16 ≤ Nat.card (P : Subgroup Q) := Nat.le_of_dvd Nat.card_pos hd
    omega
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 h5
  have hx1 : x ≠ 1 := fun he => (by decide : (1 : ℕ) ≠ 5) (by simpa only [he, orderOf_one] using hx)
  obtain ⟨i, hi, hni⟩ : ∃ i, x ∈ derivedSeries Q i ∧ x ∉ derivedSeries Q (i + 1) := by
    by_contra! hall
    apply not_isSolvable_of_mem_derivedSeries hx1 _ inferInstance
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact hall j ih
  let D := derivedSeries Q i
  let K := derivedSeries Q (i + 1)
  let f := QuotientGroup.mk' K
  let u := f x
  let A := D.map f
  have : A.Normal := (derivedSeries_normal Q i).map f (QuotientGroup.mk'_surjective K)
  have : IsMulCommutative A := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    change ⁅D.map f, D.map f⁆ = ⊥
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff]
    exact le_of_eq (by rw [QuotientGroup.ker_mk']; rfl)
  have hu : orderOf u = 5 := by
    have hd := orderOf_map_dvd f x
    rw [hx] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left fun he =>
      hni ((QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp he))
  have h8 := eight_dvd_quotient_card_of_five_image_of_rational hr K hx hu
  have h8Q : 8 ∣ Nat.card Q := h8.trans K.card_quotient_dvd_card
  have hP8 : Nat.card (P : Subgroup Q) = 8 := by
    have hd : 8 ∣ Nat.card (P : Subgroup Q) := P.pow_dvd_card_of_pow_dvd_card (n := 3) h8Q
    have hl : 8 ≤ Nat.card (P : Subgroup Q) := Nat.le_of_dvd Nat.card_pos hd
    omega
  have hk : ¬ 2 ∣ Nat.card K := fun hd => hn16
    (Subgroup.card_eq_card_quotient_mul_card_subgroup K ▸ Nat.mul_dvd_mul h8 hd)
  -- Since |P| = 8 and |C_P(tP)| ≤ 4, tP ∉ Z(P); pick a central involution sP ∈ Z(P).
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (hP8 ▸ (by decide : 1 < 8))
  have hZP := P.isPGroup'.center_nontrivial
  have h2Z : 2 ∣ Nat.card (Subgroup.center P) :=
    (P.isPGroup'.to_subgroup (Subgroup.center P)).card_eq_or_dvd.resolve_left
      (fun he => (not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp he).1) hZP)
  obtain ⟨s0, hs0⟩ := exists_prime_orderOf_dvd_card' 2 h2Z
  let s : Q := (s0.1 : Q)
  have hs : orderOf s = 2 := by
    change orderOf ((s0.1 : P) : Q) = 2
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact hs0
  have hne : s ≠ t := by
    intro he
    have htZ : tP ∈ Subgroup.center P := by
      have : tP = s0.1 := Subtype.ext he.symm
      rw [this]; exact s0.2
    have htop : Subgroup.centralizer ({tP} : Set P) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr htZ)
    rw [htop, Subgroup.card_top, hP8] at hctP
    omega
  have hst : Commute s t := (congrArg Subtype.val (Subgroup.mem_center_iff.mp s0.2 tP)).symm
  have hno10 : ∀ q : Q ⧸ K, orderOf q ≠ 10 := by
    intro q hq
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K q
    have hd := orderOf_map_dvd f w
    rw [hq] at hd
    exact hn16 (sixteen_dvd_card_of_orderOf_eq_ten_of_rational hr
      (orderOf_pow_orderOf_div (orderOf_pos w).ne' hd))
  have him (y : Q) (hy : orderOf y = 2) : orderOf (f y) = 2 := by
    have hd := orderOf_map_dvd f y
    rw [hy] at hd
    apply ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
    intro ho
    have hyK : y ∈ K := (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp ho)
    have hbad := orderOf_dvd_natCard (⟨y, hyK⟩ : K)
    apply hk
    rwa [Subgroup.orderOf_mk, hy] at hbad
  have hst2 : orderOf (s * t) = 2 := by
    have hpow : (s * t) ^ 2 = 1 := by
      rw [hst.mul_pow, ← hs, pow_orderOf_eq_one, hs, ← ht, pow_orderOf_eq_one, one_mul]
    refine ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left ?_
    intro h1
    apply hne
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← ht, pow_orderOf_eq_one])
    exact (mul_eq_one_iff_eq_inv.mp (orderOf_eq_one_iff.mp h1)).trans hti
  let v : A := ⟨u, x, hi, rfl⟩
  have hv5 : v ^ 5 = 1 := Subtype.ext (hu ▸ pow_orderOf_eq_one u)
  have hinv (y : Q) (hy : orderOf y = 2) : MulAut.conjNormal (f y) v = v⁻¹ :=
    involution_inverts_five_aux hno10 A (f y) (him y hy) v hv5
  have hprod := hinv (s * t) hst2
  rw [map_mul, map_mul, MulAut.mul_apply, hinv t ht, map_inv, hinv s hs, inv_inv] at hprod
  have hv2 : v ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr hprod
  have hbad := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hv2 : u ^ 2 = 1)
  rw [hu] at hbad
  omega

end Rationality

section CentralizerTen

/-- No element of a finite solvable ah-group of order divisible by `3600` has centraliser of
order `10`. -/
private theorem card_centralizer_ne_ten {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
    [Nontrivial G] (h : HasDistinctConjClassSizes G) (h3600 : 3600 ∣ Nat.card G) (x : G) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 10 := by
  classical
  intro hc
  have hGbig : 3600 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos h3600
  have hx1 : x ≠ 1 := by
    rintro rfl
    have htop : Subgroup.centralizer ({1} : Set G) = ⊤ := by
      rw [Subgroup.centralizer_eq_top_iff_subset]; simp
    rw [htop, Subgroup.card_top] at hc
    omega
  have hox : orderOf x = 10 := orderOf_eq_of_card_centralizer_eq_mul_primes h hx1
    Nat.prime_two (by decide : Nat.Prime 5) (by decide) hc
  let y : G := x ^ 2
  let t : G := x ^ 5
  have hoy : orderOf y = 5 := by
    rw [show y = x ^ 2 from rfl, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
      (hox ▸ (by decide : 2 ∣ 10)), hox]
  have hot : orderOf t = 2 := by
    rw [show t = x ^ 5 from rfl, orderOf_pow_of_dvd (by decide : (5 : ℕ) ≠ 0)
      (hox ▸ (by decide : 5 ∣ 10)), hox]
  have ht2 : t ^ 2 = 1 := hot ▸ pow_orderOf_eq_one t
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
  have hyt : Commute y t := (Commute.refl x).pow_pow 2 5
  have hx_eq : x = y ^ 3 * t := by
    change x = (x ^ 2) ^ 3 * x ^ 5
    rw [← pow_mul, ← pow_add, show 2 * 3 + 5 = 10 + 1 by rfl, pow_succ,
      show x ^ 10 = 1 from hox ▸ pow_orderOf_eq_one x, one_mul]
  have h4y : ¬ 4 ∣ Nat.card (Subgroup.centralizer ({y} : Set G)) :=
    prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 Nat.prime_two
      (by decide : Nat.Prime 5) (by decide) hc
  -- Find g ∈ G with g * y * g⁻¹ = y ^ 2 and g * t = t * g.
  obtain ⟨g0, hg0⟩ := isConj_iff.mp (isConj_pow_of_coprime h y (k := 2) (by rw [hoy]; decide))
  let Cy := Subgroup.centralizer ({y} : Set G)
  have htCy : t ∈ Cy := Subgroup.mem_centralizer_singleton_iff.mpr hyt.eq.symm
  have hgtCy : g0 * t * g0⁻¹ ∈ Cy := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have h1 : (g0 * t * g0⁻¹) * y ^ 2 = y ^ 2 * (g0 * t * g0⁻¹) := by
      rw [← hg0]
      have hc0 : t * y = y * t := hyt.eq.symm
      calc (g0 * t * g0⁻¹) * (g0 * y * g0⁻¹) = g0 * (t * y) * g0⁻¹ := by group
        _ = g0 * (y * t) * g0⁻¹ := by rw [hc0]
        _ = (g0 * y * g0⁻¹) * (g0 * t * g0⁻¹) := by group
    have hy_pow : (y ^ 2) ^ 3 = y := by
      rw [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
        show y ^ 5 = 1 from hoy ▸ pow_orderOf_eq_one y, one_mul]
    have h2 : Commute (g0 * t * g0⁻¹) ((y ^ 2) ^ 3) := (show Commute _ (y ^ 2) from h1).pow_right 3
    rwa [hy_pow] at h2
  let tC : Cy := ⟨t, htCy⟩
  let sC : Cy := ⟨g0 * t * g0⁻¹, hgtCy⟩
  have hotC : orderOf tC = 2 := (Subgroup.orderOf_mk _ _).trans hot
  have hosC : orderOf sC = 2 := by
    rw [Subgroup.orderOf_mk]
    have := (MulAut.conj g0).orderOf_eq t
    exact this.trans hot
  have hp_tC : IsPGroup 2 (Subgroup.zpowers tC) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hotC, pow_one])
  have hp_sC : IsPGroup 2 (Subgroup.zpowers sC) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hosC, pow_one])
  obtain ⟨P1, hP1⟩ := hp_tC.exists_le_sylow
  obtain ⟨P2, hP2⟩ := hp_sC.exists_le_sylow
  have hP1card : Nat.card (P1 : Subgroup Cy) = 2 := by
    obtain ⟨n, hn⟩ := P1.isPGroup'.exists_card_eq
    have hd : 2 ^ n ∣ Nat.card Cy := hn ▸ P1.1.card_subgroup_dvd_card
    have hge : 2 ≤ 2 ^ n := by
      have := Subgroup.card_le_of_le hP1
      rwa [Nat.card_zpowers, hotC, hn] at this
    have hlt : n < 2 := by
      by_contra! h2
      exact h4y ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
    have : n = 1 := by
      rcases n with _ | n
      · simp at hge
      · omega
    rw [hn, this, pow_one]
  obtain ⟨cC, hcC⟩ := MulAction.exists_smul_eq Cy P2 P1
  -- cC • P2 = P1, so cC * sC * cC⁻¹ ∈ P1 = zpowers tC
  have hs_mem : cC * sC * cC⁻¹ ∈ (P1 : Subgroup Cy) := by
    have hsP2 : sC ∈ (P2 : Subgroup Cy) := hP2 (Subgroup.mem_zpowers sC)
    have hmem : cC * sC * cC⁻¹ ∈ ((cC • P2 : Sylow 2 Cy) : Set Cy) := by
      rw [Sylow.coe_smul]
      exact ⟨sC, hsP2, rfl⟩
    rwa [hcC] at hmem
  have hs_ne1 : cC * sC * cC⁻¹ ≠ 1 := by
    intro he
    have : orderOf (cC * sC * cC⁻¹) = 1 := he ▸ orderOf_one
    rw [show cC * sC * cC⁻¹ = MulAut.conj cC sC from rfl, (MulAut.conj cC).orderOf_eq, hosC] at this
    omega
  have hs_eq : cC * sC * cC⁻¹ = tC :=
    (eq_one_or_eq_of_mem_of_card_eq_two hP1card (hP1 (Subgroup.mem_zpowers tC))
      (fun h1 => by rw [h1, orderOf_one] at hotC; omega) hs_mem).resolve_left hs_ne1
  let g : G := cC.1 * g0
  have hgy : g * y * g⁻¹ = y ^ 2 := by
    have hcy : cC.1 * y = y * cC.1 := Subgroup.mem_centralizer_singleton_iff.mp cC.2
    have hcy2 : cC.1 * y ^ 2 = y ^ 2 * cC.1 := (show Commute cC.1 y from hcy).pow_right 2
    calc g * y * g⁻¹ = cC.1 * (g0 * y * g0⁻¹) * cC.1⁻¹ := by dsimp [g]; group
      _ = cC.1 * y ^ 2 * cC.1⁻¹ := by rw [hg0]
      _ = y ^ 2 := by rw [hcy2, mul_inv_cancel_right]
  have hgt : g * t = t * g := by
    have h1 : g * t * g⁻¹ = t := by
      have h2 := congrArg Subtype.val hs_eq
      change cC.1 * (g0 * t * g0⁻¹) * cC.1⁻¹ = t at h2
      calc g * t * g⁻¹ = cC.1 * (g0 * t * g0⁻¹) * cC.1⁻¹ := by dsimp [g]; group
        _ = t := h2
    exact mul_inv_eq_iff_eq_mul.mp h1
  -- Take the last derived layer containing y.
  have hy1 : y ≠ 1 := fun he => by rw [he, orderOf_one] at hoy; omega
  obtain ⟨j, hj, hnj⟩ : ∃ j, y ∈ derivedSeries G j ∧ y ∉ derivedSeries G (j + 1) := by
    by_contra! hall
    apply not_isSolvable_of_mem_derivedSeries hy1 _ inferInstance
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact hall k ih
  let D := derivedSeries G j
  let L := derivedSeries G (j + 1)
  let f := QuotientGroup.mk' L
  let Q := G ⧸ L
  let A := D.map f
  have hAn : A.Normal := (derivedSeries_normal G j).map f (QuotientGroup.mk'_surjective L)
  have hAc : IsMulCommutative A := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    change ⁅D.map f, D.map f⁆ = ⊥
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff]
    exact le_of_eq (by rw [QuotientGroup.ker_mk']; rfl)
  have hfy_A : f y ∈ A := ⟨y, hj, rfl⟩
  have hofy : orderOf (f y) = 5 := by
    have hd := orderOf_map_dvd f y
    rw [hoy] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left fun h1 =>
      hnj ((QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp h1))
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let uA : A := ⟨f y, hfy_A⟩
  have hp_uA : IsPGroup 5 (Subgroup.zpowers uA) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hofy, pow_one])
  obtain ⟨P5, hP5⟩ := hp_uA.exists_le_sylow
  have hP5char : (P5 : Subgroup A).Characteristic :=
    P5.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
  let B : Subgroup Q := (P5 : Subgroup A).map A.subtype
  have hBn : B.Normal := inferInstance
  have hBc : IsMulCommutative B := inferInstanceAs (IsMulCommutative ((P5 : Subgroup A).map A.subtype))
  have hfy_B : f y ∈ B := ⟨uA, hP5 (Subgroup.mem_zpowers uA), rfl⟩
  have hB5 : IsPGroup 5 B := P5.isPGroup'.map A.subtype
  -- Show f t ≠ 1, else B ≤ C_Q(f x) forces |B| = 5, contradicting orderOf_image_dvd_three.
  have hft_ne1 : f t ≠ 1 := by
    intro hft1
    have hfx_eq : f x = (f y) ^ 3 := by
      have := congrArg f hx_eq
      simpa [map_mul, map_pow, hft1] using this
    have hBC : B ≤ Subgroup.centralizer ({f x} : Set Q) := by
      intro b hb
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      rw [hfx_eq]
      exact (show Commute b (f y) from setLike_mul_comm hb hfy_B).pow_right 3
    have hB_le : Nat.card B ≤ 10 :=
      (Subgroup.card_le_of_le hBC).trans ((card_centralizer_quotient_le L x).trans hc.le)
    have h5B : 5 ∣ Nat.card B := by
      have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hfy_B)
      rwa [Nat.card_zpowers, hofy] at hd
    obtain ⟨k, hk⟩ := hB5.exists_card_eq
    have hk1 : k = 1 := by
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [hk, pow_zero] at h5B; exact (by decide : ¬ 5 ∣ 1) h5B
      have hklt : k < 2 := by
        by_contra! hge
        have : 25 ≤ Nat.card B := by
          rw [hk]; exact le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) hge)
        omega
      omega
    have hBcard : Nat.card B = 5 := by rw [hk, hk1, pow_one]
    have : IsCyclic B := isCyclic_of_prime_card hBcard
    have h3 := orderOf_image_dvd_three h f B (by rw [hoy]; decide) hfy_B
    rw [hofy] at h3
    exact (by decide : ¬ 5 ∣ 3) h3
  have hoft : orderOf (f t) = 2 := by
    have hd := orderOf_map_dvd f t
    rw [hot] at hd
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hft_ne1)
  -- Elementary abelian 5-subgroup V = Ω₁(B) ◁ Q.
  let V : Subgroup Q :=
    { carrier := {b | b ∈ B ∧ b ^ 5 = 1}
      mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from setLike_mul_comm ha.1 hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨B.one_mem, one_pow 5⟩
      inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hVn : V.Normal := ⟨fun a ha q => ⟨hBn.conj_mem a ha.1 q, by
    rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
  have hVc : IsMulCommutative V := ⟨⟨fun a b => Subtype.ext (setLike_mul_comm a.2.1 b.2.1)⟩⟩
  let : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => hVc.is_comm.comm a b }
  have hfy_V : f y ∈ V := ⟨hfy_B, hofy ▸ pow_orderOf_eq_one (f y)⟩
  let uV : V := ⟨f y, hfy_V⟩
  -- C_V(f t) has order 5, so C_V(f t) = zpowers uV.
  let CVt : Subgroup V :=
    { carrier := {v | MulAut.conjNormal (H := V) (f t) v = v}
      mul_mem' := fun {a b} ha hb => by change _ = _; rw [map_mul, ha, hb]
      one_mem' := map_one _
      inv_mem' := fun {a} ha => by change _ = _; rw [map_inv, ha] }
  have huV_CVt : uV ∈ CVt := by
    apply Subtype.ext
    change f t * f y * (f t)⁻¹ = f y
    rw [← map_mul, ← map_inv, ← map_mul, hyt.eq.symm, mul_inv_cancel_right]
  have hCVt_card : Nat.card CVt = 5 := by
    let emb : CVt → Subgroup.centralizer ({f x} : Set Q) := fun v =>
      ⟨v.1.1, by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        have hv_y : Commute (v.1 : Q) (f y) := setLike_mul_comm v.1.2.1 hfy_B
        have hv_t : Commute (v.1 : Q) (f t) :=
          (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val v.2)).symm
        rw [show f x = (f y) ^ 3 * f t by simpa [map_mul, map_pow] using congrArg f hx_eq]
        exact (hv_y.pow_right 3).mul_right hv_t⟩
    have hinj : Function.Injective emb := fun a b he => by
      have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext hval)
    have hle10 : Nat.card CVt ≤ 10 :=
      (Nat.card_le_card_of_injective emb hinj).trans ((card_centralizer_quotient_le L x).trans hc.le)
    have hpCVt : IsPGroup 5 CVt := by
      have hpV : IsPGroup 5 V := hB5.of_injective (Subgroup.inclusion (fun _ hv => hv.1))
        (Subgroup.inclusion_injective _)
      exact hpV.to_subgroup CVt
    have h5d : 5 ∣ Nat.card CVt := by
      have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr huV_CVt)
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hofy] at hd
      exact hd
    obtain ⟨k, hk⟩ := hpCVt.exists_card_eq
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [hk, pow_zero] at h5d; exact (by decide : ¬ 5 ∣ 1) h5d
    have hklt : k < 2 := by
      by_contra! hge
      have : 25 ≤ Nat.card CVt := by
        rw [hk]; exact le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) hge)
      omega
    rw [hk, show k = 1 by omega, pow_one]
  have hCVt_eq : CVt = Subgroup.zpowers uV :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huV_CVt)
      (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hofy, hCVt_card])).symm
  -- Set up ZMod 5 vector space W = Additive V and trace argument.
  let W := Additive V
  let : AddCommGroup W := inferInstanceAs (AddCommGroup (Additive V))
  have h5W : ∀ w : W, (5 : ℕ) • w = 0 := fun w => by
    change Additive.ofMul ((Additive.toMul w) ^ 5) = Additive.ofMul 1
    exact congrArg Additive.ofMul (Subtype.ext (Additive.toMul w).2.2)
  let : Module (ZMod 5) W := AddCommGroup.zmodModule h5W
  let : Module.Free (ZMod 5) W := Module.Free.of_divisionRing (ZMod 5) W
  let : Finite W := inferInstanceAs (Finite V)
  let : Module.Finite (ZMod 5) W := Module.Finite.of_finite
  let conjAut (q : Q) : W ≃ₗ[ZMod 5] W :=
    { toFun := fun w => Additive.ofMul (MulAut.conjNormal (H := V) q (Additive.toMul w))
      invFun := fun w => Additive.ofMul (MulAut.conjNormal (H := V) q⁻¹ (Additive.toMul w))
      left_inv := fun w => by
        change Additive.ofMul ((MulAut.conjNormal (H := V) q⁻¹ * MulAut.conjNormal (H := V) q) (Additive.toMul w)) = w
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun w => by
        change Additive.ofMul ((MulAut.conjNormal (H := V) q * MulAut.conjNormal (H := V) q⁻¹) (Additive.toMul w)) = w
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      map_add' := fun a b => by
        change Additive.ofMul (MulAut.conjNormal (H := V) q (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]; rfl
      map_smul' := fun r w => by
        have hsmul (a : ZMod 5) (z : W) : a • z = a.val • z := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          exact Nat.cast_smul_eq_nsmul (ZMod 5) a.val z
        rw [RingHom.id_apply, hsmul, hsmul]
        change Additive.ofMul (MulAut.conjNormal (H := V) q ((Additive.toMul w) ^ r.val)) =
          Additive.ofMul ((MulAut.conjNormal (H := V) q (Additive.toMul w)) ^ r.val)
        rw [map_pow] }
  have conjAut_mul (q1 q2 : Q) :
      (conjAut (q1 * q2)).toLinearMap = (conjAut q1).toLinearMap.comp (conjAut q2).toLinearMap := by
    apply LinearMap.ext; intro w
    change Additive.ofMul (MulAut.conjNormal (H := V) (q1 * q2) (Additive.toMul w)) =
      Additive.ofMul (MulAut.conjNormal (H := V) q1 (MulAut.conjNormal (H := V) q2 (Additive.toMul w)))
    rw [map_mul]; rfl
  have conjAut_one : (conjAut 1).toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro w
    change Additive.ofMul (MulAut.conjNormal (H := V) (1 : Q) (Additive.toMul w)) = w
    rw [map_one]; rfl
  have trace_eq_of_isConj {q1 q2 : Q} (hcq : IsConj q1 q2) :
      LinearMap.trace (ZMod 5) W (conjAut q1).toLinearMap =
        LinearMap.trace (ZMod 5) W (conjAut q2).toLinearMap := by
    obtain ⟨c, hc'⟩ := isConj_iff.mp hcq
    have hconj : (conjAut q2).toLinearMap = (conjAut c).conj (conjAut q1).toLinearMap := by
      apply LinearMap.ext; intro w
      change Additive.ofMul (MulAut.conjNormal (H := V) q2 (Additive.toMul w)) =
        Additive.ofMul (MulAut.conjNormal (H := V) c
          (MulAut.conjNormal (H := V) q1 (MulAut.conjNormal (H := V) c⁻¹ (Additive.toMul w))))
      rw [← hc', map_mul, map_mul]; rfl
    rw [hconj, LinearMap.trace_conj']
  let uW : W := Additive.ofMul uV
  have huW_ne0 : uW ≠ 0 := fun he => by
    have : uV = 1 := congrArg Additive.toMul he
    have : f y = 1 := congrArg Subtype.val this
    rw [this, orderOf_one] at hofy
    omega
  let Lt : W →ₗ[ZMod 5] W := (conjAut (f t)).toLinearMap
  have hLt2 : Lt.comp Lt = LinearMap.id := by
    rw [← conjAut_mul, ← pow_two, show (f t) ^ 2 = 1 from hoft ▸ pow_orderOf_eq_one (f t),
      conjAut_one]
  let Pplus : W →ₗ[ZMod 5] W := (3 : ZMod 5) • (LinearMap.id + Lt)
  have hPplus_fix (w : W) : Lt (Pplus w) = Pplus w := by
    have h1 : Lt (Lt w) = w := LinearMap.congr_fun hLt2 w
    change Lt ((3 : ZMod 5) • (w + Lt w)) = (3 : ZMod 5) • (w + Lt w)
    rw [map_smul, map_add, h1, add_comm w (Lt w)]
  have hPplus_span (w : W) : ∃ a : ZMod 5, Pplus w = a • uW := by
    have hmem : Additive.toMul (Pplus w) ∈ CVt := by
      change MulAut.conjNormal (f t) (Additive.toMul (Pplus w)) = Additive.toMul (Pplus w)
      exact congrArg Additive.toMul (hPplus_fix w)
    rw [hCVt_eq] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨(i : ZMod 5), ?_⟩
    have hsmul (a : ZMod 5) : a • uW = Additive.ofMul (uV ^ a.val) := by
      have : a • uW = a.val • uW := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        exact Nat.cast_smul_eq_nsmul (ZMod 5) a.val uW
      rw [this]; rfl
    rw [hsmul]
    change Additive.ofMul (Additive.toMul (Pplus w)) = Additive.ofMul (uV ^ (i : ZMod 5).val)
    congr 1
    rw [← hi]
    have hval_eq : ((i : ZMod 5).val : ℤ) = i % 5 := ZMod.val_intCast i
    have hdiv : i = 5 * (i / 5) + ((i : ZMod 5).val : ℤ) := by omega
    have h5u : uV ^ (5 : ℤ) = 1 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact Subtype.ext uV.2.2
    rw [← zpow_natCast]
    conv_lhs => rw [hdiv]
    dsimp only
    rw [zpow_add, zpow_mul, h5u, one_zpow, one_mul]
  have hPplus_uW : Pplus uW = uW := by
    have hLtu : Lt uW = uW := congrArg Additive.ofMul huV_CVt
    simp only [Pplus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hLtu]
    rw [← two_smul (ZMod 5) uW, smul_smul, show (3 : ZMod 5) * 2 = 1 by decide, one_smul]
  have smul_uW_inj {a b : ZMod 5} (he : a • uW = b • uW) : a = b := by
    have hsub : (a - b) • uW = 0 := by rw [sub_smul, he, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (huW_ne0 h0).elim
  let φ_fun (w : W) : ZMod 5 := (hPplus_span w).choose
  have hφ_spec (w : W) : Pplus w = φ_fun w • uW := (hPplus_span w).choose_spec
  let φ : W →ₗ[ZMod 5] ZMod 5 :=
    { toFun := φ_fun
      map_add' := fun a b => smul_uW_inj (by
        rw [add_smul, ← hφ_spec, ← hφ_spec, ← hφ_spec, map_add])
      map_smul' := fun r a => smul_uW_inj (by
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← hφ_spec, ← hφ_spec, map_smul]) }
  have hφ_uW : φ uW = 1 := smul_uW_inj (by
    change φ_fun uW • uW = 1 • uW
    rw [← hφ_spec, hPplus_uW, one_smul])
  have hPplus_factor : Pplus = (LinearMap.toSpanSingleton (ZMod 5) W uW).comp φ := by
    apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
    exact hφ_spec w
  have htr_Pplus : LinearMap.trace (ZMod 5) W Pplus = 1 := by
    rw [hPplus_factor]
    have hcomm := LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.trace_comp_comm (ZMod 5) W (ZMod 5))
      (LinearMap.toSpanSingleton (ZMod 5) W uW)) φ
    change LinearMap.trace (ZMod 5) W ((LinearMap.toSpanSingleton (ZMod 5) W uW).comp φ) =
      LinearMap.trace (ZMod 5) (ZMod 5) (φ.comp (LinearMap.toSpanSingleton (ZMod 5) W uW)) at hcomm
    rw [hcomm]
    have h1 : (φ.comp (LinearMap.toSpanSingleton (ZMod 5) W uW)) = LinearMap.id := by
      apply LinearMap.ext; intro r
      simp [hφ_uW]
    rw [h1]
    simp
  -- Compute Lg uW = 2 • uW and Lgi uW = 3 • uW.
  let Lg : W →ₗ[ZMod 5] W := (conjAut (f g)).toLinearMap
  let Lgi : W →ₗ[ZMod 5] W := (conjAut (f g⁻¹)).toLinearMap
  have hLg_uW : Lg uW = (2 : ZMod 5) • uW := by
    have h1 : MulAut.conjNormal (H := V) (f g) uV = uV ^ 2 := by
      apply Subtype.ext
      change f g * f y * (f g)⁻¹ = (f y) ^ 2
      rw [← map_mul, ← map_inv, ← map_mul, hgy, map_pow]
    have h2 : (2 : ZMod 5) • uW = Additive.ofMul (uV ^ 2) := by
      have : (2 : ZMod 5) • uW = (2 : ℕ) • uW := Nat.cast_smul_eq_nsmul (ZMod 5) 2 uW
      rw [this]; rfl
    rw [h2]; exact congrArg Additive.ofMul h1
  have hLgi_uW : Lgi uW = (3 : ZMod 5) • uW := by
    have hgiy : g⁻¹ * y * g = y ^ 3 := by
      have h1 := congrArg (fun z => g⁻¹ * z * g) hgy
      have h2 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
      have h3 : g⁻¹ * y ^ 2 * g = (g⁻¹ * y * g) ^ 2 := by
        calc g⁻¹ * y ^ 2 * g = g⁻¹ * y ^ 2 * (g⁻¹)⁻¹ := by rw [inv_inv]
          _ = (g⁻¹ * y * (g⁻¹)⁻¹) ^ 2 := conj_pow.symm
          _ = (g⁻¹ * y * g) ^ 2 := by rw [inv_inv]
      rw [h2, h3] at h1
      have h5 : (g⁻¹ * y * g) ^ 5 = 1 := by
        calc (g⁻¹ * y * g) ^ 5 = (g⁻¹ * y * (g⁻¹)⁻¹) ^ 5 := by rw [inv_inv]
          _ = g⁻¹ * y ^ 5 * (g⁻¹)⁻¹ := conj_pow
          _ = g⁻¹ * 1 * g := by rw [inv_inv, show y ^ 5 = 1 from hoy ▸ pow_orderOf_eq_one y]
          _ = 1 := by group
      calc g⁻¹ * y * g = (g⁻¹ * y * g) ^ 5 * (g⁻¹ * y * g) := by rw [h5, one_mul]
        _ = (g⁻¹ * y * g) ^ (2 * 3) := by rw [← pow_succ]
        _ = ((g⁻¹ * y * g) ^ 2) ^ 3 := by rw [pow_mul]
        _ = y ^ 3 := by rw [← h1]
    have h1 : MulAut.conjNormal (H := V) (f g⁻¹) uV = uV ^ 3 := by
      apply Subtype.ext
      change f g⁻¹ * f y * (f g⁻¹)⁻¹ = (f y) ^ 3
      rw [← map_inv, inv_inv, ← map_mul, ← map_mul, hgiy, map_pow]
    have h2 : (3 : ZMod 5) • uW = Additive.ofMul (uV ^ 3) := by
      have : (3 : ZMod 5) • uW = (3 : ℕ) • uW := Nat.cast_smul_eq_nsmul (ZMod 5) 3 uW
      rw [this]; rfl
    rw [h2]; exact congrArg Additive.ofMul h1
  have hLgP : Lg.comp Pplus = (2 : ZMod 5) • Pplus := by
    apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hφ_spec w, map_smul, hLg_uW, smul_smul,
      mul_comm]
  have hLgiP : Lgi.comp Pplus = (3 : ZMod 5) • Pplus := by
    apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hφ_spec w, map_smul, hLgi_uW, smul_smul,
      mul_comm]
  have htr_Lg : LinearMap.trace (ZMod 5) W Lg = LinearMap.trace (ZMod 5) W Lgi :=
    trace_eq_of_isConj (f.map_isConj (isConj_inv h g))
  have hgt_inv : (g * t)⁻¹ = g⁻¹ * t := by
    rw [mul_inv_rev, htinv]
    calc t * g⁻¹ = g⁻¹ * (g * t) * g⁻¹ := by group
      _ = g⁻¹ * (t * g) * g⁻¹ := by rw [hgt]
      _ = g⁻¹ * t := by group
  have htr_Lgt : LinearMap.trace (ZMod 5) W (Lg.comp Lt) =
      LinearMap.trace (ZMod 5) W (Lgi.comp Lt) := by
    rw [← conjAut_mul, ← conjAut_mul, ← map_mul, ← map_mul, ← hgt_inv]
    exact trace_eq_of_isConj (f.map_isConj (isConj_inv h (g * t)))
  have hLHS : LinearMap.trace (ZMod 5) W (Lg.comp Pplus) = 2 := by
    rw [hLgP, map_smul, htr_Pplus, smul_eq_mul, mul_one]
  have hRHS : LinearMap.trace (ZMod 5) W (Lgi.comp Pplus) = 3 := by
    rw [hLgiP, map_smul, htr_Pplus, smul_eq_mul, mul_one]
  have hEq : LinearMap.trace (ZMod 5) W (Lg.comp Pplus) =
      LinearMap.trace (ZMod 5) W (Lgi.comp Pplus) := by
    have h1 : Lg.comp Pplus = (3 : ZMod 5) • (Lg + Lg.comp Lt) := by
      apply LinearMap.ext; intro w; simp [Pplus, map_smul, map_add]
    have h2 : Lgi.comp Pplus = (3 : ZMod 5) • (Lgi + Lgi.comp Lt) := by
      apply LinearMap.ext; intro w; simp [Pplus, map_smul, map_add]
    rw [h1, h2, map_smul, map_smul, map_add, map_add, htr_Lg, htr_Lgt]
  rw [hLHS, hRHS] at hEq
  exact (by decide : (2 : ZMod 5) ≠ 3) hEq

end CentralizerTen

section GroupTools

private theorem sup_eq_mul_of_normal {G : Type*} [Group G] (H K : Subgroup G) [H.Normal]
    {x : G} (hx : x ∈ H ⊔ K) : ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  let S : Subgroup G :=
    { carrier := {g | ∃ h ∈ H, ∃ k ∈ K, g = h * k}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
        refine ⟨h1 * (k1 * h2 * k1⁻¹), H.mul_mem hh1 (Subgroup.Normal.conj_mem ‹_› h2 hh2 k1),
          k1 * k2, K.mul_mem hk1 hk2, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨k⁻¹ * h⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, by group⟩
        simpa [inv_inv] using Subgroup.Normal.conj_mem ‹_› h⁻¹ (H.inv_mem hh) k⁻¹ }
  have hle : H ⊔ K ≤ S := sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by simp⟩)
    (fun k hk => ⟨1, H.one_mem, k, hk, by simp⟩)
  exact hle hx

private theorem normal_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    [hH : H.Normal] [hK : K.Normal] : (H ⊔ K).Normal := by
  constructor
  intro x hx g
  obtain ⟨h, hh, k, hk, rfl⟩ := sup_eq_mul_of_normal H K hx
  have heq : g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) := by group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hH.conj_mem h hh g))
    (Subgroup.mem_sup_right (hK.conj_mem k hk g))

private theorem card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
  classical
  let M := H ⊔ K
  let Hm : Subgroup M := H.subgroupOf M
  have : Hm.Normal := Subgroup.normal_subgroupOf
  let q := QuotientGroup.mk' Hm
  let φ : K →* M ⧸ Hm := q.comp (Subgroup.inclusion (le_sup_right : K ≤ M))
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective Hm y
    obtain ⟨h, hh, k, hk, hmk⟩ := sup_eq_mul_of_normal H K m.2
    refine ⟨⟨k, hk⟩, ?_⟩
    change q ⟨k, Subgroup.mem_sup_right hk⟩ = q m
    apply eq_of_inv_mul_eq_one
    rw [← map_inv, ← map_mul]
    have hinv : (⟨k, Subgroup.mem_sup_right hk⟩ : M)⁻¹ * m = ⟨k⁻¹ * (h * k), by
      rw [← hmk]; exact M.mul_mem (M.inv_mem (Subgroup.mem_sup_right hk)) m.2⟩ :=
      Subtype.ext (by simp [hmk])
    rw [hinv]
    apply (QuotientGroup.eq_one_iff _).mpr
    change k⁻¹ * (h * k) ∈ H
    have hconj : k⁻¹ * (h * k) = k⁻¹ * h * (k⁻¹)⁻¹ := by group
    rw [hconj]
    exact Subgroup.Normal.conj_mem ‹_› h hh k⁻¹
  have hdK : Nat.card (M ⧸ Hm) ∣ Nat.card K := by
    have h1 := φ.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at h1
    exact ⟨Nat.card φ.ker, by rw [mul_comm, h1]⟩
  have hHcard : Nat.card Hm = Nat.card H := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hM := Subgroup.card_eq_card_quotient_mul_card_subgroup Hm
  rw [hHcard] at hM
  rw [hM, mul_comm]
  exact Nat.mul_dvd_mul_left _ hdK

private theorem isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H K : Subgroup G} [H.Normal] (hH : IsPGroup p H) (hK : IsPGroup p K) :
    IsPGroup p (H ⊔ K : Subgroup G) := by
  obtain ⟨a, ha⟩ := hH.exists_card_eq
  obtain ⟨b, hb⟩ := hK.exists_card_eq
  have hd := card_sup_dvd_mul_of_normal H K
  rw [ha, hb, ← pow_add] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd
  exact IsPGroup.of_card hk

private theorem not_dvd_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H K : Subgroup G} [H.Normal] (hH : ¬ p ∣ Nat.card H) (hK : ¬ p ∣ Nat.card K) :
    ¬ p ∣ Nat.card (H ⊔ K : Subgroup G) := by
  intro hd
  have hm := hd.trans (card_sup_dvd_mul_of_normal H K)
  rcases hp.dvd_mul.mp hm with h1 | h2
  · exact hH h1
  · exact hK h2

private noncomputable def normalPCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

private theorem normalPCore_spec {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    (normalPCore G p).Normal ∧ IsPGroup p (normalPCore G p) := by
  classical
  let S : Finset (Subgroup G) := Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ IsPGroup p N})
  have hS : normalPCore G p = S.sup id := by
    change sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N} = S.sup id
    rw [Finset.sup_id_eq_sSup]
    congr 1
    ext N
    simp [S]
  rw [hS]
  have hmem : ∀ N ∈ S, N.Normal ∧ IsPGroup p N := fun N hN => by
    simpa [S] using hN
  refine Finset.induction_on S ?_ ?_ hmem
  · intro _
    simp only [Finset.sup_empty]
    exact ⟨inferInstance, IsPGroup.of_bot⟩
  · intro A T hAT ih hmem'
    rw [Finset.sup_insert, id_eq]
    have hA := hmem' A (Finset.mem_insert_self A T)
    have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
    have : A.Normal := hA.1
    have : (T.sup id).Normal := hT.1
    exact ⟨normal_sup_of_normal A (T.sup id), isPGroup_sup_of_normal hA.2 hT.2⟩

private theorem normalPCore_normal {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    (normalPCore G p).Normal := (normalPCore_spec p).1

private theorem normalPCore_isPGroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (normalPCore G p) := (normalPCore_spec p).2

private theorem isPGroup_exists_orderOf_eq_pow {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨m, hm⟩ := hG g
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hm)
  exact ⟨k, hk⟩

private theorem le_normalPCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hpN : IsPGroup p N) : N ≤ normalPCore G p :=
  le_sSup ⟨hN, hpN⟩

private theorem normalPCore_quotient_eq_bot {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    haveI := normalPCore_normal (G := G) p
    normalPCore (G ⧸ normalPCore G p) p = ⊥ := by
  classical
  let M := normalPCore G p
  have : M.Normal := normalPCore_normal p
  let q := QuotientGroup.mk' M
  let Pbar := normalPCore (G ⧸ M) p
  have : Pbar.Normal := normalPCore_normal p
  have hPbar : IsPGroup p Pbar := normalPCore_isPGroup p
  let Ptilde := Pbar.comap q
  have hPtilde_n : Ptilde.Normal := inferInstance
  have hPtilde_p : IsPGroup p Ptilde := by
    have hMp : IsPGroup p M := normalPCore_isPGroup p
    obtain ⟨a, ha⟩ := hMp.exists_card_eq
    obtain ⟨b, hb⟩ := hPbar.exists_card_eq
    let Msub : Subgroup Ptilde := M.subgroupOf Ptilde
    have : Msub.Normal := Subgroup.normal_subgroupOf
    have hMsub_card : Nat.card Msub = Nat.card M := by
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, by
            change q x.1 ∈ Pbar
            have hq1 : q x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
            rw [hq1]; exact Pbar.one_mem⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let φ : Ptilde →* Pbar :=
      { toFun := fun x => ⟨q x.1, x.2⟩
        map_one' := Subtype.ext (map_one q)
        map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change q g ∈ Pbar
      rw [show q g = y.1 from hg]
      exact y.2
    have hker : φ.ker = Msub := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hcard : Nat.card Ptilde = p ^ (a + b) := by
      have h1 := φ.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        hker, hMsub_card, ha, hb, ← pow_add] at h1
      exact h1.symm
    exact IsPGroup.of_card hcard
  have hle : Ptilde ≤ M := le_normalPCore hPtilde_n hPtilde_p
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
  exact (QuotientGroup.eq_one_iff g).mpr (hle hy)

private noncomputable def normalPPrimeCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N}

private theorem normalPPrimeCore_spec {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    (normalPPrimeCore G p).Normal ∧ ¬ p ∣ Nat.card (normalPPrimeCore G p) := by
  classical
  let S : Finset (Subgroup G) :=
    Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N})
  have hS : normalPPrimeCore G p = S.sup id := by
    change sSup {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N} = S.sup id
    rw [Finset.sup_id_eq_sSup]
    congr 1
    ext N
    simp [S]
  rw [hS]
  have hmem : ∀ N ∈ S, N.Normal ∧ ¬ p ∣ Nat.card N := fun N hN => by
    simpa [S] using hN
  refine Finset.induction_on S ?_ ?_ hmem
  · intro _
    simp only [Finset.sup_empty]
    exact ⟨inferInstance, by rw [Subgroup.card_bot]; exact hp.not_dvd_one⟩
  · intro A T hAT ih hmem'
    rw [Finset.sup_insert, id_eq]
    have hA := hmem' A (Finset.mem_insert_self A T)
    have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
    have : A.Normal := hA.1
    have : (T.sup id).Normal := hT.1
    exact ⟨normal_sup_of_normal A (T.sup id), not_dvd_sup_of_normal hp hA.2 hT.2⟩

private theorem normalPPrimeCore_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    (normalPPrimeCore G p).Normal := (normalPPrimeCore_spec hp).1

private theorem not_dvd_normalPPrimeCore {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ Nat.card (normalPPrimeCore G p) := (normalPPrimeCore_spec hp).2

private theorem le_normalPPrimeCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hnd : ¬ p ∣ Nat.card N) : N ≤ normalPPrimeCore G p :=
  le_sSup ⟨hN, hnd⟩

private theorem normalPPrimeCore_quotient_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    haveI := normalPPrimeCore_normal (G := G) hp
    normalPPrimeCore (G ⧸ normalPPrimeCore G p) p = ⊥ := by
  classical
  let M := normalPPrimeCore G p
  have : M.Normal := normalPPrimeCore_normal hp
  let q := QuotientGroup.mk' M
  let Pbar := normalPPrimeCore (G ⧸ M) p
  have : Pbar.Normal := normalPPrimeCore_normal hp
  have hPbar : ¬ p ∣ Nat.card Pbar := not_dvd_normalPPrimeCore hp
  let Ptilde := Pbar.comap q
  have hPtilde_n : Ptilde.Normal := inferInstance
  have hPtilde_nd : ¬ p ∣ Nat.card Ptilde := by
    let Msub : Subgroup Ptilde := M.subgroupOf Ptilde
    have hMsub_card : Nat.card Msub = Nat.card M := by
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, by
            change q x.1 ∈ Pbar
            have hq1 : q x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
            rw [hq1]; exact Pbar.one_mem⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let φ : Ptilde →* Pbar :=
      { toFun := fun x => ⟨q x.1, x.2⟩
        map_one' := Subtype.ext (map_one q)
        map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change q g ∈ Pbar
      rw [show q g = y.1 from hg]
      exact y.2
    have hker : φ.ker = Msub := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hcard : Nat.card Ptilde = Nat.card M * Nat.card Pbar := by
      have h1 := φ.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        hker, hMsub_card] at h1
      exact h1.symm
    rw [hcard]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_normalPPrimeCore hp h1
    · exact hPbar h2
  have hle : Ptilde ≤ M := le_normalPPrimeCore hPtilde_n hPtilde_nd
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
  exact (QuotientGroup.eq_one_iff g).mpr (hle hy)

private theorem inv_of_fpf_involution {K : Type*} [Group K] [Finite K]
    (a : MulAut K) (ha2 : ∀ k : K, a (a k) = k) (hfpf : ∀ k : K, a k = k → k = 1) :
    (∀ k : K, a k = k⁻¹) ∧ (∀ x y : K, x * y = y * x) := by
  let φ : K → K := fun u => u⁻¹ * a u
  have hinj : Function.Injective φ := by
    intro u v huv
    have h1 : v * u⁻¹ = a (v * u⁻¹) := by
      rw [map_mul, map_inv]
      have h2 : u⁻¹ * a u = v⁻¹ * a v := huv
      calc v * u⁻¹ = v * (u⁻¹ * a u) * (a u)⁻¹ := by group
        _ = v * (v⁻¹ * a v) * (a u)⁻¹ := by rw [h2]
        _ = a v * (a u)⁻¹ := by group
    have h2 : v * u⁻¹ = 1 := hfpf _ h1.symm
    exact (mul_inv_eq_one.mp h2).symm
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
  have hinv : ∀ k : K, a k = k⁻¹ := by
    intro k
    obtain ⟨u, rfl⟩ := hsurj k
    change a (u⁻¹ * a u) = (u⁻¹ * a u)⁻¹
    rw [map_mul, map_inv, ha2, mul_inv_rev, inv_inv]
  refine ⟨hinv, fun x y => ?_⟩
  have h1 : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
    rw [← hinv (x * y), map_mul, hinv x, hinv y]
  rw [mul_inv_rev] at h1
  have h2 := congrArg Inv.inv h1
  simpa [mul_inv_rev] using h2

private theorem mem_centralizer_quotient_of_coprime_prime {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
    (hcop : ¬ p ∣ Nat.card N) {x : G} (hx : orderOf x = p)
    {g : G} (hg : QuotientGroup.mk' N g ∈ Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N))) :
    ∃ n ∈ N, n * g ∈ Subgroup.centralizer ({x} : Set G) := by
  classical
  let q := QuotientGroup.mk' N
  have hgx_q : q (g * x * g⁻¹) = q x := by
    have hc := Subgroup.mem_centralizer_singleton_iff.mp hg
    change q g * q x = q x * q g at hc
    rw [map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
  let X := Subgroup.zpowers x
  let H := N ⊔ X
  have hNX : N ⊓ X = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ⟨haN, haX⟩
    have hdN : orderOf a ∣ Nat.card N := by
      have := orderOf_dvd_natCard (⟨a, haN⟩ : N)
      rwa [Subgroup.orderOf_mk] at this
    have hdX : orderOf a ∣ p := by
      have := orderOf_dvd_natCard (⟨a, haX⟩ : X)
      rwa [Subgroup.orderOf_mk, Nat.card_zpowers, hx] at this
    rcases (Nat.dvd_prime hp.out).mp hdX with h1 | hp'
    · exact orderOf_eq_one_iff.mp h1
    · exact (hcop (hp' ▸ hdN)).elim
  have hHcard : Nat.card H = Nat.card N * p := by
    have hd1 : Nat.card H ∣ Nat.card N * p := by
      simpa [X, Nat.card_zpowers, hx] using card_sup_dvd_mul_of_normal N X
    have hN_dvd : Nat.card N ∣ Nat.card H := Subgroup.card_dvd_of_le le_sup_left
    have hp_dvd : p ∣ Nat.card H := by
      have := Subgroup.card_dvd_of_le (le_sup_right : X ≤ H)
      rwa [Nat.card_zpowers, hx] at this
    have hcop' : (Nat.card N).Coprime p := (hp.out.coprime_iff_not_dvd.mpr hcop).symm
    have hd2 : Nat.card N * p ∣ Nat.card H := hcop'.mul_dvd_of_dvd_of_dvd hN_dvd hp_dvd
    exact Nat.dvd_antisymm hd1 hd2
  have hgx_mem : g * x * g⁻¹ ∈ H := by
    have hdiff : (g * x * g⁻¹) * x⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change q ((g * x * g⁻¹) * x⁻¹) = 1
      rw [map_mul, map_inv, hgx_q, mul_inv_cancel])
    have heq : g * x * g⁻¹ = ((g * x * g⁻¹) * x⁻¹) * x := by group
    rw [heq]
    exact H.mul_mem (Subgroup.mem_sup_left hdiff) (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  let xH : H := ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
  let yH : H := ⟨g * x * g⁻¹, hgx_mem⟩
  have hoxH : orderOf xH = p := (Subgroup.orderOf_mk _ _).trans hx
  have hoyH : orderOf yH = p := by
    rw [Subgroup.orderOf_mk]
    exact ((MulAut.conj g).orderOf_eq x).trans hx
  have hpX : IsPGroup p (Subgroup.zpowers xH) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoxH, pow_one])
  have hpY : IsPGroup p (Subgroup.zpowers yH) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoyH, pow_one])
  obtain ⟨P1, hP1⟩ := hpX.exists_le_sylow
  obtain ⟨P2, hP2⟩ := hpY.exists_le_sylow
  have hP1card : Nat.card (P1 : Subgroup H) = p := by
    obtain ⟨k, hk⟩ := P1.isPGroup'.exists_card_eq
    have hd : p ^ k ∣ Nat.card N * p := by
      rw [← hHcard, ← hk]; exact P1.1.card_subgroup_dvd_card
    have hge : p ≤ p ^ k := by
      have := Subgroup.card_le_of_le hP1
      rwa [Nat.card_zpowers, hoxH, hk] at this
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero] at hge; exact (hp.out.one_lt.not_ge hge)
    have hklt : k < 2 := by
      by_contra! h2
      have hp2 : p * p ∣ Nat.card N * p :=
        (show p * p ∣ p ^ k by rw [← pow_two]; exact pow_dvd_pow p h2).trans hd
      exact hcop (Nat.dvd_of_mul_dvd_mul_right hp.out.pos hp2)
    rw [hk, show k = 1 by omega, pow_one]
  have hP1eq : (P1 : Subgroup H) = Subgroup.zpowers xH :=
    (Subgroup.eq_of_le_of_card_ge hP1 (by rw [Nat.card_zpowers, hoxH, hP1card])).symm
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P2 P1
  have hy_in : h * yH * h⁻¹ ∈ Subgroup.zpowers xH := by
    rw [← hP1eq]
    have hyP2 : yH ∈ (P2 : Subgroup H) := hP2 (Subgroup.mem_zpowers yH)
    have hmem : h * yH * h⁻¹ ∈ ((h • P2 : Sylow p H) : Set H) := by
      rw [Sylow.coe_smul]
      exact ⟨yH, hyP2, rfl⟩
    rwa [hh] at hmem
  obtain ⟨n, hnN, z, hzX, hnz⟩ := sup_eq_mul_of_normal N X h.2
  obtain ⟨j, rfl⟩ := hzX
  let n' : G := (x ^ j)⁻¹ * n * x ^ j
  have hn'N : n' ∈ N := by
    simpa [n', inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› n hnN (x ^ j)⁻¹
  have hconj_X : n' * (g * x * g⁻¹) * n'⁻¹ ∈ X := by
    obtain ⟨i, hi⟩ := hy_in
    have hval : h.1 * (g * x * g⁻¹) * h.1⁻¹ = x ^ i := (congrArg Subtype.val hi).symm
    have heq : n' * (g * x * g⁻¹) * n'⁻¹ = (x ^ j)⁻¹ * (h.1 * (g * x * g⁻¹) * h.1⁻¹) * x ^ j := by
      dsimp [n']; rw [hnz]; group
    rw [heq, hval]
    have : (x ^ j)⁻¹ * x ^ i * x ^ j = x ^ i := by
      rw [← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1; ring
    rw [this]
    exact ⟨i, rfl⟩
  have hq_eq : q (n' * (g * x * g⁻¹) * n'⁻¹) = q x := by
    have hqn' : q n' = 1 := (QuotientGroup.eq_one_iff n').mpr hn'N
    rw [map_mul, map_mul, map_inv, hqn', one_mul, inv_one, mul_one, hgx_q]
  have heq_x : n' * (g * x * g⁻¹) * n'⁻¹ = x := by
    have hdiff : (n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹ ∈ N ⊓ X :=
      ⟨(QuotientGroup.eq_one_iff _).mp (by
        change q ((n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹) = 1
        rw [map_mul, map_inv, hq_eq, mul_inv_cancel]),
       X.mul_mem hconj_X (X.inv_mem (Subgroup.mem_zpowers x))⟩
    rw [hNX] at hdiff
    exact mul_inv_eq_one.mp hdiff
  refine ⟨n', hn'N, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  have h1 : (n' * g) * x * (n' * g)⁻¹ = x := by
    calc (n' * g) * x * (n' * g)⁻¹ = n' * (g * x * g⁻¹) * n'⁻¹ := by group
      _ = x := heq_x
  exact mul_inv_eq_iff_eq_mul.mp h1

private theorem card_centralizer_quotient_of_coprime_prime {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {p : ℕ} [Fact p.Prime]
    (hcop : ¬ p ∣ Nat.card N) {x : G} (hx : orderOf x = p) :
    Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N))) *
      Nat.card (N ⊓ Subgroup.centralizer ({x} : Set G) : Subgroup G) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  classical
  let q := QuotientGroup.mk' N
  let Cx := Subgroup.centralizer ({x} : Set G)
  let Cq := Subgroup.centralizer ({q x} : Set (G ⧸ N))
  let φ : Cx →* Cq :=
    { toFun := fun c => ⟨q c.1, Subgroup.mem_centralizer_singleton_iff.mpr (by
        have hc := Subgroup.mem_centralizer_singleton_iff.mp c.2
        change q c.1 * q x = q x * q c.1
        rw [← map_mul, ← map_mul, hc])⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun a b => Subtype.ext (map_mul q a.1 b.1) }
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N y.1
    obtain ⟨n, hnN, hng⟩ := mem_centralizer_quotient_of_coprime_prime N hcop hx (hg.symm ▸ y.2)
    refine ⟨⟨n * g, hng⟩, Subtype.ext ?_⟩
    change q (n * g) = y.1
    have hqn : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hnN
    rw [map_mul, hqn, one_mul, hg]
  have hker_card : Nat.card φ.ker = Nat.card (N ⊓ Cx : Subgroup G) := by
    apply Nat.card_congr
    exact
      { toFun := fun c => ⟨c.1.1, (QuotientGroup.eq_one_iff c.1.1).mp (congrArg Subtype.val c.2), c.1.2⟩
        invFun := fun c => ⟨⟨c.1, c.2.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff c.1).mpr c.2.1)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h1 := φ.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
    hker_card, mul_comm] at h1
  exact h1

private theorem exists_derivedSeries_eq_bot {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : ∃ n, derivedSeries G n = ⊥ := by
  have hanti (k : ℕ) : derivedSeries G (k + 1) ≤ derivedSeries G k := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_le.mpr fun a ha b hb =>
      (derivedSeries G k).mul_mem
        ((derivedSeries G k).mul_mem ((derivedSeries G k).mul_mem ha hb) ((derivedSeries G k).inv_mem ha))
        ((derivedSeries G k).inv_mem hb)
  have hmono : ∀ a b, a ≤ b → derivedSeries G b ≤ derivedSeries G a := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | @step m _ ih => exact (hanti m).trans ih
  by_contra! hall
  have hstrict : ∀ k, Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    intro k
    have hle := Subgroup.card_le_of_le (hanti k)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hstab : derivedSeries G (k + 1) = derivedSeries G k :=
      Subgroup.eq_of_le_of_card_ge (hanti k) heq.ge
    have hconst : ∀ m, derivedSeries G (k + m) = derivedSeries G k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, derivedSeries_succ, ih, ← derivedSeries_succ, hstab]
    have : Nontrivial (derivedSeries G k) := (derivedSeries G k).nontrivial_iff_ne_bot.mpr (hall k)
    obtain ⟨x, hx1⟩ := exists_ne (1 : derivedSeries G k)
    apply not_isSolvable_of_mem_derivedSeries (fun h => hx1 (Subtype.ext h)) _ inferInstance
    intro m
    by_cases hmk : m ≤ k
    · exact hmono m k hmk x.2
    · have : m = k + (m - k) := by omega
      rw [this, hconst (m - k)]
      exact x.2
  have hdec : ∀ k, Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
    intro k
    induction k with
    | zero => simp [derivedSeries_zero]
    | succ k ih =>
      have := hstrict k
      omega
  have hbad := hdec (Nat.card G)
  have hpos : 0 < Nat.card (derivedSeries G (Nat.card G)) := Nat.card_pos
  omega

private theorem exists_abelian_normal_nontrivial_of_solvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  classical
  have hex : ∃ n, derivedSeries G n ≠ ⊥ ∧ derivedSeries G (n + 1) = ⊥ := by
    by_contra! hall
    have hne : ∀ k, derivedSeries G k ≠ ⊥ := fun k => by
      induction k with
      | zero =>
        rw [derivedSeries_zero]
        intro htop
        obtain ⟨x, hx⟩ := exists_ne (1 : G)
        exact hx (by simpa [htop] using Subgroup.mem_top x)
      | succ k ih => exact hall k ih
    obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := G)
    exact hne m hm
  obtain ⟨n, hne, hbot⟩ := hex
  refine ⟨derivedSeries G n, derivedSeries_normal G n, ?_, hne⟩
  exact Subgroup.commutator_self_eq_bot_iff.mp hbot

private theorem normal_centralizer_of_normal {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal] :
    (Subgroup.centralizer (H : Set G)).Normal := by
  constructor
  intro c hc g
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have h1 := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * h * g) (by
    simpa [inv_inv] using hH.conj_mem h hh g⁻¹)
  calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
    _ = g * c * g⁻¹ * h := by group

private theorem card_quotient_normalPPrimeCore_dvd_six_of_three_exact {M : Type*} [Group M]
    [Finite M] [Group.IsSolvable M] (h3 : 3 ∣ Nat.card M) (h9 : ¬ 9 ∣ Nat.card M) :
    haveI := normalPPrimeCore_normal (G := M) Nat.prime_three
    Nat.card (M ⧸ normalPPrimeCore M 3) ∣ 6 := by
  classical
  let L := normalPPrimeCore M 3
  have : L.Normal := normalPPrimeCore_normal Nat.prime_three
  let Mbar := M ⧸ L
  have hLnd : ¬ 3 ∣ Nat.card L := not_dvd_normalPPrimeCore Nat.prime_three
  have hMcard := Subgroup.card_eq_card_quotient_mul_card_subgroup L
  have h3bar : 3 ∣ Nat.card Mbar := (Nat.prime_three.dvd_mul.mp (hMcard ▸ h3)).resolve_right hLnd
  have h9bar : ¬ 9 ∣ Nat.card Mbar := fun hd => h9 (hMcard ▸ dvd_mul_of_dvd_left hd _)
  have hbot : normalPPrimeCore Mbar 3 = ⊥ := normalPPrimeCore_quotient_eq_bot Nat.prime_three
  have : Nontrivial Mbar := Finite.one_lt_card_iff_nontrivial.mp (by
    have := Nat.le_of_dvd Nat.card_pos h3bar; omega)
  obtain ⟨A, hAn, hAc, hAne⟩ := exists_abelian_normal_nontrivial_of_solvable (G := Mbar)
  have h3A : 3 ∣ Nat.card A := by
    by_contra hnd
    have hle : A ≤ normalPPrimeCore Mbar 3 := le_normalPPrimeCore hAn hnd
    rw [hbot] at hle
    exact hAne (le_bot_iff.mp hle)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := A) 3 h3A
  have hp_a0 : IsPGroup 3 (Subgroup.zpowers a0) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha0, pow_one])
  obtain ⟨P3, hP3⟩ := hp_a0.exists_le_sylow
  have hP3char : (P3 : Subgroup A).Characteristic :=
    P3.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
  let S3 : Subgroup Mbar := (P3 : Subgroup A).map A.subtype
  have hS3n : S3.Normal := inferInstance
  have hS3card : Nat.card S3 = 3 := by
    have hS3p : IsPGroup 3 S3 := P3.isPGroup'.map A.subtype
    obtain ⟨k, hk⟩ := hS3p.exists_card_eq
    have h3S : 3 ∣ Nat.card S3 := by
      have := Subgroup.card_dvd_of_le (Subgroup.map_mono (f := A.subtype) hP3)
      rw [show Nat.card ((Subgroup.zpowers a0).map A.subtype) = 3 by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
          Nat.card_zpowers, ha0]] at this
      exact this
    have hk0 : k ≠ 0 := by rintro rfl; rw [hk, pow_zero] at h3S; exact (by decide : ¬ 3 ∣ 1) h3S
    have hklt : k < 2 := by
      by_contra! h2
      have h9S : 9 ∣ Nat.card S3 := by
        rw [hk]; exact (show 3 ^ 2 ∣ 3 ^ k from pow_dvd_pow 3 h2)
      exact h9bar (h9S.trans S3.card_subgroup_dvd_card)
    rw [hk, show k = 1 by omega, pow_one]
  let Cbar := Subgroup.centralizer (S3 : Set Mbar)
  have hCbarn : Cbar.Normal := normal_centralizer_of_normal S3
  have hS3leC : S3 ≤ Cbar := by
    have hS3c : IsMulCommutative S3 := inferInstanceAs (IsMulCommutative ((P3 : Subgroup A).map A.subtype))
    intro s hs
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact setLike_mul_comm ht hs
  -- |Mbar : Cbar| ∣ 2 via conjugation action on S3 (cyclic of order 3).
  let ψ : Mbar →* MulAut S3 :=
    { toFun := fun g => MulAut.conjNormal (H := S3) g
      map_one' := map_one _
      map_mul' := fun g1 g2 => map_mul _ g1 g2 }
  have hkerψ : ψ.ker = Cbar := by
    ext g
    constructor
    · intro hg
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have h1 : MulAut.conjNormal (H := S3) g ⟨s, hs⟩ = ⟨s, hs⟩ := by
        change ψ g ⟨s, hs⟩ = ⟨s, hs⟩
        rw [MonoidHom.mem_ker.mp hg]; rfl
      exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h1)).symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      ext s
      change g * s.1 * g⁻¹ = s.1
      exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg s.1 s.2).symm
  have hidx2 : Cbar.index ∣ 2 := by
    rw [← hkerψ, Subgroup.index_ker]
    have hS3cyc : IsCyclic S3 := isCyclic_of_prime_card hS3card
    have haut : Nat.card (MulAut S3) = 2 := by rw [IsCyclic.card_mulAut, hS3card]; decide
    exact haut ▸ ψ.range.card_subgroup_dvd_card
  -- In Cbar, S3 is central of order 3 and coprime to its index, giving a characteristic 3'-complement B.
  let S3C : Subgroup Cbar := S3.subgroupOf Cbar
  have hS3C_card : Nat.card S3C = 3 := by
    rw [← hS3card]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hS3leC x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hS3C_Z : S3C ≤ Subgroup.center Cbar := by
    intro s hs
    apply Subgroup.mem_center_iff.mpr
    intro c
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 s.1 hs).symm
  have hS3C_n : S3C.Normal := ⟨fun s hs c => by
    have hcs := Subgroup.mem_center_iff.mp (hS3C_Z hs) c
    rwa [hcs, mul_inv_cancel_right]⟩
  have hnd_idx : ¬ 3 ∣ S3C.index := by
    intro h3i
    have h9C : 9 ∣ Nat.card Cbar := by
      rw [← S3C.card_mul_index, hS3C_card]
      exact Nat.mul_dvd_mul_left 3 h3i
    exact h9bar (h9C.trans Cbar.card_subgroup_dvd_card)
  have hcop : (Nat.card S3C).Coprime S3C.index := by
    rw [hS3C_card]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hnd_idx
  obtain ⟨B, hB⟩ := Subgroup.exists_right_complement'_of_coprime (N := S3C) hcop
  have hBcard : Nat.card B = S3C.index := hB.symm.index_eq_card.symm
  have hBnd : ¬ 3 ∣ Nat.card B := hBcard ▸ hnd_idx
  have hBchar : ∀ c : Cbar, c ∈ B ↔ c ^ Nat.card B = 1 := by
    intro c
    constructor
    · intro hc
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hc⟩ : B)))
    · intro hc
      obtain ⟨⟨s, b⟩, hsb⟩ := hB.2 c
      change s.1 * b.1 = c at hsb
      have hcomm : Commute s.1 b.1 := (Subgroup.mem_center_iff.mp (hS3C_Z s.2) b.1).symm
      have hbpow : b.1 ^ Nat.card B = 1 := congrArg Subtype.val (pow_card_eq_one' (x := b))
      have hspow : s.1 ^ Nat.card B = 1 := by
        have h1 : (s.1 * b.1) ^ Nat.card B = 1 := hsb.symm ▸ hc
        rw [hcomm.mul_pow, hbpow, mul_one] at h1
        exact h1
      have hs3 : s.1 ^ 3 = 1 := by
        have hpow : s ^ Nat.card S3C = 1 := pow_card_eq_one' (x := s)
        rw [hS3C_card] at hpow
        exact congrArg Subtype.val hpow
      have hs1 : s.1 = 1 := by
        have hd1 : orderOf s.1 ∣ 3 := orderOf_dvd_of_pow_eq_one hs3
        have hd2 : orderOf s.1 ∣ Nat.card B := orderOf_dvd_of_pow_eq_one hspow
        have hd : orderOf s.1 ∣ Nat.gcd 3 (Nat.card B) := Nat.dvd_gcd hd1 hd2
        have hgc : Nat.gcd 3 (Nat.card B) = 1 := Nat.prime_three.coprime_iff_not_dvd.mpr hBnd
        rw [hgc] at hd
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
      rw [← hsb, hs1, one_mul]
      exact b.2
  let BM : Subgroup Mbar := B.map Cbar.subtype
  have hBMn : BM.Normal := by
    constructor
    rintro _ ⟨b, hb, rfl⟩ g
    refine ⟨⟨g * b.1 * g⁻¹, hCbarn.conj_mem b.1 b.2 g⟩, ?_, rfl⟩
    change (⟨g * b.1 * g⁻¹, hCbarn.conj_mem b.1 b.2 g⟩ : Cbar) ∈ B
    rw [hBchar]
    apply Subtype.ext
    change (g * b.1 * g⁻¹) ^ Nat.card B = 1
    rw [conj_pow, show b.1 ^ Nat.card B = 1 from congrArg Subtype.val ((hBchar b).mp hb),
      mul_one, mul_inv_cancel]
  have hBMnd : ¬ 3 ∣ Nat.card BM := by
    have hBMcard : Nat.card BM = Nat.card B :=
      Nat.card_congr (Subgroup.equivMapOfInjective B Cbar.subtype Subtype.val_injective).symm.toEquiv
    rwa [hBMcard]
  have hBMbot : BM = ⊥ := le_bot_iff.mp ((le_normalPPrimeCore hBMn hBMnd).trans_eq hbot)
  have hB1 : Nat.card B = 1 := by
    have hBMcard : Nat.card B = Nat.card BM :=
      Nat.card_congr (Subgroup.equivMapOfInjective B Cbar.subtype Subtype.val_injective).toEquiv
    rw [hBMcard, hBMbot, Subgroup.card_bot]
  have hCcard : Nat.card Cbar = 3 := by
    rw [← S3C.card_mul_index, hS3C_card, ← hBcard, hB1, mul_one]
  rw [← Cbar.card_mul_index, hCcard]
  exact Nat.mul_dvd_mul_left 3 hidx2

private theorem centralizer_fitting_le_of_two_three_five {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 ∨ p = 5)
    (hO2 : normalPCore G 2 = ⊥) :
    Subgroup.centralizer ((normalPCore G 3 ⊔ normalPCore G 5 : Subgroup G) : Set G) ≤
      normalPCore G 3 ⊔ normalPCore G 5 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let U := normalPCore G 3
  let V := normalPCore G 5
  have : U.Normal := normalPCore_normal 3
  have : V.Normal := normalPCore_normal 5
  let F := U ⊔ V
  have : F.Normal := normal_sup_of_normal U V
  let C := Subgroup.centralizer (F : Set G)
  have : C.Normal := normal_centralizer_of_normal F
  by_contra hnot
  let qF := QuotientGroup.mk' F
  let Cbar := C.map qF
  have : Cbar.Normal := Subgroup.Normal.map ‹_› qF (QuotientGroup.mk'_surjective F)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have h1 : qF c = 1 := by
      have : qF c ∈ Cbar := ⟨c, hc, rfl⟩
      rwa [hbot] at this
    exact (QuotientGroup.eq_one_iff c).mp h1
  have : Nontrivial Cbar := Cbar.nontrivial_iff_ne_bot.mpr hCbar_ne
  obtain ⟨A0, _, hA0c, hA0ne⟩ : ∃ A0 : Subgroup Cbar, A0.Characteristic ∧ IsMulCommutative A0 ∧ A0 ≠ ⊥ := by
    have hex : ∃ n, derivedSeries Cbar n ≠ ⊥ ∧ derivedSeries Cbar (n + 1) = ⊥ := by
      by_contra! hall
      have hne : ∀ k, derivedSeries Cbar k ≠ ⊥ := fun k => by
        induction k with
        | zero =>
          rw [derivedSeries_zero]
          intro htop
          obtain ⟨x, hx⟩ := exists_ne (1 : Cbar)
          exact hx (by simpa [htop] using Subgroup.mem_top x)
        | succ k ih => exact hall k ih
      obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := Cbar)
      exact hne m hm
    obtain ⟨n, hne, hbot⟩ := hex
    refine ⟨derivedSeries Cbar n, inferInstance, ?_, hne⟩
    exact Subgroup.commutator_self_eq_bot_iff.mp hbot
  let Abar : Subgroup (G ⧸ F) := A0.map Cbar.subtype
  have : Abar.Normal := inferInstance
  have : IsMulCommutative Abar := inferInstanceAs (IsMulCommutative (A0.map Cbar.subtype))
  have hAbar_ne : Abar ≠ ⊥ := by
    intro hb
    apply hA0ne
    rw [eq_bot_iff]
    intro x hx
    have : (x : G ⧸ F) ∈ Abar := ⟨x, hx, rfl⟩
    rw [hb] at this
    exact Subtype.ext this
  have hAbar_gt1 : 1 < Nat.card Abar := Abar.one_lt_card_iff_ne_bot.mpr hAbar_ne
  obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hAbar_gt1.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := Abar) p hpA
  have hp_a0 : IsPGroup p (Subgroup.zpowers a0) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha0, pow_one])
  obtain ⟨Pp, hPp⟩ := hp_a0.exists_le_sylow
  have hPp_char : (Pp : Subgroup Abar).Characteristic :=
    Pp.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
  let Pbar : Subgroup (G ⧸ F) := (Pp : Subgroup Abar).map Abar.subtype
  have : Pbar.Normal := inferInstance
  have hPbar_p : IsPGroup p Pbar := Pp.isPGroup'.map Abar.subtype
  have hPbar_ne : Pbar ≠ ⊥ := by
    intro hb
    have hmem : (a0 : G ⧸ F) ∈ Pbar := ⟨a0, hPp (Subgroup.mem_zpowers a0), rfl⟩
    rw [hb] at hmem
    have h1 : a0 = 1 := Subtype.ext hmem
    rw [h1, orderOf_one] at ha0
    exact hp.ne_one ha0.symm
  have hPbar_leC : Pbar ≤ Cbar := by
    rintro _ ⟨a, _, rfl⟩
    obtain ⟨c, _, hc⟩ := a.2
    change (a : G ⧸ F) ∈ Cbar
    rw [← hc]
    exact c.2
  let D : Subgroup G := Pbar.comap qF ⊓ C
  have : D.Normal := Subgroup.normal_inf_normal _ _
  have hDmap : D.map qF = Pbar := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩; exact hd.1
    · intro y hy
      obtain ⟨c, hcC, rfl⟩ := hPbar_leC hy
      exact ⟨c, ⟨hy, hcC⟩, rfl⟩
  let KDF : Subgroup D := F.subgroupOf D
  have hKDF_Z : KDF ≤ Subgroup.center D := by
    intro d hd
    apply Subgroup.mem_center_iff.mpr
    intro e
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp e.2.2 d.1 hd).symm
  have hKDF_comm : ∀ a ∈ KDF, ∀ b ∈ KDF, a * b = b * a := fun a ha b _ =>
    (Subgroup.mem_center_iff.mp (hKDF_Z ha) b).symm
  let R : Subgroup D :=
    { carrier := {d | d ∈ KDF ∧ (orderOf d).Coprime p}
      one_mem' := ⟨KDF.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨KDF.mul_mem ha.1 hb.1, ?_⟩
        have hcomm : Commute a b := hKDF_comm a ha.1 b hb.1
        exact (ha.2.mul_left hb.2).coprime_dvd_left (hcomm.orderOf_mul_dvd_mul_orderOf)
      inv_mem' := fun {a} ha => ⟨KDF.inv_mem ha.1, by rw [orderOf_inv]; exact ha.2⟩ }
  have hRZ : R ≤ Subgroup.center D := fun r hr => hKDF_Z hr.1
  have hRn : R.Normal := ⟨fun r hr d => by
    have hdr := Subgroup.mem_center_iff.mp (hRZ hr) d
    rwa [hdr, mul_inv_cancel_right]⟩
  have hRcop : (Nat.card R).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpR
    obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := R) p hpR
    have hcop_r : (orderOf (r : D)).Coprime p := r.2.2
    rw [Subgroup.orderOf_coe, hr] at hcop_r
    have hp1 : p = 1 := by simpa [Nat.Coprime] using hcop_r
    exact hp.ne_one hp1
  have hDR_p : IsPGroup p (D ⧸ R) := by
    rw [IsPGroup.iff_orderOf]
    intro y
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective R y
    have hqd : qF d.1 ∈ Pbar := d.2.1
    obtain ⟨k, hk⟩ := hPbar_p.exists_card_eq
    have hd_pk : d ^ p ^ k ∈ KDF := by
      change (d ^ p ^ k).1 ∈ F
      rw [Subgroup.coe_pow]
      apply (QuotientGroup.eq_one_iff _).mp
      change qF (d.1 ^ p ^ k) = 1
      rw [map_pow, ← hk]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨qF d.1, hqd⟩ : Pbar)))
    let w : D := d ^ p ^ k
    let r := (orderOf w).factorization p
    have hpr_dvd : p ^ r ∣ orderOf w := Nat.ordProj_dvd (orderOf w) p
    let m := orderOf w / p ^ r
    have hm_cop : m.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp (orderOf_pos w).ne'
    have hwm : orderOf (w ^ p ^ r) = m := by
      rw [orderOf_pow_of_dvd (pow_ne_zero r hp.ne_zero) hpr_dvd]
    have hwR : w ^ p ^ r ∈ R := ⟨KDF.pow_mem hd_pk _, hwm.symm ▸ hm_cop⟩
    have hpow1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = 1 := by
      have h1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = QuotientGroup.mk' R (w ^ p ^ r) := by
        rw [pow_add, pow_mul, ← map_pow, ← map_pow]
      rw [h1]
      exact (QuotientGroup.eq_one_iff _).mpr hwR
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow1)
    exact ⟨e, he⟩
  have hRidx_cop : (Nat.card R).Coprime R.index := by
    obtain ⟨e, he⟩ := hDR_p.exists_card_eq
    change (Nat.card R).Coprime (Nat.card (D ⧸ R))
    rw [he]
    exact hRcop.pow_right e
  obtain ⟨S, hS⟩ := Subgroup.exists_right_complement'_of_coprime (N := R) hRidx_cop
  have hScard : Nat.card S = R.index := hS.symm.index_eq_card.symm
  have hSp : IsPGroup p S := by
    obtain ⟨e, he⟩ := hDR_p.exists_card_eq
    exact IsPGroup.of_card (hScard.trans he)
  have hSchar : ∀ d : D, d ∈ S ↔ d ^ Nat.card S = 1 := by
    intro d
    constructor
    · intro hd
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨d, hd⟩ : S)))
    · intro hd
      obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 d
      change r.1 * s.1 = d at hrs
      have hcomm : Commute r.1 s.1 := (Subgroup.mem_center_iff.mp (hRZ r.2) s.1).symm
      have hspow : s.1 ^ Nat.card S = 1 := congrArg Subtype.val (pow_card_eq_one' (x := s))
      have hrpow : r.1 ^ Nat.card S = 1 := by
        have h1 : (r.1 * s.1) ^ Nat.card S = 1 := hrs.symm ▸ hd
        rw [hcomm.mul_pow, hspow, mul_one] at h1
        exact h1
      have hrR : r.1 ^ Nat.card R = 1 := congrArg Subtype.val (pow_card_eq_one' (x := r))
      have hr1 : r.1 = 1 := by
        have hd1 : orderOf r.1 ∣ Nat.card R := orderOf_dvd_of_pow_eq_one hrR
        have hd2 : orderOf r.1 ∣ Nat.card S := orderOf_dvd_of_pow_eq_one hrpow
        have hd0 : orderOf r.1 ∣ Nat.gcd (Nat.card R) (Nat.card S) := Nat.dvd_gcd hd1 hd2
        rw [hScard, show Nat.gcd (Nat.card R) R.index = 1 from hRidx_cop] at hd0
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0)
      rw [← hrs, hr1, one_mul]
      exact s.2
  let SG : Subgroup G := S.map D.subtype
  have hSGn : SG.Normal := by
    constructor
    rintro _ ⟨s, hs, rfl⟩ g
    refine ⟨⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩, ?_, rfl⟩
    change (⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩ : D) ∈ S
    rw [hSchar]
    apply Subtype.ext
    change (g * s.1 * g⁻¹) ^ Nat.card S = 1
    rw [conj_pow, show s.1 ^ Nat.card S = 1 from congrArg Subtype.val ((hSchar s).mp hs),
      mul_one, mul_inv_cancel]
  have hSGp : IsPGroup p SG := hSp.map D.subtype
  have hpG : p ∣ Nat.card G :=
    hpA.trans (Abar.card_subgroup_dvd_card.trans F.card_quotient_dvd_card)
  have hSG_leF : SG ≤ F := by
    rcases hprimes p hp hpG with rfl | rfl | rfl
    · have hle := le_normalPCore hSGn hSGp
      rw [hO2] at hle
      exact le_trans hle bot_le
    · exact (le_normalPCore hSGn hSGp).trans le_sup_left
    · exact (le_normalPCore hSGn hSGp).trans le_sup_right
  have hD_leF : D ≤ F := by
    intro d hd
    obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 ⟨d, hd⟩
    have hval : r.1.1 * s.1.1 = d := congrArg Subtype.val hrs
    rw [← hval]
    exact F.mul_mem r.2.1 (hSG_leF ⟨s.1, s.2, rfl⟩)
  apply hPbar_ne
  rw [← hDmap, eq_bot_iff]
  rintro _ ⟨d, hd, rfl⟩
  exact (QuotientGroup.eq_one_iff d).mpr (hD_leF hd)

private theorem no_v4_action_of_fpf_three {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (hVodd : ¬ 2 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {y e1 : H} (hy3 : y ^ 3 = 1) (hCy : ∀ v : V, act y v = v → v = 1)
    (he1_ne : e1 ≠ 1) (he1_sq : e1 ^ 2 = 1)
    (hcomm : Commute e1 (y * e1 * y⁻¹))
    (hprod : e1 * (y * e1 * y⁻¹) * (y ^ 2 * e1 * (y ^ 2)⁻¹) = 1) : False := by
  let e2 : H := y * e1 * y⁻¹
  let e3 : H := y ^ 2 * e1 * (y ^ 2)⁻¹
  have he2_sq : e2 ^ 2 = 1 := by
    dsimp [e2]; rw [conj_pow, he1_sq, mul_one, mul_inv_cancel]
  have he3_sq : e3 ^ 2 = 1 := by
    dsimp [e3]; rw [conj_pow, he1_sq, mul_one, mul_inv_cancel]
  have he3_eq : e3 = e1 * e2 := by
    have h1 : e1 * e2 * e3 = 1 := hprod
    have h2 : e3 = (e1 * e2)⁻¹ := eq_inv_of_mul_eq_one_right h1
    have h3 : (e1 * e2) ^ 2 = 1 := by rw [hcomm.mul_pow, he1_sq, he2_sq, one_mul]
    rw [h2]
    exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using h3)
  have hcomm12 : e1 * e2 = e2 * e1 := hcomm.eq
  have hcomm13 : Commute e1 e3 := by rw [he3_eq]; exact Commute.mul_right (Commute.refl e1) hcomm
  have hcomm23 : Commute e2 e3 := by rw [he3_eq]; exact Commute.mul_right hcomm.symm (Commute.refl e2)
  have hy_e1 : y * e1 * y⁻¹ = e2 := rfl
  have hy_e2 : y * e2 * y⁻¹ = e3 := by dsimp [e2, e3]; rw [pow_two]; group
  have hy_e3 : y * e3 * y⁻¹ = e1 := by
    dsimp [e3]
    have h1 : y * (y ^ 2 * e1 * (y ^ 2)⁻¹) * y⁻¹ = y ^ 3 * e1 * (y ^ 3)⁻¹ := by
      rw [show y ^ 3 = y * y ^ 2 by rw [pow_succ']]; group
    rw [h1, hy3]; group
  have hsq_eq_one (v : V) (hv : v ^ 2 = 1) : v = 1 := by
    have hd1 := orderOf_dvd_of_pow_eq_one hv
    have hd2 := orderOf_dvd_natCard v
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h2
    · exact orderOf_eq_one_iff.mp h1
    · exact (hVodd (h2 ▸ hd2)).elim
  have he1_fix_all : ∀ v : V, act e3 v = v := by
    intro v
    have h1 (u : V) : u * act e1 u = act e2 u * act e3 u := by
      let u1 : V := u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹
      have act_mul (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
      have act_sq (a : H) (ha : a ^ 2 = 1) (z : V) : act a (act a z) = z := by
        rw [← act_mul, ← pow_two, ha, map_one]; rfl
      have act_e1_e2 (z : V) : act e1 (act e2 z) = act e3 z := by
        rw [← act_mul, ← he3_eq]
      have act_e1_e3 (z : V) : act e1 (act e3 z) = act e2 z := by
        rw [← act_mul, he3_eq, ← mul_assoc, ← pow_two, he1_sq, one_mul]
      have act_e2_e1 (z : V) : act e2 (act e1 z) = act e3 z := by
        rw [← act_mul, ← hcomm12, ← he3_eq]
      have act_e2_e3 (z : V) : act e2 (act e3 z) = act e1 z := by
        have h : e2 * e3 = e1 := by
          calc e2 * e3 = e2 * (e1 * e2) := by rw [he3_eq]
            _ = e2 * (e2 * e1) := by rw [hcomm12]
            _ = e2 ^ 2 * e1 := by rw [← mul_assoc, pow_two]
            _ = e1 := by rw [he2_sq, one_mul]
        rw [← act_mul, h]
      have act_e3_e1 (z : V) : act e3 (act e1 z) = act e2 z := by
        rw [← act_mul, ← hcomm13.eq, he3_eq, ← mul_assoc, ← pow_two, he1_sq, one_mul]
      have act_e3_e2 (z : V) : act e3 (act e2 z) = act e1 z := by
        rw [← act_mul, ← hcomm23.eq, act_mul, act_e2_e3]
      have hu1_e1 : act e1 u1 = u1 := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e1 he1_sq, act_e1_e2, act_e1_e3]
        ac_rfl
      have hu1_e2 : act e2 u1 = u1⁻¹ := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e2 he2_sq, act_e2_e1, act_e2_e3, mul_inv_rev, inv_inv]
        ac_rfl
      have hu1_e3 : act e3 u1 = u1⁻¹ := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e3 he3_sq, act_e3_e1, act_e3_e2, mul_inv_rev, inv_inv]
        ac_rfl
      have hsum : u1 * act y u1 * act (y ^ 2) u1 = 1 := by
        apply hCy
        simp only [map_mul, ← act_mul, show y * y = y ^ 2 from (pow_two y).symm,
          show y * y ^ 2 = y ^ 3 from (pow_succ' y 2).symm, hy3, map_one, MulAut.one_apply]
        ac_rfl
      have hyi : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy3])
      have hy2i : (y ^ 2)⁻¹ = y := by rw [← hyi, inv_inv]
      have he1y : e1 * y = y * e3 := by
        calc e1 * y = y * (y⁻¹ * e1 * y) := by group
          _ = y * (y ^ 2 * e1 * (y ^ 2)⁻¹) := by rw [hyi, hy2i]
          _ = y * e3 := rfl
      have he1y2 : e1 * y ^ 2 = y ^ 2 * e2 := by
        calc e1 * y ^ 2 = y ^ 2 * ((y ^ 2)⁻¹ * e1 * y ^ 2) := by group
          _ = y ^ 2 * (y * e1 * y⁻¹) := by rw [hy2i, ← hyi]
          _ = y ^ 2 * e2 := rfl
      have hsum2 : u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹ = 1 := by
        have h0 := congrArg (act e1) hsum
        rw [map_one, map_mul, map_mul, hu1_e1, ← act_mul, he1y, act_mul, hu1_e3, map_inv,
          ← act_mul, he1y2, act_mul, hu1_e2, map_inv] at h0
        exact h0
      have hu1sq : u1 ^ 2 = 1 := by
        have hmul : (u1 * act y u1 * act (y ^ 2) u1) *
            (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) = 1 := by
          rw [hsum, hsum2, one_mul]
        rw [pow_two]
        calc u1 * u1
            = (u1 * u1) * (act y u1 * (act y u1)⁻¹) * (act (y ^ 2) u1 * (act (y ^ 2) u1)⁻¹) := by
              rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
          _ = (u1 * act y u1 * act (y ^ 2) u1) * (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) := by ac_rfl
          _ = 1 := hmul
      have hu1_1 : u1 = 1 := hsq_eq_one u1 hu1sq
      dsimp [u1] at hu1_1
      calc u * act e1 u
          = (u * act e1 u) * ((act e2 u)⁻¹ * act e2 u) * ((act e3 u)⁻¹ * act e3 u) := by
            rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
        _ = (u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹) * (act e2 u * act e3 u) := by ac_rfl
        _ = 1 * (act e2 u * act e3 u) := by rw [hu1_1]
        _ = act e2 u * act e3 u := one_mul _
    have ha := h1 v
    have hb : v * act e2 v = act e3 v * act e1 v := by
      have h0 := congrArg (act y) (h1 (act y⁻¹ v))
      have act_mul (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
      rw [map_mul, map_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul,
        ← act_mul] at h0
      have hy1 : y * y⁻¹ = 1 := mul_inv_cancel y
      have hy2 : y * e1 * y⁻¹ = e2 := rfl
      rw [hy1, hy2, hy_e2, hy_e3, map_one, MulAut.one_apply] at h0
      exact h0
    have hsq : (v * (act e3 v)⁻¹) ^ 2 = 1 := by
      have hmul : (v * act e1 v) * (v * act e2 v) = (act e2 v * act e3 v) * (act e3 v * act e1 v) := by
        rw [ha, hb]
      have hv2 : v ^ 2 = (act e3 v) ^ 2 := by
        apply mul_right_cancel (b := act e1 v * act e2 v)
        rw [pow_two, pow_two]
        calc v * v * (act e1 v * act e2 v) = (v * act e1 v) * (v * act e2 v) := by ac_rfl
          _ = (act e2 v * act e3 v) * (act e3 v * act e1 v) := hmul
          _ = act e3 v * act e3 v * (act e1 v * act e2 v) := by ac_rfl
      rw [mul_pow, inv_pow, hv2, mul_inv_cancel]
    exact (mul_inv_eq_one.mp (hsq_eq_one _ hsq)).symm
  have he3_one : e3 = 1 := hfaith (by
    ext v
    rw [map_one, MulAut.one_apply]
    exact he1_fix_all v)
  apply he1_ne
  rw [← hy_e3, he3_one, mul_one, mul_inv_cancel]

end GroupTools

section CentralizerSix

private theorem not_five_dvd_card_centralizer_order_three {G : Type} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) {x y t : G}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 6)
    (hoy : orderOf y = 3) (hot : orderOf t = 2) (hyt : Commute y t)
    (hCx_eq : Subgroup.centralizer ({x} : Set G) =
      Subgroup.centralizer ({y} : Set G) ⊓ Subgroup.centralizer ({t} : Set G))
    (h4y : ¬ 4 ∣ Nat.card (Subgroup.centralizer ({y} : Set G))) :
    ¬ 5 ∣ Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  classical
  let Cy := Subgroup.centralizer ({y} : Set G)
  let Cx := Subgroup.centralizer ({x} : Set G)
  have ht2 : t ^ 2 = 1 := hot ▸ pow_orderOf_eq_one t
  have hy3 : y ^ 3 = 1 := hoy ▸ pow_orderOf_eq_one y
  have htCy : t ∈ Cy := Subgroup.mem_centralizer_singleton_iff.mpr hyt.eq.symm
  have hyCy : y ∈ Cy := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let tCy : Cy := ⟨t, htCy⟩
  let yCy : Cy := ⟨y, hyCy⟩
  have hotCy : orderOf tCy = 2 := (Subgroup.orderOf_mk _ _).trans hot
  have hoyCy : orderOf yCy = 3 := (Subgroup.orderOf_mk _ _).trans hoy
  have hp_tCy : IsPGroup 2 (Subgroup.zpowers tCy) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hotCy, pow_one])
  obtain ⟨P2y, hP2y⟩ := hp_tCy.exists_le_sylow
  have hP2y_card : Nat.card (P2y : Subgroup Cy) = 2 := by
    obtain ⟨n, hn⟩ := P2y.isPGroup'.exists_card_eq
    have hd : 2 ^ n ∣ Nat.card Cy := hn ▸ P2y.1.card_subgroup_dvd_card
    have hge : 2 ≤ 2 ^ n := by
      have := Subgroup.card_le_of_le hP2y
      rwa [Nat.card_zpowers, hotCy, hn] at this
    have hn0 : n ≠ 0 := by rintro rfl; simp at hge
    have hnlt : n < 2 := by
      by_contra! h2
      exact h4y ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
    rw [hn, show n = 1 by omega, pow_one]
  have htCy1 : tCy ≠ 1 := fun he => by rw [he, orderOf_one] at hotCy; omega
  obtain ⟨Ky, hKyn, hKycomp, hKydecomp⟩ :=
    exists_normal_complement_of_sylow_card_two P2y hP2y_card (hP2y (Subgroup.mem_zpowers tCy)) htCy1
  have hCy_card : Nat.card Cy = Nat.card Ky * 2 := by
    have hidx : Ky.index = Nat.card (P2y : Subgroup Cy) := hKycomp.symm.index_eq_card
    rw [← Ky.card_mul_index, hidx, hP2y_card]
  have hKy_odd : ¬ 2 ∣ Nat.card Ky := fun h2 => h4y (by rw [hCy_card]; exact Nat.mul_dvd_mul_right h2 2)
  have hyKy : yCy ∈ Ky := by
    rcases hKydecomp yCy with ⟨k, hk, rfl | he⟩
    · exact hk
    · exfalso
      have h3 : (k * tCy) ^ 3 = 1 := by rw [← he]; exact Subtype.ext hy3
      let qKy := QuotientGroup.mk' Ky
      have hq3 : (qKy tCy) ^ 3 = 1 := by
        have h1 := congrArg qKy h3
        have hqk : qKy k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
        rw [map_pow, map_mul, hqk, one_mul, map_one] at h1
        exact h1
      have hq2 : (qKy tCy) ^ 2 = 1 := by
        rw [← map_pow, show tCy ^ 2 = 1 from Subtype.ext ht2, map_one]
      have hq1 : qKy tCy = 1 := by
        calc qKy tCy = (qKy tCy) ^ 3 * ((qKy tCy) ^ 2)⁻¹ := by group
          _ = 1 := by rw [hq3, hq2]; group
      have htKy : tCy ∈ Ky := (QuotientGroup.eq_one_iff tCy).mp hq1
      have h2K : 2 ∣ Nat.card Ky := by
        have := orderOf_dvd_natCard (⟨tCy, htKy⟩ : Ky)
        rwa [Subgroup.orderOf_mk, hotCy] at this
      exact hKy_odd h2K
  have hCKy_t : ∀ k : Ky, tCy * k.1 * tCy⁻¹ = k.1 → k.1 ∈ Subgroup.zpowers yCy := by
    intro k hk
    let CKt : Subgroup Ky :=
      { carrier := {u | tCy * u.1 * tCy⁻¹ = u.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change tCy * (a.1 * b.1) * tCy⁻¹ = a.1 * b.1
          calc tCy * (a.1 * b.1) * tCy⁻¹ = (tCy * a.1 * tCy⁻¹) * (tCy * b.1 * tCy⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change tCy * a.1⁻¹ * tCy⁻¹ = a.1⁻¹
          calc tCy * a.1⁻¹ * tCy⁻¹ = (tCy * a.1 * tCy⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    have hCKt_dvd6 : Nat.card CKt ∣ 6 := by
      let φ : CKt →* Cx :=
        { toFun := fun u => ⟨u.1.1.1, by
            dsimp only [Cx]; rw [hCx_eq]
            exact ⟨u.1.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
              (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val u.2)).symm⟩⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b he => by
        have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext (Subtype.ext hval))
      rw [← hc, ← Nat.card_congr (Equiv.ofInjective φ hinj).symm]
      exact (MonoidHom.range φ).card_subgroup_dvd_card
    have hCKt_odd : ¬ 2 ∣ Nat.card CKt := fun h2 => hKy_odd (h2.trans CKt.card_subgroup_dvd_card)
    have hCKt_dvd3 : Nat.card CKt ∣ 3 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hCKt_odd).symm.dvd_of_dvd_mul_left hCKt_dvd6
    let yKy : Ky := ⟨yCy, hyKy⟩
    have hyCKt : yKy ∈ CKt := Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hyt.eq.symm)
    have hCKt_eq : CKt = Subgroup.zpowers yKy :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyCKt) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hoyCy]
        exact Nat.le_of_dvd (by decide) hCKt_dvd3)).symm
    obtain ⟨i, hi⟩ := (hCKt_eq ▸ hk : k ∈ Subgroup.zpowers yKy)
    exact ⟨i, congrArg Subtype.val hi⟩
  let YKy : Subgroup Ky := Subgroup.zpowers ⟨yCy, hyKy⟩
  have hYKy_Z : YKy ≤ Subgroup.center Ky := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr; intro k
    exact Subtype.ext (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp k.1.2)))
  have hYKy_n : YKy.Normal := ⟨fun a ha k => by
    have hka := Subgroup.mem_center_iff.mp (hYKy_Z ha) k
    rwa [hka, mul_inv_cancel_right]⟩
  have hKy_quot_comm : ∀ a b : Ky ⧸ YKy, a * b = b * a := by
    let τK : MulAut Ky := MulAut.conjNormal (H := Ky) tCy
    have hτK2 (k : Ky) : τK (τK k) = k := by
      apply Subtype.ext
      change tCy * (tCy * k.1 * tCy⁻¹) * tCy⁻¹ = k.1
      have h1 : tCy * (tCy * k.1 * tCy⁻¹) * tCy⁻¹ = tCy ^ 2 * k.1 * (tCy ^ 2)⁻¹ := by
        rw [pow_two]; group
      rw [h1, show tCy ^ 2 = 1 from Subtype.ext ht2]; group
    have hτK_Y : ∀ a ∈ YKy, τK a = a := by
      rintro a ⟨i, rfl⟩
      rw [map_zpow]; congr 1
      exact Subtype.ext (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hyt.eq.symm))
    let qY := QuotientGroup.mk' YKy
    have hker_le : YKy ≤ (qY.comp τK.toMonoidHom).ker := fun a ha => by
      change qY (τK a) = 1; rw [hτK_Y a ha]; exact (QuotientGroup.eq_one_iff a).mpr ha
    let τQ_hom : (Ky ⧸ YKy) →* (Ky ⧸ YKy) := QuotientGroup.lift YKy (qY.comp τK.toMonoidHom) hker_le
    have hτQ2 (u : Ky ⧸ YKy) : τQ_hom (τQ_hom u) = u := by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective YKy u
      change qY (τK (τK k)) = qY k; rw [hτK2]
    let τQ : MulAut (Ky ⧸ YKy) :=
      { toFun := τQ_hom, invFun := τQ_hom, left_inv := hτQ2, right_inv := hτQ2
        map_mul' := τQ_hom.map_mul }
    have hfpf : ∀ u : Ky ⧸ YKy, τQ u = u → u = 1 := by
      intro u hu
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective YKy u
      have hmem : k⁻¹ * τK k ∈ YKy := (QuotientGroup.eq_one_iff _).mp (by
        change qY (k⁻¹ * τK k) = 1
        rw [map_mul, map_inv, show qY (τK k) = qY k from hu, inv_mul_cancel])
      let z : Ky := k⁻¹ * τK k
      have hz_fix : τK z = z := hτK_Y z hmem
      have hk_eq : τK k = k * z := by dsimp [z]; group
      have hz2 : z ^ 2 = 1 := by
        have h1 : k = τK (τK k) := (hτK2 k).symm
        rw [hk_eq, map_mul, hk_eq, hz_fix, mul_assoc, ← pow_two] at h1
        exact mul_left_cancel (a := k) (by simpa using h1.symm)
      have hz3 : z ^ 3 = 1 := by
        obtain ⟨i, hi⟩ := hmem
        dsimp only [z]
        rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          show (⟨yCy, hyKy⟩ : Ky) ^ 3 = 1 from Subtype.ext (Subtype.ext hy3), one_zpow]
      have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
        _ = 1 := by rw [hz3, hz2]; group
      have hfix : tCy * k.1 * tCy⁻¹ = k.1 := congrArg Subtype.val (show τK k = k by rw [hk_eq, hz1, mul_one])
      obtain ⟨i, hi⟩ := hCKy_t k hfix
      exact (QuotientGroup.eq_one_iff k).mpr ⟨i, Subtype.ext hi⟩
    exact (inv_of_fpf_involution τQ hτQ2 hfpf).2
  intro h5
  have h5K : 5 ∣ Nat.card Ky := by
    rw [hCy_card] at h5
    exact (Nat.prime_five.dvd_mul.mp h5).resolve_right (by decide)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := Ky) 5 h5K
  have hs_central (u : Ky) (hu : orderOf u = 5) (k : Ky) : k * u = u * k := by
    let qY := QuotientGroup.mk' YKy
    have hcommQ : qY (k * u * k⁻¹ * u⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hKy_quot_comm (qY k) (qY u)]; group
    have hzY : k * u * k⁻¹ * u⁻¹ ∈ YKy := (QuotientGroup.eq_one_iff _).mp hcommQ
    let z := k * u * k⁻¹ * u⁻¹
    have hcz_u : Commute u z := Subgroup.mem_center_iff.mp (hYKy_Z hzY) u
    have hku : k * u * k⁻¹ = u * z := by
      calc k * u * k⁻¹ = z * u := by dsimp [z]; group
        _ = u * z := hcz_u.eq.symm
    have hz5 : z ^ 5 = 1 := by
      have h1 : (k * u * k⁻¹) ^ 5 = 1 := by
        rw [conj_pow, show u ^ 5 = 1 from hu ▸ pow_orderOf_eq_one u, mul_one, mul_inv_cancel]
      rw [hku, hcz_u.mul_pow, show u ^ 5 = 1 from hu ▸ pow_orderOf_eq_one u, one_mul] at h1
      exact h1
    have hz3 : z ^ 3 = 1 := by
      obtain ⟨i, hi⟩ := hzY
      dsimp only [z]
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (⟨yCy, hyKy⟩ : Ky) ^ 3 = 1 from Subtype.ext (Subtype.ext hy3), one_zpow]
    have hz1 : z = 1 := by
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz5) (orderOf_dvd_of_pow_eq_one hz3)
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by simpa using hd))
    exact mul_inv_eq_iff_eq_mul.mp (by rw [hku, hz1, mul_one])
  have hs2_ord : orderOf (s.1 ^ 2) = 5 := by
    have ho : orderOf s.1 = 5 := (Subgroup.orderOf_coe s).trans hs
    rw [orderOf_pow, ho]; decide
  have hzpow_eq : Subgroup.zpowers s.1 = Subgroup.zpowers (s.1 ^ 2) := by
    apply le_antisymm
    · apply Subgroup.zpowers_le.mpr
      refine ⟨(3 : ℕ), ?_⟩
      dsimp only
      rw [zpow_natCast, ← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
        show s.1 ^ 5 = 1 from (Subgroup.orderOf_coe s).trans hs ▸ pow_orderOf_eq_one s.1, one_mul]
    · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers s.1 2)
  have hconj_s : IsConj s.1 (s.1 ^ 2) :=
    isConj_in_centralizer_of_coprime h (by rw [hoy, Subgroup.orderOf_coe, hs]; decide)
      (by rw [hoy, hs2_ord]; decide) (by rw [centralizer_singleton_eq_of_zpowers_eq hzpow_eq])
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj_s
  rcases hKydecomp g with ⟨k, hk, hgk | hgk⟩
  · rw [hgk] at hg
    have hcomm : k * s.1 = s.1 * k := congrArg Subtype.val (hs_central s hs ⟨k, hk⟩)
    rw [hcomm, mul_inv_cancel_right] at hg
    have hs1 : s.1 = 1 := mul_left_cancel (a := s.1) (by simpa [pow_two] using hg)
    have : orderOf s.1 = 1 := hs1 ▸ orderOf_one
    rw [Subgroup.orderOf_coe, hs] at this; omega
  · subst hgk
    let ts : Ky := ⟨tCy * s.1 * tCy⁻¹, hKyn.conj_mem s.1 s.2 tCy⟩
    have hts_ord : orderOf ts = 5 := by
      rw [Subgroup.orderOf_mk]
      exact ((MulAut.conj tCy).orderOf_eq s.1).trans ((Subgroup.orderOf_coe s).trans hs)
    have hkts : k * ts.1 = ts.1 * k := congrArg Subtype.val (hs_central ts hts_ord ⟨k, hk⟩)
    have hts_eq : tCy * s.1 * tCy⁻¹ = s.1 ^ 2 := by
      calc tCy * s.1 * tCy⁻¹ = ts.1 := rfl
        _ = k * ts.1 * k⁻¹ := by rw [hkts, mul_inv_cancel_right]
        _ = (k * tCy) * s.1 * (k * tCy)⁻¹ := by dsimp [ts]; group
        _ = s.1 ^ 2 := hg
    have hs4 : s.1 = s.1 ^ 4 := by
      calc s.1 = tCy ^ 2 * s.1 * (tCy ^ 2)⁻¹ := by rw [show tCy ^ 2 = 1 from Subtype.ext ht2]; group
        _ = tCy * (tCy * s.1 * tCy⁻¹) * tCy⁻¹ := by rw [pow_two]; group
        _ = tCy * s.1 ^ 2 * tCy⁻¹ := by rw [hts_eq]
        _ = (tCy * s.1 * tCy⁻¹) ^ 2 := (conj_pow).symm
        _ = (s.1 ^ 2) ^ 2 := by rw [hts_eq]
        _ = s.1 ^ 4 := by rw [← pow_mul]
    have hs3 : s.1 ^ 3 = 1 := mul_left_cancel (a := s.1) (by rw [mul_one, ← pow_succ', ← hs4])
    have hd := orderOf_dvd_of_pow_eq_one hs3
    rw [Subgroup.orderOf_coe, hs] at hd; omega

private theorem not_five_dvd_card_centralizer_order_two {G : Type} [Group G] [Fintype G]
    [Group.IsSolvable G] (h : HasDistinctConjClassSizes G) {x y t : G}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 6)
    (hoy : orderOf y = 3) (hot : orderOf t = 2) (hyt : Commute y t)
    (hCx_eq : Subgroup.centralizer ({x} : Set G) =
      Subgroup.centralizer ({y} : Set G) ⊓ Subgroup.centralizer ({t} : Set G))
    (h9t : ¬ 9 ∣ Nat.card (Subgroup.centralizer ({t} : Set G))) :
    ¬ 5 ∣ Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  classical
  let Ct := Subgroup.centralizer ({t} : Set G)
  let Cx := Subgroup.centralizer ({x} : Set G)
  have ht2 : t ^ 2 = 1 := hot ▸ pow_orderOf_eq_one t
  have hy3 : y ^ 3 = 1 := hoy ▸ pow_orderOf_eq_one y
  have hyCt : y ∈ Ct := Subgroup.mem_centralizer_singleton_iff.mpr hyt.eq
  have htCt : t ∈ Ct := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  intro h5
  let yCt : Ct := ⟨y, hyCt⟩
  let tCt : Ct := ⟨t, htCt⟩
  have hoyCt : orderOf yCt = 3 := (Subgroup.orderOf_mk _ _).trans hoy
  have hotCt : orderOf tCt = 2 := (Subgroup.orderOf_mk _ _).trans hot
  have h3Ct : 3 ∣ Nat.card Ct := hoyCt ▸ orderOf_dvd_natCard yCt
  let L := normalPPrimeCore Ct 3
  have : L.Normal := normalPPrimeCore_normal Nat.prime_three
  have hLnd3 : ¬ 3 ∣ Nat.card L := not_dvd_normalPPrimeCore Nat.prime_three
  have hQ6 : Nat.card (Ct ⧸ L) ∣ 6 :=
    card_quotient_normalPPrimeCore_dvd_six_of_three_exact h3Ct h9t
  have h5L : 5 ∣ Nat.card L := by
    have hC := Subgroup.card_eq_card_quotient_mul_card_subgroup L
    rw [hC] at h5
    refine (Nat.prime_five.dvd_mul.mp h5).resolve_left fun h5Q => ?_
    exact (by decide : ¬ 5 ∣ 6) (h5Q.trans hQ6)
  have htCt_Z : tCt ∈ Subgroup.center Ct := Subgroup.mem_center_iff.mpr fun c =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.2)
  have htL : tCt ∈ L := by
    have hTn : (Subgroup.zpowers tCt).Normal := ⟨fun a ha c => by
      obtain ⟨i, rfl⟩ := ha
      rw [(show Commute c tCt from Subgroup.mem_center_iff.mp htCt_Z c).zpow_right i, mul_inv_cancel_right]
      exact ⟨i, rfl⟩⟩
    exact le_normalPPrimeCore hTn (by rw [Nat.card_zpowers, hotCt]; decide) (Subgroup.mem_zpowers tCt)
  let TL : Subgroup L := Subgroup.zpowers ⟨tCt, htL⟩
  have hTL_Z : TL ≤ Subgroup.center L := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr; intro l
    exact Subtype.ext (Subgroup.mem_center_iff.mp htCt_Z l.1))
  have hTL_n : TL.Normal := ⟨fun a ha l => by
    have hla := Subgroup.mem_center_iff.mp (hTL_Z ha) l
    rwa [hla, mul_inv_cancel_right]⟩
  have hTL_card : Nat.card TL = 2 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotCt]
  let αL : MulAut L := MulAut.conjNormal (H := L) yCt
  have hαL3 (l : L) : (αL : L → L)^[3] l = l := by
    apply Subtype.ext
    change yCt * (yCt * (yCt * l.1 * yCt⁻¹) * yCt⁻¹) * yCt⁻¹ = l.1
    have h1 : yCt * (yCt * (yCt * l.1 * yCt⁻¹) * yCt⁻¹) * yCt⁻¹ = yCt ^ 3 * l.1 * (yCt ^ 3)⁻¹ := by
      rw [pow_succ, pow_two]; group
    rw [h1, show yCt ^ 3 = 1 from Subtype.ext hy3]; group
  have hαL_TL : ∀ a ∈ TL, αL a = a := by
    rintro a ⟨i, rfl⟩
    rw [map_zpow]; congr 1
    exact Subtype.ext (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hyt.eq))
  let qT := QuotientGroup.mk' TL
  have hker_T : TL ≤ (qT.comp αL.toMonoidHom).ker := fun a ha => by
    change qT (αL a) = 1; rw [hαL_TL a ha]; exact (QuotientGroup.eq_one_iff a).mpr ha
  let αQ_hom := QuotientGroup.lift TL (qT.comp αL.toMonoidHom) hker_T
  have hαQ3_fun : (αQ_hom : (L ⧸ TL) → (L ⧸ TL))^[3] = id := by
    funext u; obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective TL u
    change qT (αL (αL (αL l))) = qT l; rw [show αL (αL (αL l)) = l from hαL3 l]
  let αQ : MulAut (L ⧸ TL) :=
    { toFun := αQ_hom, invFun := αQ_hom.comp αQ_hom
      left_inv := fun u => congrFun hαQ3_fun u, right_inv := fun u => congrFun hαQ3_fun u
      map_mul' := αQ_hom.map_mul }
  have hαQ_fpf : MonoidHom.FixedPointFree αQ := by
    intro u hu
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective TL u
    have hmem : l⁻¹ * αL l ∈ TL := (QuotientGroup.eq_one_iff _).mp (by
      change qT (l⁻¹ * αL l) = 1; rw [map_mul, map_inv, show qT (αL l) = qT l from hu, inv_mul_cancel])
    let z := l⁻¹ * αL l
    have hz_fix : αL z = z := hαL_TL z hmem
    have hl_eq : αL l = l * z := by dsimp [z]; group
    have hz3 : z ^ 3 = 1 := by
      have h1 : l = αL (αL (αL l)) := (hαL3 l).symm
      rw [hl_eq, map_mul, hl_eq, hz_fix, map_mul, map_mul, hl_eq, hz_fix] at h1
      have h2 : l * z * z * z = l * z ^ 3 := by rw [pow_succ, pow_two]; group
      rw [h2] at h1
      exact mul_left_cancel (a := l) (by simpa using h1.symm)
    have hz2 : z ^ 2 = 1 := by
      obtain ⟨i, hi⟩ := hmem
      dsimp only [z]
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (⟨tCt, htL⟩ : L) ^ 2 = 1 from Subtype.ext (Subtype.ext ht2), one_zpow]
    have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
      _ = 1 := by rw [hz3, hz2]; group
    have hfix : yCt * l.1 * yCt⁻¹ = l.1 := congrArg Subtype.val (show αL l = l by rw [hl_eq, hz1, mul_one])
    let CLy : Subgroup L :=
      { carrier := {w | yCt * w.1 * yCt⁻¹ = w.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change yCt * (a.1 * b.1) * yCt⁻¹ = a.1 * b.1
          calc yCt * (a.1 * b.1) * yCt⁻¹ = (yCt * a.1 * yCt⁻¹) * (yCt * b.1 * yCt⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change yCt * a.1⁻¹ * yCt⁻¹ = a.1⁻¹
          calc yCt * a.1⁻¹ * yCt⁻¹ = (yCt * a.1 * yCt⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    have hCLy_dvd6 : Nat.card CLy ∣ 6 := by
      let φ : CLy →* Cx :=
        { toFun := fun w => ⟨w.1.1.1, by
            dsimp only [Cx]; rw [hCx_eq]
            exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr
              (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val w.2)).symm, w.1.1.2⟩⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b he => by
        have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext (Subtype.ext hval))
      rw [← hc, ← Nat.card_congr (Equiv.ofInjective φ hinj).symm]
      exact (MonoidHom.range φ).card_subgroup_dvd_card
    have hCLy_nd3 : ¬ 3 ∣ Nat.card CLy := fun h3d => hLnd3 (h3d.trans CLy.card_subgroup_dvd_card)
    have hCLy_dvd2 : Nat.card CLy ∣ 2 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hCLy_nd3).symm.dvd_of_dvd_mul_right hCLy_dvd6
    have htCLy : (⟨tCt, htL⟩ : L) ∈ CLy := Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hyt.eq)
    have hCLy_eq : CLy = TL := (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htCLy)
      (by rw [hTL_card]; exact Nat.le_of_dvd (by decide) hCLy_dvd2)).symm
    exact (QuotientGroup.eq_one_iff l).mpr (hCLy_eq ▸ hfix)
  have : Group.IsNilpotent (L ⧸ TL) := isNilpotent_of_fixedPointFree_three αQ hαQ_fpf hαQ3_fun
  have h5Q : 5 ∣ Nat.card (L ⧸ TL) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup TL
    rw [hTL_card] at h1; rw [h1] at h5L
    exact (Nat.prime_five.dvd_mul.mp h5L).resolve_right (by decide)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨zbar, hzbarZ, hzbar5⟩ := exists_prime_order_in_center_of_nilpotent (K := L ⧸ TL) 5 h5Q
  obtain ⟨z0, hz0⟩ := QuotientGroup.mk'_surjective TL zbar
  let z : L := z0 ^ 2
  have hqz : qT z = zbar ^ 2 := by change qT (z0 ^ 2) = zbar ^ 2; rw [map_pow, hz0]
  have hoz : orderOf z = 5 := by
    have hz0_5 : z0 ^ 5 ∈ TL := (QuotientGroup.eq_one_iff _).mp (by
      change qT (z0 ^ 5) = 1; rw [map_pow, hz0, ← hzbar5, pow_orderOf_eq_one])
    have hz5 : z ^ 5 = 1 := by
      dsimp [z]; rw [← pow_mul, mul_comm, pow_mul]
      obtain ⟨i, hi⟩ := hz0_5
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (⟨tCt, htL⟩ : L) ^ 2 = 1 from Subtype.ext (Subtype.ext ht2), one_zpow]
    have ho_q : orderOf (qT z) = 5 := by rw [hqz, orderOf_pow, hzbar5]; decide
    have hd1 := orderOf_dvd_of_pow_eq_one hz5
    have hd2 := orderOf_map_dvd qT z
    rw [ho_q] at hd2
    exact Nat.dvd_antisymm hd1 hd2
  have hzZL : z ∈ Subgroup.center L := by
    apply Subgroup.mem_center_iff.mpr; intro l
    have hcommQ : qT (l * z * l⁻¹ * z⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hqz]
      have hcz : qT l * zbar = zbar * qT l := Subgroup.mem_center_iff.mp hzbarZ (qT l)
      have hcz2 : qT l * zbar ^ 2 = zbar ^ 2 * qT l := (show Commute (qT l) zbar from hcz).pow_right 2
      rw [hcz2]; group
    have hwTL : l * z * l⁻¹ * z⁻¹ ∈ TL := (QuotientGroup.eq_one_iff _).mp hcommQ
    let w := l * z * l⁻¹ * z⁻¹
    have hcomm_wz : Commute z w := Subgroup.mem_center_iff.mp (hTL_Z hwTL) z
    have hlz : l * z * l⁻¹ = z * w := by
      calc l * z * l⁻¹ = w * z := by dsimp [w]; group
        _ = z * w := hcomm_wz.eq.symm
    have hw5 : w ^ 5 = 1 := by
      have h1 : (l * z * l⁻¹) ^ 5 = 1 := by
        rw [conj_pow, show z ^ 5 = 1 from hoz ▸ pow_orderOf_eq_one z, mul_one, mul_inv_cancel]
      rw [hlz, hcomm_wz.mul_pow, show z ^ 5 = 1 from hoz ▸ pow_orderOf_eq_one z, one_mul] at h1
      exact h1
    have hw2 : w ^ 2 = 1 := by
      obtain ⟨i, hi⟩ := hwTL
      dsimp only [w]
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (⟨tCt, htL⟩ : L) ^ 2 = 1 from Subtype.ext (Subtype.ext ht2), one_zpow]
    have hw1 : w = 1 := by
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw5) (orderOf_dvd_of_pow_eq_one hw2)
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by simpa using hd))
    exact mul_inv_eq_iff_eq_mul.mp (by rw [hlz, hw1, mul_one])
  have hozCt : orderOf z.1 = 5 := (Subgroup.orderOf_coe z).trans hoz
  have hoz2Ct : orderOf (z.1 ^ 2) = 5 := by rw [orderOf_pow, hozCt]; decide
  have hzpow_eq : Subgroup.zpowers z.1 = Subgroup.zpowers (z.1 ^ 2) := by
    apply le_antisymm
    · apply Subgroup.zpowers_le.mpr; refine ⟨(3 : ℕ), ?_⟩
      dsimp only
      rw [zpow_natCast, ← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
        show z.1 ^ 5 = 1 from hozCt ▸ pow_orderOf_eq_one z.1, one_mul]
    · exact Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers z.1 2)
  have hconj_z : IsConj z.1 (z.1 ^ 2) :=
    isConj_in_centralizer_of_coprime h (by rw [hot, hozCt]; decide)
      (by rw [hot, hoz2Ct]; decide) (by rw [centralizer_singleton_eq_of_zpowers_eq hzpow_eq])
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj_z
  have iter (i : ℕ) : g ^ i * z.1 * (g ^ i)⁻¹ = z.1 ^ (2 ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc g ^ (i + 1) * z.1 * (g ^ (i + 1))⁻¹
          = g ^ i * (g * z.1 * g⁻¹) * (g ^ i)⁻¹ := by rw [pow_succ]; group
        _ = (g ^ i * z.1 * (g ^ i)⁻¹) ^ 2 := by rw [hg, conj_pow]
        _ = z.1 ^ (2 ^ (i + 1)) := by rw [ih, ← pow_mul, pow_succ]
  let qg := QuotientGroup.mk' L g
  have hgL : g ^ orderOf qg ∈ L := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' L (g ^ orderOf qg) = 1; rw [map_pow]; exact pow_orderOf_eq_one qg)
  have hcomm_gz : g ^ orderOf qg * z.1 = z.1 * g ^ orderOf qg :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hzZL ⟨g ^ orderOf qg, hgL⟩)
  have hpow_eq : z.1 ^ (2 ^ orderOf qg) = z.1 ^ (1 : ℕ) := by
    rw [← iter, hcomm_gz, mul_inv_cancel_right, pow_one]
  have hmod := pow_eq_pow_iff_modEq.mp hpow_eq
  rw [hozCt] at hmod
  let v := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  have hov : orderOf v = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hv1 : v ^ orderOf qg = 1 := by
    apply Units.ext; change (2 : ZMod 5) ^ orderOf qg = 1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod)
  have h4qg : 4 ∣ orderOf qg := hov ▸ orderOf_dvd_of_pow_eq_one hv1
  exact (by decide : ¬ 4 ∣ 6) ((h4qg.trans (orderOf_dvd_natCard qg)).trans hQ6)

private theorem exists_normal_five_subgroup_in_involution_centralizer {Gbar : Type*} [Group Gbar]
    [Finite Gbar] [Group.IsSolvable Gbar] {ybar tbar : Gbar}
    (hoybar : orderOf ybar = 3) (hotbar : orderOf tbar = 2) (hytbar : Commute ybar tbar)
    (hCbar_inter : Nat.card (Subgroup.centralizer ({ybar} : Set Gbar) ⊓
      Subgroup.centralizer ({tbar} : Set Gbar) : Subgroup Gbar) = 6)
    (h9tbar : ¬ 9 ∣ Nat.card (Subgroup.centralizer ({tbar} : Set Gbar)))
    (h5 : 5 ∣ Nat.card (Subgroup.centralizer ({tbar} : Set Gbar))) :
    ∃ (Tbar : Subgroup Gbar) (e5 : ℕ), 0 < e5 ∧ Nat.card Tbar = 5 ^ e5 ∧
      Tbar ≤ Subgroup.centralizer ({tbar} : Set Gbar) ∧
      ∀ g ∈ Subgroup.centralizer ({tbar} : Set Gbar), ∀ u ∈ Tbar, g * u * g⁻¹ ∈ Tbar := by
  classical
  let Cybar := Subgroup.centralizer ({ybar} : Set Gbar)
  let Ctbar := Subgroup.centralizer ({tbar} : Set Gbar)
  have hybar_Ctbar : ybar ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr hytbar.eq
  have htbar_Ctbar : tbar ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let yCtbar : Ctbar := ⟨ybar, hybar_Ctbar⟩
  let tCtbar : Ctbar := ⟨tbar, htbar_Ctbar⟩
  have hoyC : orderOf yCtbar = 3 := (Subgroup.orderOf_mk _ _).trans hoybar
  have hotC : orderOf tCtbar = 2 := (Subgroup.orderOf_mk _ _).trans hotbar
  have h3C : 3 ∣ Nat.card Ctbar := hoyC ▸ orderOf_dvd_natCard yCtbar
  let Lbar := normalPPrimeCore Ctbar 3
  have : Lbar.Normal := normalPPrimeCore_normal Nat.prime_three
  have hLnd3 : ¬ 3 ∣ Nat.card Lbar := not_dvd_normalPPrimeCore Nat.prime_three
  have hQ6 : Nat.card (Ctbar ⧸ Lbar) ∣ 6 :=
    card_quotient_normalPPrimeCore_dvd_six_of_three_exact h3C h9tbar
  have h5L : 5 ∣ Nat.card Lbar := by
    have hC := Subgroup.card_eq_card_quotient_mul_card_subgroup Lbar
    rw [hC] at h5
    refine (Nat.prime_five.dvd_mul.mp h5).resolve_left fun h5Q => ?_
    exact (by decide : ¬ 5 ∣ 6) (h5Q.trans hQ6)
  have ht_Z : tCtbar ∈ Subgroup.center Ctbar := Subgroup.mem_center_iff.mpr fun c =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp c.2)
  have htL : tCtbar ∈ Lbar := by
    have hTn : (Subgroup.zpowers tCtbar).Normal := ⟨fun a ha c => by
      obtain ⟨i, rfl⟩ := ha
      rw [(show Commute c tCtbar from Subgroup.mem_center_iff.mp ht_Z c).zpow_right i, mul_inv_cancel_right]
      exact ⟨i, rfl⟩⟩
    exact le_normalPPrimeCore hTn (by rw [Nat.card_zpowers, hotC]; decide) (Subgroup.mem_zpowers tCtbar)
  let TL : Subgroup Lbar := Subgroup.zpowers ⟨tCtbar, htL⟩
  have hTL_Z : TL ≤ Subgroup.center Lbar := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr; intro l
    exact Subtype.ext (Subgroup.mem_center_iff.mp ht_Z l.1))
  have hTL_n : TL.Normal := ⟨fun a ha l => by
    have hla := Subgroup.mem_center_iff.mp (hTL_Z ha) l
    rwa [hla, mul_inv_cancel_right]⟩
  have hTL_card : Nat.card TL = 2 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotC]
  let αL : MulAut Lbar := MulAut.conjNormal (H := Lbar) yCtbar
  have hαL3 (l : Lbar) : (αL : Lbar → Lbar)^[3] l = l := by
    apply Subtype.ext
    change yCtbar * (yCtbar * (yCtbar * l.1 * yCtbar⁻¹) * yCtbar⁻¹) * yCtbar⁻¹ = l.1
    have h1 : yCtbar * (yCtbar * (yCtbar * l.1 * yCtbar⁻¹) * yCtbar⁻¹) * yCtbar⁻¹ =
        yCtbar ^ 3 * l.1 * (yCtbar ^ 3)⁻¹ := by rw [pow_succ, pow_two]; group
    rw [h1, show yCtbar ^ 3 = 1 from Subtype.ext (hoybar ▸ pow_orderOf_eq_one ybar)]; group
  have hαL_TL : ∀ a ∈ TL, αL a = a := by
    rintro a ⟨i, rfl⟩
    rw [map_zpow]; congr 1
    exact Subtype.ext (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hytbar.eq))
  let qT := QuotientGroup.mk' TL
  have hker_T : TL ≤ (qT.comp αL.toMonoidHom).ker := fun a ha => by
    change qT (αL a) = 1; rw [hαL_TL a ha]; exact (QuotientGroup.eq_one_iff a).mpr ha
  let αQ_hom := QuotientGroup.lift TL (qT.comp αL.toMonoidHom) hker_T
  have hαQ3_fun : (αQ_hom : (Lbar ⧸ TL) → (Lbar ⧸ TL))^[3] = id := by
    funext u; obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective TL u
    change qT (αL (αL (αL l))) = qT l; rw [show αL (αL (αL l)) = l from hαL3 l]
  let αQ : MulAut (Lbar ⧸ TL) :=
    { toFun := αQ_hom, invFun := αQ_hom.comp αQ_hom
      left_inv := fun u => congrFun hαQ3_fun u, right_inv := fun u => congrFun hαQ3_fun u
      map_mul' := αQ_hom.map_mul }
  have hαQ_fpf : MonoidHom.FixedPointFree αQ := by
    intro u hu
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective TL u
    have hmem : l⁻¹ * αL l ∈ TL := (QuotientGroup.eq_one_iff _).mp (by
      change qT (l⁻¹ * αL l) = 1; rw [map_mul, map_inv, show qT (αL l) = qT l from hu, inv_mul_cancel])
    let z := l⁻¹ * αL l
    have hz_fix : αL z = z := hαL_TL z hmem
    have hl_eq : αL l = l * z := by dsimp [z]; group
    have hz3 : z ^ 3 = 1 := by
      have h1 : l = αL (αL (αL l)) := (hαL3 l).symm
      rw [hl_eq, map_mul, hl_eq, hz_fix, map_mul, map_mul, hl_eq, hz_fix] at h1
      have h2 : l * z * z * z = l * z ^ 3 := by rw [pow_succ, pow_two]; group
      rw [h2] at h1
      exact mul_left_cancel (a := l) (by simpa using h1.symm)
    have hz2 : z ^ 2 = 1 := by
      obtain ⟨i, hi⟩ := hmem
      dsimp only [z]
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (⟨tCtbar, htL⟩ : Lbar) ^ 2 = 1 from Subtype.ext (Subtype.ext (hotbar ▸ pow_orderOf_eq_one tbar)),
        one_zpow]
    have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
      _ = 1 := by rw [hz3, hz2]; group
    have hfix : yCtbar * l.1 * yCtbar⁻¹ = l.1 := congrArg Subtype.val (show αL l = l by rw [hl_eq, hz1, mul_one])
    let CLy : Subgroup Lbar :=
      { carrier := {w | yCtbar * w.1 * yCtbar⁻¹ = w.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change yCtbar * (a.1 * b.1) * yCtbar⁻¹ = a.1 * b.1
          calc yCtbar * (a.1 * b.1) * yCtbar⁻¹ = (yCtbar * a.1 * yCtbar⁻¹) * (yCtbar * b.1 * yCtbar⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change yCtbar * a.1⁻¹ * yCtbar⁻¹ = a.1⁻¹
          calc yCtbar * a.1⁻¹ * yCtbar⁻¹ = (yCtbar * a.1 * yCtbar⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    have hCLy_dvd6 : Nat.card CLy ∣ 6 := by
      let φ : CLy →* (Cybar ⊓ Ctbar : Subgroup Gbar) :=
        { toFun := fun w => ⟨w.1.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val w.2)).symm, w.1.1.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b he => by
        have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext (Subtype.ext hval))
      rw [← hCbar_inter, ← Nat.card_congr (Equiv.ofInjective φ hinj).symm]
      exact (MonoidHom.range φ).card_subgroup_dvd_card
    have hCLy_nd3 : ¬ 3 ∣ Nat.card CLy := fun h3d => hLnd3 (h3d.trans CLy.card_subgroup_dvd_card)
    have hCLy_dvd2 : Nat.card CLy ∣ 2 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hCLy_nd3).symm.dvd_of_dvd_mul_right hCLy_dvd6
    have htCLy : (⟨tCtbar, htL⟩ : Lbar) ∈ CLy := Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hytbar.eq)
    have hCLy_eq : CLy = TL := (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htCLy)
      (by rw [hTL_card]; exact Nat.le_of_dvd (by decide) hCLy_dvd2)).symm
    exact (QuotientGroup.eq_one_iff l).mpr (hCLy_eq ▸ hfix)
  have : Group.IsNilpotent (Lbar ⧸ TL) := isNilpotent_of_fixedPointFree_three αQ hαQ_fpf hαQ3_fun
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P5Q⟩ := (inferInstance : Nonempty (Sylow 5 (Lbar ⧸ TL)))
  have hP5Q_n : (P5Q : Subgroup (Lbar ⧸ TL)).Normal := inferInstance
  let P5tilde : Subgroup Lbar := (P5Q : Subgroup (Lbar ⧸ TL)).comap qT
  have : P5tilde.Normal := inferInstance
  let TLsub : Subgroup P5tilde := TL.subgroupOf P5tilde
  have hTLsub_Z : TLsub ≤ Subgroup.center P5tilde := fun a ha =>
    Subgroup.mem_center_iff.mpr fun b => Subtype.ext (Subgroup.mem_center_iff.mp (hTL_Z ha) b.1)
  have hTLsub_n : TLsub.Normal := ⟨fun a ha b => by
    have := Subgroup.mem_center_iff.mp (hTLsub_Z ha) b; rwa [this, mul_inv_cancel_right]⟩
  have hTLsub_card : Nat.card TLsub = 2 := by
    rw [← hTL_card]; apply Nat.card_congr
    exact
      { toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun a => ⟨⟨a.1, by
          change qT a.1 ∈ (P5Q : Subgroup _)
          have hq1 : qT a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
          rw [hq1]; exact P5Q.1.one_mem⟩, a.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hP5tilde_idx : TLsub.index = Nat.card (P5Q : Subgroup (Lbar ⧸ TL)) := by
    let φ : P5tilde →* (P5Q : Subgroup (Lbar ⧸ TL)) :=
      { toFun := fun a => ⟨qT a.1, a.2⟩, map_one' := Subtype.ext (map_one qT)
        map_mul' := fun a b => Subtype.ext (map_mul qT a.1 b.1) }
    have hsurj : Function.Surjective φ := fun b => by
      obtain ⟨l, hl⟩ := QuotientGroup.mk'_surjective TL b.1
      refine ⟨⟨l, ?_⟩, Subtype.ext hl⟩
      change qT l ∈ (P5Q : Subgroup _); rw [show qT l = b.1 from hl]; exact b.2
    have hker : φ.ker = TLsub := by
      ext a; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff a.1
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
  obtain ⟨e5, he5⟩ := P5Q.isPGroup'.exists_card_eq
  have he5_pos : 0 < e5 := by
    by_contra h0
    have h1 : e5 = 0 := by omega
    have h5Q : 5 ∣ Nat.card (Lbar ⧸ TL) := by
      have h1' := Subgroup.card_eq_card_quotient_mul_card_subgroup TL
      rw [hTL_card] at h1'; rw [h1'] at h5L
      exact (Nat.prime_five.dvd_mul.mp h5L).resolve_right (by decide)
    have h5P : 5 ∣ Nat.card (P5Q : Subgroup (Lbar ⧸ TL)) :=
      P5Q.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using h5Q)
    rw [he5, h1, pow_zero] at h5P
    exact (by decide : ¬ 5 ∣ 1) h5P
  have hcop5 : (Nat.card TLsub).Coprime TLsub.index := by
    rw [hTLsub_card, hP5tilde_idx, he5]
    exact (by decide : Nat.Coprime 2 5).pow_right e5
  obtain ⟨T0, hT0⟩ := Subgroup.exists_right_complement'_of_coprime (N := TLsub) hcop5
  have hT0card : Nat.card T0 = 5 ^ e5 := hT0.symm.index_eq_card.symm.trans (hP5tilde_idx.trans he5)
  have hT0char : ∀ w : P5tilde, w ∈ T0 ↔ w ^ (5 ^ e5) = 1 := by
    intro w
    constructor
    · intro hw; exact congrArg Subtype.val (hT0card ▸ pow_card_eq_one' (x := (⟨w, hw⟩ : T0)))
    · intro hw
      obtain ⟨⟨r, s⟩, hrs⟩ := hT0.2 w
      change r.1 * s.1 = w at hrs
      have hcomm : Commute r.1 s.1 := (Subgroup.mem_center_iff.mp (hTLsub_Z r.2) s.1).symm
      have hspow : s.1 ^ (5 ^ e5) = 1 := congrArg Subtype.val (hT0card ▸ pow_card_eq_one' (x := s))
      have hrpow : r.1 ^ (5 ^ e5) = 1 := by
        have := hrs.symm ▸ hw; rwa [hcomm.mul_pow, hspow, mul_one] at this
      have hr2 : r.1 ^ 2 = 1 := congrArg Subtype.val (hTLsub_card ▸ pow_card_eq_one' (x := r))
      have hr1 : r.1 = 1 := by
        have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr2) (orderOf_dvd_of_pow_eq_one hrpow)
        have hgc : Nat.gcd 2 (5 ^ e5) = 1 := (by decide : Nat.Coprime 2 5).pow_right e5
        rw [hgc] at hd; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
      rw [← hrs, hr1, one_mul]; exact s.2
  let Tbar : Subgroup Gbar := ((T0.map P5tilde.subtype).map Lbar.subtype).map Ctbar.subtype
  have hTbar_card : Nat.card Tbar = 5 ^ e5 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
      hT0card]
  have hTbar_leCt : Tbar ≤ Ctbar := by rintro _ ⟨a, _, rfl⟩; exact a.2
  refine ⟨Tbar, e5, he5_pos, hTbar_card, hTbar_leCt, fun g hg u hu => ?_⟩
  obtain ⟨_, ⟨_, ⟨uP, huP, rfl⟩, rfl⟩, rfl⟩ := hu
  let gC : Ctbar := ⟨g, hg⟩
  let uL' : Lbar := ⟨gC * uP.1.1 * gC⁻¹, Subgroup.Normal.conj_mem ‹Lbar.Normal› uP.1.1 uP.1.2 gC⟩
  have huP' : uL' ∈ P5tilde := by
    change qT uL' ∈ (P5Q : Subgroup (Lbar ⧸ TL))
    have ho : orderOf (qT uL') ∣ 5 ^ e5 := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      have hpow1 : uL' ^ (5 ^ e5) = 1 := by
        apply Subtype.ext
        change (gC * uP.1.1 * gC⁻¹) ^ (5 ^ e5) = 1
        rw [conj_pow]
        have h1 : uP.1.1 ^ (5 ^ e5) = 1 :=
          congrArg (fun v : P5tilde => v.1.1) ((hT0char uP).mp huP)
        rw [h1, mul_one, mul_inv_cancel]
      rw [hpow1, map_one]
    have hpg : IsPGroup 5 (Subgroup.zpowers (qT uL')) := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp ho
      exact IsPGroup.of_card (by rw [Nat.card_zpowers, hk])
    obtain ⟨P', hP'⟩ := hpg.exists_le_sylow
    have hPeq : P' = P5Q := by
      obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (Lbar ⧸ TL) P5Q P'
      rw [← hc, Sylow.smul_eq_of_normal]
    exact hPeq ▸ hP' (Subgroup.mem_zpowers (qT uL'))
  refine ⟨gC * uP.1.1 * gC⁻¹, ⟨uL', ⟨⟨uL', huP'⟩, ?_, rfl⟩, rfl⟩, rfl⟩
  change (⟨uL', huP'⟩ : P5tilde) ∈ T0
  rw [hT0char]
  apply Subtype.ext; apply Subtype.ext
  change (gC * uP.1.1 * gC⁻¹) ^ (5 ^ e5) = 1
  rw [conj_pow]
  have h1 : uP.1.1 ^ (5 ^ e5) = 1 :=
    congrArg (fun v : P5tilde => v.1.1) ((hT0char uP).mp huP)
  rw [h1, mul_one, mul_inv_cancel]

private theorem five_dvd_centralizer_of_quotient_normal_five {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] (hM2 : IsPGroup 2 M) {y t : G}
    (hoy : orderOf y = 3) (hot : orderOf t = 2) (hyt : Commute y t)
    (hMCy_bot : M ⊓ Subgroup.centralizer ({y} : Set G) = ⊥)
    (Tbar : Subgroup (G ⧸ M)) {e5 : ℕ} (he5_pos : 0 < e5) (hTbar_card : Nat.card Tbar = 5 ^ e5)
    (hTbar_leCt : Tbar ≤ Subgroup.centralizer ({QuotientGroup.mk' M t} : Set (G ⧸ M)))
    (hTbar_conj : ∀ g ∈ Subgroup.centralizer ({QuotientGroup.mk' M t} : Set (G ⧸ M)),
      ∀ u ∈ Tbar, g * u * g⁻¹ ∈ Tbar) :
    5 ∣ Nat.card (Subgroup.centralizer ({t} : Set G)) := by
  classical
  let q := QuotientGroup.mk' M
  let ybar := q y
  let tbar := q t
  let Ctbar := Subgroup.centralizer ({tbar} : Set (G ⧸ M))
  have hy3 : y ^ 3 = 1 := hoy ▸ pow_orderOf_eq_one y
  have hMnd3 : ¬ 3 ∣ Nat.card M := by
    obtain ⟨m, hm⟩ := hM2.exists_card_eq; rw [hm]
    intro h3m; exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3m)
  have hoybar : orderOf ybar = 3 := by
    have hd := orderOf_map_dvd q y; rw [hoy] at hd
    refine ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left fun h1 => ?_
    have hyM : y ∈ M := (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp h1)
    have hy1 : y = 1 := Subgroup.mem_bot.mp (hMCy_bot ▸ ⟨hyM, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩)
    rw [hy1, orderOf_one] at hoy; omega
  have hybar_Ctbar : ybar ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr (by
    change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq])
  have htbar_Ctbar : tbar ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let M5 : Subgroup G := Tbar.comap q
  let N1 : Subgroup G := M ⊔ Subgroup.zpowers t
  let E : Subgroup G := M5 ⊔ Subgroup.zpowers y ⊔ Subgroup.zpowers t
  have hM_le_M5 : M ≤ M5 := fun m hm => by
    change q m ∈ Tbar; rw [show q m = 1 from (QuotientGroup.eq_one_iff m).mpr hm]; exact Tbar.one_mem
  have hM5_card : Nat.card M5 = Nat.card M * 5 ^ e5 := by
    let φ : M5 →* Tbar :=
      { toFun := fun a => ⟨q a.1, a.2⟩, map_one' := Subtype.ext (map_one q)
        map_mul' := fun a b => Subtype.ext (map_mul q a.1 b.1) }
    have hsurj : Function.Surjective φ := fun b => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M b.1
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change q g ∈ Tbar; rw [show q g = b.1 from hg]; exact b.2
    have hker_card : Nat.card φ.ker = Nat.card M := by
      apply Nat.card_congr
      exact
        { toFun := fun a => ⟨a.1.1, (QuotientGroup.eq_one_iff a.1.1).mp (congrArg Subtype.val a.2)⟩
          invFun := fun a => ⟨⟨a.1, hM_le_M5 a.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff a.1).mpr a.2)⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h1 := φ.ker.card_mul_index
    rw [hker_card, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      hTbar_card] at h1
    exact h1.symm
  have hE_leCtbar : ∀ e ∈ E, q e ∈ Ctbar := by
    have hle : E ≤ Ctbar.comap q := sup_le (sup_le (fun a ha => hTbar_leCt ha)
      (Subgroup.zpowers_le.mpr hybar_Ctbar)) (Subgroup.zpowers_le.mpr htbar_Ctbar)
    exact fun e he => hle he
  have hM5_conj : ∀ e ∈ E, ∀ a ∈ M5, e * a * e⁻¹ ∈ M5 := by
    intro e he a ha
    change q (e * a * e⁻¹) ∈ Tbar
    rw [map_mul, map_mul, map_inv]
    exact hTbar_conj (q e) (hE_leCtbar e he) (q a) ha
  have hN1_conj : ∀ e ∈ E, ∀ a ∈ N1, e * a * e⁻¹ ∈ N1 := by
    intro e he a ha
    have hqa : q a ∈ Subgroup.zpowers tbar := by
      have hle : N1 ≤ (Subgroup.zpowers tbar).comap q :=
        sup_le (fun m hm => Subgroup.mem_comap.mpr (by rw [show q m = 1 from (QuotientGroup.eq_one_iff m).mpr hm]; exact Subgroup.one_mem _))
          (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers tbar))
      exact hle ha
    obtain ⟨i, hi⟩ := hqa
    have hqconj : q (e * a * e⁻¹) = tbar ^ i := by
      rw [map_mul, map_mul, map_inv, ← hi]
      have hcomm : Commute (q e) tbar := Subgroup.mem_centralizer_singleton_iff.mp (hE_leCtbar e he)
      rw [hcomm.zpow_right i, mul_inv_cancel_right]
    have hdiff : (e * a * e⁻¹) * (t ^ i)⁻¹ ∈ M := (QuotientGroup.eq_one_iff _).mp (by
      change q ((e * a * e⁻¹) * (t ^ i)⁻¹) = 1
      rw [map_mul, map_inv, hqconj, map_zpow, mul_inv_cancel])
    have heq : e * a * e⁻¹ = ((e * a * e⁻¹) * (t ^ i)⁻¹) * t ^ i := by group
    rw [heq]
    exact N1.mul_mem (Subgroup.mem_sup_left hdiff) (Subgroup.mem_sup_right ⟨i, rfl⟩)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨S5_M⟩ := (inferInstance : Nonempty (Sylow 5 M5))
  have hS5_card : Nat.card (S5_M : Subgroup M5) = 5 ^ e5 := by
    obtain ⟨k, hk⟩ := S5_M.isPGroup'.exists_card_eq
    have hd1 : 5 ^ k ∣ Nat.card M * 5 ^ e5 := hM5_card ▸ hk ▸ S5_M.1.card_subgroup_dvd_card
    obtain ⟨m2, hm2⟩ := hM2.exists_card_eq
    have hd1' : 5 ^ k ∣ 5 ^ e5 :=
      ((by decide : Nat.Coprime 5 2).pow_left k |>.pow_right m2).dvd_of_dvd_mul_left (hm2 ▸ hd1)
    have hd2 : 5 ^ e5 ∣ 5 ^ k :=
      hk ▸ S5_M.pow_dvd_card_of_pow_dvd_card (hM5_card ▸ dvd_mul_left (5 ^ e5) (Nat.card M))
    rw [hk]; exact Nat.dvd_antisymm hd1' hd2
  have frattini (S : Sylow 5 M5) (hScard : Nat.card (S : Subgroup M5) = 5 ^ e5)
      (e : G) (he : e ∈ E) : ∃ m ∈ M, ∀ s ∈ (S : Subgroup M5),
        (m * e) * s.1 * (m * e)⁻¹ ∈ (S : Subgroup M5).map M5.subtype := by
    let conjE : MulAut M5 :=
      { toFun := fun a => ⟨e * a.1 * e⁻¹, hM5_conj e he a.1 a.2⟩
        invFun := fun a => ⟨e⁻¹ * a.1 * e, by simpa [inv_inv] using hM5_conj e⁻¹ (E.inv_mem he) a.1 a.2⟩
        left_inv := fun a => Subtype.ext (by change e⁻¹ * (e * a.1 * e⁻¹) * e = a.1; group)
        right_inv := fun a => Subtype.ext (by change e * (e⁻¹ * a.1 * e) * e⁻¹ = a.1; group)
        map_mul' := fun a b => Subtype.ext (by change e * (a.1 * b.1) * e⁻¹ = (e * a.1 * e⁻¹) * (e * b.1 * e⁻¹); group) }
    let S' : Sylow 5 M5 := conjE • S
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq M5 S' S
    have hM5_eq : (M.subgroupOf M5) ⊔ (S : Subgroup M5) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hd1 : Nat.card M ∣ Nat.card ((M.subgroupOf M5) ⊔ (S : Subgroup M5) : Subgroup M5) := by
        have h1 : Nat.card (M.subgroupOf M5) = Nat.card M := by
          apply Nat.card_congr
          exact { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, hM_le_M5 u.2⟩, u.2⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact h1 ▸ Subgroup.card_dvd_of_le le_sup_left
      have hd2 : 5 ^ e5 ∣ Nat.card ((M.subgroupOf M5) ⊔ (S : Subgroup M5) : Subgroup M5) :=
        hScard ▸ Subgroup.card_dvd_of_le le_sup_right
      obtain ⟨m2, hm2⟩ := hM2.exists_card_eq
      have hcop' : (Nat.card M).Coprime (5 ^ e5) := by
        rw [hm2]; exact ((by decide : Nat.Coprime 2 5).pow_left m2).pow_right e5
      exact Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
        (hM5_card ▸ hcop'.mul_dvd_of_dvd_of_dvd hd1 hd2)
    have : (M.subgroupOf M5).Normal := Subgroup.normal_subgroupOf
    obtain ⟨mM, hmM, sS, hsS, hms⟩ := sup_eq_mul_of_normal (M.subgroupOf M5) (S : Subgroup M5)
      (hM5_eq.symm ▸ Subgroup.mem_top a)
    let m' : M5 := sS⁻¹ * mM * sS
    have hm' : m'.1 ∈ M := by
      have h1 : sS⁻¹ * mM * (sS⁻¹)⁻¹ ∈ M.subgroupOf M5 :=
        Subgroup.Normal.conj_mem ‹(M.subgroupOf M5).Normal› mM hmM sS⁻¹
      rw [inv_inv] at h1
      exact h1
    refine ⟨m'.1, hm', fun s hs => ?_⟩
    have hmem1 : a * conjE s * a⁻¹ ∈ (S : Subgroup M5) := by
      have h1 : conjE s ∈ (S' : Subgroup M5) := ⟨s, hs, rfl⟩
      have h2 : a * conjE s * a⁻¹ ∈ ((a • S' : Sylow 5 M5) : Set M5) := by
        rw [Sylow.coe_smul]; exact ⟨conjE s, h1, rfl⟩
      rwa [ha] at h2
    have hmem2 : sS⁻¹ * (a * conjE s * a⁻¹) * sS ∈ (S : Subgroup M5) :=
      S.1.mul_mem (S.1.mul_mem (S.1.inv_mem hsS) hmem1) hsS
    refine ⟨sS⁻¹ * (a * conjE s * a⁻¹) * sS, hmem2, ?_⟩
    change sS.1⁻¹ * (a.1 * (e * s.1 * e⁻¹) * a.1⁻¹) * sS.1 = (m'.1 * e) * s.1 * (m'.1 * e)⁻¹
    have ha_val : a.1 = mM.1 * sS.1 := congrArg Subtype.val hms
    have hm'_val : m'.1 = sS.1⁻¹ * mM.1 * sS.1 := rfl
    rw [ha_val, hm'_val]; group
  obtain ⟨m1, hm1, hy_norm⟩ := frattini S5_M hS5_card y (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers y)))
  let y1 : G := m1 * y
  have hy1_My : y1 ∈ M ⊔ Subgroup.zpowers y :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left hm1) (Subgroup.mem_sup_right (Subgroup.mem_zpowers y))
  have hqy1 : q y1 = ybar := by
    dsimp [y1]; rw [map_mul, show q m1 = 1 from (QuotientGroup.eq_one_iff m1).mpr hm1, one_mul]
  have h3_y1 : 3 ∣ orderOf y1 := by
    have := orderOf_map_dvd q y1; rwa [hqy1, hoybar] at this
  let y2 : G := y1 ^ (orderOf y1 / 3)
  have hoy2 : orderOf y2 = 3 := orderOf_pow_orderOf_div (orderOf_pos y1).ne' h3_y1
  have hy2_My : y2 ∈ M ⊔ Subgroup.zpowers y := Subgroup.pow_mem _ hy1_My _
  have hy2_norm : ∀ s ∈ (S5_M : Subgroup M5), y2 * s.1 * y2⁻¹ ∈ (S5_M : Subgroup M5).map M5.subtype := by
    have hiter (k : ℕ) : ∀ s ∈ (S5_M : Subgroup M5),
        y1 ^ k * s.1 * (y1 ^ k)⁻¹ ∈ (S5_M : Subgroup M5).map M5.subtype := by
      induction k with
      | zero =>
        intro s hs
        rw [pow_zero, inv_one, one_mul, mul_one]
        exact ⟨s, hs, rfl⟩
      | succ k ih =>
        intro s hs
        obtain ⟨s', hs', hs'eq⟩ := ih s hs
        obtain ⟨s'', hs'', hs''eq⟩ := hy_norm s' hs'
        refine ⟨s'', hs'', ?_⟩
        change s''.1 = y1 ^ (k + 1) * s.1 * (y1 ^ (k + 1))⁻¹
        have h1 : s''.1 = y1 * s'.1 * y1⁻¹ := hs''eq
        have h2 : s'.1 = y1 ^ k * s.1 * (y1 ^ k)⁻¹ := hs'eq
        rw [h1, h2, pow_succ']; group
    exact hiter (orderOf y1 / 3)
  let My : Subgroup G := M ⊔ Subgroup.zpowers y
  have hMy_card : Nat.card My = Nat.card M * 3 := by
    have hd1 : Nat.card My ∣ Nat.card M * 3 := by
      simpa [Nat.card_zpowers, hoy] using card_sup_dvd_mul_of_normal M (Subgroup.zpowers y)
    have hM_dvd : Nat.card M ∣ Nat.card My := Subgroup.card_dvd_of_le le_sup_left
    have h3_dvd : 3 ∣ Nat.card My := by
      have := Subgroup.card_dvd_of_le (le_sup_right : Subgroup.zpowers y ≤ My)
      rwa [Nat.card_zpowers, hoy] at this
    exact Nat.dvd_antisymm hd1 ((Nat.prime_three.coprime_iff_not_dvd.mpr hMnd3).symm.mul_dvd_of_dvd_of_dvd hM_dvd h3_dvd)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let yMy : My := ⟨y, Subgroup.mem_sup_right (Subgroup.mem_zpowers y)⟩
  let y2My : My := ⟨y2, hy2_My⟩
  have hpY1 : IsPGroup 3 (Subgroup.zpowers yMy) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hoy, pow_one])
  have hpY2 : IsPGroup 3 (Subgroup.zpowers y2My) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hoy2, pow_one])
  obtain ⟨Py1, hPy1⟩ := hpY1.exists_le_sylow
  obtain ⟨Py2, hPy2⟩ := hpY2.exists_le_sylow
  have hPy1_card : Nat.card (Py1 : Subgroup My) = 3 := by
    obtain ⟨k, hk⟩ := Py1.isPGroup'.exists_card_eq
    have hd : 3 ^ k ∣ Nat.card M * 3 := hMy_card ▸ hk ▸ Py1.1.card_subgroup_dvd_card
    have hge : 3 ≤ 3 ^ k := by
      have := Subgroup.card_le_of_le hPy1; rwa [Nat.card_zpowers, Subgroup.orderOf_mk, hoy, hk] at this
    have hk0 : k ≠ 0 := by rintro rfl; simp at hge
    have hklt : k < 2 := by
      by_contra! h2
      exact hMnd3 (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3)
        ((show 3 * 3 ∣ 3 ^ k by rw [← pow_two]; exact pow_dvd_pow 3 h2).trans hd))
    rw [hk, show k = 1 by omega, pow_one]
  have hPy1_eq : (Py1 : Subgroup My) = Subgroup.zpowers yMy :=
    (Subgroup.eq_of_le_of_card_ge hPy1 (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hoy, hPy1_card])).symm
  obtain ⟨h0, hh0⟩ := MulAction.exists_smul_eq My Py2 Py1
  obtain ⟨m0_raw, hm0_raw, w0, hw0, hmw0⟩ := sup_eq_mul_of_normal M (Subgroup.zpowers y) h0.2
  obtain ⟨j0, rfl⟩ := hw0
  let m0 : G := (y ^ j0)⁻¹ * m0_raw * y ^ j0
  have hm0 : m0 ∈ M := by
    simpa [m0, inv_inv] using Subgroup.Normal.conj_mem ‹M.Normal› m0_raw hm0_raw (y ^ j0)⁻¹
  have hm0y2 : m0 * y2 * m0⁻¹ ∈ Subgroup.zpowers y := by
    have hin : h0 * y2My * h0⁻¹ ∈ Subgroup.zpowers yMy := by
      rw [← hPy1_eq]
      have hmem : h0 * y2My * h0⁻¹ ∈ ((h0 • Py2 : Sylow 3 My) : Set My) := by
        rw [Sylow.coe_smul]; exact ⟨y2My, hPy2 (Subgroup.mem_zpowers y2My), rfl⟩
      rwa [hh0] at hmem
    obtain ⟨i, hi⟩ := hin
    have hval : h0.1 * y2 * h0.1⁻¹ = y ^ i := (congrArg Subtype.val hi).symm
    have heq : m0 * y2 * m0⁻¹ = (y ^ j0)⁻¹ * (h0.1 * y2 * h0.1⁻¹) * y ^ j0 := by
      dsimp [m0]; rw [hmw0]; group
    rw [heq, hval]
    have : (y ^ j0)⁻¹ * y ^ i * y ^ j0 = y ^ i := by rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
    rw [this]; exact ⟨i, rfl⟩
  have hm0y2_gen : Subgroup.zpowers (m0 * y2 * m0⁻¹) = Subgroup.zpowers y := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm0y2)
    rw [Nat.card_zpowers, Nat.card_zpowers, hoy,
      show orderOf (m0 * y2 * m0⁻¹) = orderOf y2 from (MulAut.conj m0).orderOf_eq y2, hoy2]
  let m0M5 : M5 := ⟨m0, hM_le_M5 hm0⟩
  let S5' : Sylow 5 M5 := m0M5 • S5_M
  have hS5'_card : Nat.card (S5' : Subgroup M5) = 5 ^ e5 := by
    rw [← hS5_card]
    apply Nat.card_congr
    exact ((MulAut.conj m0M5).toEquiv.subtypeEquiv (fun x => by
      change x ∈ (S5_M : Subgroup M5) ↔ m0M5 * x * m0M5⁻¹ ∈ (S5' : Subgroup M5)
      constructor
      · intro hx'; change m0M5 * x * m0M5⁻¹ ∈ ((m0M5 • S5_M : Sylow 5 M5) : Set M5)
        rw [Sylow.coe_smul]; exact ⟨x, hx', rfl⟩
      · intro hx'; change m0M5 * x * m0M5⁻¹ ∈ ((m0M5 • S5_M : Sylow 5 M5) : Set M5) at hx'
        rw [Sylow.coe_smul] at hx'; rcases hx' with ⟨u, hu, hu_eq⟩
        have : u = x := (MulAut.conj m0M5).injective hu_eq
        rwa [← this])).symm
  let S5G : Subgroup G := (S5' : Subgroup M5).map M5.subtype
  have hS5G_card : Nat.card S5G = 5 ^ e5 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv, hS5'_card]
  have hS5G_leM5 : S5G ≤ M5 := by rintro _ ⟨s, _, rfl⟩; exact s.2
  have hy_norm_S5G : ∀ s ∈ S5G, y * s * y⁻¹ ∈ S5G := by
    have hgen_norm : ∀ s ∈ S5G, (m0 * y2 * m0⁻¹) * s * (m0 * y2 * m0⁻¹)⁻¹ ∈ S5G := by
      rintro _ ⟨s', hs', rfl⟩
      change s' ∈ ((m0M5 • S5_M : Sylow 5 M5) : Set M5) at hs'
      rw [Sylow.coe_smul] at hs'
      obtain ⟨s0, hs0, rfl⟩ := hs'
      obtain ⟨s1, hs1, hs1eq⟩ := hy2_norm s0 hs0
      refine ⟨m0M5 * s1 * m0M5⁻¹, ?_, ?_⟩
      · change m0M5 * s1 * m0M5⁻¹ ∈ ((m0M5 • S5_M : Sylow 5 M5) : Set M5)
        rw [Sylow.coe_smul]; exact ⟨s1, hs1, rfl⟩
      · change m0 * s1.1 * m0⁻¹ = (m0 * y2 * m0⁻¹) * (m0 * s0.1 * m0⁻¹) * (m0 * y2 * m0⁻¹)⁻¹
        have hs1' : s1.1 = y2 * s0.1 * y2⁻¹ := hs1eq
        rw [hs1']; group
    have hy_in : y ∈ Subgroup.zpowers (m0 * y2 * m0⁻¹) := hm0y2_gen.symm ▸ Subgroup.mem_zpowers y
    obtain ⟨i, hi⟩ := hy_in
    let w := m0 * y2 * m0⁻¹
    have hw_inv : ∀ s ∈ S5G, w⁻¹ * s * w ∈ S5G := by
      intro s hs
      have h3w : w ^ 3 = 1 := by
        have : orderOf w = 3 := ((MulAut.conj m0).orderOf_eq y2).trans hoy2
        exact this ▸ pow_orderOf_eq_one w
      have hwi : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using h3w)
      rw [hwi, show w ^ 2 = w * w by rw [pow_two]]
      have h1 := hgen_norm s hs
      have h2 := hgen_norm (w * s * w⁻¹) h1
      have heq : (w * w) * s * (w * w)⁻¹ = w * (w * s * w⁻¹) * w⁻¹ := by group
      have hwi2 : (w * w)⁻¹ = w := by rw [← pow_two, ← hwi, inv_inv]
      rw [hwi2] at heq
      rwa [← heq] at h2
    have hzpow_norm (k : ℤ) : ∀ s ∈ S5G, w ^ k * s * (w ^ k)⁻¹ ∈ S5G := by
      induction k using Int.induction_on with
      | zero => intro s hs; simpa using hs
      | succ n ih =>
        intro s hs
        have h1 := hgen_norm _ (ih s hs)
        have heq : w ^ (n + 1 : ℤ) * s * (w ^ (n + 1 : ℤ))⁻¹ = w * (w ^ (n : ℤ) * s * (w ^ (n : ℤ))⁻¹) * w⁻¹ := by
          rw [zpow_add_one]; group
        rwa [← heq] at h1
      | pred n ih =>
        intro s hs
        have h1 := hw_inv _ (ih s hs)
        have heq : w ^ (-(n : ℤ) - 1) * s * (w ^ (-(n : ℤ) - 1))⁻¹ =
            w⁻¹ * (w ^ (-(n : ℤ)) * s * (w ^ (-(n : ℤ)))⁻¹) * w := by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; group
        rwa [← heq] at h1
    intro s hs; rw [← hi]; exact hzpow_norm i s hs
  obtain ⟨m2, hm2, ht'_norm⟩ := frattini S5' hS5'_card t (Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
  let t' : G := m2 * t
  have ht'_N1 : t' ∈ N1 := N1.mul_mem (Subgroup.mem_sup_left hm2) (Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
  have ht'_q : q t' = tbar := by
    dsimp [t']; rw [map_mul, show q m2 = 1 from (QuotientGroup.eq_one_iff m2).mpr hm2, one_mul]
  have ht'_cent : ∀ s ∈ S5G, t' * s = s * t' := by
    intro s hs
    have hN1_2 : IsPGroup 2 N1 := isPGroup_sup_of_normal hM2
      (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hot, pow_one]))
    have hcomm_in : t' * s * t'⁻¹ * s⁻¹ ∈ N1 ⊓ S5G := by
      refine ⟨?_, ?_⟩
      · have hsE : s ∈ E := Subgroup.mem_sup_left (Subgroup.mem_sup_left (hS5G_leM5 hs))
        have h1 : s * t'⁻¹ * s⁻¹ ∈ N1 := hN1_conj s hsE t'⁻¹ (N1.inv_mem ht'_N1)
        have heq : t' * s * t'⁻¹ * s⁻¹ = t' * (s * t'⁻¹ * s⁻¹) := by group
        rw [heq]; exact N1.mul_mem ht'_N1 h1
      · obtain ⟨sM, hsM, rfl⟩ := hs
        exact S5G.mul_mem (ht'_norm sM hsM) (S5G.inv_mem ⟨sM, hsM, rfl⟩)
    have h5S5G : IsPGroup 5 S5G := S5'.isPGroup'.map M5.subtype
    have hbot : N1 ⊓ S5G = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ⟨ha1, ha2⟩
      obtain ⟨k1, hk1⟩ := isPGroup_exists_orderOf_eq_pow hN1_2 ⟨a, ha1⟩
      obtain ⟨k2, hk2⟩ := isPGroup_exists_orderOf_eq_pow h5S5G ⟨a, ha2⟩
      rw [Subgroup.orderOf_mk] at hk1 hk2
      have hcop : (2 ^ k1).Coprime (5 ^ k2) := ((by decide : Nat.Coprime 2 5).pow_left k1).pow_right k2
      have h1 : orderOf a = 1 := by
        have : orderOf a = Nat.gcd (2 ^ k1) (5 ^ k2) := by rw [← hk1, ← hk2, Nat.gcd_self]
        exact this.trans hcop
      exact orderOf_eq_one_iff.mp h1
    rw [hbot] at hcomm_in
    have h1 : t' * s * t'⁻¹ * s⁻¹ = 1 := hcomm_in
    calc t' * s = (t' * s * t'⁻¹ * s⁻¹) * (s * t') := by group
      _ = s * t' := by rw [h1, one_mul]
  let X : Set G := {u | u ∈ N1 ∧ q u = tbar ∧ ∀ s ∈ S5G, u * s = s * u}
  have : Fintype X := Fintype.ofFinite X
  let CM : Subgroup M :=
    { carrier := {m | ∀ s ∈ S5G, m.1 * s = s * m.1}
      one_mem' := fun s _ => by simp
      mul_mem' := fun {a b} ha hb s hs => by
        change (a.1 * b.1) * s = s * (a.1 * b.1)
        rw [mul_assoc, hb s hs, ← mul_assoc, ha s hs, mul_assoc]
      inv_mem' := fun {a} ha s hs => by
        change a.1⁻¹ * s = s * a.1⁻¹
        calc a.1⁻¹ * s = a.1⁻¹ * (s * a.1) * a.1⁻¹ := by group
          _ = a.1⁻¹ * (a.1 * s) * a.1⁻¹ := by rw [ha s hs]
          _ = s * a.1⁻¹ := by group }
  have hXcard : Nat.card X = Nat.card CM := by
    apply Nat.card_congr
    exact
      { toFun := fun u => ⟨⟨u.1 * t'⁻¹, (QuotientGroup.eq_one_iff _).mp (by
          change q (u.1 * t'⁻¹) = 1; rw [map_mul, map_inv, u.2.2.1, ht'_q, mul_inv_cancel])⟩,
          fun s hs => by
            change (u.1 * t'⁻¹) * s = s * (u.1 * t'⁻¹)
            have hts : t'⁻¹ * s = s * t'⁻¹ := by
              calc t'⁻¹ * s = t'⁻¹ * (s * t') * t'⁻¹ := by group
                _ = t'⁻¹ * (t' * s) * t'⁻¹ := by rw [ht'_cent s hs]
                _ = s * t'⁻¹ := by group
            rw [mul_assoc, hts, ← mul_assoc, u.2.2.2 s hs, mul_assoc]⟩
        invFun := fun m => ⟨m.1.1 * t', N1.mul_mem (Subgroup.mem_sup_left m.1.2) ht'_N1,
          by rw [map_mul, show q m.1.1 = 1 from (QuotientGroup.eq_one_iff m.1.1).mpr m.1.2, one_mul, ht'_q],
          fun s hs => by rw [mul_assoc, ht'_cent s hs, ← mul_assoc, m.2 s hs, mul_assoc]⟩
        left_inv := fun u => Subtype.ext (by group)
        right_inv := fun m => Subtype.ext (Subtype.ext (by group)) }
  have hX_nd3 : ¬ 3 ∣ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, hXcard]
    obtain ⟨k, hk⟩ := (hM2.to_subgroup CM).exists_card_eq; rw [hk]
    intro h3d; exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3d)
  let actY (u : X) : X := ⟨y * u.1 * y⁻¹,
    hN1_conj y (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers y))) u.1 u.2.1,
    by rw [map_mul, map_mul, map_inv, u.2.2.1, show q y * tbar = tbar * q y by
        change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq], mul_inv_cancel_right],
    fun s hs => by
      have hs' : y⁻¹ * s * y ∈ S5G := by
        have hyi : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hy3)
        rw [hyi, show y ^ 2 = y * y by rw [pow_two]]
        have h1 := hy_norm_S5G s hs
        have h2 := hy_norm_S5G (y * s * y⁻¹) h1
        have heq : (y * y) * s * (y * y)⁻¹ = y * (y * s * y⁻¹) * y⁻¹ := by group
        have h3 : (y * y)⁻¹ = y := by rw [← pow_two, ← hyi, inv_inv]
        rw [h3] at heq; rwa [← heq] at h2
      have hcomm := u.2.2.2 (y⁻¹ * s * y) hs'
      calc (y * u.1 * y⁻¹) * s = y * (u.1 * (y⁻¹ * s * y)) * y⁻¹ := by group
        _ = y * ((y⁻¹ * s * y) * u.1) * y⁻¹ := by rw [hcomm]
        _ = s * (y * u.1 * y⁻¹) := by group⟩
  let σ : Equiv.Perm X :=
    { toFun := actY, invFun := fun u => actY (actY u)
      left_inv := fun u => Subtype.ext (by
        change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
        have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
          rw [pow_succ, pow_two]; group
        rw [h1, hy3]; group)
      right_inv := fun u => Subtype.ext (by
        change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
        have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
          rw [pow_succ, pow_two]; group
        rw [h1, hy3]; group) }
  have hσ3 : σ ^ 3 ^ 1 = 1 := by
    ext u
    change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
    have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
      rw [pow_succ, pow_two]; group
    rw [h1, hy3]; group
  obtain ⟨u0, hu0⟩ := Equiv.Perm.exists_fixed_point_of_prime hX_nd3 hσ3
  have hu0_y : y * u0.1 * y⁻¹ = u0.1 := congrArg Subtype.val hu0
  have hm_in : u0.1 * t⁻¹ ∈ M ⊓ Subgroup.centralizer ({y} : Set G) := by
    refine ⟨(QuotientGroup.eq_one_iff _).mp (by
      change q (u0.1 * t⁻¹) = 1; rw [map_mul, map_inv, u0.2.2.1, mul_inv_cancel]),
      Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have hcy_u : u0.1 * y = y * u0.1 := (mul_inv_eq_iff_eq_mul.mp hu0_y).symm
    have hcy_t : t⁻¹ * y = y * t⁻¹ := by
      calc t⁻¹ * y = t⁻¹ * (y * t) * t⁻¹ := by group
        _ = t⁻¹ * (t * y) * t⁻¹ := by rw [hyt.eq]
        _ = y * t⁻¹ := by group
    rw [mul_assoc, hcy_t, ← mul_assoc, hcy_u, mul_assoc]
  rw [hMCy_bot] at hm_in
  have hu0_eq : u0.1 = t := mul_inv_eq_one.mp hm_in
  have hS5G_leCt : S5G ≤ Subgroup.centralizer ({t} : Set G) := fun s hs =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hu0_eq ▸ u0.2.2.2 s hs).symm
  exact (dvd_pow_self 5 he5_pos.ne').trans (hS5G_card ▸ Subgroup.card_dvd_of_le hS5G_leCt)

private theorem extract_q8_of_no_v4 {H : Type*} [Group H] [Finite H]
    (R : Subgroup H) [R.Normal] (hR2 : IsPGroup 2 R)
    {tH yH : H} (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3)
    (htH_Z : tH ∈ Subgroup.center H) (htH_R : tH ∈ R)
    (hCRy : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ Subgroup.zpowers tH)
    (hno_v4 : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
      Commute e1 (yH * e1 * yH⁻¹) →
      e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False)
    (W : Subgroup R) (hW_t : (⟨tH, htH_R⟩ : R) ∈ W) (hW_gt : 2 < Nat.card W)
    (hW_y : ∀ w ∈ W, (⟨yH * w.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› w.1 w.2 yH⟩ : R) ∈ W) :
    ∃ a ∈ W, a.1 ^ 2 = tH ∧
      let b : H := yH * a.1 * yH⁻¹
      let c : H := yH ^ 2 * a.1 * (yH ^ 2)⁻¹
      a.1 * b * a.1⁻¹ * b⁻¹ = tH ∧ (a.1 * b = c ∨ a.1 * b = c * tH) ∧
      (a.1 * b * c = 1 ∨ a.1 * b * c = tH) ∧
      (∀ w ∈ W, w.1 * a.1 * w.1⁻¹ = a.1 ∨ w.1 * a.1 * w.1⁻¹ = a.1 * tH) ∧
      (∀ w ∈ W, w.1 * b * w.1⁻¹ = b ∨ w.1 * b * w.1⁻¹ = b * tH) := by
  classical
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have hy3 : yH ^ 3 = 1 := hoyH ▸ pow_orderOf_eq_one yH
  let TW : Subgroup W := Subgroup.zpowers ⟨⟨tH, htH_R⟩, hW_t⟩
  have hTW_Z : TW ≤ Subgroup.center W := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr; intro w
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp htH_Z w.1.1)))
  have hTW_n : TW.Normal := ⟨fun a ha w => by
    have := Subgroup.mem_center_iff.mp (hTW_Z ha) w; rwa [this, mul_inv_cancel_right]⟩
  have hTW_card : Nat.card TW = 2 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk, hotH]
  let Wbar := W ⧸ TW
  let qW := QuotientGroup.mk' TW
  have : Nontrivial Wbar := Finite.one_lt_card_iff_nontrivial.mp (by
    change 1 < Nat.card (W ⧸ TW)
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup TW
    rw [hTW_card] at h1; omega)
  have hW2 : IsPGroup 2 W := hR2.to_subgroup W
  have hWbar2 : IsPGroup 2 Wbar := hW2.to_quotient TW
  have hZWbar_nt : Nontrivial (Subgroup.center Wbar) := hWbar2.center_nontrivial
  have h2Z : 2 ∣ Nat.card (Subgroup.center Wbar) :=
    (hWbar2.to_subgroup (Subgroup.center Wbar)).card_eq_or_dvd.resolve_left
      (fun h1 => (not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h1).1) hZWbar_nt)
  obtain ⟨abar0, habar0⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Wbar) 2 h2Z
  obtain ⟨a, ha_q⟩ := QuotientGroup.mk'_surjective TW abar0.1
  have ha_ne_t : a ∉ TW := by
    intro haTW
    have h1 : abar0.1 = 1 := ha_q ▸ (QuotientGroup.eq_one_iff a).mpr haTW
    have h2 : abar0 = 1 := Subtype.ext h1
    rw [h2, orderOf_one] at habar0; omega
  have ha_sq_TW : a ^ 2 ∈ TW := (QuotientGroup.eq_one_iff _).mp (by
    change qW (a ^ 2) = 1
    rw [map_pow, ha_q]
    exact congrArg Subtype.val (habar0 ▸ pow_orderOf_eq_one abar0))
  let bW : W := ⟨⟨yH * a.1.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 yH⟩, hW_y a.1 a.2⟩
  let cW : W := ⟨⟨yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 (yH ^ 2)⟩, by
    have h1 := hW_y bW.1 bW.2
    have heq : yH * (yH * a.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹ := by
      rw [pow_two]; group
    convert h1 using 1; exact Subtype.ext heq.symm⟩
  have ha_Z : ∀ w : W, w * a * w⁻¹ * a⁻¹ ∈ TW := fun w => (QuotientGroup.eq_one_iff _).mp (by
    change qW (w * a * w⁻¹ * a⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha_q,
      Subgroup.mem_center_iff.mp abar0.2 (qW w)]; group)
  have hb_Z : ∀ w : W, w * bW * w⁻¹ * bW⁻¹ ∈ TW := fun w => by
    let w0 : W := ⟨⟨yH⁻¹ * w.1.1 * yH, by
      simpa [inv_inv] using Subgroup.Normal.conj_mem ‹R.Normal› w.1.1 w.1.2 yH⁻¹⟩, by
      have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hy3)
      have h1 := hW_y w.1 w.2
      have h2 := hW_y _ h1
      have heq : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH⁻¹ * w.1.1 * yH := by
        have h3 : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * w.1.1 * (yH ^ 2)⁻¹ := by rw [pow_two]; group
        rw [h3, ← hyi, inv_inv]
      convert h2 using 1; exact Subtype.ext heq.symm⟩
    obtain ⟨i, hi⟩ := ha_Z w0
    refine ⟨i, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hval := congrArg (fun u : W => yH * u.1.1 * yH⁻¹) hi
    have htfix : yH * tH ^ i * yH⁻¹ = tH ^ i := by
      rw [(show Commute yH tH from Subgroup.mem_center_iff.mp htH_Z yH).zpow_right i, mul_inv_cancel_right]
    have hval2 : yH * (w0.1.1 * a.1.1 * w0.1.1⁻¹ * a.1.1⁻¹) * yH⁻¹ =
        w.1.1 * bW.1.1 * w.1.1⁻¹ * bW.1.1⁻¹ := by dsimp [w0, bW]; group
    simpa [htfix, hval2] using hval
  have hfpf_Wbar : ∀ w : W, yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ ∈ Subgroup.zpowers tH → w ∈ TW := by
    intro w hw
    obtain ⟨i, hi⟩ := hw
    let z := tH ^ i
    have hi' : tH ^ i = yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ := hi
    have hw_eq : yH * w.1.1 * yH⁻¹ = z * w.1.1 := by dsimp [z]; rw [hi']; group
    have hz_comm : Commute yH z := (show Commute yH tH from Subgroup.mem_center_iff.mp htH_Z yH).zpow_right i
    have hz3 : z ^ 3 = 1 := by
      have hstep (u : H) (hu : yH * u * yH⁻¹ = z * u) : yH * (z * u) * yH⁻¹ = z * (z * u) := by
        calc yH * (z * u) * yH⁻¹ = (yH * z * yH⁻¹) * (yH * u * yH⁻¹) := by group
          _ = z * (z * u) := by rw [hz_comm.eq, mul_inv_cancel_right, hu]
      have h1 : w.1.1 = z ^ 3 * w.1.1 := by
        calc w.1.1 = yH ^ 3 * w.1.1 * (yH ^ 3)⁻¹ := by rw [hy3]; group
          _ = yH * (yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹) * yH⁻¹ := by rw [pow_succ, pow_two]; group
          _ = yH * (yH * (z * w.1.1) * yH⁻¹) * yH⁻¹ := by rw [hw_eq]
          _ = yH * (z * (z * w.1.1)) * yH⁻¹ := by rw [hstep w.1.1 hw_eq]
          _ = (yH * z * yH⁻¹) * (yH * (z * w.1.1) * yH⁻¹) := by group
          _ = z * (z * (z * w.1.1)) := by rw [hz_comm.eq, mul_inv_cancel_right, hstep w.1.1 hw_eq]
          _ = z ^ 3 * w.1.1 := by rw [pow_succ, pow_two]; group
      exact mul_right_cancel (b := w.1.1) (by simpa using h1.symm)
    have hz2 : z ^ 2 = 1 := by
      dsimp [z]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht2, one_zpow]
    have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
      _ = 1 := by rw [hz3, hz2]; group
    have hfix : yH * w.1.1 * yH⁻¹ = w.1.1 := by rw [hw_eq, hz1, one_mul]
    obtain ⟨j, hj⟩ := hCRy w.1.1 w.1.2 hfix
    exact ⟨j, Subtype.ext (Subtype.ext hj)⟩
  have habc_TW : a * bW * cW ∈ TW := by
    apply hfpf_Wbar (a * bW * cW)
    have h1 : yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ = bW.1.1 * cW.1.1 * a.1.1 := by
      have hyc : yH * cW.1.1 * yH⁻¹ = a.1.1 := by
        dsimp [cW]
        have h3 : yH * (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a.1.1 * (yH ^ 3)⁻¹ := by
          rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
        rw [h3, hy3]; group
      have hyb : yH * bW.1.1 * yH⁻¹ = cW.1.1 := by dsimp [bW, cW]; rw [pow_two]; group
      calc yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹
          = (yH * a.1.1 * yH⁻¹) * (yH * bW.1.1 * yH⁻¹) * (yH * cW.1.1 * yH⁻¹) := by group
        _ = bW.1.1 * cW.1.1 * a.1.1 := by rw [hyb, hyc]
    obtain ⟨i, hi⟩ := ha_Z (bW * cW)
    refine ⟨i, ?_⟩
    have hval : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ = tH ^ i := by
      have h0 := congrArg (fun u : W => u.1.1) hi
      have heq : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ =
          (bW.1.1 * cW.1.1) * a.1.1 * (bW.1.1 * cW.1.1)⁻¹ * a.1.1⁻¹ := by group
      rw [heq]; exact h0.symm
    change tH ^ i = yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ * (a.1.1 * bW.1.1 * cW.1.1)⁻¹
    rw [h1]; exact hval.symm
  have hmem_tH (z : H) (hz : z ∈ Subgroup.zpowers tH) : z = 1 ∨ z = tH :=
    eq_one_or_eq_of_mem_of_card_eq_two (by rw [Nat.card_zpowers, hotH]) (Subgroup.mem_zpowers tH)
      (fun h1 => by rw [h1, orderOf_one] at hotH; omega) hz
  have hTW_val (w : W) (hw : w ∈ TW) : w.1.1 = 1 ∨ w.1.1 = tH := by
    obtain ⟨i, hi⟩ := hw
    exact hmem_tH w.1.1 ⟨i, congrArg (fun u : W => u.1.1) hi⟩
  have habc_eq : a.1.1 * bW.1.1 * cW.1.1 = 1 ∨ a.1.1 * bW.1.1 * cW.1.1 = tH := hTW_val _ habc_TW
  have ha_sq_eq : a.1.1 ^ 2 = 1 ∨ a.1.1 ^ 2 = tH := hTW_val _ ha_sq_TW
  have ha_sq_tH : a.1.1 ^ 2 = tH := by
    rcases ha_sq_eq with ha1 | hat
    · exfalso
      have hb1 : bW.1.1 ^ 2 = 1 := by dsimp [bW]; rw [conj_pow, ha1, mul_one, mul_inv_cancel]
      have hc1 : cW.1.1 ^ 2 = 1 := by dsimp [cW]; rw [conj_pow, ha1, mul_one, mul_inv_cancel]
      have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
      have hcinv : cW.1.1⁻¹ = cW.1.1 := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hc1)
      have hab_sq : (a.1.1 * bW.1.1) ^ 2 = 1 := by
        rcases habc_eq with h1 | ht
        · have hab : a.1.1 * bW.1.1 = cW.1.1 := by
            calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
              _ = cW.1.1 := by rw [h1, one_mul, hcinv]
          rw [hab, hc1]
        · have hab : a.1.1 * bW.1.1 = cW.1.1 * tH := by
            have hcomm_ct : Commute tH cW.1.1 := (Subgroup.mem_center_iff.mp htH_Z cW.1.1).symm
            calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
              _ = tH * cW.1.1 := by rw [ht, hcinv]
              _ = cW.1.1 * tH := hcomm_ct.eq
          rw [hab, (show Commute cW.1.1 tH from Subgroup.mem_center_iff.mp htH_Z cW.1.1).mul_pow,
            hc1, ht2, one_mul]
      have hab_comm : Commute a.1.1 bW.1.1 := by
        have h1 : a.1.1 * bW.1.1 = (a.1.1 * bW.1.1)⁻¹ :=
          (inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hab_sq)).symm
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hb1),
          inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ha1)] at h1
        exact h1
      rcases habc_eq with h1 | ht
      · have ha_ne1 : a.1.1 ≠ 1 := fun h0 => ha_ne_t (by
          have : a = 1 := Subtype.ext (Subtype.ext h0); rw [this]; exact TW.one_mem)
        exact hno_v4 a.1.1 ha_ne1 ha1 hab_comm h1
      · let e1 := a.1.1 * tH
        have he1_ne : e1 ≠ 1 := fun h0 => ha_ne_t (by
          have : a.1.1 = tH := (mul_eq_one_iff_eq_inv.mp h0).trans htinv
          exact ⟨1, Subtype.ext (Subtype.ext (by simpa using this.symm))⟩)
        have hct_a : Commute a.1.1 tH := Subgroup.mem_center_iff.mp htH_Z a.1.1
        have he1_sq : e1 ^ 2 = 1 := by
          dsimp [e1]; rw [hct_a.mul_pow, ha1, ht2, one_mul]
        have hye1 : yH * e1 * yH⁻¹ = bW.1.1 * tH := by
          dsimp [e1, bW]
          have hyt' : yH * tH * yH⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)
          calc yH * (a.1.1 * tH) * yH⁻¹ = (yH * a.1.1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
            _ = bW.1.1 * tH := by rw [hyt']
        have hy2e1 : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = cW.1.1 * tH := by
          dsimp [e1, cW]
          have hy2t : yH ^ 2 * tH * (yH ^ 2)⁻¹ = tH :=
            mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z (yH ^ 2))
          calc yH ^ 2 * (a.1.1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
            _ = cW.1.1 * tH := by rw [hy2t]
        have he1_comm : Commute e1 (yH * e1 * yH⁻¹) := by
          rw [hye1]
          have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
          change (a.1.1 * tH) * (bW.1.1 * tH) = (bW.1.1 * tH) * (a.1.1 * tH)
          calc a.1.1 * tH * (bW.1.1 * tH) = a.1.1 * (tH * bW.1.1) * tH := by group
            _ = a.1.1 * (bW.1.1 * tH) * tH := by rw [hct_b.eq.symm]
            _ = (a.1.1 * bW.1.1) * (tH * tH) := by group
            _ = (bW.1.1 * a.1.1) * (tH * tH) := by rw [hab_comm.eq]
            _ = bW.1.1 * (a.1.1 * tH) * tH := by group
            _ = bW.1.1 * (tH * a.1.1) * tH := by rw [hct_a.eq]
            _ = (bW.1.1 * tH) * (a.1.1 * tH) := by group
        have he1_prod : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 := by
          rw [hye1, hy2e1]
          have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
          calc (a.1.1 * tH) * (bW.1.1 * tH) * (cW.1.1 * tH)
              = a.1.1 * (tH * bW.1.1) * tH * (cW.1.1 * tH) := by group
            _ = a.1.1 * (bW.1.1 * tH) * tH * (cW.1.1 * tH) := by rw [hct_b.eq.symm]
            _ = a.1.1 * bW.1.1 * tH ^ 2 * (cW.1.1 * tH) := by rw [pow_two]; group
            _ = a.1.1 * bW.1.1 * cW.1.1 * tH := by rw [ht2]; group
            _ = tH * tH := by rw [ht]
            _ = 1 := by rw [← pow_two, ht2]
        exact hno_v4 e1 he1_ne he1_sq he1_comm he1_prod
    · exact hat
  have hb_sq_tH : bW.1.1 ^ 2 = tH := by
    dsimp [bW]; rw [conj_pow, ha_sq_tH, mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)]
  have hc_sq_tH : cW.1.1 ^ 2 = tH := by
    dsimp [cW]; rw [conj_pow, ha_sq_tH, mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z (yH ^ 2))]
  have hab_coset : a.1.1 * bW.1.1 = cW.1.1 ∨ a.1.1 * bW.1.1 = cW.1.1 * tH := by
    have hct_c : Commute cW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z cW.1.1
    have hcinv : cW.1.1⁻¹ = cW.1.1 * tH := by
      apply mul_left_cancel (a := cW.1.1)
      rw [mul_inv_cancel, ← mul_assoc, ← pow_two, hc_sq_tH, ← pow_two, ht2]
    rcases habc_eq with h1 | ht
    · right
      calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
        _ = cW.1.1 * tH := by rw [h1, one_mul, hcinv]
    · left
      calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
        _ = tH * (cW.1.1 * tH) := by rw [ht, hcinv]
        _ = cW.1.1 * (tH * tH) := by rw [← mul_assoc, hct_c.eq.symm, mul_assoc]
        _ = cW.1.1 := by rw [← pow_two, ht2, mul_one]
  have hab_comm_tH : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = tH := by
    rcases hTW_val _ (hb_Z a) with h1 | ht
    · exfalso
      have hcm : Commute a.1.1 bW.1.1 := by
        have h0 : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = 1 := h1
        calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹) * (bW.1.1 * a.1.1) := by group
          _ = bW.1.1 * a.1.1 := by rw [h0, one_mul]
      have hsq1 : (a.1.1 * bW.1.1) ^ 2 = 1 := by
        rw [hcm.mul_pow, ha_sq_tH, hb_sq_tH, ← pow_two, ht2]
      have hsqt : (a.1.1 * bW.1.1) ^ 2 = tH := by
        rcases hab_coset with h | h
        · rw [h, hc_sq_tH]
        · rw [h, (show Commute cW.1.1 tH from Subgroup.mem_center_iff.mp htH_Z cW.1.1).mul_pow,
            hc_sq_tH, ht2, mul_one]
      have ht1 : tH = 1 := hsqt.symm.trans hsq1
      rw [ht1, orderOf_one] at hotH; omega
    · exact ht
  have hwa : ∀ w ∈ W, w.1 * a.1.1 * w.1⁻¹ = a.1.1 ∨ w.1 * a.1.1 * w.1⁻¹ = a.1.1 * tH := by
    intro w hw
    rcases hTW_val _ (ha_Z ⟨w, hw⟩) with h1 | ht
    · left; exact mul_inv_eq_one.mp h1
    · right
      have hct_a : Commute a.1.1 tH := Subgroup.mem_center_iff.mp htH_Z a.1.1
      have ht' : w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹ = tH := ht
      calc w.1 * a.1.1 * w.1⁻¹ = (w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹) * a.1.1 := by group
        _ = tH * a.1.1 := by rw [ht']
        _ = a.1.1 * tH := hct_a.eq.symm
  have hwb : ∀ w ∈ W, w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 ∨ w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 * tH := by
    intro w hw
    rcases hTW_val _ (hb_Z ⟨w, hw⟩) with h1 | ht
    · left; exact mul_inv_eq_one.mp h1
    · right
      have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
      have ht' : w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹ = tH := ht
      calc w.1 * bW.1.1 * w.1⁻¹ = (w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹) * bW.1.1 := by group
        _ = tH * bW.1.1 := by rw [ht']
        _ = bW.1.1 * tH := hct_b.eq.symm
  exact ⟨a.1, a.2, ha_sq_tH, hab_comm_tH, hab_coset, habc_eq, hwa, hwb⟩

private theorem false_of_rational_q8_ext_s3 {H : Type*} [Group H] [Fintype H]
    (hrH : IsRational H) (R : Subgroup H) [R.Normal] (hR2 : IsPGroup 2 R)
    {tH yH a : H} (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3)
    (htH_Z : tH ∈ Subgroup.center H) (hHR6 : Nat.card (H ⧸ R) ∣ 6)
    (_h3H : 3 ∣ Nat.card H) (hRnd3 : ¬ 3 ∣ Nat.card R)
    (haR : a ∈ R) (ha_sq : a ^ 2 = tH)
    (hab_comm : a * (yH * a * yH⁻¹) * a⁻¹ * (yH * a * yH⁻¹)⁻¹ = tH)
    (hab_coset : a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ ∨
      a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ * tH)
    (hR_cover : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
      r = yH * a * yH⁻¹ ∨ r = yH * a * yH⁻¹ * tH ∨
      r = a * (yH * a * yH⁻¹) ∨ r = a * (yH * a * yH⁻¹) * tH)
    (hR_card : Nat.card R = 8) : False := by
  classical
  let b : H := yH * a * yH⁻¹
  let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
  let c' : H := a * b
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have ht_ne1 : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hotH; omega
  have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
  have hy3 : yH ^ 3 = 1 := hoyH ▸ pow_orderOf_eq_one yH
  have hct (u : H) : Commute u tH := Subgroup.mem_center_iff.mp htH_Z u
  have hb_sq : b ^ 2 = tH := by
    dsimp [b]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct yH)]
  have hc_sq : c ^ 2 = tH := by
    dsimp [c]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
  have hc'_sq : c' ^ 2 = tH := by
    rcases hab_coset with h | h
    · change (a * b) ^ 2 = tH; rw [h, hc_sq]
    · change (a * b) ^ 2 = tH; rw [h, (hct c).mul_pow, hc_sq, ht2, mul_one]
  have hba : b * a = c' * tH := by
    dsimp [c']
    have h1 : a * b = tH * (b * a) := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = tH * (b * a) := by rw [hab_comm]
    calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
      _ = tH * (a * b) := by rw [← h1]
      _ = (a * b) * tH := (hct (a * b)).eq.symm
  have hac' : a * c' = b * tH := by
    dsimp [c']; rw [← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm]
  have hc'a : c' * a = b := by
    dsimp [c']; rw [mul_assoc, hba]; dsimp [c']
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
  have hbc' : b * c' = a := by
    calc b * c' = (b * a) * b := by dsimp [c']; group
      _ = (a * b) * (tH * b) := by rw [hba]; dsimp [c']; group
      _ = (a * b) * (b * tH) := by rw [(hct b).eq.symm]
      _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
      _ = a * tH ^ 2 := by rw [hb_sq, pow_two]
      _ = a := by rw [ht2, mul_one]
  have hc'b : c' * b = a * tH := by
    dsimp [c']; rw [mul_assoc, ← pow_two, hb_sq]
  have hsq_tH_of_coset (u : H) (hu : u ^ 2 = tH) : (u * tH) ^ 2 = tH := by
    rw [(hct u).mul_pow, hu, ht2, mul_one]
  -- Every element of R not in {1, tH} has square tH; {a, a*tH}, {b, b*tH}, {c', c'*tH} are pairwise disjoint.
  have hbc'_disj : b ≠ c' ∧ b ≠ c' * tH := by
    constructor
    · intro hbc
      have ha_eq : a = tH := by rw [← hbc', hbc, ← pow_two, hc'_sq]
      rw [ha_eq, ht2] at ha_sq; exact ht_ne1 ha_sq.symm
    · intro hbc
      have ha_eq : a = 1 := by
        calc a = b * c' := hbc'.symm
          _ = (c' * tH) * c' := by rw [hbc]
          _ = c' * (c' * tH) := by rw [mul_assoc, (hct c').eq.symm]
          _ = c' ^ 2 * tH := by rw [← mul_assoc, ← pow_two]
          _ = 1 := by rw [hc'_sq, ← pow_two, ht2]
      rw [ha_eq, one_pow] at ha_sq; exact ht_ne1 ha_sq.symm
  -- Show |H / R| = 6 and |H| = 48.
  let qR := QuotientGroup.mk' R
  have hoyR : orderOf (qR yH) = 3 := by
    have hd := orderOf_map_dvd qR yH; rw [hoyH] at hd
    refine ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left fun h1 => ?_
    have hyR : yH ∈ R := (QuotientGroup.eq_one_iff yH).mp (orderOf_eq_one_iff.mp h1)
    have h3R : 3 ∣ Nat.card R := by
      have := orderOf_dvd_natCard (⟨yH, hyR⟩ : R); rwa [Subgroup.orderOf_mk, hoyH] at this
    exact hRnd3 h3R
  have h3HR : 3 ∣ Nat.card (H ⧸ R) := hoyR ▸ orderOf_dvd_natCard (qR yH)
  have hHR_noncomm : ¬ ∀ u v : H ⧸ R, u * v = v * u := by
    intro hcomm
    obtain ⟨w, hw⟩ := isConj_iff.mp (qR.map_isConj (isConj_inv_of_rational hrH yH))
    rw [hcomm w (qR yH), mul_inv_cancel_right, map_inv] at hw
    have h2 : (qR yH) ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hw
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [hoyR] at hd; omega
  have hHR_card : Nat.card (H ⧸ R) = 6 := by
    have hpos : 0 < Nat.card (H ⧸ R) := Nat.card_pos
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hHR6
    obtain ⟨k, hk⟩ := h3HR
    have hk2 : k = 1 ∨ k = 2 := by omega
    rcases hk2 with rfl | rfl
    · exfalso
      have : IsCyclic (H ⧸ R) := isCyclic_of_prime_card (by simpa using hk)
      exact hHR_noncomm (fun u v => mul_comm' u v)
    · simpa using hk
  have hH_card : Nat.card H = 48 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup R, hHR_card, hR_card]
  -- Pick S : Sylow 2 H containing R (|S| = 16), pick g ∈ S \ R!
  obtain ⟨S, hRS⟩ := hR2.exists_le_sylow
  have hS_card : Nat.card (S : Subgroup H) = 16 := by
    obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
    have hd1 : 2 ^ k ∣ 48 := hH_card ▸ hk ▸ S.1.card_subgroup_dvd_card
    have hd2 : 16 ∣ 2 ^ k := hk ▸ S.pow_dvd_card_of_pow_dvd_card (n := 4) (hH_card ▸ (by decide : 2 ^ 4 ∣ 48))
    have hle1 : 16 ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hd2
    have hlt5 : k < 5 := by
      by_contra! h5
      exact (by decide : ¬ 32 ∣ 48) ((show 2 ^ 5 ∣ 2 ^ k from pow_dvd_pow 2 h5).trans hd1)
    have hge4 : 4 ≤ k := by
      by_contra! h4
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this; omega
    rw [hk, show k = 4 by omega]; rfl
  have hex_g : ∃ g ∈ (S : Subgroup H), g ∉ R := by
    by_contra! hall
    have hle : (S : Subgroup H) ≤ R := hall
    have := Subgroup.card_le_of_le hle
    rw [hS_card, hR_card] at this; omega
  obtain ⟨g, hgS, hgR⟩ := hex_g
  have hg2_R : g ^ 2 ∈ R := by
    have hRsub_idx : (R.subgroupOf S).index = 2 := by
      have hcardR : Nat.card (R.subgroupOf S) = 8 := by
        rw [← hR_card]; apply Nat.card_congr
        exact { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, hRS u.2⟩, u.2⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 := (R.subgroupOf S).card_mul_index
      rw [hcardR, hS_card] at h1; omega
    have : (R.subgroupOf S).Normal := Subgroup.normal_of_index_eq_two hRsub_idx
    have hq2 : (QuotientGroup.mk' (R.subgroupOf S) ⟨g, hgS⟩) ^ 2 = 1 := by
      have := pow_card_eq_one' (x := QuotientGroup.mk' (R.subgroupOf S) ⟨g, hgS⟩)
      rwa [show Nat.card (S ⧸ R.subgroupOf S) = 2 from hRsub_idx] at this
    rw [← map_pow] at hq2
    have hmem : (⟨g, hgS⟩ : S) ^ 2 ∈ R.subgroupOf S := (QuotientGroup.eq_one_iff _).mp hq2
    exact hmem
  -- Show ∃ z ∈ H \ R with z^2 ∈ R and orderOf z = 8!
  have hex_z : ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
    have ord8_of_sq_tH (z : H) (hzsq : (z ^ 2) ^ 2 = tH) : orderOf z = 8 := by
      have hz4 : z ^ 4 = tH := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hzsq]
      have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hz4, ht2]
      have hd := orderOf_dvd_of_pow_eq_one hz8
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
      have hk3 : k = 3 := by
        by_contra hne
        have hle2 : k ≤ 2 := by omega
        have hd4 : orderOf z ∣ 4 := hk ▸ pow_dvd_pow 2 hle2
        have h1 : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd4
        exact ht_ne1 (hz4.symm.trans h1)
      rw [hk, hk3]; rfl
    have hex_z_of_sq_in_tH (hg2_t : g ^ 2 = 1 ∨ g ^ 2 = tH) :
        ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
      -- Find v ∈ {a, b, c'} such that g * v * g⁻¹ ∉ {v, v*tH}.
      have hgy_inv : qR g * qR yH * (qR g)⁻¹ = (qR yH)⁻¹ := by
        have hord_g : orderOf (qR g) = 2 := by
          have h2 : (qR g) ^ 2 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hg2_R
          exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)).resolve_left
            (fun h1 => hgR ((QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp h1)))
        have hy_idx : (Subgroup.zpowers (qR yH)).index = 2 := by
          have h1 := (Subgroup.zpowers (qR yH)).card_mul_index
          rw [Nat.card_zpowers, hoyR, hHR_card] at h1; omega
        have hy_n : (Subgroup.zpowers (qR yH)).Normal := Subgroup.normal_of_index_eq_two hy_idx
        obtain ⟨i, hi⟩ := hy_n.conj_mem _ (Subgroup.mem_zpowers _) (qR g)
        let r := (i % 3).toNat
        have hpow_r : (qR yH) ^ r = qR g * qR yH * (qR g)⁻¹ := by
          rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))]
          exact zpow_eq_zpow_iff_modEq.mpr (by rw [hoyR]; exact Int.mod_modEq i 3)
        have hrlt : r < 3 := by dsimp [r]; omega
        interval_cases r
        · exfalso; simp only [pow_zero] at hpow_r
          have : qR yH = 1 := by
            calc qR yH = (qR g)⁻¹ * (qR g * qR yH * (qR g)⁻¹) * qR g := by group
              _ = 1 := by rw [← hpow_r]; group
          rw [this, orderOf_one] at hoyR; omega
        · exfalso; simp only [pow_one] at hpow_r
          have hcomm_gy : Commute (qR g) (qR yH) := mul_inv_eq_iff_eq_mul.mp hpow_r.symm
          have htop : Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            have hd1 : 3 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) : Subgroup (H ⧸ R)) := by
              have := Subgroup.card_dvd_of_le (le_sup_left : Subgroup.zpowers (qR yH) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g))
              rwa [Nat.card_zpowers, hoyR] at this
            have hd2 : 2 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) : Subgroup (H ⧸ R)) := by
              have := Subgroup.card_dvd_of_le (le_sup_right : Subgroup.zpowers (qR g) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g))
              rwa [Nat.card_zpowers, hord_g] at this
            rw [hHR_card]
            exact Nat.dvd_antisymm (by rw [← hHR_card]; exact Subgroup.card_subgroup_dvd_card _)
              ((by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd hd1 hd2)
          apply hHR_noncomm; intro u v
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR g)) (htop.symm ▸ Subgroup.mem_top u)
          obtain ⟨v1, hv1, v2, hv2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR g)) (htop.symm ▸ Subgroup.mem_top v)
          obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
          have hc1 := hcomm_gy.zpow_zpow a2 b1
          have hc2 := hcomm_gy.symm.zpow_zpow a1 b2
          have hc3 : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
          have hc4 : (qR g) ^ a2 * (qR g) ^ b2 = (qR g) ^ b2 * (qR g) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
          calc (qR yH) ^ a1 * (qR g) ^ a2 * ((qR yH) ^ b1 * (qR g) ^ b2)
              = (qR yH) ^ a1 * ((qR g) ^ a2 * (qR yH) ^ b1) * (qR g) ^ b2 := by group
            _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR g) ^ a2) * (qR g) ^ b2 := by rw [hc1.eq]
            _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR g) ^ a2 * (qR g) ^ b2) := by group
            _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR g) ^ b2 * (qR g) ^ a2) := by rw [hc3, hc4]
            _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR g) ^ b2) * (qR g) ^ a2 := by group
            _ = (qR yH) ^ b1 * ((qR g) ^ b2 * (qR yH) ^ a1) * (qR g) ^ a2 := by rw [hc2.eq]
            _ = (qR yH) ^ b1 * (qR g) ^ b2 * ((qR yH) ^ a1 * (qR g) ^ a2) := by group
        · rw [← hpow_r]; apply mul_right_cancel (b := qR yH)
          rw [← pow_succ, show (2 : ℕ) + 1 = 3 by rfl, inv_mul_cancel, ← hoyR, pow_orderOf_eq_one]
      have hnot_fix_all : ¬ ((g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH) ∧
          (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH)) := by
        rintro ⟨hga, hgb⟩
        have hgy_R : (g * yH * g⁻¹) * yH ∈ R := (QuotientGroup.eq_one_iff _).mp (by
          change qR ((g * yH * g⁻¹) * yH) = 1
          rw [map_mul, map_mul, map_mul, map_inv, hgy_inv, inv_mul_cancel])
        let r0 := (g * yH * g⁻¹) * yH
        have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy3])
        have hgy_eq : g * yH * g⁻¹ = r0 * yH ^ 2 := by dsimp [r0]; rw [← hyi]; group
        have hway1 : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b ∨
            (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b * tH := by
          have hg_inv_a : g⁻¹ * a * g = a ∨ g⁻¹ * a * g = a * tH := by
            rcases hga with h | h
            · left; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹) * g := by rw [h]
                _ = a := by group
            · right; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹ * tH) * g := by rw [h, mul_assoc a tH tH, ← pow_two, ht2, mul_one]
                _ = a * (g⁻¹ * tH * g) := by group
                _ = a * tH := by rw [show g⁻¹ * tH * g = tH from by rw [(hct g⁻¹).eq, inv_mul_cancel_right]]
          have heq : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = g * (yH * (g⁻¹ * a * g) * yH⁻¹) * g⁻¹ := by group
          rw [heq]
          rcases hg_inv_a with h1 | h1
          · rw [h1]; exact hgb
          · rw [h1]
            have hyat : yH * (a * tH) * yH⁻¹ = b * tH := by
              calc yH * (a * tH) * yH⁻¹ = (yH * a * yH⁻¹) * (yH * tH * yH⁻¹) := by group
                _ = b * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct yH)]
            rw [hyat]
            have hgt : g * tH * g⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (hct g)
            rcases hgb with h2 | h2
            · right; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
                _ = b * tH := by rw [h2, hgt]
            · left; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
                _ = b * tH * tH := by rw [h2, hgt]
                _ = b := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        have hway2 : r0 * c * r0⁻¹ = c' ∨ r0 * c * r0⁻¹ = c' * tH := by
          have hc_in : c = c' ∨ c = c' * tH := by
            rcases hab_coset with h | h
            · left; exact h.symm
            · right; calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
                _ = c' * tH := by rw [← h]
          have hconj_c' (r : H) (hr : r ∈ R) : r * c' * r⁻¹ = c' ∨ r * c' * r⁻¹ = c' * tH := by
            have hconj_t (u : H) (hu : u * c' * u⁻¹ = c' ∨ u * c' * u⁻¹ = c' * tH) :
                (u * tH) * c' * (u * tH)⁻¹ = c' ∨ (u * tH) * c' * (u * tH)⁻¹ = c' * tH := by
              have : (u * tH) * c' * (u * tH)⁻¹ = u * c' * u⁻¹ := by
                calc (u * tH) * c' * (u * tH)⁻¹ = u * (tH * c') * tH⁻¹ * u⁻¹ := by group
                  _ = u * (c' * tH) * tH⁻¹ * u⁻¹ := by rw [(hct c').eq.symm]
                  _ = u * c' * u⁻¹ := by group
              rwa [this]
            have ha_c' : a * c' * a⁻¹ = c' * tH := by
              apply mul_right_cancel (b := a)
              calc a * c' * a⁻¹ * a = a * c' := inv_mul_cancel_right _ _
                _ = b * tH := hac'
                _ = c' * a * tH := by rw [hc'a]
                _ = c' * (a * tH) := mul_assoc _ _ _
                _ = c' * (tH * a) := by rw [(hct a).eq]
                _ = c' * tH * a := (mul_assoc _ _ _).symm
            have hb_c' : b * c' * b⁻¹ = c' * tH := by
              rw [hbc']; apply mul_right_cancel (b := b)
              rw [inv_mul_cancel_right, mul_assoc, (hct b).eq.symm, ← mul_assoc, hc'b,
                mul_assoc, ← pow_two, ht2, mul_one]
            have hc'_c' : c' * c' * c'⁻¹ = c' := by group
            rcases hR_cover r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; group
            · left; exact mul_inv_eq_iff_eq_mul.mpr (hct c').symm
            · right; exact ha_c'
            · exact hconj_t a (Or.inr ha_c')
            · right; exact hb_c'
            · exact hconj_t b (Or.inr hb_c')
            · left; exact hc'_c'
            · exact hconj_t c' (Or.inl hc'_c')
          rcases hc_in with h | h
          · rw [h]; exact hconj_c' r0 hgy_R
          · rw [h]
            have hrt : r0 * tH * r0⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (hct r0)
            rcases hconj_c' r0 hgy_R with h2 | h2
            · right; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
                _ = c' * tH := by rw [h2, hrt]
            · left; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
                _ = c' * tH * tH := by rw [h2, hrt]
                _ = c' := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        have hEq : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = r0 * c * r0⁻¹ := by
          rw [hgy_eq]; dsimp [c]; group
        rw [hEq] at hway1
        rcases hway1 with h1 | h1 <;> rcases hway2 with h2 | h2
        · exact hbc'_disj.1 (h1.symm.trans h2)
        · exact hbc'_disj.2 (h1.symm.trans h2)
        · exact hbc'_disj.2 (by calc b = (b * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h1, h2])
        · exact hbc'_disj.1 (mul_right_cancel (b := tH) (h1.symm.trans h2))
      have prod_sq_tH (v w : H) (hvR : v ∈ R) (hgv : g * v * g⁻¹ = w) (hvw : (v * w) ^ 2 = tH) :
          ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
        refine ⟨v * g, fun hvgR => hgR (by
          have : g = v⁻¹ * (v * g) := by group
          rw [this]; exact R.mul_mem (R.inv_mem hvR) hvgR), ?_, ?_⟩
        · have heq : (v * g) ^ 2 = v * (g * v * g⁻¹) * g ^ 2 := by rw [pow_two]; group
          rw [heq]; exact R.mul_mem (R.mul_mem hvR (Subgroup.Normal.conj_mem ‹R.Normal› v hvR g)) hg2_R
        · apply ord8_of_sq_tH
          have heq : (v * g) ^ 2 = (v * w) * g ^ 2 := by rw [pow_two, ← hgv]; group
          rw [heq]
          rcases hg2_t with h1 | ht
          · rw [h1, mul_one, hvw]
          · rw [ht]; exact hsq_tH_of_coset (v * w) hvw
      have hbR : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a haR yH
      by_cases hga : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH
      · have hgb_not : ¬ (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH) := fun hgb => hnot_fix_all ⟨hga, hgb⟩
        have hgbR : g * b * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› b hbR g
        have hgb_sq : (g * b * g⁻¹) ^ 2 = tH := by
          rw [conj_pow, hb_sq, mul_inv_eq_iff_eq_mul.mpr (hct g)]
        rcases hR_cover (g * b * g⁻¹) hgbR with h | h | h | h | h | h | h | h
        · exfalso; rw [h, one_pow] at hgb_sq; exact ht_ne1 hgb_sq.symm
        · exfalso; rw [h, ht2] at hgb_sq; exact ht_ne1 hgb_sq.symm
        · exact prod_sq_tH b a hbR h (by rw [hba]; exact hsq_tH_of_coset c' hc'_sq)
        · exact prod_sq_tH b (a * tH) hbR h (by
            rw [← mul_assoc, hba, mul_assoc, ← pow_two, ht2, mul_one, hc'_sq])
        · exact (hgb_not (Or.inl h)).elim
        · exact (hgb_not (Or.inr h)).elim
        · exact prod_sq_tH b c' hbR h (by rw [hbc', ha_sq])
        · exact prod_sq_tH b (c' * tH) hbR h (by
            rw [← mul_assoc, hbc']; exact hsq_tH_of_coset a ha_sq)
      · have hgaR : g * a * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a haR g
        have hga_sq : (g * a * g⁻¹) ^ 2 = tH := by
          rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct g)]
        rcases hR_cover (g * a * g⁻¹) hgaR with h | h | h | h | h | h | h | h
        · exfalso; rw [h, one_pow] at hga_sq; exact ht_ne1 hga_sq.symm
        · exfalso; rw [h, ht2] at hga_sq; exact ht_ne1 hga_sq.symm
        · exact (hga (Or.inl h)).elim
        · exact (hga (Or.inr h)).elim
        · exact prod_sq_tH a b haR h hc'_sq
        · exact prod_sq_tH a (b * tH) haR h (by rw [← mul_assoc]; exact hsq_tH_of_coset c' hc'_sq)
        · exact prod_sq_tH a c' haR h (by rw [hac']; exact hsq_tH_of_coset b hb_sq)
        · exact prod_sq_tH a (c' * tH) haR h (by
            rw [← mul_assoc, hac', mul_assoc, ← pow_two, ht2, mul_one, hb_sq])
    rcases hR_cover (g ^ 2) hg2_R with hg2 | hg2 | hg2 | hg2 | hg2 | hg2 | hg2 | hg2
    · exact hex_z_of_sq_in_tH (Or.inl hg2)
    · exact hex_z_of_sq_in_tH (Or.inr hg2)
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ ha_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset a ha_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hb_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset b hb_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hc'_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset c' hc'_sq)⟩
  -- Now z ∈ H \ R has orderOf z = 8 and z^2 ∈ R: derive 12 ≤ conjClassCard (mk z) ≤ 6!
  obtain ⟨z, hzR, hz2R, hoz⟩ := hex_z
  have hord_qz : orderOf (qR z) = 2 := by
    have h2 : (qR z) ^ 2 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hz2R
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)).resolve_left
      (fun h1 => hzR ((QuotientGroup.eq_one_iff z).mp (orderOf_eq_one_iff.mp h1)))
  have hno_comm_yz : qR yH * qR z ≠ qR z * qR yH := by
    intro hcomm
    have hcomm_yz : Commute (qR yH) (qR z) := hcomm
    have htop : Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hd1 : 3 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) : Subgroup (H ⧸ R)) := by
        have := Subgroup.card_dvd_of_le (le_sup_left : Subgroup.zpowers (qR yH) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z))
        rwa [Nat.card_zpowers, hoyR] at this
      have hd2 : 2 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) : Subgroup (H ⧸ R)) := by
        have := Subgroup.card_dvd_of_le (le_sup_right : Subgroup.zpowers (qR z) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z))
        rwa [Nat.card_zpowers, hord_qz] at this
      rw [hHR_card]
      exact Nat.dvd_antisymm (by rw [← hHR_card]; exact Subgroup.card_subgroup_dvd_card _)
        ((by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd hd1 hd2)
    have : (Subgroup.zpowers (qR yH)).Normal := Subgroup.normal_of_index_eq_two (by
      have h1 := (Subgroup.zpowers (qR yH)).card_mul_index
      rw [Nat.card_zpowers, hoyR, hHR_card] at h1; omega)
    apply hHR_noncomm; intro u v
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR z)) (htop.symm ▸ Subgroup.mem_top u)
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR z)) (htop.symm ▸ Subgroup.mem_top v)
    obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
    have hc1 := hcomm_yz.symm.zpow_zpow a2 b1
    have hc2 := hcomm_yz.zpow_zpow a1 b2
    have hc3 : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
    have hc4 : (qR z) ^ a2 * (qR z) ^ b2 = (qR z) ^ b2 * (qR z) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
    calc (qR yH) ^ a1 * (qR z) ^ a2 * ((qR yH) ^ b1 * (qR z) ^ b2)
        = (qR yH) ^ a1 * ((qR z) ^ a2 * (qR yH) ^ b1) * (qR z) ^ b2 := by group
      _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR z) ^ a2) * (qR z) ^ b2 := by rw [hc1.eq]
      _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR z) ^ a2 * (qR z) ^ b2) := by group
      _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR z) ^ b2 * (qR z) ^ a2) := by rw [hc3, hc4]
      _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR z) ^ b2) * (qR z) ^ a2 := by group
      _ = (qR yH) ^ b1 * ((qR z) ^ b2 * (qR yH) ^ a1) * (qR z) ^ a2 := by rw [hc2.eq]
      _ = (qR yH) ^ b1 * (qR z) ^ b2 * ((qR yH) ^ a1 * (qR z) ^ a2) := by group
  have hcoset_inj : Function.Injective (fun i : Fin 3 => (qR yH) ^ (i : ℕ) * qR z * ((qR yH) ^ (i : ℕ))⁻¹) := by
    intro i j hij
    have hpow_comm (k : ℕ) (hk : (qR yH) ^ k * qR z = qR z * (qR yH) ^ k) (hk1 : k = 1 ∨ k = 2) : False := by
      rcases hk1 with rfl | rfl
      · exact hno_comm_yz (by simpa using hk)
      · apply hno_comm_yz
        have h4 : (qR yH) ^ 4 * qR z = qR z * (qR yH) ^ 4 := by
          have := (show Commute ((qR yH) ^ 2) (qR z) from hk).pow_left 2
          simpa [← pow_mul] using this.eq
        have hy4 : (qR yH) ^ 4 = qR yH := by
          rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ← hoyR, pow_orderOf_eq_one, one_mul]
        rwa [hy4] at h4
    have h12 (h : qR yH * qR z * (qR yH)⁻¹ = (qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) : False := by
      have h1 : qR yH * qR z * (qR yH)⁻¹ = qR z := by
        calc qR yH * qR z * (qR yH)⁻¹ = (qR yH)⁻¹ * ((qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) * qR yH := by rw [pow_two]; group
          _ = (qR yH)⁻¹ * (qR yH * qR z * (qR yH)⁻¹) * qR yH := by rw [← h]
          _ = qR z := by group
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp h1) (Or.inl rfl)
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp hij.symm) (Or.inl rfl)
    · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 2 (mul_inv_eq_iff_eq_mul.mp hij.symm) (Or.inr rfl)
    · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp hij) (Or.inl rfl)
    · rfl
    · exfalso; simp only [pow_one] at hij; exact h12 hij
    · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 2 (mul_inv_eq_iff_eq_mul.mp hij) (Or.inr rfl)
    · exfalso; simp only [pow_one] at hij; exact h12 hij.symm
    · rfl
  let emb : Fin 3 × Fin 4 → (ConjClasses.mk z).carrier := fun ⟨i, j⟩ =>
    ⟨yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹, by
      have hcop : (2 * (j : ℕ) + 1).Coprime (orderOf z) := by
        rw [hoz]; fin_cases j <;> decide
      have h1 : IsConj z (z ^ (2 * (j : ℕ) + 1)) := hrH z (2 * (j : ℕ) + 1) hcop
      have h2 : IsConj (z ^ (2 * (j : ℕ) + 1)) (yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹) :=
        isConj_iff.mpr ⟨yH ^ (i : ℕ), rfl⟩
      exact h1.trans h2⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ he
    have hval : yH ^ (i1 : ℕ) * z ^ (2 * (j1 : ℕ) + 1) * (yH ^ (i1 : ℕ))⁻¹ =
        yH ^ (i2 : ℕ) * z ^ (2 * (j2 : ℕ) + 1) * (yH ^ (i2 : ℕ))⁻¹ := congrArg Subtype.val he
    have hq_odd (j : Fin 4) : qR (z ^ (2 * (j : ℕ) + 1)) = qR z := by
      rw [pow_succ, pow_mul, map_mul, map_pow, show qR (z ^ 2) = 1 from (QuotientGroup.eq_one_iff (z ^ 2)).mpr hz2R,
        one_pow, one_mul]
    have hq_eq : (qR yH) ^ (i1 : ℕ) * qR z * ((qR yH) ^ (i1 : ℕ))⁻¹ =
        (qR yH) ^ (i2 : ℕ) * qR z * ((qR yH) ^ (i2 : ℕ))⁻¹ := by
      have h0 := congrArg qR hval
      simpa only [map_mul, map_inv, map_pow, hq_odd] using h0
    have hi : i1 = i2 := hcoset_inj hq_eq
    subst hi
    have hzpow : z ^ (2 * (j1 : ℕ) + 1) = z ^ (2 * (j2 : ℕ) + 1) := by
      have h1 := congrArg (fun u => (yH ^ (i1 : ℕ))⁻¹ * u * yH ^ (i1 : ℕ)) hval
      simpa [mul_assoc] using h1
    have hmod := pow_eq_pow_iff_modEq.mp hzpow
    rw [hoz] at hmod
    have hj1lt : 2 * (j1 : ℕ) + 1 < 8 := by omega
    have hj2lt : 2 * (j2 : ℕ) + 1 < 8 := by omega
    have hj_eq : 2 * (j1 : ℕ) + 1 = 2 * (j2 : ℕ) + 1 := by
      have := hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hj1lt, Nat.mod_eq_of_lt hj2lt] at this
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have h12 : 12 ≤ conjClassCard (ConjClasses.mk z) := by
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hle
    exact hle
  have hprod := conjClassCard_mk_mul_card_centralizer z
  rw [hH_card] at hprod
  have h8C : 8 ≤ Nat.card (Subgroup.centralizer ({z} : Set H)) := by
    have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
      (show z ∈ Subgroup.centralizer ({z} : Set H) from Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    rw [Nat.card_zpowers, hoz] at hd
    exact Nat.le_of_dvd Nat.card_pos hd
  have hmul : 12 * 8 ≤ conjClassCard (ConjClasses.mk z) * Nat.card (Subgroup.centralizer ({z} : Set H)) :=
    Nat.mul_le_mul h12 h8C
  omega

private theorem false_of_rational_two_three_no_v4 {H : Type*} [Group H] [Fintype H]
    [Group.IsSolvable H] (hrH : IsRational H) {tH yH : H}
    (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3) (htH_Z : tH ∈ Subgroup.center H)
    (h8H : 8 ∣ Nat.card H) (h9H : ¬ 9 ∣ Nat.card H) (h5H : ¬ 5 ∣ Nat.card H)
    (hHprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3 ∨ p = 5)
    (hCHy : Nat.card (Subgroup.centralizer ({yH} : Set H)) ∣ 6)
    (hno_v4 : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
      Commute e1 (yH * e1 * yH⁻¹) →
      e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False) : False := by
  classical
  have h3H : 3 ∣ Nat.card H := hoyH ▸ orderOf_dvd_natCard yH
  let R := normalPPrimeCore H 3
  have : R.Normal := normalPPrimeCore_normal Nat.prime_three
  have hRnd3 : ¬ 3 ∣ Nat.card R := not_dvd_normalPPrimeCore Nat.prime_three
  have hHR6 : Nat.card (H ⧸ R) ∣ 6 :=
    card_quotient_normalPPrimeCore_dvd_six_of_three_exact h3H h9H
  have hR2 : IsPGroup 2 R := by
    apply IsPGroup.iff_card.mpr
    have hprimesR : ∀ p : ℕ, p.Prime → p ∣ Nat.card R → p = 2 := by
      intro p hp hpR
      rcases hHprimes p hp (hpR.trans R.card_subgroup_dvd_card) with rfl | rfl | rfl
      · rfl
      · exact (hRnd3 hpR).elim
      · exact (h5H (hpR.trans R.card_subgroup_dvd_card)).elim
    have hpow : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hpr
        by_cases h1 : n = 1
        · exact ⟨0, h1⟩
        · have hp2 : n.minFac = 2 := hpr n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)
          have h2n : 2 ∣ n := hp2 ▸ Nat.minFac_dvd n
          obtain ⟨m, rfl⟩ := h2n
          have hm0 : m ≠ 0 := by intro h0; subst h0; exact hn rfl
          obtain ⟨k, hk⟩ := ih m (by omega) hm0 (fun p hp hpm => hpr p hp (dvd_mul_of_dvd_right hpm 2))
          exact ⟨k + 1, by rw [hk, pow_succ']⟩
    exact hpow (Nat.card R) Nat.card_pos.ne' hprimesR
  have htH_R : tH ∈ R := by
    have hTn : (Subgroup.zpowers tH).Normal := ⟨fun a ha g => by
      obtain ⟨i, rfl⟩ := ha
      rw [(show Commute g tH from Subgroup.mem_center_iff.mp htH_Z g).zpow_right i, mul_inv_cancel_right]
      exact ⟨i, rfl⟩⟩
    exact le_normalPPrimeCore hTn (by rw [Nat.card_zpowers, hotH]; decide) (Subgroup.mem_zpowers tH)
  have h4R : 4 ∣ Nat.card R := by
    have hHcard := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    rw [hHcard] at h8H
    have hnd4 : ¬ 4 ∣ Nat.card (H ⧸ R) := fun h4 => (by decide : ¬ 4 ∣ 6) (h4.trans hHR6)
    obtain ⟨k, hk⟩ := hR2.exists_card_eq
    by_contra h4not
    have hklt : k < 2 := by by_contra! h2; exact h4not (hk ▸ pow_dvd_pow 2 h2)
    rcases k with _ | k
    · rw [hk, pow_zero, mul_one] at h8H; exact hnd4 ((by decide : 4 ∣ 8).trans h8H)
    · have hk1 : k = 0 := by omega
      rw [hk, hk1, zero_add, pow_one] at h8H
      exact hnd4 (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) h8H)
  have hCRy : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ Subgroup.zpowers tH := by
    let CRy : Subgroup R :=
      { carrier := {r | yH * r.1 * yH⁻¹ = r.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change yH * (a.1 * b.1) * yH⁻¹ = a.1 * b.1
          calc yH * (a.1 * b.1) * yH⁻¹ = (yH * a.1 * yH⁻¹) * (yH * b.1 * yH⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change yH * a.1⁻¹ * yH⁻¹ = a.1⁻¹
          calc yH * a.1⁻¹ * yH⁻¹ = (yH * a.1 * yH⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    have hCRy_dvd6 : Nat.card CRy ∣ 6 := by
      let φ : CRy →* Subgroup.centralizer ({yH} : Set H) :=
        { toFun := fun r => ⟨r.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp r.2).symm⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b he => by
        have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext hval)
      rw [← Nat.card_congr (Equiv.ofInjective φ hinj).symm]
      exact (MonoidHom.range φ).card_subgroup_dvd_card.trans hCHy
    have hCRy_nd3 : ¬ 3 ∣ Nat.card CRy := fun h3d => hRnd3 (h3d.trans CRy.card_subgroup_dvd_card)
    have hCRy_dvd2 : Nat.card CRy ∣ 2 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hCRy_nd3).symm.dvd_of_dvd_mul_right hCRy_dvd6
    have htCRy : (⟨tH, htH_R⟩ : R) ∈ CRy :=
      mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)
    have hCRy_eq : CRy = Subgroup.zpowers (⟨tH, htH_R⟩ : R) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htCRy) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotH]
        exact Nat.le_of_dvd (by decide) hCRy_dvd2)).symm
    intro r hr hfix
    obtain ⟨i, hi⟩ := (hCRy_eq ▸ (hfix : (⟨r, hr⟩ : R) ∈ CRy) : (⟨r, hr⟩ : R) ∈ Subgroup.zpowers (⟨tH, htH_R⟩ : R))
    exact ⟨i, congrArg Subtype.val hi⟩
  -- Apply extract_q8_of_no_v4 to ⊤ ≤ R!
  have hR_gt2 : 2 < Nat.card (⊤ : Subgroup R) := by
    rw [Subgroup.card_top]; have := Nat.le_of_dvd Nat.card_pos h4R; omega
  obtain ⟨aR, _, ha_sq, hab_comm, hab_coset, habc_eq, hra_conj, hrb_conj⟩ :=
    extract_q8_of_no_v4 R hR2 hotH hoyH htH_Z htH_R hCRy hno_v4 ⊤ (Subgroup.mem_top _) hR_gt2
      (fun _ _ => Subgroup.mem_top _)
  let a : H := aR.1
  let b : H := yH * a * yH⁻¹
  let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
  let c' : H := a * b
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have ht_ne1 : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hotH; omega
  have hct (u : H) : Commute u tH := Subgroup.mem_center_iff.mp htH_Z u
  have hbR : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a aR.2 yH
  have hc'R : c' ∈ R := R.mul_mem aR.2 hbR
  have hb_sq : b ^ 2 = tH := by
    dsimp [b]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct yH)]
  have hc_sq : c ^ 2 = tH := by
    dsimp [c]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
  have hc'_sq : c' ^ 2 = tH := by
    rcases hab_coset with h | h
    · change (a * b) ^ 2 = tH; rw [h, hc_sq]
    · change (a * b) ^ 2 = tH; rw [h, (hct c).mul_pow, hc_sq, ht2, mul_one]
  have hba : b * a = c' * tH := by
    dsimp [c']
    have h1 : a * b = tH * (b * a) := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = tH * (b * a) := by rw [hab_comm]
    calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
      _ = tH * (a * b) := by rw [← h1]
      _ = (a * b) * tH := (hct (a * b)).eq.symm
  have hac' : a * c' = b * tH := by
    dsimp [c']; rw [← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm]
  have hc'a : c' * a = b := by
    dsimp [c']; rw [mul_assoc, hba]; dsimp [c']
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
  have hbc' : b * c' = a := by
    calc b * c' = (b * a) * b := by dsimp [c']; group
      _ = (a * b) * (tH * b) := by rw [hba]; dsimp [c']; group
      _ = (a * b) * (b * tH) := by rw [(hct b).eq.symm]
      _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
      _ = a * tH ^ 2 := by rw [hb_sq, pow_two]
      _ = a := by rw [ht2, mul_one]
  have hc'b : c' * b = a * tH := by dsimp [c']; rw [mul_assoc, ← pow_two, hb_sq]
  -- Define C0 := {r : R | r.1 * a = a * r.1 ∧ r.1 * b = b * r.1} ≤ R.
  let C0 : Subgroup R :=
    { carrier := {r | r.1 * a = a * r.1 ∧ r.1 * b = b * r.1}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {u v} hu hv => ⟨by
        change (u.1 * v.1) * a = a * (u.1 * v.1)
        rw [mul_assoc, hv.1, ← mul_assoc, hu.1, mul_assoc],
        by change (u.1 * v.1) * b = b * (u.1 * v.1)
           rw [mul_assoc, hv.2, ← mul_assoc, hu.2, mul_assoc]⟩
      inv_mem' := fun {u} hu => ⟨by
        change u.1⁻¹ * a = a * u.1⁻¹
        calc u.1⁻¹ * a = u.1⁻¹ * (a * u.1) * u.1⁻¹ := by group
          _ = u.1⁻¹ * (u.1 * a) * u.1⁻¹ := by rw [hu.1]
          _ = a * u.1⁻¹ := by group,
        by change u.1⁻¹ * b = b * u.1⁻¹
           calc u.1⁻¹ * b = u.1⁻¹ * (b * u.1) * u.1⁻¹ := by group
             _ = u.1⁻¹ * (u.1 * b) * u.1⁻¹ := by rw [hu.2]
             _ = b * u.1⁻¹ := by group⟩ }
  have htC0 : (⟨tH, htH_R⟩ : R) ∈ C0 := ⟨(hct a).eq.symm, (hct b).eq.symm⟩
  have hC0_y : ∀ r ∈ C0, (⟨yH * r.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› r.1 r.2 yH⟩ : R) ∈ C0 := by
    intro r hr
    have hrc' : r.1 * c' = c' * r.1 := by
      dsimp [c']; rw [← mul_assoc, hr.1, mul_assoc, hr.2, ← mul_assoc]
    have hrc : r.1 * c = c * r.1 := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact hrc'
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq, ← mul_assoc, hrc', mul_assoc, (hct r.1).eq, ← mul_assoc]
    have hyc : yH * c * yH⁻¹ = a := by
      dsimp [c]
      have h1 : yH * (yH ^ 2 * a * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a * (yH ^ 3)⁻¹ := by
        rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
      rw [h1, show yH ^ 3 = 1 from hoyH ▸ pow_orderOf_eq_one yH]; group
    refine ⟨?_, ?_⟩
    · change (yH * r.1 * yH⁻¹) * a = a * (yH * r.1 * yH⁻¹)
      calc (yH * r.1 * yH⁻¹) * a = yH * (r.1 * c) * yH⁻¹ := by rw [← hyc]; group
        _ = yH * (c * r.1) * yH⁻¹ := by rw [hrc]
        _ = a * (yH * r.1 * yH⁻¹) := by rw [← hyc]; group
    · change (yH * r.1 * yH⁻¹) * b = b * (yH * r.1 * yH⁻¹)
      calc (yH * r.1 * yH⁻¹) * b = yH * (r.1 * a) * yH⁻¹ := by dsimp [b]; group
        _ = yH * (a * r.1) * yH⁻¹ := by rw [hr.1]
        _ = b * (yH * r.1 * yH⁻¹) := by dsimp [b]; group
  -- Show |C0| ≤ 2, else extract_q8_of_no_v4 on C0 gives a' ∈ C0 and e1 := a * a' contradicts hno_v4!
  have hC0_le2 : Nat.card C0 ≤ 2 := by
    by_contra! hC0_gt2
    obtain ⟨a'R, ha'C0, ha'_sq, ha'b'_comm, _, ha'b'c'_eq, _, _⟩ :=
      extract_q8_of_no_v4 R hR2 hotH hoyH htH_Z htH_R hCRy hno_v4 C0 htC0 hC0_gt2 hC0_y
    let a' : H := a'R.1
    let b' : H := yH * a' * yH⁻¹
    let c'' : H := yH ^ 2 * a' * (yH ^ 2)⁻¹
    have hb'C0 : (⟨b', Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 yH⟩ : R) ∈ C0 := hC0_y a'R ha'C0
    have hc''C0 : (⟨c'', Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 (yH ^ 2)⟩ : R) ∈ C0 := by
      have h1 := hC0_y _ hb'C0
      have heq : yH * (yH * a' * yH⁻¹) * yH⁻¹ = yH ^ 2 * a' * (yH ^ 2)⁻¹ := by rw [pow_two]; group
      convert h1 using 1; exact Subtype.ext heq.symm
    have ha'_a : Commute a' a := ha'C0.1
    have ha'_b : Commute a' b := ha'C0.2
    have hb'_a : Commute b' a := hb'C0.1
    have hb'_b : Commute b' b := hb'C0.2
    have hc''_a : Commute c'' a := hc''C0.1
    have hc''_b : Commute c'' b := hc''C0.2
    have ha'_c : Commute a' c := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact ha'_a.mul_right ha'_b
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq]; exact (ha'_a.mul_right ha'_b).mul_right (hct a')
    have hb'_c : Commute b' c := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact hb'_a.mul_right hb'_b
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq]; exact (hb'_a.mul_right hb'_b).mul_right (hct b')
    let e1 : H := a * a'
    have he1_ne : e1 ≠ 1 ∧ e1 ≠ tH := by
      have hnot_ab : a * b ≠ b * a := fun h => by
        rw [hba] at h
        have h' : c' = c' * tH := h
        exact ht_ne1 (mul_left_cancel (a := c') (by simpa using h'.symm))
      constructor
      · intro h0
        have ha'_eq : a' = a * tH := by
          have : a' = a⁻¹ := eq_inv_of_mul_eq_one_right h0
          rw [this]; apply mul_left_cancel (a := a)
          rw [mul_inv_cancel, ← mul_assoc, ← pow_two, ha_sq, ← pow_two, ht2]
        have hba' : a' * b = b * a' := ha'_b.eq
        rw [ha'_eq, mul_assoc, (hct b).eq.symm, ← mul_assoc, ← mul_assoc b a tH] at hba'
        exact hnot_ab (mul_right_cancel (b := tH) hba')
      · intro h0
        have ha'_eq : a' = a := by
          apply mul_left_cancel (a := a); rw [← pow_two, ha_sq]; exact h0
        exact hnot_ab (ha'_eq ▸ ha'_b.eq)
    have he1_sq : e1 ^ 2 = 1 := by
      dsimp [e1]; rw [ha'_a.symm.mul_pow, ha_sq, ha'_sq, ← pow_two, ht2]
    have hye1 : yH * e1 * yH⁻¹ = b * b' := by dsimp [e1, b, b']; group
    have hy2e1 : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = c * c'' := by dsimp [e1, c, c'']; group
    have he1_comm : Commute e1 (yH * e1 * yH⁻¹) := by
      rw [hye1]; dsimp [e1]
      have hba' : b' * a' = a' * b' * tH := by
        have h1 : a' * b' = tH * (b' * a') := by
          calc a' * b' = (a' * b' * a'⁻¹ * b'⁻¹) * (b' * a') := by group
            _ = tH * (b' * a') := by rw [ha'b'_comm]
        calc b' * a' = tH * (tH * (b' * a')) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
          _ = tH * (a' * b') := by rw [← h1]
          _ = (a' * b') * tH := (hct (a' * b')).eq.symm
      change (a * a') * (b * b') = (b * b') * (a * a')
      calc (a * a') * (b * b') = a * (a' * b) * b' := by group
        _ = a * (b * a') * b' := by rw [ha'_b.eq]
        _ = (a * b) * (a' * b') := by group
        _ = (b * a * tH) * (b' * a' * tH) := by
          rw [hba, hba']; dsimp [c']
          rw [mul_assoc (a * b) tH tH, ← pow_two, ht2, mul_one,
            mul_assoc (a' * b') tH tH, ← pow_two, ht2, mul_one]
        _ = (b * a) * (b' * a') * (tH * tH) := by
          calc (b * a * tH) * (b' * a' * tH) = (b * a) * (tH * (b' * a')) * tH := by group
            _ = (b * a) * ((b' * a') * tH) * tH := by rw [(hct (b' * a')).eq.symm]
            _ = (b * a) * (b' * a') * (tH * tH) := by group
        _ = b * (a * b') * a' := by rw [← pow_two, ht2, mul_one]; group
        _ = b * (b' * a) * a' := by rw [hb'_a.eq.symm]
        _ = (b * b') * (a * a') := by group
    have hprod_eq : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) =
        (a * b * c) * (a' * b' * c'') := by
      rw [hye1, hy2e1]; dsimp [e1]
      calc (a * a') * (b * b') * (c * c'') = a * (a' * b) * b' * c * c'' := by group
        _ = a * (b * a') * b' * c * c'' := by rw [ha'_b.eq]
        _ = a * b * a' * (b' * c) * c'' := by group
        _ = a * b * a' * (c * b') * c'' := by rw [hb'_c.eq]
        _ = a * b * (a' * c) * b' * c'' := by group
        _ = a * b * (c * a') * b' * c'' := by rw [ha'_c.eq]
        _ = (a * b * c) * (a' * b' * c'') := by group
    have hprod_in : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 ∨
        e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = tH := by
      rw [hprod_eq]
      rcases habc_eq with h1 | h1 <;> rcases ha'b'c'_eq with h2 | h2
      · left; rw [h1, h2, one_mul]
      · right; rw [h1, h2, one_mul]
      · right; rw [h1, h2, mul_one]
      · left; rw [h1, h2, ← pow_two, ht2]
    rcases hprod_in with hp1 | hpt
    · exact hno_v4 e1 he1_ne.1 he1_sq he1_comm hp1
    · let e1' := e1 * tH
      have he1'_ne : e1' ≠ 1 := fun h0 => he1_ne.2 (by
        have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
        exact (mul_eq_one_iff_eq_inv.mp h0).trans htinv)
      have he1'_sq : e1' ^ 2 = 1 := by dsimp [e1']; rw [(hct e1).mul_pow, he1_sq, ht2, one_mul]
      have hye1' : yH * e1' * yH⁻¹ = (yH * e1 * yH⁻¹) * tH := by
        dsimp [e1']
        calc yH * (e1 * tH) * yH⁻¹ = (yH * e1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
          _ = (yH * e1 * yH⁻¹) * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct yH)]
      have hy2e1' : yH ^ 2 * e1' * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by
        dsimp [e1']
        calc yH ^ 2 * (e1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
          _ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
      have he1'_comm : Commute e1' (yH * e1' * yH⁻¹) := by
        rw [hye1']; dsimp [e1']
        change (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH)
        calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = e1 * (tH * (yH * e1 * yH⁻¹)) * tH := by group
          _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH := by rw [(hct _).eq.symm]
          _ = (e1 * (yH * e1 * yH⁻¹)) * (tH * tH) := by group
          _ = ((yH * e1 * yH⁻¹) * e1) * (tH * tH) := by rw [he1_comm.eq]
          _ = (yH * e1 * yH⁻¹) * (e1 * tH) * tH := by group
          _ = (yH * e1 * yH⁻¹) * (tH * e1) * tH := by rw [(hct e1).eq]
          _ = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH) := by group
      have he1'_prod : e1' * (yH * e1' * yH⁻¹) * (yH ^ 2 * e1' * (yH ^ 2)⁻¹) = 1 := by
        rw [hye1', hy2e1']; dsimp [e1']
        calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH)
            = e1 * (tH * (yH * e1 * yH⁻¹)) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by group
          _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [(hct _).eq.symm]
          _ = e1 * (yH * e1 * yH⁻¹) * tH ^ 2 * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [pow_two tH]; group
          _ = (e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹)) * tH := by rw [ht2]; group
          _ = 1 := by rw [hpt, ← pow_two, ht2]
      exact hno_v4 e1' he1'_ne he1'_sq he1'_comm he1'_prod
  -- Now C0 = ⟨tH⟩, and every r ∈ R equals u * c0 for u ∈ {1, a, b, c'} and c0 ∈ C0 = {1, tH}!
  have hC0_mem (r : R) (hr : r ∈ C0) : r.1 = 1 ∨ r.1 = tH := by
    have hC0_eq : C0 = Subgroup.zpowers (⟨tH, htH_R⟩ : R) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htC0) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotH]; exact hC0_le2)).symm
    have hmem : r ∈ Subgroup.zpowers (⟨tH, htH_R⟩ : R) := hC0_eq ▸ hr
    obtain ⟨i, hi⟩ := hmem
    exact eq_one_or_eq_of_mem_of_card_eq_two (by rw [Nat.card_zpowers, hotH]) (Subgroup.mem_zpowers tH)
      ht_ne1 ⟨i, congrArg Subtype.val hi⟩
  have hR_cover : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
      r = b ∨ r = b * tH ∨ r = c' ∨ r = c' * tH := by
    intro r hr
    let rR : R := ⟨r, hr⟩
    have ha_conj_b : b * a * b⁻¹ = a * tH := by
      apply mul_right_cancel (b := b)
      calc b * a * b⁻¹ * b = b * a := inv_mul_cancel_right _ _
        _ = a * b * tH := hba
        _ = a * (b * tH) := mul_assoc _ _ _
        _ = a * (tH * b) := by rw [(hct b).eq]
        _ = a * tH * b := (mul_assoc _ _ _).symm
    have hb_conj_a : a * b * a⁻¹ = b * tH := by
      apply mul_right_cancel (b := a)
      calc a * b * a⁻¹ * a = a * b := inv_mul_cancel_right _ _
        _ = c' := rfl
        _ = c' * tH * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        _ = b * a * tH := by rw [← hba]
        _ = b * (a * tH) := mul_assoc _ _ _
        _ = b * (tH * a) := by rw [(hct a).eq]
        _ = b * tH * a := (mul_assoc _ _ _).symm
    have hba_conj_a : c' * a * c'⁻¹ = a * tH := by
      rw [hc'a]; apply mul_right_cancel (b := c')
      rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, hac', mul_assoc, ← pow_two, ht2, mul_one]
    have hba_conj_b : c' * b * c'⁻¹ = b * tH := by
      rw [hc'b]; apply mul_right_cancel (b := c')
      rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, hbc']
    rcases hra_conj rR (Subgroup.mem_top rR) with hra | hra <;>
      rcases hrb_conj rR (Subgroup.mem_top rR) with hrb | hrb
    · have hrC0 : rR ∈ C0 := ⟨mul_inv_eq_iff_eq_mul.mp hra, mul_inv_eq_iff_eq_mul.mp hrb⟩
      rcases hC0_mem rR hrC0 with h1 | ht
      · exact Or.inl h1
      · exact Or.inr (Or.inl ht)
    · have hrC0 : aR⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (a⁻¹ * r) * a = a * (a⁻¹ * r)
          have h1 := mul_inv_eq_iff_eq_mul.mp hra
          calc a⁻¹ * r * a = a⁻¹ * (r * a) := mul_assoc _ _ _
            _ = a⁻¹ * (a * r) := by rw [h1]
            _ = a * (a⁻¹ * r) := by group
        · change (a⁻¹ * r) * b = b * (a⁻¹ * r)
          have h1 : r * b = b * tH * r := mul_inv_eq_iff_eq_mul.mp hrb
          have h2 : a * b = b * tH * a := mul_inv_eq_iff_eq_mul.mp hb_conj_a
          apply mul_left_cancel (a := a)
          calc a * (a⁻¹ * r * b) = r * b := by group
            _ = b * tH * r := h1
            _ = (a * b * a⁻¹) * r := by rw [hb_conj_a]
            _ = a * (b * (a⁻¹ * r)) := by group
      rcases hC0_mem (aR⁻¹ * rR) hrC0 with h1 | ht
      · right; right; left
        have h0 : a⁻¹ * r = 1 := h1
        calc r = a * (a⁻¹ * r) := by group
          _ = a := by rw [h0, mul_one]
      · right; right; right; left
        have h0 : a⁻¹ * r = tH := ht
        calc r = a * (a⁻¹ * r) := by group
          _ = a * tH := by rw [h0]
    · have hrC0 : (⟨b, hbR⟩ : R)⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (b⁻¹ * r) * a = a * (b⁻¹ * r)
          have h1 : r * a = a * tH * r := mul_inv_eq_iff_eq_mul.mp hra
          apply mul_left_cancel (a := b)
          calc b * (b⁻¹ * r * a) = r * a := by group
            _ = a * tH * r := h1
            _ = (b * a * b⁻¹) * r := by rw [ha_conj_b]
            _ = b * (a * (b⁻¹ * r)) := by group
        · change (b⁻¹ * r) * b = b * (b⁻¹ * r)
          have h1 := mul_inv_eq_iff_eq_mul.mp hrb
          calc b⁻¹ * r * b = b⁻¹ * (r * b) := mul_assoc _ _ _
            _ = b⁻¹ * (b * r) := by rw [h1]
            _ = b * (b⁻¹ * r) := by group
      rcases hC0_mem ((⟨b, hbR⟩ : R)⁻¹ * rR) hrC0 with h1 | ht
      · right; right; right; right; left
        have h0 : b⁻¹ * r = 1 := h1
        calc r = b * (b⁻¹ * r) := by group
          _ = b := by rw [h0, mul_one]
      · right; right; right; right; right; left
        have h0 : b⁻¹ * r = tH := ht
        calc r = b * (b⁻¹ * r) := by group
          _ = b * tH := by rw [h0]
    · have hrC0 : (⟨c', hc'R⟩ : R)⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (c'⁻¹ * r) * a = a * (c'⁻¹ * r)
          have h1 : r * a = a * tH * r := mul_inv_eq_iff_eq_mul.mp hra
          apply mul_left_cancel (a := c')
          calc c' * (c'⁻¹ * r * a) = r * a := by group
            _ = a * tH * r := h1
            _ = (c' * a * c'⁻¹) * r := by rw [hba_conj_a]
            _ = c' * (a * (c'⁻¹ * r)) := by group
        · change (c'⁻¹ * r) * b = b * (c'⁻¹ * r)
          have h1 : r * b = b * tH * r := mul_inv_eq_iff_eq_mul.mp hrb
          apply mul_left_cancel (a := c')
          calc c' * (c'⁻¹ * r * b) = r * b := by group
            _ = b * tH * r := h1
            _ = (c' * b * c'⁻¹) * r := by rw [hba_conj_b]
            _ = c' * (b * (c'⁻¹ * r)) := by group
      rcases hC0_mem ((⟨c', hc'R⟩ : R)⁻¹ * rR) hrC0 with h1 | ht
      · right; right; right; right; right; right; left
        have h0 : c'⁻¹ * r = 1 := h1
        calc r = c' * (c'⁻¹ * r) := by group
          _ = c' := by rw [h0, mul_one]
      · right; right; right; right; right; right; right
        have h0 : c'⁻¹ * r = tH := ht
        calc r = c' * (c'⁻¹ * r) := by group
          _ = c' * tH := by rw [h0]
  -- Deduce Nat.card R = 8 (since |R| ≤ 8 from hR_cover, 4 ∣ |R|, and R is non-abelian since a*b ≠ b*a!).
  have hR_le8 : Nat.card R ≤ 8 := by
    let S : Finset H := {1, tH, a, a * tH, b, b * tH, c', c' * tH}
    have hS_le : S.card ≤ 8 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (by simp)
    let f : R → S := fun r => ⟨r.1, by
      dsimp [S]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hR_cover r.1 r.2⟩
    have hf_inj : Function.Injective f := fun a b he => Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val he)
    exact (Nat.card_le_card_of_injective f hf_inj).trans (by simpa [Nat.card_coe_set_eq] using hS_le)
  have hR_ne4 : Nat.card R ≠ 4 := by
    intro h4
    have hRcomm : ∀ u v : R, u * v = v * u := by
      have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hZR := hR2.center_nontrivial
      -- Every group of order 4 is abelian: |Z(R)| ∈ {2, 4}, if |Z(R)| = 2 then R/Z(R) is cyclic of order 2 so R is abelian!
      have hZ2 : 2 ∣ Nat.card (Subgroup.center R) :=
        (hR2.to_subgroup (Subgroup.center R)).card_eq_or_dvd.resolve_left
          (fun h1 => (not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h1).1) hZR)
      have hQZ : Nat.card (R ⧸ Subgroup.center R) ≤ 2 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center R)
        rw [h4] at h1
        have h2 : 2 ≤ Nat.card (Subgroup.center R) := Nat.le_of_dvd Nat.card_pos hZ2
        by_contra! hgt
        have hmul : 3 * 2 ≤ Nat.card (R ⧸ Subgroup.center R) * Nat.card (Subgroup.center R) :=
          Nat.mul_le_mul hgt h2
        omega
      have : IsCyclic (R ⧸ Subgroup.center R) := by
        have hpos : 0 < Nat.card (R ⧸ Subgroup.center R) := Nat.card_pos
        rcases (show Nat.card (R ⧸ Subgroup.center R) = 1 ∨ Nat.card (R ⧸ Subgroup.center R) = 2 by omega) with h1 | h2
        · have : Subsingleton (R ⧸ Subgroup.center R) := (Nat.card_eq_one_iff_unique.mp h1).1
          exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
        · exact isCyclic_of_prime_card h2
      obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := R ⧸ Subgroup.center R)
      obtain ⟨x0, hx0⟩ := QuotientGroup.mk'_surjective (Subgroup.center R) g0
      intro u v
      obtain ⟨iu, hiu⟩ := hg0 (QuotientGroup.mk' (Subgroup.center R) u)
      obtain ⟨iv, hiv⟩ := hg0 (QuotientGroup.mk' (Subgroup.center R) v)
      have hiu' : g0 ^ iu = QuotientGroup.mk' (Subgroup.center R) u := hiu
      have hiv' : g0 ^ iv = QuotientGroup.mk' (Subgroup.center R) v := hiv
      have hzu : (x0 ^ iu)⁻¹ * u ∈ Subgroup.center R := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.center R) ((x0 ^ iu)⁻¹ * u) = 1
        rw [map_mul, map_inv, map_zpow, hx0, hiu', inv_mul_cancel])
      have hzv : (x0 ^ iv)⁻¹ * v ∈ Subgroup.center R := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.center R) ((x0 ^ iv)⁻¹ * v) = 1
        rw [map_mul, map_inv, map_zpow, hx0, hiv', inv_mul_cancel])
      let zu := (x0 ^ iu)⁻¹ * u
      let zv := (x0 ^ iv)⁻¹ * v
      have hu_eq : u = x0 ^ iu * zu := by dsimp [zu]; group
      have hv_eq : v = x0 ^ iv * zv := by dsimp [zv]; group
      have h1 : x0 ^ iu * x0 ^ iv = x0 ^ iv * x0 ^ iu := by rw [← zpow_add, ← zpow_add, add_comm]
      have h2 := Subgroup.mem_center_iff.mp hzu (x0 ^ iv)
      have h3 := Subgroup.mem_center_iff.mp hzv (x0 ^ iu)
      have h4 := Subgroup.mem_center_iff.mp hzu zv
      rw [hu_eq, hv_eq]
      calc x0 ^ iu * zu * (x0 ^ iv * zv) = x0 ^ iu * (zu * x0 ^ iv) * zv := by group
        _ = x0 ^ iu * (x0 ^ iv * zu) * zv := by rw [h2.symm]
        _ = (x0 ^ iu * x0 ^ iv) * (zu * zv) := by group
        _ = (x0 ^ iv * x0 ^ iu) * (zv * zu) := by rw [h1, h4.symm]
        _ = x0 ^ iv * (x0 ^ iu * zv) * zu := by group
        _ = x0 ^ iv * (zv * x0 ^ iu) * zu := by rw [h3]
        _ = x0 ^ iv * zv * (x0 ^ iu * zu) := by group
    have hab := congrArg Subtype.val (hRcomm aR ⟨b, hbR⟩)
    change a * b = b * a at hab
    rw [hba] at hab
    have hab' : c' = c' * tH := hab
    exact ht_ne1 (mul_left_cancel (a := c') (by simpa using hab'.symm))
  have hR_card : Nat.card R = 8 := by
    obtain ⟨k, hk⟩ := hR2.exists_card_eq
    have h4 : 4 ≤ 2 ^ k := hk ▸ Nat.le_of_dvd Nat.card_pos h4R
    have h8 : 2 ^ k ≤ 8 := hk ▸ hR_le8
    have hk3 : k = 3 := by
      have hklt : k < 4 := by
        by_contra! hge
        have : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hge)
        omega
      have hkge : 2 ≤ k := by
        by_contra! hlt
        interval_cases k <;> omega
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exfalso; exact hR_ne4 (by simpa using hk)
      · rfl
    rw [hk, hk3]; rfl
  exact false_of_rational_q8_ext_s3 hrH R hR2 hotH hoyH htH_Z hHR6 h3H hRnd3
    aR.2 ha_sq hab_comm hab_coset hR_cover hR_card

/-- No element of a finite solvable `{2,3,5}`-ah-group of order divisible by `3600` has
centraliser of order `6`. -/
private theorem card_centralizer_ne_six {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
    [Nontrivial G] (h : HasDistinctConjClassSizes G)
    (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
    (h3600 : 3600 ∣ Nat.card G) (x : G) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 6 := by
  classical
  intro hc
  have hGbig : 3600 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos h3600
  have hx1 : x ≠ 1 := by
    rintro rfl
    have htop : Subgroup.centralizer ({1} : Set G) = ⊤ := by
      rw [Subgroup.centralizer_eq_top_iff_subset]; simp
    rw [htop, Subgroup.card_top] at hc; omega
  have hox : orderOf x = 6 := orderOf_eq_of_card_centralizer_eq_mul_primes h hx1
    Nat.prime_two Nat.prime_three (by decide) hc
  let y : G := x ^ 2
  let t : G := x ^ 3
  have hoy : orderOf y = 3 := by
    rw [show y = x ^ 2 from rfl, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
      (hox ▸ (by decide : 2 ∣ 6)), hox]
  have hot : orderOf t = 2 := by
    rw [show t = x ^ 3 from rfl, orderOf_pow_of_dvd (by decide : (3 : ℕ) ≠ 0)
      (hox ▸ (by decide : 3 ∣ 6)), hox]
  have hyt : Commute y t := (Commute.refl x).pow_pow 2 3
  have hx_eq : x = y ^ 2 * t := by
    change x = (x ^ 2) ^ 2 * x ^ 3
    rw [← pow_mul, ← pow_add, show 2 * 2 + 3 = 6 + 1 by rfl, pow_succ,
      show x ^ 6 = 1 from hox ▸ pow_orderOf_eq_one x, one_mul]
  let Cy := Subgroup.centralizer ({y} : Set G)
  let Ct := Subgroup.centralizer ({t} : Set G)
  let Cx := Subgroup.centralizer ({x} : Set G)
  have hCx_eq : Cx = Cy ⊓ Ct := by
    apply le_antisymm
    · intro g hg
      have hgx : Commute g x := Subgroup.mem_centralizer_singleton_iff.mp hg
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hgx.pow_right 2),
        Subgroup.mem_centralizer_singleton_iff.mpr (hgx.pow_right 3)⟩
    · rintro g ⟨hgy, hgt⟩
      apply Subgroup.mem_centralizer_singleton_iff.mpr; rw [hx_eq]
      exact ((show Commute g y from Subgroup.mem_centralizer_singleton_iff.mp hgy).pow_right 2).mul_right
        (Subgroup.mem_centralizer_singleton_iff.mp hgt)
  have h4y : ¬ 4 ∣ Nat.card Cy :=
    prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 Nat.prime_two Nat.prime_three (by decide) hc
  have h9t : ¬ 9 ∣ Nat.card Ct :=
    prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 Nat.prime_three Nat.prime_two (by decide)
      (by rwa [mul_comm])
  have h9y : 9 ∣ Nat.card Cy :=
    prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_three hoy
      ((by decide : 3 ^ 2 ∣ 3600).trans h3600)
  have htCy : t ∈ Cy := Subgroup.mem_centralizer_singleton_iff.mpr hyt.eq.symm
  have hyCy : y ∈ Cy := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  -- Steps A1 & A2: 5 ∤ |C_G(y)| and 5 ∤ |C_G(t)|.
  have h5y : ¬ 5 ∣ Nat.card Cy :=
    not_five_dvd_card_centralizer_order_three h hc hoy hot hyt hCx_eq h4y
  have h5t : ¬ 5 ∣ Nat.card Ct :=
    not_five_dvd_card_centralizer_order_two h hc hoy hot hyt hCx_eq h9t
  -- Step A3: M := O_2(G) satisfies M ⊓ Cy = ⊥.
  let M := normalPCore G 2
  have : M.Normal := normalPCore_normal 2
  have hM2 : IsPGroup 2 M := normalPCore_isPGroup 2
  have hMCy_bot : M ⊓ Cy = ⊥ := by
    let tCy : Cy := ⟨t, htCy⟩
    have hotCy : orderOf tCy = 2 := (Subgroup.orderOf_mk _ _).trans hot
    have htCy1 : tCy ≠ 1 := fun he => by rw [he, orderOf_one] at hotCy; omega
    have hp_tCy : IsPGroup 2 (Subgroup.zpowers tCy) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hotCy, pow_one])
    obtain ⟨P2y, hP2y⟩ := hp_tCy.exists_le_sylow
    have hP2y_card : Nat.card (P2y : Subgroup Cy) = 2 := by
      obtain ⟨n, hn⟩ := P2y.isPGroup'.exists_card_eq
      have hd : 2 ^ n ∣ Nat.card Cy := hn ▸ P2y.1.card_subgroup_dvd_card
      have hge : 2 ≤ 2 ^ n := by
        have := Subgroup.card_le_of_le hP2y; rwa [Nat.card_zpowers, hotCy, hn] at this
      have hn0 : n ≠ 0 := by rintro rfl; simp at hge
      have hnlt : n < 2 := by by_contra! h2; exact h4y ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
      rw [hn, show n = 1 by omega, pow_one]
    let MC : Subgroup Cy := M.subgroupOf Cy
    have hMC2 : IsPGroup 2 MC := hM2.of_injective
      { toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun u : M => u.1) he)))
    have hMCn : MC.Normal := Subgroup.normal_subgroupOf
    obtain ⟨k, hk⟩ := hMC2.exists_card_eq
    have hklt : k < 2 := by
      by_contra! h2; exact h4y ((show 4 ∣ 2 ^ k from pow_dvd_pow 2 h2).trans (hk ▸ MC.card_subgroup_dvd_card))
    have hMCbot : MC = ⊥ := by
      by_cases hk0 : k = 0
      · exact Subgroup.eq_bot_of_card_eq MC (by simpa [hk0] using hk)
      · exfalso
        have hMCcard : Nat.card MC = 2 := by rw [hk, show k = 1 by omega, pow_one]
        have : Nontrivial MC := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, hu1⟩ := exists_ne (1 : MC)
        have huZ : u.1 ∈ Subgroup.center Cy := by
          apply Subgroup.mem_center_iff.mpr; intro c
          have hconj_mem : c * u.1 * c⁻¹ ∈ MC := hMCn.conj_mem u.1 u.2 c
          have hne1 : c * u.1 * c⁻¹ ≠ 1 := fun h1 => hu1 (Subtype.ext (by
            calc u.1 = c⁻¹ * (c * u.1 * c⁻¹) * c := by group
              _ = 1 := by rw [h1]; group))
          exact mul_inv_eq_iff_eq_mul.mp ((eq_one_or_eq_of_mem_of_card_eq_two hMCcard u.2
            (fun h => hu1 (Subtype.ext h)) hconj_mem).resolve_left hne1)
        have hou : orderOf u.1 = 2 := by
          have hd := orderOf_dvd_natCard u; rw [hMCcard, ← Subgroup.orderOf_coe] at hd
          exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
            (mt orderOf_eq_one_iff.mp (fun h => hu1 (Subtype.ext h)))
        obtain ⟨Pu, hPu⟩ := (IsPGroup.of_card (p := 2) (G := Subgroup.zpowers u.1) (n := 1)
          (by rw [Nat.card_zpowers, hou, pow_one])).exists_le_sylow
        obtain ⟨c, hcP⟩ := MulAction.exists_smul_eq Cy Pu P2y
        have hu_P2 : u.1 ∈ (P2y : Subgroup Cy) := by
          have hmem : c * u.1 * c⁻¹ ∈ ((c • Pu : Sylow 2 Cy) : Set Cy) := by
            rw [Sylow.coe_smul]; exact ⟨u.1, hPu (Subgroup.mem_zpowers u.1), rfl⟩
          rw [hcP, Subgroup.mem_center_iff.mp huZ c, mul_inv_cancel_right] at hmem; exact hmem
        have hut : u.1 = tCy := (eq_one_or_eq_of_mem_of_card_eq_two hP2y_card
          (hP2y (Subgroup.mem_zpowers tCy)) htCy1 hu_P2).resolve_left (fun h => hu1 (Subtype.ext h))
        have htZ : tCy ∈ Subgroup.center Cy := hut ▸ huZ
        have hCyleCx : Cy ≤ Cx := fun g hg => by
          rw [hCx_eq]
          exact ⟨hg, Subgroup.mem_centralizer_singleton_iff.mpr
            (congrArg Subtype.val (Subgroup.mem_center_iff.mp htZ ⟨g, hg⟩))⟩
        exact (by decide : ¬ 9 ∣ 6) (h9y.trans (hc ▸ Subgroup.card_dvd_of_le hCyleCx))
    apply eq_bot_iff.mpr; intro g ⟨hgM, hgCy⟩
    have : (⟨g, hgCy⟩ : Cy) ∈ MC := hgM
    rw [hMCbot] at this; exact congrArg Subtype.val this
  -- Step A4: Pass to Gbar := G ⧸ M.
  let q := QuotientGroup.mk' M
  let Gbar := G ⧸ M
  have hrGbar : IsRational Gbar := isRational_quotient (isRational_of_ah h) M
  have hO2bar : normalPCore Gbar 2 = ⊥ := normalPCore_quotient_eq_bot 2
  have hGbar_primes : ∀ p : ℕ, p.Prime → p ∣ Nat.card Gbar → p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp hpbar
    obtain ⟨a, b, c, habc⟩ := hs
    have hd : p ∣ 2 ^ a * 3 ^ b * 5 ^ c := habc ▸ hpbar.trans M.card_quotient_dvd_card
    by_contra hnot
    exact not_dvd_smooth hp (fun h1 => hnot (Or.inl h1)) (fun h1 => hnot (Or.inr (Or.inl h1)))
      (fun h1 => hnot (Or.inr (Or.inr h1))) a b c hd
  have h25bar : 25 ∣ Nat.card Gbar := by
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    obtain ⟨m, hm⟩ := hM2.exists_card_eq
    have h25G : 25 ∣ Nat.card G := (by decide : 25 ∣ 3600).trans h3600
    rw [hcard, hm] at h25G
    exact (show Nat.Coprime 25 (2 ^ m) from (by decide : Nat.Coprime 25 2).pow_right m).dvd_of_dvd_mul_right h25G
  let ybar := q y
  let tbar := q t
  have hytbar : Commute ybar tbar := by
    change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq]
  have hMnd3 : ¬ 3 ∣ Nat.card M := by
    obtain ⟨m, hm⟩ := hM2.exists_card_eq; rw [hm]
    intro h3m; exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3m)
  have hoybar : orderOf ybar = 3 := by
    have hd := orderOf_map_dvd q y; rw [hoy] at hd
    refine ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left fun h1 => ?_
    have hyM : y ∈ M := (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp h1)
    have hy_in : y ∈ M ⊓ Cy := ⟨hyM, hyCy⟩
    rw [hMCy_bot] at hy_in
    have hy1 : y = 1 := hy_in
    rw [hy1, orderOf_one] at hoy; omega
  have hotbar : orderOf tbar = 2 := by
    have hd := orderOf_map_dvd q t; rw [hot] at hd
    refine ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left fun h1 => ?_
    have htM : t ∈ M := (QuotientGroup.eq_one_iff t).mp (orderOf_eq_one_iff.mp h1)
    have ht_in : t ∈ M ⊓ Cy := ⟨htM, htCy⟩
    rw [hMCy_bot] at ht_in
    have ht1 : t = 1 := ht_in
    rw [ht1, orderOf_one] at hot; omega
  let Cybar := Subgroup.centralizer ({ybar} : Set Gbar)
  let Ctbar := Subgroup.centralizer ({tbar} : Set Gbar)
  have hCybar_card : Nat.card Cybar = Nat.card Cy := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h1 := card_centralizer_quotient_of_coprime_prime M hMnd3 hoy
    rw [hMCy_bot, Subgroup.card_bot, mul_one] at h1; exact h1
  have h5ybar : ¬ 5 ∣ Nat.card Cybar := hCybar_card ▸ h5y
  have hCbar_inter : Nat.card (Cybar ⊓ Ctbar : Subgroup Gbar) = 6 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let φ : Cy →* Cybar :=
      { toFun := fun c => ⟨q c.1, Subgroup.mem_centralizer_singleton_iff.mpr (by
          have hc' := Subgroup.mem_centralizer_singleton_iff.mp c.2
          change q c.1 * q y = q y * q c.1; rw [← map_mul, ← map_mul, hc'])⟩
        map_one' := Subtype.ext (map_one q), map_mul' := fun a b => Subtype.ext (map_mul q a.1 b.1) }
    have hφ_inj : Function.Injective φ := fun a b hab => by
      have h1 : q (a.1 * b.1⁻¹) = 1 := by
        rw [map_mul, map_inv, show q a.1 = q b.1 from congrArg Subtype.val hab, mul_inv_cancel]
      have h2 : a.1 * b.1⁻¹ ∈ M ⊓ Cy := ⟨(QuotientGroup.eq_one_iff _).mp h1, Cy.mul_mem a.2 (Cy.inv_mem b.2)⟩
      rw [hMCy_bot] at h2; exact Subtype.ext (mul_inv_eq_one.mp h2)
    have hφ_surj : Function.Surjective φ := fun b => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M b.1
      obtain ⟨m, hmM, hmg⟩ := mem_centralizer_quotient_of_coprime_prime M hMnd3 hoy (hg.symm ▸ b.2)
      refine ⟨⟨m * g, hmg⟩, Subtype.ext ?_⟩
      change q (m * g) = b.1; rw [map_mul, show q m = 1 from (QuotientGroup.eq_one_iff m).mpr hmM, one_mul, hg]
    let e : Cy ≃* Cybar := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    rw [← hc]; apply Nat.card_congr
    exact
      { toFun := fun u => ⟨(e.symm ⟨u.1, u.2.1⟩).1, by
          change (e.symm ⟨u.1, u.2.1⟩).1 ∈ Cx; rw [hCx_eq]
          refine ⟨(e.symm ⟨u.1, u.2.1⟩).2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
          have h1 : e (e.symm ⟨u.1, u.2.1⟩ * ⟨t, htCy⟩) = e (⟨t, htCy⟩ * e.symm ⟨u.1, u.2.1⟩) := by
            rw [map_mul, map_mul, e.apply_symm_apply]
            exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp u.2.2)
          exact congrArg Subtype.val (e.injective h1)⟩
        invFun := fun v => ⟨q v.1,
          Subgroup.mem_centralizer_singleton_iff.mpr (by
            have hv := Subgroup.mem_centralizer_singleton_iff.mp (show v.1 ∈ Cy ⊓ Ct from hCx_eq ▸ v.2).1
            change q v.1 * q y = q y * q v.1; rw [← map_mul, ← map_mul, hv]),
          Subgroup.mem_centralizer_singleton_iff.mpr (by
            have hv := Subgroup.mem_centralizer_singleton_iff.mp (show v.1 ∈ Cy ⊓ Ct from hCx_eq ▸ v.2).2
            change q v.1 * q t = q t * q v.1; rw [← map_mul, ← map_mul, hv])⟩
        left_inv := fun u => Subtype.ext (show q (e.symm ⟨u.1, u.2.1⟩).1 = u.1 from
          congrArg Subtype.val (e.apply_symm_apply ⟨u.1, u.2.1⟩))
        right_inv := fun v => Subtype.ext (show (e.symm ⟨q v.1, _⟩).1 = v.1 from
          congrArg Subtype.val (e.symm_apply_apply ⟨v.1, (show v.1 ∈ Cy ⊓ Ct from hCx_eq ▸ v.2).1⟩)) }
  have hybar_Ctbar : ybar ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr hytbar.eq
  have h9tbar : ¬ 9 ∣ Nat.card Ctbar := by
    intro h9
    have h9c := prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_three
      (x := (⟨ybar, hybar_Ctbar⟩ : Ctbar)) ((Subgroup.orderOf_mk _ _).trans hoybar) h9
    have hcard_eq : Nat.card (Subgroup.centralizer ({(⟨ybar, hybar_Ctbar⟩ : Ctbar)} : Set Ctbar)) = 6 := by
      rw [← hCbar_inter]; apply Nat.card_congr
      exact
        { toFun := fun u => ⟨u.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
            (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2)), u.1.2⟩
          invFun := fun v => ⟨⟨v.1, v.2.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
            (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp v.2.1))⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [hcard_eq] at h9c; exact (by decide : ¬ 9 ∣ 6) h9c
  have h5tbar : ¬ 5 ∣ Nat.card Ctbar := by
    intro h5
    obtain ⟨Tbar, e5, he5_pos, hTbar_card, hTbar_leCt, hTbar_conj⟩ :=
      exists_normal_five_subgroup_in_involution_centralizer hoybar hotbar hytbar hCbar_inter h9tbar h5
    exact h5t (five_dvd_centralizer_of_quotient_normal_five M hM2 hoy hot hyt hMCy_bot
      Tbar he5_pos hTbar_card hTbar_leCt hTbar_conj)
  -- Step A5: Fitting subgroup F = O_3(Gbar) ⊔ O_5(Gbar).
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let U := normalPCore Gbar 3
  let V := normalPCore Gbar 5
  have : U.Normal := normalPCore_normal 3
  have : V.Normal := normalPCore_normal 5
  have hU3 : IsPGroup 3 U := normalPCore_isPGroup 3
  have hV5 : IsPGroup 5 V := normalPCore_isPGroup 5
  let F := U ⊔ V
  have : F.Normal := normal_sup_of_normal U V
  have hCF_le : Subgroup.centralizer (F : Set Gbar) ≤ F :=
    centralizer_fitting_le_of_two_three_five hGbar_primes hO2bar
  have hUV_comm : ∀ u ∈ U, ∀ v ∈ V, u * v = v * u := by
    intro u hu v hv
    have hmem : u * v * u⁻¹ * v⁻¹ ∈ U ⊓ V := ⟨by
      have h1 : v * u⁻¹ * v⁻¹ ∈ U := Subgroup.Normal.conj_mem ‹U.Normal› u⁻¹ (U.inv_mem hu) v
      have heq : u * v * u⁻¹ * v⁻¹ = u * (v * u⁻¹ * v⁻¹) := by group
      rw [heq]; exact U.mul_mem hu h1,
      V.mul_mem (Subgroup.Normal.conj_mem ‹V.Normal› v hv u) (V.inv_mem hv)⟩
    have hbot : U ⊓ V = ⊥ := by
      apply eq_bot_iff.mpr; intro a ⟨ha1, ha2⟩
      obtain ⟨k1, hk1⟩ := isPGroup_exists_orderOf_eq_pow hU3 ⟨a, ha1⟩
      obtain ⟨k2, hk2⟩ := isPGroup_exists_orderOf_eq_pow hV5 ⟨a, ha2⟩
      rw [Subgroup.orderOf_mk] at hk1 hk2
      have hcop : (3 ^ k1).Coprime (5 ^ k2) := ((by decide : Nat.Coprime 3 5).pow_left k1).pow_right k2
      have h1 : orderOf a = 1 := (by rw [← hk1, ← hk2, Nat.gcd_self] : orderOf a = Nat.gcd (3 ^ k1) (5 ^ k2)).trans hcop
      exact orderOf_eq_one_iff.mp h1
    rw [hbot] at hmem
    have h1 : u * v * u⁻¹ * v⁻¹ = 1 := hmem
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = v * u := by rw [h1, one_mul]
  have hCVt : ∀ v : V, tbar * v.1 * tbar⁻¹ = v.1 → v = 1 := by
    intro v hv
    have hvCt : v.1 ∈ Ctbar := Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hv).symm
    obtain ⟨k, hk⟩ := isPGroup_exists_orderOf_eq_pow hV5 v
    rcases k with _ | k
    · exact orderOf_eq_one_iff.mp (by simpa using hk)
    · exfalso
      have h5v : 5 ∣ orderOf v.1 := by rw [Subgroup.orderOf_coe, hk]; exact dvd_pow_self 5 (Nat.succ_ne_zero k)
      exact h5tbar (h5v.trans (by have := orderOf_dvd_natCard (⟨v.1, hvCt⟩ : Ctbar); rwa [Subgroup.orderOf_mk] at this))
  have hCVy : ∀ v : V, ybar * v.1 * ybar⁻¹ = v.1 → v = 1 := by
    intro v hv
    have hvCy : v.1 ∈ Cybar := Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hv).symm
    obtain ⟨k, hk⟩ := isPGroup_exists_orderOf_eq_pow hV5 v
    rcases k with _ | k
    · exact orderOf_eq_one_iff.mp (by simpa using hk)
    · exfalso
      have h5v : 5 ∣ orderOf v.1 := by rw [Subgroup.orderOf_coe, hk]; exact dvd_pow_self 5 (Nat.succ_ne_zero k)
      exact h5ybar (h5v.trans (by have := orderOf_dvd_natCard (⟨v.1, hvCy⟩ : Cybar); rwa [Subgroup.orderOf_mk] at this))
  have hV_inv_comm : (∀ v : V, tbar * v.1 * tbar⁻¹ = v.1⁻¹) ∧ (∀ a b : V, a * b = b * a) := by
    let τV : MulAut V := MulAut.conjNormal (H := V) tbar
    have hτV2 (v : V) : τV (τV v) = v := by
      apply Subtype.ext; change tbar * (tbar * v.1 * tbar⁻¹) * tbar⁻¹ = v.1
      have h1 : tbar * (tbar * v.1 * tbar⁻¹) * tbar⁻¹ = tbar ^ 2 * v.1 * (tbar ^ 2)⁻¹ := by rw [pow_two]; group
      rw [h1, show tbar ^ 2 = 1 from hotbar ▸ pow_orderOf_eq_one tbar]; group
    have hτ := inv_of_fpf_involution τV hτV2 (fun v hv => hCVt v (congrArg Subtype.val hv))
    exact ⟨fun v => congrArg Subtype.val (hτ.1 v), hτ.2⟩
  have hUCt_card : Nat.card (U ⊓ Ctbar : Subgroup Gbar) = 1 ∨ Nat.card (U ⊓ Ctbar : Subgroup Gbar) = 3 := by
    have h3p : IsPGroup 3 (U ⊓ Ctbar : Subgroup Gbar) :=
      hU3.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
    obtain ⟨k, hk⟩ := h3p.exists_card_eq
    have hklt : k < 2 := by
      by_contra! h2
      exact h9tbar ((show 3 ^ 2 ∣ 3 ^ k from pow_dvd_pow 3 h2).trans (hk ▸ Subgroup.card_dvd_of_le inf_le_right))
    rcases k with _ | k
    · left; rw [hk, pow_zero]
    · right; rw [hk, show k + 1 = 1 by omega, pow_one]
  rcases hUCt_card with hUCt1 | hUCt3
  · -- Case 1: U ⊓ Ctbar = ⊥ ⇒ H := Gbar ⧸ C_{Gbar}(V) satisfies false_of_rational_two_three_no_v4!
    have hU_inv_comm : (∀ u : U, tbar * u.1 * tbar⁻¹ = u.1⁻¹) ∧ (∀ a b : U, a * b = b * a) := by
      let τU : MulAut U := MulAut.conjNormal (H := U) tbar
      have hτU2 (u : U) : τU (τU u) = u := by
        apply Subtype.ext; change tbar * (tbar * u.1 * tbar⁻¹) * tbar⁻¹ = u.1
        have h1 : tbar * (tbar * u.1 * tbar⁻¹) * tbar⁻¹ = tbar ^ 2 * u.1 * (tbar ^ 2)⁻¹ := by rw [pow_two]; group
        rw [h1, show tbar ^ 2 = 1 from hotbar ▸ pow_orderOf_eq_one tbar]; group
      have hfpf : ∀ u : U, τU u = u → u = 1 := fun u hu => by
        have hmem : u.1 ∈ U ⊓ Ctbar := ⟨u.2, Subgroup.mem_centralizer_singleton_iff.mpr
          (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hu)).symm⟩
        rw [Subgroup.eq_bot_of_card_eq _ hUCt1] at hmem; exact Subtype.ext hmem
      have hτ := inv_of_fpf_involution τU hτU2 hfpf
      exact ⟨fun u => congrArg Subtype.val (hτ.1 u), hτ.2⟩
    have hF_inv : ∀ f ∈ F, tbar * f * tbar⁻¹ = f⁻¹ := fun f hf => by
      obtain ⟨u, hu, v, hv, rfl⟩ := sup_eq_mul_of_normal U V hf
      calc tbar * (u * v) * tbar⁻¹ = (tbar * u * tbar⁻¹) * (tbar * v * tbar⁻¹) := by group
        _ = u⁻¹ * v⁻¹ := by rw [hU_inv_comm.1 ⟨u, hu⟩, hV_inv_comm.1 ⟨v, hv⟩]
        _ = (v * u)⁻¹ := (mul_inv_rev v u).symm
        _ = (u * v)⁻¹ := by rw [hUV_comm u hu v hv]
    have hF_comm : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := fun a ha b hb => by
      obtain ⟨u1, hu1, v1, hv1, rfl⟩ := sup_eq_mul_of_normal U V ha
      obtain ⟨u2, hu2, v2, hv2, rfl⟩ := sup_eq_mul_of_normal U V hb
      have hu12 : u1 * u2 = u2 * u1 := congrArg Subtype.val (hU_inv_comm.2 ⟨u1, hu1⟩ ⟨u2, hu2⟩)
      have hv12 : v1 * v2 = v2 * v1 := congrArg Subtype.val (hV_inv_comm.2 ⟨v1, hv1⟩ ⟨v2, hv2⟩)
      calc u1 * v1 * (u2 * v2) = u1 * (v1 * u2) * v2 := by group
        _ = u1 * (u2 * v1) * v2 := by rw [hUV_comm u2 hu2 v1 hv1]
        _ = (u1 * u2) * (v1 * v2) := by group
        _ = (u2 * u1) * (v2 * v1) := by rw [hu12, hv12]
        _ = u2 * (u1 * v2) * v1 := by group
        _ = u2 * (v2 * u1) * v1 := by rw [hUV_comm u1 hu1 v2 hv2]
        _ = u2 * v2 * (u1 * v1) := by group
    have hF_odd : ¬ 2 ∣ Nat.card F := not_dvd_sup_of_normal Nat.prime_two
      (by obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]; intro h2; exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2))
      (by obtain ⟨k, hk⟩ := hV5.exists_card_eq; rw [hk]; intro h2; exact (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h2))
    have hGbar_eq : ∀ g : Gbar, ∃ f ∈ F, f * g ∈ Ctbar := fun g => by
      have hcommF : g * tbar * g⁻¹ * tbar⁻¹ ∈ Subgroup.centralizer (F : Set Gbar) := by
        rw [Subgroup.mem_centralizer_iff]; intro f hf
        have hgf : g⁻¹ * f⁻¹ * g ∈ F := by
          have h0 := Subgroup.Normal.conj_mem ‹F.Normal› f⁻¹ (F.inv_mem hf) g⁻¹
          rwa [inv_inv] at h0
        have htbar2 : tbar ^ 2 = 1 := hotbar ▸ pow_orderOf_eq_one tbar
        have htinv : tbar⁻¹ = tbar := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using htbar2)
        have ht_inv_f : tbar⁻¹ * f * tbar = f⁻¹ := by
          calc tbar⁻¹ * f * tbar = tbar * f * tbar⁻¹ := by rw [htinv]
            _ = f⁻¹ := hF_inv f hf
        have h1 : (g * tbar * g⁻¹ * tbar⁻¹) * f * (g * tbar * g⁻¹ * tbar⁻¹)⁻¹ = f := by
          calc (g * tbar * g⁻¹ * tbar⁻¹) * f * (g * tbar * g⁻¹ * tbar⁻¹)⁻¹
              = g * tbar * g⁻¹ * (tbar⁻¹ * f * tbar) * g * tbar⁻¹ * g⁻¹ := by group
            _ = g * (tbar * (g⁻¹ * f⁻¹ * g) * tbar⁻¹) * g⁻¹ := by rw [ht_inv_f]; group
            _ = g * (g⁻¹ * f⁻¹ * g)⁻¹ * g⁻¹ := by rw [hF_inv _ hgf]
            _ = f := by group
        exact (mul_inv_eq_iff_eq_mul.mp h1).symm
      have hqcomm : QuotientGroup.mk' F g ∈ Subgroup.centralizer ({QuotientGroup.mk' F tbar} : Set (Gbar ⧸ F)) := by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        have h1 : QuotientGroup.mk' F (g * tbar * g⁻¹ * tbar⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hCF_le hcommF)
        rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
        exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
      exact mem_centralizer_quotient_of_coprime_prime F hF_odd hotbar hqcomm
    have hVne : V ≠ ⊥ := by
      intro hVbot
      have hF_eqU : F = U := by dsimp [F]; rw [hVbot, sup_bot_eq]
      have h5F : ¬ 5 ∣ Nat.card F := by
        rw [hF_eqU]; obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]
        intro h5; exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h5)
      have hGbar_top : F ⊔ Ctbar = ⊤ := by
        apply eq_top_iff.mpr; intro g _
        obtain ⟨f, hf, hfg⟩ := hGbar_eq g
        have heq : g = f⁻¹ * (f * g) := by group
        rw [heq]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (F.inv_mem hf)) (Subgroup.mem_sup_right hfg)
      have hd := card_sup_dvd_mul_of_normal F Ctbar
      rw [hGbar_top, Subgroup.card_top] at hd
      rcases Nat.prime_five.dvd_mul.mp (((by decide : 5 ∣ 25).trans h25bar).trans hd) with h1 | h2
      · exact h5F h1
      · exact h5tbar h2
    let CV := Subgroup.centralizer (V : Set Gbar)
    have : CV.Normal := normal_centralizer_of_normal V
    let H := Gbar ⧸ CV
    let : Fintype H := Fintype.ofFinite H
    let qV := QuotientGroup.mk' CV
    have hrH : IsRational H := isRational_quotient hrGbar CV
    have hF_leCV : F ≤ CV := fun f hf => Subgroup.mem_centralizer_iff.mpr fun v hv => hF_comm v (Subgroup.mem_sup_right hv) f hf
    let πH : Ctbar →* H := qV.comp Ctbar.subtype
    have hπH_surj : Function.Surjective πH := fun h => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective CV h
      obtain ⟨f, hf, hfg⟩ := hGbar_eq g
      refine ⟨⟨f * g, hfg⟩, ?_⟩
      change qV (f * g) = qV g; rw [map_mul, show qV f = 1 from (QuotientGroup.eq_one_iff f).mpr (hF_leCV hf), one_mul]
    have hH_dvd_Ctbar : Nat.card H ∣ Nat.card Ctbar := by
      have h1 := πH.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπH_surj, Subgroup.card_top] at h1
      exact ⟨Nat.card πH.ker, by rw [mul_comm, h1]⟩
    have h5H : ¬ 5 ∣ Nat.card H := fun h5 => h5tbar (h5.trans hH_dvd_Ctbar)
    have h9H : ¬ 9 ∣ Nat.card H := fun h9 => h9tbar (h9.trans hH_dvd_Ctbar)
    let tH : H := qV tbar
    let yH : H := qV ybar
    have hotH : orderOf tH = 2 := by
      have hd := orderOf_map_dvd qV tbar; rw [hotbar] at hd
      refine ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left fun h1 => ?_
      have htCV : tbar ∈ CV := (QuotientGroup.eq_one_iff tbar).mp (orderOf_eq_one_iff.mp h1)
      have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVne
      obtain ⟨v, hv1⟩ := exists_ne (1 : V)
      exact hv1 (hCVt v (mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp htCV v.1 v.2).symm))
    have hoyH : orderOf yH = 3 := by
      have hd := orderOf_map_dvd qV ybar; rw [hoybar] at hd
      refine ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left fun h1 => ?_
      have hyCV : ybar ∈ CV := (QuotientGroup.eq_one_iff ybar).mp (orderOf_eq_one_iff.mp h1)
      have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hVne
      obtain ⟨v, hv1⟩ := exists_ne (1 : V)
      exact hv1 (hCVy v (mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hyCV v.1 v.2).symm))
    have htH_Z : tH ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun h => by
      obtain ⟨c, rfl⟩ := hπH_surj h
      change qV c.1 * qV tbar = qV tbar * qV c.1
      rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp c.2]
    have h8H : 8 ∣ Nat.card H := by
      have h5V : 5 ∣ Nat.card V := by
        obtain ⟨k, hk⟩ := hV5.exists_card_eq
        rcases k with _ | k
        · exfalso; exact hVne (Subgroup.eq_bot_of_card_eq V (by simpa using hk))
        · rw [hk]; exact dvd_pow_self 5 (Nat.succ_ne_zero k)
      obtain ⟨v0, hv0⟩ := exists_prime_orderOf_dvd_card' (G := V) 5 h5V
      have hv0_G : orderOf (v0 : Gbar) = 5 := (Subgroup.orderOf_coe v0).trans hv0
      have hCV_le : CV ≤ Subgroup.centralizer ({(v0 : Gbar)} : Set Gbar) := fun g hg =>
        Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hg v0.1 v0.2).symm
      obtain ⟨q4, hq4⟩ := exists_quotient_order_multiple_prime_sub_one_of_rational hrGbar CV hv0_G hCV_le
      let w4 : H := q4 ^ (orderOf q4 / 4)
      have how4 : orderOf w4 = 4 := orderOf_pow_orderOf_div (orderOf_pos q4).ne' hq4
      have hd := orderOf_mul_totient_dvd_card_of_rational hrH w4
      rwa [how4, show (4 : ℕ).totient = 2 by decide] at hd
    have hCHy_dvd6 : Nat.card (Subgroup.centralizer ({yH} : Set H)) ∣ 6 := by
      have h3H : 3 ∣ Nat.card H := hoyH ▸ orderOf_dvd_natCard yH
      have hker2 : ¬ 3 ∣ Nat.card πH.ker := fun h3k => by
        have h1 := πH.ker.card_mul_index
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπH_surj, Subgroup.card_top] at h1
        exact h9tbar (h1 ▸ Nat.mul_dvd_mul h3k h3H)
      let eH : (Ctbar ⧸ πH.ker) ≃* H := QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj
      have h1 := card_centralizer_quotient_of_coprime_prime πH.ker hker2
        (x := (⟨ybar, hybar_Ctbar⟩ : Ctbar)) ((Subgroup.orderOf_mk _ _).trans hoybar)
      have hcardC : Nat.card (Subgroup.centralizer ({(⟨ybar, hybar_Ctbar⟩ : Ctbar)} : Set Ctbar)) = 6 := by
        rw [← hCbar_inter]; apply Nat.card_congr
        exact
          { toFun := fun u => ⟨u.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
              (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2)), u.1.2⟩
            invFun := fun v => ⟨⟨v.1, v.2.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
              (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp v.2.1))⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcardE : Nat.card (Subgroup.centralizer ({yH} : Set H)) =
          Nat.card (Subgroup.centralizer ({QuotientGroup.mk' πH.ker ⟨ybar, hybar_Ctbar⟩} : Set (Ctbar ⧸ πH.ker))) := by
        apply Nat.card_congr
        apply eH.symm.toEquiv.subtypeEquiv; intro u
        simp only [Subgroup.mem_centralizer_singleton_iff]
        constructor
        · intro hu; apply eH.injective
          have heH_y : eH (QuotientGroup.mk' πH.ker ⟨ybar, hybar_Ctbar⟩) = yH := rfl
          have hsymm : eH (eH.symm.toEquiv u) = u := eH.apply_symm_apply u
          rw [map_mul, map_mul, hsymm, heH_y]; exact hu
        · intro hu; have := congrArg eH hu
          have heH_y : eH (QuotientGroup.mk' πH.ker ⟨ybar, hybar_Ctbar⟩) = yH := rfl
          have hsymm : eH (eH.symm.toEquiv u) = u := eH.apply_symm_apply u
          rwa [map_mul, map_mul, hsymm, heH_y] at this
      rw [hcardE]
      exact ⟨Nat.card (πH.ker ⊓ Subgroup.centralizer ({(⟨ybar, hybar_Ctbar⟩ : Ctbar)} : Set Ctbar) : Subgroup Ctbar),
        by rw [hcardC] at h1; exact h1.symm⟩
    let : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_inv_comm.2 }
    have hVodd : ¬ 2 ∣ Nat.card V := by
      obtain ⟨k, hk⟩ := hV5.exists_card_eq; rw [hk]
      intro h2; exact (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h2)
    let actG : Gbar →* MulAut V :=
      { toFun := fun g => MulAut.conjNormal (H := V) g
        map_one' := map_one _, map_mul' := fun g1 g2 => map_mul _ g1 g2 }
    have hker_actG : actG.ker = CV := by
      ext g; constructor
      · intro hg; rw [Subgroup.mem_centralizer_iff]; intro v hv
        have h1 : actG g ⟨v, hv⟩ = ⟨v, hv⟩ := by rw [MonoidHom.mem_ker.mp hg]; rfl
        exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h1)).symm
      · intro hg; apply MonoidHom.mem_ker.mpr; ext v; change g * v.1 * g⁻¹ = v.1
        exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg v.1 v.2).symm
    let actH : H →* MulAut V := QuotientGroup.lift CV actG (hker_actG ▸ le_refl _)
    have hactH_inj : Function.Injective actH := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro h hh
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective CV h
      have hg : g ∈ actG.ker := hh; rw [hker_actG] at hg
      exact (QuotientGroup.eq_one_iff g).mpr hg
    exact false_of_rational_two_three_no_v4 hrH hotH hoyH htH_Z h8H h9H h5H
      (fun p hp hpH => hGbar_primes p hp (hpH.trans CV.card_quotient_dvd_card)) hCHy_dvd6
      (fun e1 he1 hsq hcm hpr => no_v4_action_of_fpf_three hVodd actH hactH_inj
        (hoyH ▸ pow_orderOf_eq_one yH) (fun v hv => hCVy v (by
          have hact : actH yH v = MulAut.conjNormal (H := V) ybar v := by
            change (QuotientGroup.lift CV actG _ (QuotientGroup.mk ybar)) v = _
            rw [QuotientGroup.lift_mk]; rfl
          exact congrArg Subtype.val (hact.symm.trans hv))) he1 hsq hcm hpr)
  · -- Case 2: |U ⊓ Ctbar| = 3 ⇒ ybar ∈ U, |Ctbar| ∣ 12, Hbar := Gbar ⧸ U contradicts no_five_of_small_involution_centralizer_of_rational!
    let UC_Ct : Subgroup Ctbar := U.subgroupOf Ctbar
    have hUC_Ct_card : Nat.card UC_Ct = 3 := by
      rw [← hUCt3]; apply Nat.card_congr
      exact { toFun := fun u => ⟨u.1.1, u.2, u.1.2⟩, invFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2.1⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hUC_Ct_n : UC_Ct.Normal := Subgroup.normal_subgroupOf
    have hybar_U : ybar ∈ U := by
      let yC : Ctbar := ⟨ybar, hybar_Ctbar⟩
      have hoyC : orderOf yC = 3 := (Subgroup.orderOf_mk _ _).trans hoybar
      obtain ⟨P1, hP1⟩ := (IsPGroup.of_card (p := 3) (G := UC_Ct) (n := 1) (by rw [hUC_Ct_card, pow_one])).exists_le_sylow
      obtain ⟨P2, hP2⟩ := (IsPGroup.of_card (p := 3) (G := Subgroup.zpowers yC) (n := 1) (by rw [Nat.card_zpowers, hoyC, pow_one])).exists_le_sylow
      have hP1card : Nat.card (P1 : Subgroup Ctbar) = 3 := by
        obtain ⟨k, hk⟩ := P1.isPGroup'.exists_card_eq
        have hd : 3 ^ k ∣ Nat.card Ctbar := hk ▸ P1.1.card_subgroup_dvd_card
        have hge : 3 ≤ 3 ^ k := by have := Subgroup.card_le_of_le hP1; rwa [hUC_Ct_card, hk] at this
        have hk0 : k ≠ 0 := by rintro rfl; simp at hge
        have hklt : k < 2 := by by_contra! h2; exact h9tbar ((show 9 ∣ 3 ^ k from pow_dvd_pow 3 h2).trans hd)
        rw [hk, show k = 1 by omega, pow_one]
      have hP1eq : (P1 : Subgroup Ctbar) = UC_Ct :=
        (Subgroup.eq_of_le_of_card_ge hP1 (by rw [hUC_Ct_card, hP1card])).symm
      have : P1.Normal := hP1eq.symm ▸ hUC_Ct_n
      obtain ⟨c, hc⟩ := MulAction.exists_smul_eq Ctbar P1 P2
      have hP2eq : (P2 : Subgroup Ctbar) = UC_Ct := by
        have hP2P1 : P2 = P1 := by rw [← hc, Sylow.smul_eq_of_normal]
        rw [hP2P1, hP1eq]
      have hmem : yC ∈ (P2 : Subgroup Ctbar) := hP2 (Subgroup.mem_zpowers yC)
      rw [hP2eq] at hmem
      exact hmem
    have hUC_Ct_eq : UC_Ct = Subgroup.zpowers (⟨ybar, hybar_Ctbar⟩ : Ctbar) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (show (⟨ybar, hybar_Ctbar⟩ : Ctbar) ∈ UC_Ct from hybar_U)) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hoybar, hUC_Ct_card])).symm
    have hCtbar_dvd12 : Nat.card Ctbar ∣ 12 := by
      let ψ : Ctbar →* MulAut UC_Ct :=
        { toFun := fun c => MulAut.conjNormal (H := UC_Ct) c
          map_one' := map_one _, map_mul' := fun a b => map_mul _ a b }
      have hker_card : Nat.card ψ.ker = 6 := by
        rw [← hCbar_inter]; apply Nat.card_congr
        exact
          { toFun := fun c => ⟨c.1.1, Subgroup.mem_centralizer_singleton_iff.mpr (by
              have h1 : ψ c.1 ⟨⟨ybar, hybar_Ctbar⟩, hybar_U⟩ = ⟨⟨ybar, hybar_Ctbar⟩, hybar_U⟩ := by
                rw [MonoidHom.mem_ker.mp c.2]; rfl
              exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun u : UC_Ct => u.1.1) h1)), c.1.2⟩
            invFun := fun g => ⟨⟨g.1, g.2.2⟩, MonoidHom.mem_ker.mpr (by
              ext u
              obtain ⟨i, hi⟩ := (hUC_Ct_eq ▸ u.2 : u.1 ∈ Subgroup.zpowers (⟨ybar, hybar_Ctbar⟩ : Ctbar))
              have hi' : (⟨ybar, hybar_Ctbar⟩ : Ctbar) ^ i = u.1 := hi
              change g.1 * u.1.1 * g.1⁻¹ = u.1.1
              rw [← congrArg Subtype.val hi']
              have hcomm : Commute g.1 ybar := Subgroup.mem_centralizer_singleton_iff.mp g.2.1
              have hval : ((⟨ybar, hybar_Ctbar⟩ : Ctbar) ^ i).1 = ybar ^ i := by simp
              rw [hval, hcomm.zpow_right i, mul_inv_cancel_right])⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hcyc : IsCyclic UC_Ct := isCyclic_of_prime_card hUC_Ct_card
      have haut : Nat.card (MulAut UC_Ct) = 2 := by rw [IsCyclic.card_mulAut, hUC_Ct_card]; decide
      have hidx : ψ.ker.index ∣ 2 := by rw [Subgroup.index_ker, ← haut]; exact ψ.range.card_subgroup_dvd_card
      rw [← ψ.ker.card_mul_index, hker_card]; exact Nat.mul_dvd_mul_left 6 hidx
    let Hbar := Gbar ⧸ U
    let qU := QuotientGroup.mk' U
    let : Fintype Hbar := Fintype.ofFinite Hbar
    have hrHbar : IsRational Hbar := isRational_quotient hrGbar U
    have hUnd2 : ¬ 2 ∣ Nat.card U := by
      obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]
      intro h2; exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2)
    have h5Hbar : 5 ∣ Nat.card Hbar := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U
      have h5G : 5 ∣ Nat.card Gbar := (by decide : 5 ∣ 25).trans h25bar
      rw [h1] at h5G
      refine (Nat.prime_five.dvd_mul.mp h5G).resolve_right fun h5U => ?_
      obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk] at h5U
      exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h5U)
    have hotHbar : orderOf (qU tbar) = 2 := by
      have hd := orderOf_map_dvd qU tbar; rw [hotbar] at hd
      refine ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left fun h1 => ?_
      have htU : tbar ∈ U := (QuotientGroup.eq_one_iff tbar).mp (orderOf_eq_one_iff.mp h1)
      have h2U : 2 ∣ Nat.card U := by
        have := orderOf_dvd_natCard (⟨tbar, htU⟩ : U); rwa [Subgroup.orderOf_mk, hotbar] at this
      exact hUnd2 h2U
    have hCHbar_le4 : Nat.card (Subgroup.centralizer ({qU tbar} : Set Hbar)) ≤ 4 := by
      have h1 := card_centralizer_quotient_of_coprime_prime U hUnd2 hotbar
      rw [hUCt3] at h1
      have hle12 : Nat.card Ctbar ≤ 12 := Nat.le_of_dvd (by decide) hCtbar_dvd12
      change Nat.card (Subgroup.centralizer ({QuotientGroup.mk' U tbar} : Set (Gbar ⧸ U))) ≤ 4
      change Nat.card (Subgroup.centralizer ({QuotientGroup.mk' U tbar} : Set (Gbar ⧸ U))) * 3 = Nat.card Ctbar at h1
      omega
    exact no_five_of_small_involution_centralizer_of_rational hrHbar hotHbar hCHbar_le4 h5Hbar

end CentralizerSix

end OMA.ConjugacyClassSizesR2H2

theorem OMA.solution :
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H3_R1.H1 := by
  intro G _ _ _ _ h _ hs h3600 x
  exact ⟨OMA.ConjugacyClassSizesR2H2.card_centralizer_ne_six h hs h3600 x,
    OMA.ConjugacyClassSizesR2H2.card_centralizer_ne_ten h h3600 x⟩
