import OMAStatements.S_oeis_a341743

namespace OeisA341743Proof

open SimpleGraph

private def IsGood (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = n + 1

private lemma neighborSet_ncard_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]

private lemma edgeSet_ncard_eq_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, G.coe_edgeFinset]

private lemma simpleGraph_finite (n : ℕ) : Finite (SimpleGraph (Fin n)) :=
  Finite.of_injective (fun G : SimpleGraph (Fin n) => G.Adj) (fun _ _ h => SimpleGraph.ext h)

/-! ### Case n = 4 -/

private lemma T_four : OMA.S_oeis_a341743.T 4 5 = 0 := by
  classical
  have hempty : {G : SimpleGraph (Fin 4) | IsGood 4 G} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, heven, hedges⟩
    have hsum : ∑ v : Fin 4, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    rw [edgeSet_ncard_eq_card] at hedges
    have hle : ∀ v : Fin 4, G.degree v ≤ 2 := by
      intro v
      have hlt : G.degree v < 4 := G.degree_lt_card_verts v
      have hev : Even (G.degree v) := by
        simpa [neighborSet_ncard_eq_degree] using heven v
      rcases hev with ⟨r, hr⟩
      omega
    have hsum_le : ∑ v : Fin 4, G.degree v ≤ ∑ _v : Fin 4, 2 :=
      Finset.sum_le_sum (fun v _ => hle v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
    omega
  change {G : SimpleGraph (Fin 4) | IsGood 4 G}.ncard = 0
  rw [hempty, Set.ncard_empty]

/-! ### Canonical figure-eight graph baseGraph for n >= 5 -/

private def baseAdjDir (n a i j : ℕ) : Prop :=
  (i < a ∧ j = i + 1) ∨
  (i = 0 ∧ j = a) ∨
  (i = 0 ∧ j = a + 1) ∨
  (a + 1 ≤ i ∧ i + 1 < n ∧ j = i + 1) ∨
  (i = 0 ∧ j = n - 1)

private def baseGraph (n : ℕ) (hn : 5 ≤ n) (k : Fin (n - 4)) : SimpleGraph (Fin n) where
  Adj u v := baseAdjDir n (k.val + 2) u.val v.val ∨ baseAdjDir n (k.val + 2) v.val u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    have hk := k.isLt
    rcases h with h | h <;> unfold baseAdjDir at h <;> omega⟩

private lemma baseGraph_adj_zero_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (v : Fin n) :
    (baseGraph n hn k).Adj ⟨0, by omega⟩ v ↔
      v.val = 1 ∨ v.val = k.val + 2 ∨ v.val = k.val + 3 ∨ v.val = n - 1 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  constructor
  · rintro (h | h) <;> rcases h with h | h | h | h | h <;> omega
  · rintro (h | h | h | h)
    · left; left; exact ⟨by omega, h⟩
    · left; right; left; exact ⟨trivial, h⟩
    · left; right; right; left; exact ⟨trivial, h⟩
    · left; right; right; right; right; exact ⟨trivial, h⟩

private lemma baseGraph_adj_one_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (v : Fin n) :
    (baseGraph n hn k).Adj ⟨1, by omega⟩ v ↔ v.val = 0 ∨ v.val = 2 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  omega

private lemma baseGraph_adj_mid1_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (u v : Fin n)
    (h1 : 1 < u.val) (h2 : u.val < k.val + 2) :
    (baseGraph n hn k).Adj u v ↔ v.val = u.val - 1 ∨ v.val = u.val + 1 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  omega

private lemma baseGraph_adj_a_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (v : Fin n) :
    (baseGraph n hn k).Adj ⟨k.val + 2, by omega⟩ v ↔ v.val = 0 ∨ v.val = k.val + 1 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  constructor
  · rintro (h | h) <;> rcases h with h | h | h | h | h <;> omega
  · rintro (h | h)
    · right; right; left; exact ⟨h, trivial⟩
    · right; left; exact ⟨by omega, by omega⟩

private lemma baseGraph_adj_a1_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (v : Fin n) :
    (baseGraph n hn k).Adj ⟨k.val + 3, by omega⟩ v ↔ v.val = 0 ∨ v.val = k.val + 4 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  constructor
  · rintro (h | h) <;> rcases h with h | h | h | h | h <;> omega
  · rintro (h | h)
    · right; right; right; left; exact ⟨h, trivial⟩
    · left; right; right; right; left; exact ⟨by omega, by omega, by omega⟩

private lemma baseGraph_adj_mid2_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (u v : Fin n)
    (h1 : k.val + 3 < u.val) (h2 : u.val < n - 1) :
    (baseGraph n hn k).Adj u v ↔ v.val = u.val - 1 ∨ v.val = u.val + 1 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  omega

private lemma baseGraph_adj_last_iff {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (v : Fin n) :
    (baseGraph n hn k).Adj ⟨n - 1, by omega⟩ v ↔ v.val = 0 ∨ v.val = n - 2 := by
  have hk := k.isLt
  have hv := v.isLt
  simp only [baseGraph, baseAdjDir]
  constructor
  · rintro (h | h) <;> rcases h with h | h | h | h | h <;> omega
  · rintro (h | h)
    · right; right; right; right; right; exact ⟨h, trivial⟩
    · right; right; right; right; left; exact ⟨by omega, by omega, by omega⟩

private lemma baseGraph_degree_zero {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4))
    [DecidableRel (baseGraph n hn k).Adj] :
    (baseGraph n hn k).degree ⟨0, by omega⟩ = 4 := by
  have hk := k.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (baseGraph n hn k).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨k.val + 2, by omega⟩, ⟨k.val + 3, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, baseGraph_adj_zero_iff, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  rw [hset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;>
    omega

private lemma card_pair_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    ({x, y} : Finset α).card = 2 := by
  rw [Finset.card_pair h]

private lemma baseGraph_degree_ne_zero {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4))
    [DecidableRel (baseGraph n hn k).Adj] (u : Fin n) (hu : u.val ≠ 0) :
    (baseGraph n hn k).degree u = 2 := by
  have hk := k.isLt
  have hu_lt := u.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h1 : u.val = 1
  · have hu_eq : u = ⟨1, by omega⟩ := Fin.ext h1
    rw [hu_eq]
    have hset : (baseGraph n hn k).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
      ext v
      simp only [mem_neighborFinset, baseGraph_adj_one_iff, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
    rw [hset, Finset.card_pair]
    simp [Fin.ext_iff]
  · by_cases h2 : u.val < k.val + 2
    · have hset : (baseGraph n hn k).neighborFinset u =
          {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
        ext v
        simp only [mem_neighborFinset, baseGraph_adj_mid1_iff hn k u v (by omega) h2,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.card_pair]
      simp only [ne_eq, Fin.ext_iff]
      omega
    · by_cases h3 : u.val = k.val + 2
      · have hu_eq : u = ⟨k.val + 2, by omega⟩ := Fin.ext h3
        rw [hu_eq]
        have hset : (baseGraph n hn k).neighborFinset ⟨k.val + 2, by omega⟩ =
            {⟨0, by omega⟩, ⟨k.val + 1, by omega⟩} := by
          ext v
          simp only [mem_neighborFinset, baseGraph_adj_a_iff, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [hset, Finset.card_pair]
        simp only [ne_eq, Fin.ext_iff]
        omega
      · by_cases h4 : u.val = k.val + 3
        · have hu_eq : u = ⟨k.val + 3, by omega⟩ := Fin.ext h4
          rw [hu_eq]
          have hset : (baseGraph n hn k).neighborFinset ⟨k.val + 3, by omega⟩ =
              {⟨0, by omega⟩, ⟨k.val + 4, by omega⟩} := by
            ext v
            simp only [mem_neighborFinset, baseGraph_adj_a1_iff, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
          rw [hset, Finset.card_pair]
          simp only [ne_eq, Fin.ext_iff]
          omega
        · by_cases h5 : u.val < n - 1
          · have hset : (baseGraph n hn k).neighborFinset u =
                {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
              ext v
              simp only [mem_neighborFinset, baseGraph_adj_mid2_iff hn k u v (by omega) h5,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.card_pair]
            simp only [ne_eq, Fin.ext_iff]
            omega
          · have hu_eq : u = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hu_eq]
            have hset : (baseGraph n hn k).neighborFinset ⟨n - 1, by omega⟩ =
                {⟨0, by omega⟩, ⟨n - 2, by omega⟩} := by
              ext v
              simp only [mem_neighborFinset, baseGraph_adj_last_iff, Finset.mem_insert,
                Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.card_pair]
            simp only [ne_eq, Fin.ext_iff]
            omega

private lemma baseGraph_connected {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    (baseGraph n hn k).Connected := by
  have hk := k.isLt
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach0 : ∀ v : Fin n, (baseGraph n hn k).Reachable ⟨0, by omega⟩ v := by
    intro v
    have hv_lt := v.isLt
    by_cases hv : v.val ≤ k.val + 2
    · have hrec : ∀ m (hm : m ≤ k.val + 2),
          (baseGraph n hn k).Reachable ⟨0, by omega⟩ ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; exact Reachable.refl _
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hadj : (baseGraph n hn k).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
            simp only [baseGraph, baseAdjDir]; left; left; exact ⟨by omega, trivial⟩
          exact hprev.trans hadj.reachable
      simpa using hrec v.val hv
    · have hrec : ∀ d (hd : k.val + 3 + d < n),
          (baseGraph n hn k).Reachable ⟨0, by omega⟩ ⟨k.val + 3 + d, hd⟩ := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hadj : (baseGraph n hn k).Adj ⟨0, by omega⟩ ⟨k.val + 3, hd⟩ := by
            simp only [baseGraph, baseAdjDir]; left; right; right; left; exact ⟨trivial, trivial⟩
          exact hadj.reachable
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hadj : (baseGraph n hn k).Adj ⟨k.val + 3 + d, by omega⟩
              ⟨k.val + 3 + (d + 1), hd⟩ := by
            simp only [baseGraph, baseAdjDir]; left; right; right; right; left; exact ⟨by omega, by omega, by omega⟩
          exact hprev.trans hadj.reachable
      have hv_eq : v = ⟨k.val + 3 + (v.val - (k.val + 3)), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hv_eq]
      exact hrec (v.val - (k.val + 3)) (by omega)
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private lemma baseGraph_isGood {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    IsGood n (baseGraph n hn k) := by
  classical
  refine ⟨baseGraph_connected hn k, ?_, ?_⟩
  · intro v
    rw [neighborSet_ncard_eq_degree]
    by_cases hv : v.val = 0
    · have hv0 : v = ⟨0, by omega⟩ := Fin.ext hv
      rw [hv0, baseGraph_degree_zero]
      exact ⟨2, rfl⟩
    · rw [baseGraph_degree_ne_zero hn k v hv]
      exact ⟨1, rfl⟩
  · rw [edgeSet_ncard_eq_card]
    have hsum := (baseGraph n hn k).sum_degrees_eq_twice_card_edges
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0, baseGraph_degree_zero] at hsum
    have herase : ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        (baseGraph n hn k).degree x = ∑ _x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hne : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx).1
      exact baseGraph_degree_ne_zero hn k x (fun h => hne (Fin.ext h))
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega

/-! ### Graph transport along permutations -/

private def buildGraph {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    SimpleGraph (Fin n) :=
  (baseGraph n hn k).comap σ.symm

private lemma degree_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (v : Fin n) : G₂.degree v = G₁.degree (e.symm v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    simpa using (e.symm.map_rel_iff).mpr hx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, by simp⟩
    rw [mem_neighborFinset] at hy ⊢
    have : G₁.Adj (e.symm v) (e.symm (e y)) := by simpa using hy
    exact (e.symm.map_rel_iff).mp this

private lemma isGood_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂)
    (h : IsGood n G₁) : IsGood n G₂ := by
  classical
  rcases h with ⟨hconn, heven, hedges⟩
  have : Nonempty (Fin n) := hconn.nonempty
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (e.symm u) (e.symm v)
    exact ⟨by simpa using w.map e.toHom⟩
  · intro v
    rw [neighborSet_ncard_eq_degree, degree_eq_of_iso e v, ← neighborSet_ncard_eq_degree]
    exact heven (e.symm v)
  · rw [edgeSet_ncard_eq_card] at hedges ⊢
    have h1 := G₁.sum_degrees_eq_twice_card_edges
    have h2 := G₂.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin n, G₂.degree v = ∑ u : Fin n, G₁.degree u := by
      calc ∑ v : Fin n, G₂.degree v
          = ∑ v : Fin n, G₁.degree (e.symm.toEquiv v) :=
            Finset.sum_congr rfl (fun v _ => degree_eq_of_iso e v)
        _ = ∑ u : Fin n, G₁.degree u := Equiv.sum_comp e.symm.toEquiv (fun u => G₁.degree u)
    omega

private lemma buildGraph_isGood {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)) :
    IsGood n (buildGraph hn σ k) := by
  have e : baseGraph n hn k ≃g buildGraph hn σ k :=
    ⟨σ, by intro u v; simp [buildGraph]⟩
  exact isGood_of_iso e (baseGraph_isGood hn k)

/-! ### Path uniqueness and fiber size 8 -/

private structure OrientedCycle {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) where
  seq : ℕ → Fin n
  hm : 2 ≤ m
  zero_eq : seq 0 = ⟨0, by have := (seq 0).isLt; omega⟩
  adj_step : ∀ i, i < m → G.Adj (seq i) (seq (i + 1))
  adj_close : G.Adj (seq m) (seq 0)
  not_adj_zero : ∀ i, 1 < i → i < m → ¬ G.Adj (seq i) (seq 0)
  nbr_eq : ∀ i, 1 ≤ i → i < m → ∀ w, G.Adj (seq i) w → w = seq (i - 1) ∨ w = seq (i + 1)
  ne_prev_next : ∀ i, 1 ≤ i → i < m → seq (i - 1) ≠ seq (i + 1)

private lemma path_uniqueness {n m₁ m₂ : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (φ : Equiv.Perm (Fin n))
    (hφ : ∀ x y, G₂.Adj (φ x) (φ y) ↔ G₁.Adj x y)
    (C₁ : OrientedCycle G₁ m₁) (C₂ : OrientedCycle G₂ m₂)
    (h0 : φ (C₁.seq 0) = C₂.seq 0) (h1 : φ (C₁.seq 1) = C₂.seq 1) :
    m₁ = m₂ ∧ ∀ i ≤ m₁, φ (C₁.seq i) = C₂.seq i := by
  have hprefix : ∀ i, i ≤ min m₁ m₂ → φ (C₁.seq i) = C₂.seq i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | j + 2 =>
        have hj1 : j + 1 < m₁ := by omega
        have hj2 : j + 1 < m₂ := by omega
        have hprev := ih j (by omega) (by omega)
        have hcur := ih (j + 1) (by omega) (by omega)
        have hadj1 : G₁.Adj (C₁.seq (j + 1)) (C₁.seq (j + 2)) := C₁.adj_step (j + 1) hj1
        have hadj2 : G₂.Adj (C₂.seq (j + 1)) (φ (C₁.seq (j + 2))) := by
          rw [← hcur]; exact (hφ _ _).mpr hadj1
        rcases C₂.nbr_eq (j + 1) (by omega) hj2 _ hadj2 with heq | heq
        · exfalso
          have hinj : C₁.seq (j + 2) = C₁.seq j := by
            apply φ.injective
            simpa [hprev] using heq
          exact C₁.ne_prev_next (j + 1) (by omega) hj1 hinj.symm
        · exact heq
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hseq : φ (C₁.seq m₁) = C₂.seq m₁ := hprefix m₁ (by omega)
      have hadj : G₂.Adj (C₂.seq m₁) (C₂.seq 0) := by
        rw [← hseq, ← h0]; exact (hφ _ _).mpr C₁.adj_close
      exact C₂.not_adj_zero m₁ (by have := C₁.hm; omega) hlt hadj
    · have hseq : φ (C₁.seq m₂) = C₂.seq m₂ := hprefix m₂ (by omega)
      have hadj : G₁.Adj (C₁.seq m₂) (C₁.seq 0) := by
        rw [← hφ, hseq, h0]; exact C₂.adj_close
      exact C₁.not_adj_zero m₂ (by have := C₂.hm; omega) hgt hadj
  refine ⟨hm_eq, fun i hi => hprefix i (by omega)⟩

private def cyc1Fwd {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    OrientedCycle (baseGraph n hn k) (k.val + 2) where
  seq i := if hi : i ≤ k.val + 2 then ⟨i, by have := k.isLt; omega⟩ else ⟨0, by omega⟩
  hm := by omega
  zero_eq := by simp
  adj_step := by
    intro i hi
    have hk := k.isLt
    simp only [dif_pos (by omega : i ≤ k.val + 2), dif_pos (by omega : i + 1 ≤ k.val + 2),
      baseGraph, baseAdjDir]
    left; left; exact ⟨by omega, trivial⟩
  adj_close := by
    have hk := k.isLt
    simp only [dif_pos (le_refl _), dif_pos (Nat.zero_le _), baseGraph, baseAdjDir]
    right; right; left; exact ⟨trivial, trivial⟩
  not_adj_zero := by
    intro i hi1 hi2
    have hk := k.isLt
    simp only [dif_pos (by omega : i ≤ k.val + 2), dif_pos (Nat.zero_le _)]
    rw [SimpleGraph.adj_comm, baseGraph_adj_zero_iff]
    dsimp only
    omega
  nbr_eq := by
    intro i hi1 hi2 w hw
    have hk := k.isLt
    simp only [dif_pos (by omega : i ≤ k.val + 2), dif_pos (by omega : i - 1 ≤ k.val + 2),
      dif_pos (by omega : i + 1 ≤ k.val + 2)] at hw ⊢
    by_cases h1 : i = 1
    · subst h1
      rw [baseGraph_adj_one_iff] at hw
      rcases hw with hw | hw <;> [left; right] <;> exact Fin.ext (by dsimp only; omega)
    · rw [baseGraph_adj_mid1_iff hn k _ w (by dsimp only; omega) (by dsimp only; omega)] at hw
      rcases hw with hw | hw <;> [left; right] <;> exact Fin.ext (by dsimp only at *; omega)
  ne_prev_next := by
    intro i hi1 hi2
    have hk := k.isLt
    simp only [dif_pos (by omega : i - 1 ≤ k.val + 2), dif_pos (by omega : i + 1 ≤ k.val + 2),
      ne_eq, Fin.ext_iff]
    omega

private def cyc1Rev {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    OrientedCycle (baseGraph n hn k) (k.val + 2) where
  seq i := if i = 0 then ⟨0, by omega⟩ else
    if hi : i ≤ k.val + 2 then ⟨k.val + 3 - i, by have := k.isLt; omega⟩ else ⟨0, by omega⟩
  hm := by omega
  zero_eq := by simp
  adj_step := by
    intro i hi
    have hk := k.isLt
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : 1 ≤ k.val + 2), baseGraph, baseAdjDir]
      left; right; left; exact ⟨trivial, by omega⟩
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : i ≤ k.val + 2), dif_pos (by omega : i + 1 ≤ k.val + 2),
        baseGraph, baseAdjDir]
      right; left; exact ⟨by omega, by omega⟩
  adj_close := by
    have hk := k.isLt
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      dif_pos (le_refl _), baseGraph, baseAdjDir]
    right; left; exact ⟨by omega, by omega⟩
  not_adj_zero := by
    intro i hi1 hi2
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceIte, dif_pos (by omega : i ≤ k.val + 2)]
    rw [SimpleGraph.adj_comm, baseGraph_adj_zero_iff]
    dsimp only
    omega
  nbr_eq := by
    intro i hi1 hi2 w hw
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceIte, dif_pos (by omega : i ≤ k.val + 2)] at hw
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ k.val + 2)]
      have hw' : (baseGraph n hn k).Adj ⟨k.val + 2, by omega⟩ w := by
        convert hw using 1
        exact Fin.ext (by dsimp only; omega)
      rw [baseGraph_adj_a_iff] at hw'
      rcases hw' with hw' | hw' <;> [left; right] <;> exact Fin.ext (by dsimp only; omega)
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceIte, dif_pos (by omega : i - 1 ≤ k.val + 2),
        dif_pos (by omega : i + 1 ≤ k.val + 2)]
      rw [baseGraph_adj_mid1_iff hn k _ w (by dsimp only; omega) (by dsimp only; omega)] at hw
      rcases hw with hw | hw <;> [right; left] <;> exact Fin.ext (by dsimp only at *; omega)
  ne_prev_next := by
    intro i hi1 hi2
    have hk := k.isLt
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ k.val + 2), ne_eq, Fin.ext_iff]
      omega
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceIte, dif_pos (by omega : i - 1 ≤ k.val + 2),
        dif_pos (by omega : i + 1 ≤ k.val + 2), ne_eq, Fin.ext_iff]
      omega

private def cyc2Fwd {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    OrientedCycle (baseGraph n hn k) (n - 3 - k.val) where
  seq i := if i = 0 then ⟨0, by omega⟩ else
    if hi : i ≤ n - 3 - k.val then ⟨k.val + 2 + i, by have := k.isLt; omega⟩ else ⟨0, by omega⟩
  hm := by have := k.isLt; omega
  zero_eq := by simp
  adj_step := by
    intro i hi
    have hk := k.isLt
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : 1 ≤ n - 3 - k.val), baseGraph, baseAdjDir]
      left; right; right; left; exact ⟨trivial, trivial⟩
    · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : i ≤ n - 3 - k.val), dif_pos (by omega : i + 1 ≤ n - 3 - k.val),
        baseGraph, baseAdjDir]
      left; right; right; right; left; exact ⟨by omega, by omega, by omega⟩
  adj_close := by
    have hk := k.isLt
    have h0 : n - 3 - k.val ≠ 0 := by omega
    simp only [h0, ↓reduceIte, dif_pos (le_refl _), baseGraph, baseAdjDir]
    right; right; right; right; right; exact ⟨trivial, by omega⟩
  not_adj_zero := by
    intro i hi1 hi2
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceIte, dif_pos (by omega : i ≤ n - 3 - k.val)]
    rw [SimpleGraph.adj_comm, baseGraph_adj_zero_iff]
    dsimp only
    omega
  nbr_eq := by
    intro i hi1 hi2 w hw
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceIte, dif_pos (by omega : i ≤ n - 3 - k.val)] at hw
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ n - 3 - k.val)]
      have hw' : (baseGraph n hn k).Adj ⟨k.val + 3, by omega⟩ w := by
        convert hw using 1
      rw [baseGraph_adj_a1_iff] at hw'
      rcases hw' with hw' | hw' <;> [left; right] <;> exact Fin.ext (by dsimp only; omega)
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceIte, dif_pos (by omega : i - 1 ≤ n - 3 - k.val),
        dif_pos (by omega : i + 1 ≤ n - 3 - k.val)]
      rw [baseGraph_adj_mid2_iff hn k _ w (by dsimp only; omega) (by dsimp only; omega)] at hw
      rcases hw with hw | hw <;> [left; right] <;> exact Fin.ext (by dsimp only at *; omega)
  ne_prev_next := by
    intro i hi1 hi2
    have hk := k.isLt
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ n - 3 - k.val), ne_eq, Fin.ext_iff]
      omega
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceIte, dif_pos (by omega : i - 1 ≤ n - 3 - k.val),
        dif_pos (by omega : i + 1 ≤ n - 3 - k.val), ne_eq, Fin.ext_iff]
      omega

private def cyc2Rev {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    OrientedCycle (baseGraph n hn k) (n - 3 - k.val) where
  seq i := if h0 : i = 0 then ⟨0, by omega⟩ else
    if hi : i ≤ n - 3 - k.val then ⟨n - i, by have := k.isLt; omega⟩ else ⟨0, by omega⟩
  hm := by have := k.isLt; omega
  zero_eq := by simp
  adj_step := by
    intro i hi
    have hk := k.isLt
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : 1 ≤ n - 3 - k.val), baseGraph, baseAdjDir]
      left; right; right; right; right; exact ⟨trivial, trivial⟩
    · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        dif_pos (by omega : i ≤ n - 3 - k.val), dif_pos (by omega : i + 1 ≤ n - 3 - k.val),
        baseGraph, baseAdjDir]
      right; right; right; right; left; exact ⟨by omega, by omega, by omega⟩
  adj_close := by
    have hk := k.isLt
    have h0 : n - 3 - k.val ≠ 0 := by omega
    simp only [h0, ↓reduceDIte, dif_pos (le_refl _), baseGraph, baseAdjDir]
    right; right; right; left; exact ⟨trivial, by omega⟩
  not_adj_zero := by
    intro i hi1 hi2
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceDIte, dif_pos (by omega : i ≤ n - 3 - k.val)]
    rw [SimpleGraph.adj_comm, baseGraph_adj_zero_iff]
    dsimp only
    omega
  nbr_eq := by
    intro i hi1 hi2 w hw
    have hk := k.isLt
    have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceDIte, dif_pos (by omega : i ≤ n - 3 - k.val)] at hw
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceDIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ n - 3 - k.val)]
      have hw' : (baseGraph n hn k).Adj ⟨n - 1, by omega⟩ w := by
        convert hw using 1
      rw [baseGraph_adj_last_iff] at hw'
      rcases hw' with hw' | hw' <;> [left; right] <;> exact Fin.ext (by dsimp only; omega)
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceDIte, dif_pos (by omega : i - 1 ≤ n - 3 - k.val),
        dif_pos (by omega : i + 1 ≤ n - 3 - k.val)]
      rw [baseGraph_adj_mid2_iff hn k _ w (by dsimp only; omega) (by dsimp only; omega)] at hw
      rcases hw with hw | hw <;> [right; left] <;> exact Fin.ext (by dsimp only at *; omega)
  ne_prev_next := by
    intro i hi1 hi2
    have hk := k.isLt
    by_cases h1 : i = 1
    · subst h1
      simp only [Nat.sub_self, ↓reduceDIte, Nat.reduceEqDiff,
        dif_pos (by omega : 2 ≤ n - 3 - k.val), ne_eq, Fin.ext_iff]
      omega
    · have hm1 : i - 1 ≠ 0 := by omega
      have hp1 : i + 1 ≠ 0 := by omega
      simp only [hm1, hp1, ↓reduceDIte, dif_pos (by omega : i - 1 ≤ n - 3 - k.val),
        dif_pos (by omega : i + 1 ≤ n - 3 - k.val), ne_eq, Fin.ext_iff]
      omega

/-! ### The 8 symmetries of baseGraph -/

private def flip1 {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) : Equiv.Perm (Fin n) where
  toFun x := if h : 1 ≤ x.val ∧ x.val ≤ k.val + 2 then ⟨k.val + 3 - x.val, by have := k.isLt; omega⟩ else x
  invFun x := if h : 1 ≤ x.val ∧ x.val ≤ k.val + 2 then ⟨k.val + 3 - x.val, by have := k.isLt; omega⟩ else x
  left_inv x := by
    have hk := k.isLt
    by_cases h : 1 ≤ x.val ∧ x.val ≤ k.val + 2
    · simp only [dif_pos h]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · simp only [dif_neg h]
  right_inv x := by
    have hk := k.isLt
    by_cases h : 1 ≤ x.val ∧ x.val ≤ k.val + 2
    · simp only [dif_pos h]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · simp only [dif_neg h]

private def flip2 {n : ℕ} (_hn : 5 ≤ n) (k : Fin (n - 4)) : Equiv.Perm (Fin n) where
  toFun x := if h : k.val + 3 ≤ x.val then ⟨k.val + 2 + n - x.val, by have := k.isLt; have := x.isLt; omega⟩ else x
  invFun x := if h : k.val + 3 ≤ x.val then ⟨k.val + 2 + n - x.val, by have := k.isLt; have := x.isLt; omega⟩ else x
  left_inv x := by
    have hk := k.isLt
    have hx := x.isLt
    by_cases h : k.val + 3 ≤ x.val
    · simp only [dif_pos h]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · simp only [dif_neg h]
  right_inv x := by
    have hk := k.isLt
    have hx := x.isLt
    by_cases h : k.val + 3 ≤ x.val
    · simp only [dif_pos h]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · simp only [dif_neg h]

private def swapK {n : ℕ} (k : Fin (n - 4)) : Fin (n - 4) :=
  ⟨n - 5 - k.val, by have := k.isLt; omega⟩

private def swapCyclesFun {n : ℕ} (_hn : 5 ≤ n) (k : Fin (n - 4)) (x : Fin n) : Fin n :=
  if x.val = 0 then x
  else if h : x.val ≤ k.val + 2 then ⟨x.val + (n - 3 - k.val), by have := k.isLt; omega⟩
  else ⟨x.val - (k.val + 2), by have := k.isLt; have := x.isLt; omega⟩

private def swapCycles {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) : Equiv.Perm (Fin n) where
  toFun := swapCyclesFun hn k
  invFun := swapCyclesFun hn (swapK k)
  left_inv x := by
    have hk := k.isLt
    have hx := x.isLt
    unfold swapCyclesFun swapK
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val ≤ k.val + 2
      · simp only [h0, ↓reduceIte, dif_pos h1]
        rw [if_neg (by omega), dif_neg (by omega)]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h0, ↓reduceIte, dif_neg h1]
        rw [if_neg (by omega), dif_pos (by omega)]
        exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    have hk := k.isLt
    have hx := x.isLt
    unfold swapCyclesFun swapK
    by_cases h0 : x.val = 0
    · simp [h0]
    · by_cases h1 : x.val ≤ n - 5 - k.val + 2
      · simp only [h0, ↓reduceIte, dif_pos h1]
        rw [if_neg (by omega), dif_neg (by omega)]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h0, ↓reduceIte, dif_neg h1]
        rw [if_neg (by omega), dif_pos (by omega)]
        exact Fin.ext (by dsimp only; omega)

private lemma flip1_adj_mp {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n)
    (h : (baseGraph n hn k).Adj x y) :
    (baseGraph n hn k).Adj (flip1 hn k x) (flip1 hn k y) := by
  have hdir : ∀ u v : Fin n, baseAdjDir n (k.val + 2) u.val v.val →
      (baseGraph n hn k).Adj (flip1 hn k u) (flip1 hn k v) := by
    intro u v huv
    have hk := k.isLt
    have hu := u.isLt
    have hv := v.isLt
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · by_cases hu0 : u.val = 0
      · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
          dif_neg (by omega : ¬ (1 ≤ u.val ∧ u.val ≤ k.val + 2)),
          dif_pos (by omega : 1 ≤ v.val ∧ v.val ≤ k.val + 2)]
        left; right; left; omega
      · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
          dif_pos (by omega : 1 ≤ u.val ∧ u.val ≤ k.val + 2),
          dif_pos (by omega : 1 ≤ v.val ∧ v.val ≤ k.val + 2)]
        right; left; omega
    · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (1 ≤ u.val ∧ u.val ≤ k.val + 2)),
        dif_pos (by omega : 1 ≤ v.val ∧ v.val ≤ k.val + 2)]
      left; left; omega
    · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (1 ≤ u.val ∧ u.val ≤ k.val + 2)),
        dif_neg (by omega : ¬ (1 ≤ v.val ∧ v.val ≤ k.val + 2))]
      left; right; right; left; omega
    · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (1 ≤ u.val ∧ u.val ≤ k.val + 2)),
        dif_neg (by omega : ¬ (1 ≤ v.val ∧ v.val ≤ k.val + 2))]
      left; right; right; right; left; omega
    · simp only [baseGraph, baseAdjDir, flip1, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (1 ≤ u.val ∧ u.val ≤ k.val + 2)),
        dif_neg (by omega : ¬ (1 ≤ v.val ∧ v.val ≤ k.val + 2))]
      left; right; right; right; right; omega
  rcases h with h | h
  · exact hdir x y h
  · exact (hdir y x h).symm

private lemma flip1_adj {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n) :
    (baseGraph n hn k).Adj (flip1 hn k x) (flip1 hn k y) ↔ (baseGraph n hn k).Adj x y := by
  refine ⟨fun h => ?_, flip1_adj_mp hn k x y⟩
  have h2 := flip1_adj_mp hn k (flip1 hn k x) (flip1 hn k y) h
  have hinv : ∀ z, flip1 hn k (flip1 hn k z) = z := (flip1 hn k).left_inv
  rwa [hinv, hinv] at h2

private lemma flip2_adj_mp {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n)
    (h : (baseGraph n hn k).Adj x y) :
    (baseGraph n hn k).Adj (flip2 hn k x) (flip2 hn k y) := by
  have hdir : ∀ u v : Fin n, baseAdjDir n (k.val + 2) u.val v.val →
      (baseGraph n hn k).Adj (flip2 hn k u) (flip2 hn k v) := by
    intro u v huv
    have hk := k.isLt
    have hu := u.isLt
    have hv := v.isLt
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · simp only [baseGraph, baseAdjDir, flip2, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (k.val + 3 ≤ u.val)),
        dif_neg (by omega : ¬ (k.val + 3 ≤ v.val))]
      left; left; omega
    · simp only [baseGraph, baseAdjDir, flip2, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (k.val + 3 ≤ u.val)),
        dif_neg (by omega : ¬ (k.val + 3 ≤ v.val))]
      left; right; left; omega
    · simp only [baseGraph, baseAdjDir, flip2, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (k.val + 3 ≤ u.val)),
        dif_pos (by omega : k.val + 3 ≤ v.val)]
      left; right; right; right; right; omega
    · simp only [baseGraph, baseAdjDir, flip2, Equiv.coe_fn_mk,
        dif_pos (by omega : k.val + 3 ≤ u.val),
        dif_pos (by omega : k.val + 3 ≤ v.val)]
      right; right; right; right; left; omega
    · simp only [baseGraph, baseAdjDir, flip2, Equiv.coe_fn_mk,
        dif_neg (by omega : ¬ (k.val + 3 ≤ u.val)),
        dif_pos (by omega : k.val + 3 ≤ v.val)]
      left; right; right; left; omega
  rcases h with h | h
  · exact hdir x y h
  · exact (hdir y x h).symm

private lemma flip2_adj {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n) :
    (baseGraph n hn k).Adj (flip2 hn k x) (flip2 hn k y) ↔ (baseGraph n hn k).Adj x y := by
  refine ⟨fun h => ?_, flip2_adj_mp hn k x y⟩
  have h2 := flip2_adj_mp hn k (flip2 hn k x) (flip2 hn k y) h
  have hinv : ∀ z, flip2 hn k (flip2 hn k z) = z := (flip2 hn k).left_inv
  rwa [hinv, hinv] at h2

private lemma swapCycles_adj_mp {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n)
    (h : (baseGraph n hn k).Adj x y) :
    (baseGraph n hn (swapK k)).Adj (swapCycles hn k x) (swapCycles hn k y) := by
  have hdir : ∀ u v : Fin n, baseAdjDir n (k.val + 2) u.val v.val →
      (baseGraph n hn (swapK k)).Adj (swapCycles hn k u) (swapCycles hn k v) := by
    intro u v huv
    have hk := k.isLt
    have hu := u.isLt
    have hv := v.isLt
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · by_cases hu0 : u.val = 0
      · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
          if_pos hu0, if_neg (by omega : v.val ≠ 0), dif_pos (by omega : v.val ≤ k.val + 2)]
        left; right; right; left; omega
      · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
          if_neg hu0, if_neg (by omega : v.val ≠ 0), dif_pos (by omega : u.val ≤ k.val + 2),
          dif_pos (by omega : v.val ≤ k.val + 2)]
        left; right; right; right; left; omega
    · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
        if_pos h1, if_neg (by omega : v.val ≠ 0), dif_pos (by omega : v.val ≤ k.val + 2)]
      left; right; right; right; right; omega
    · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
        if_pos h1, if_neg (by omega : v.val ≠ 0), dif_neg (by omega : ¬ (v.val ≤ k.val + 2))]
      left; left; omega
    · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
        if_neg (by omega : u.val ≠ 0), if_neg (by omega : v.val ≠ 0),
        dif_neg (by omega : ¬ (u.val ≤ k.val + 2)), dif_neg (by omega : ¬ (v.val ≤ k.val + 2))]
      left; left; omega
    · simp only [baseGraph, baseAdjDir, swapCycles, swapCyclesFun, swapK, Equiv.coe_fn_mk,
        if_pos h1, if_neg (by omega : v.val ≠ 0), dif_neg (by omega : ¬ (v.val ≤ k.val + 2))]
      left; right; left; omega
  rcases h with h | h
  · exact hdir x y h
  · exact (hdir y x h).symm

private lemma swapCycles_adj {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (x y : Fin n) :
    (baseGraph n hn (swapK k)).Adj (swapCycles hn k x) (swapCycles hn k y) ↔
      (baseGraph n hn k).Adj x y := by
  refine ⟨fun h => ?_, swapCycles_adj_mp hn k x y⟩
  have h2 := swapCycles_adj_mp hn (swapK k) (swapCycles hn k x) (swapCycles hn k y) h
  have hkk : swapK (swapK k) = k := Fin.ext (by have := k.isLt; simp only [swapK]; omega)
  have hinv : ∀ z, swapCycles hn (swapK k) (swapCycles hn k z) = z := (swapCycles hn k).left_inv
  rwa [hkk, hinv, hinv] at h2

private def symMap {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (b : Bool × Bool × Bool) :
    Equiv.Perm (Fin n) × Fin (n - 4) :=
  let φ1 := if b.2.1 then flip1 hn k else Equiv.refl _
  let φ2 := if b.2.2 then flip2 hn k else Equiv.refl _
  let φ3 := if b.1 then swapCycles hn k else Equiv.refl _
  ((φ1.trans φ2).trans φ3, if b.1 then swapK k else k)

private lemma symMap_adj {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (b : Bool × Bool × Bool)
    (x y : Fin n) :
    (baseGraph n hn (symMap hn k b).2).Adj ((symMap hn k b).1 x) ((symMap hn k b).1 y) ↔
      (baseGraph n hn k).Adj x y := by
  rcases b with ⟨s, r1, r2⟩
  dsimp only [symMap]
  have h3 : ∀ u v, (baseGraph n hn (if s then swapK k else k)).Adj
      ((if s then swapCycles hn k else Equiv.refl _) u)
      ((if s then swapCycles hn k else Equiv.refl _) v) ↔ (baseGraph n hn k).Adj u v := by
    cases s <;> intro u v
    · rfl
    · exact swapCycles_adj hn k u v
  have h2 : ∀ u v, (baseGraph n hn k).Adj
      ((if r2 then flip2 hn k else Equiv.refl _) u)
      ((if r2 then flip2 hn k else Equiv.refl _) v) ↔ (baseGraph n hn k).Adj u v := by
    cases r2 <;> intro u v
    · rfl
    · exact flip2_adj hn k u v
  have h1 : ∀ u v, (baseGraph n hn k).Adj
      ((if r1 then flip1 hn k else Equiv.refl _) u)
      ((if r1 then flip1 hn k else Equiv.refl _) v) ↔ (baseGraph n hn k).Adj u v := by
    cases r1 <;> intro u v
    · rfl
    · exact flip1_adj hn k u v
  simp only [Equiv.trans_apply]
  rw [h3, h2, h1]

private lemma symMap_val_one {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (s r1 r2 : Bool) :
    ((symMap hn k (s, r1, r2)).1 ⟨1, by omega⟩).val =
      match s, r1 with
      | false, false => 1
      | false, true => k.val + 2
      | true, false => n - 2 - k.val
      | true, true => n - 1 := by
  have hk := k.isLt
  cases s <;> cases r1 <;> cases r2 <;>
    simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, flip2, swapCycles,
      swapCyclesFun, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte] <;>
    (repeat (split_ifs <;> try dsimp only)) <;> (try dsimp only at *) <;> omega

private lemma symMap_val_a1 {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) (s r1 r2 : Bool) :
    ((symMap hn k (s, r1, r2)).1 ⟨k.val + 3, by have := k.isLt; omega⟩).val =
      match s, r2 with
      | false, false => k.val + 3
      | false, true => n - 1
      | true, false => 1
      | true, true => n - 3 - k.val := by
  have hk := k.isLt
  cases s <;> cases r1 <;> cases r2 <;>
    simp [symMap, flip1, flip2, swapCycles, swapCyclesFun] <;>
    (try split_ifs) <;> (try simp only) <;> omega

private lemma symMap_injective {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4)) :
    Function.Injective (symMap hn k) := by
  have hk := k.isLt
  rintro ⟨s₁, r1₁, r2₁⟩ ⟨s₂, r1₂, r2₂⟩ h
  have h1 : ((symMap hn k (s₁, r1₁, r2₁)).1 ⟨1, by omega⟩).val =
      ((symMap hn k (s₂, r1₂, r2₂)).1 ⟨1, by omega⟩).val := by rw [h]
  have ha1 : ((symMap hn k (s₁, r1₁, r2₁)).1 ⟨k.val + 3, by omega⟩).val =
      ((symMap hn k (s₂, r1₂, r2₂)).1 ⟨k.val + 3, by omega⟩).val := by rw [h]
  have hl : (symMap hn k (s₁, r1₁, r2₁)).2.val = (symMap hn k (s₂, r1₂, r2₂)).2.val := by rw [h]
  clear h
  rw [symMap_val_one, symMap_val_one] at h1
  rw [symMap_val_a1, symMap_val_a1] at ha1
  dsimp only [symMap] at hl
  cases s₁ <;> cases s₂ <;> cases r1₁ <;> cases r1₂ <;> cases r2₁ <;> cases r2₂ <;>
    (try rfl) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, swapK] at h1 ha1 hl <;>
    omega

private lemma symMap_surjective {n : ℕ} (hn : 5 ≤ n) (k : Fin (n - 4))
    (φ : Equiv.Perm (Fin n)) (l : Fin (n - 4))
    (hφ : ∀ x y, (baseGraph n hn l).Adj (φ x) (φ y) ↔ (baseGraph n hn k).Adj x y) :
    ∃ b : Bool × Bool × Bool, symMap hn k b = (φ, l) := by
  classical
  have hk := k.isLt
  have hl := l.isLt
  let e : baseGraph n hn k ≃g baseGraph n hn l :=
    ⟨φ, by intro x y; exact hφ x y⟩
  have hφ0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    have hdeg1 := degree_eq_of_iso e (φ ⟨0, by omega⟩)
    have hsym : e.symm (φ ⟨0, by omega⟩) = ⟨0, by omega⟩ := e.symm_apply_apply ⟨0, by omega⟩
    rw [hsym, baseGraph_degree_zero, baseGraph_degree_ne_zero hn l (φ ⟨0, by omega⟩)
      (fun h => hne (Fin.ext h))] at hdeg1
    omega
  have hadj01 : (baseGraph n hn l).Adj ⟨0, by omega⟩ (φ ⟨1, by omega⟩) := by
    rw [← hφ0, hφ]
    simp only [baseGraph, baseAdjDir]; left; left; exact ⟨by omega, trivial⟩
  have hφ1_mem := (baseGraph_adj_zero_iff hn l (φ ⟨1, by omega⟩)).mp hadj01
  have hadj0a1 : (baseGraph n hn l).Adj ⟨0, by omega⟩ (φ ⟨k.val + 3, by omega⟩) := by
    rw [← hφ0, hφ]
    simp only [baseGraph, baseAdjDir]; left; right; right; left; exact ⟨trivial, trivial⟩
  have hφa1_mem := (baseGraph_adj_zero_iff hn l (φ ⟨k.val + 3, by omega⟩)).mp hadj0a1
  have hne_a1_1 : φ ⟨k.val + 3, by omega⟩ ≠ φ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val (φ.injective h); dsimp only at this; omega
  have hne_a1_a : φ ⟨k.val + 3, by omega⟩ ≠ φ ⟨k.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val (φ.injective h); dsimp only at this; omega
  have hfinish : ∀ (s r1 r2 : Bool),
      (if s then swapK k else k) = l →
      (∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ k.val + 2),
        (φ ⟨i, by omega⟩).val = ((symMap hn k (s, r1, r2)).1 ⟨i, by omega⟩).val) →
      (∀ i (hi1 : k.val + 3 ≤ i) (hi2 : i < n),
        (φ ⟨i, by omega⟩).val = ((symMap hn k (s, r1, r2)).1 ⟨i, by omega⟩).val) →
      symMap hn k (s, r1, r2) = (φ, l) := by
    intro s r1 r2 hleq hpart1 hpart2
    refine Prod.ext ?_ hleq
    ext x
    by_cases hx0 : x.val = 0
    · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [hx, hφ0]
      cases s <;> cases r1 <;> cases r2 <;>
        simp [symMap, flip1, flip2, swapCycles, swapCyclesFun]
    · by_cases hx1 : x.val ≤ k.val + 2
      · exact (hpart1 x.val (by omega) hx1).symm
      · exact (hpart2 x.val (by omega) x.isLt).symm
  -- Helper to extract symMap value on cycle 1 and cycle 2
  rcases hφ1_mem with h1 | h1 | h1 | h1
  · -- Case φ 1 = 1: s = false, r1 = false
    obtain ⟨hm, hseq1⟩ := path_uniqueness φ hφ (cyc1Fwd hn k) (cyc1Fwd hn l)
      (by simpa [cyc1Fwd] using hφ0)
      (by
        simp only [cyc1Fwd, dif_pos (by omega : 1 ≤ k.val + 2), dif_pos (by omega : 1 ≤ l.val + 2)]
        exact Fin.ext h1)
    have hlk : l = k := Fin.ext (by omega)
    subst l
    have hφa : (φ ⟨k.val + 2, by omega⟩).val = k.val + 2 := by
      have := congrArg Fin.val (hseq1 (k.val + 2) (le_refl _))
      simpa [cyc1Fwd] using this
    rcases hφa1_mem with ha1 | ha1 | ha1 | ha1
    · exfalso; exact hne_a1_1 (Fin.ext (by omega))
    · exfalso; exact hne_a1_a (Fin.ext (by omega))
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc2Fwd hn k)
        (by simpa [cyc2Fwd] using hφ0)
        (by
          simp only [cyc2Fwd, one_ne_zero, ↓reduceIte, dif_pos (by omega : 1 ≤ n - 3 - k.val)]
          exact Fin.ext ha1)
      refine ⟨(false, false, false), hfinish false false false rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, dif_pos hi2] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte]
        exact this
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte]
        omega
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc2Rev hn k)
        (by simpa [cyc2Fwd, cyc2Rev] using hφ0)
        (by
          simp only [cyc2Fwd, cyc2Rev, one_ne_zero, ↓reduceIte, ↓reduceDIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val)]
          exact Fin.ext ha1)
      refine ⟨(false, false, true), hfinish false false true rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, dif_pos hi2] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip2, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_neg (by omega : ¬ (k.val + 3 ≤ i))]
        exact this
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc2Rev, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip2, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_pos hi1]
        omega
  · -- Case φ 1 = a': s = false, r1 = true
    obtain ⟨hm, hseq1⟩ := path_uniqueness φ hφ (cyc1Fwd hn k) (cyc1Rev hn l)
      (by simpa [cyc1Fwd, cyc1Rev] using hφ0)
      (by
        simp only [cyc1Fwd, cyc1Rev, one_ne_zero, ↓reduceIte,
          dif_pos (by omega : 1 ≤ k.val + 2), dif_pos (by omega : 1 ≤ l.val + 2)]
        exact Fin.ext (by dsimp only; omega))
    have hlk : l = k := Fin.ext (by omega)
    subst l
    have hφa : (φ ⟨k.val + 2, by omega⟩).val = 1 := by
      have := congrArg Fin.val (hseq1 (k.val + 2) (le_refl _))
      simp only [cyc1Fwd, cyc1Rev, show k.val + 2 ≠ 0 by omega, ↓reduceIte,
        dif_pos (le_refl _)] at this
      omega
    rcases hφa1_mem with ha1 | ha1 | ha1 | ha1
    · exfalso; exact hne_a1_a (Fin.ext (by omega))
    · exfalso; exact hne_a1_1 (Fin.ext (by omega))
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc2Fwd hn k)
        (by simpa [cyc2Fwd] using hφ0)
        (by
          simp only [cyc2Fwd, one_ne_zero, ↓reduceIte, dif_pos (by omega : 1 ≤ n - 3 - k.val)]
          exact Fin.ext ha1)
      refine ⟨(false, true, false), hfinish false true false rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc1Rev, show i ≠ 0 by omega, ↓reduceIte, dif_pos hi2] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_pos (And.intro hi1 hi2)]
        exact this
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_neg (by omega : ¬ (1 ≤ i ∧ i ≤ k.val + 2))]
        omega
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc2Rev hn k)
        (by simpa [cyc2Fwd, cyc2Rev] using hφ0)
        (by
          simp only [cyc2Fwd, cyc2Rev, one_ne_zero, ↓reduceIte, ↓reduceDIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val)]
          exact Fin.ext ha1)
      refine ⟨(false, true, true), hfinish false true true rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc1Rev, show i ≠ 0 by omega, ↓reduceIte, dif_pos hi2] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, flip2, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_pos (And.intro hi1 hi2),
          dif_neg (by omega : ¬ (k.val + 3 ≤ k.val + 3 - i))]
        exact this
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc2Rev, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, flip2, Equiv.coe_fn_mk,
          Bool.false_eq_true, ↓reduceIte, dif_neg (by omega : ¬ (1 ≤ i ∧ i ≤ k.val + 2)),
          dif_pos hi1]
        omega
  · -- Case φ 1 = a' + 1: s = true, r1 = false
    obtain ⟨hm, hseq1⟩ := path_uniqueness φ hφ (cyc1Fwd hn k) (cyc2Fwd hn l)
      (by simpa [cyc1Fwd, cyc2Fwd] using hφ0)
      (by
        simp only [cyc1Fwd, cyc2Fwd, one_ne_zero, ↓reduceIte,
          dif_pos (by omega : 1 ≤ k.val + 2), dif_pos (by omega : 1 ≤ n - 3 - l.val)]
        exact Fin.ext (by dsimp only; omega))
    have hlk : l = swapK k := Fin.ext (by simp only [swapK]; omega)
    subst l
    have hsk : (swapK k).val = n - 5 - k.val := rfl
    have hφa : (φ ⟨k.val + 2, by omega⟩).val = n - 1 := by
      have := congrArg Fin.val (hseq1 (k.val + 2) (le_refl _))
      simp only [cyc1Fwd, cyc2Fwd, show k.val + 2 ≠ 0 by omega, ↓reduceIte,
        dif_pos (le_refl _), dif_pos (by omega : k.val + 2 ≤ n - 3 - (swapK k).val)] at this
      omega
    rcases hφa1_mem with ha1 | ha1 | ha1 | ha1
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc1Fwd hn (swapK k))
        (by simpa [cyc2Fwd, cyc1Fwd] using hφ0)
        (by
          simp only [cyc2Fwd, cyc1Fwd, one_ne_zero, ↓reduceIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val),
            dif_pos (by omega : 1 ≤ (swapK k).val + 2)]
          exact Fin.ext ha1)
      refine ⟨(true, false, false), hfinish true false false rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc2Fwd, show i ≠ 0 by omega, ↓reduceIte, dif_pos hi2,
          dif_pos (by omega : i ≤ n - 3 - (swapK k).val)] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, show i ≠ 0 by omega, dif_pos hi2]
        omega
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc1Fwd, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val),
          dif_pos (by omega : i - (k.val + 2) ≤ (swapK k).val + 2)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, show i ≠ 0 by omega,
          dif_neg (by omega : ¬ (i ≤ k.val + 2))]
        exact this
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc1Rev hn (swapK k))
        (by simpa [cyc2Fwd, cyc1Rev] using hφ0)
        (by
          simp only [cyc2Fwd, cyc1Rev, one_ne_zero, ↓reduceIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val),
            dif_pos (by omega : 1 ≤ (swapK k).val + 2)]
          exact Fin.ext (by
            change (φ ⟨k.val + 3, by omega⟩).val = (swapK k).val + 3 - 1
            omega))
      refine ⟨(true, false, true), hfinish true false true rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc2Fwd, show i ≠ 0 by omega, ↓reduceIte, dif_pos hi2,
          dif_pos (by omega : i ≤ n - 3 - (swapK k).val)] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip2, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
          dif_neg (by omega : ¬ (k.val + 3 ≤ i)), show i ≠ 0 by omega, dif_pos hi2]
        omega
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc1Rev, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val),
          dif_pos (by omega : i - (k.val + 2) ≤ (swapK k).val + 2)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip2, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, dif_pos hi1,
          show k.val + 2 + n - i ≠ 0 by omega,
          dif_neg (by omega : ¬ (k.val + 2 + n - i ≤ k.val + 2))]
        omega
    · exfalso; exact hne_a1_1 (Fin.ext (by omega))
    · exfalso; exact hne_a1_a (Fin.ext (by omega))
  · -- Case φ 1 = n - 1: s = true, r1 = true
    obtain ⟨hm, hseq1⟩ := path_uniqueness φ hφ (cyc1Fwd hn k) (cyc2Rev hn l)
      (by simpa [cyc1Fwd, cyc2Rev] using hφ0)
      (by
        simp only [cyc1Fwd, cyc2Rev, one_ne_zero, ↓reduceDIte,
          dif_pos (by omega : 1 ≤ k.val + 2), dif_pos (by omega : 1 ≤ n - 3 - l.val)]
        exact Fin.ext (by dsimp only; omega))
    have hlk : l = swapK k := Fin.ext (by simp only [swapK]; omega)
    subst l
    have hsk : (swapK k).val = n - 5 - k.val := rfl
    have hφa : (φ ⟨k.val + 2, by omega⟩).val = (swapK k).val + 3 := by
      have := congrArg Fin.val (hseq1 (k.val + 2) (le_refl _))
      simp only [cyc1Fwd, cyc2Rev, show k.val + 2 ≠ 0 by omega, ↓reduceDIte,
        dif_pos (le_refl _), dif_pos (by omega : k.val + 2 ≤ n - 3 - (swapK k).val)] at this
      omega
    rcases hφa1_mem with ha1 | ha1 | ha1 | ha1
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc1Fwd hn (swapK k))
        (by simpa [cyc2Fwd, cyc1Fwd] using hφ0)
        (by
          simp only [cyc2Fwd, cyc1Fwd, one_ne_zero, ↓reduceIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val),
            dif_pos (by omega : 1 ≤ (swapK k).val + 2)]
          exact Fin.ext ha1)
      refine ⟨(true, true, false), hfinish true true false rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc2Rev, show i ≠ 0 by omega, ↓reduceDIte, dif_pos hi2,
          dif_pos (by omega : i ≤ n - 3 - (swapK k).val)] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, dif_pos (And.intro hi1 hi2),
          show k.val + 3 - i ≠ 0 by omega, dif_pos (by omega : k.val + 3 - i ≤ k.val + 2)]
        omega
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc1Fwd, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val),
          dif_pos (by omega : i - (k.val + 2) ≤ (swapK k).val + 2)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, Equiv.refl_apply, flip1, swapCycles, swapCyclesFun,
          Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
          dif_neg (by omega : ¬ (1 ≤ i ∧ i ≤ k.val + 2)), show i ≠ 0 by omega,
          dif_neg (by omega : ¬ (i ≤ k.val + 2))]
        exact this
    · obtain ⟨_, hseq2⟩ := path_uniqueness φ hφ (cyc2Fwd hn k) (cyc1Rev hn (swapK k))
        (by simpa [cyc2Fwd, cyc1Rev] using hφ0)
        (by
          simp only [cyc2Fwd, cyc1Rev, one_ne_zero, ↓reduceIte,
            dif_pos (by omega : 1 ≤ n - 3 - k.val),
            dif_pos (by omega : 1 ≤ (swapK k).val + 2)]
          exact Fin.ext (by
            change (φ ⟨k.val + 3, by omega⟩).val = (swapK k).val + 3 - 1
            omega))
      refine ⟨(true, true, true), hfinish true true true rfl ?_ ?_⟩
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq1 i hi2)
        simp only [cyc1Fwd, cyc2Rev, show i ≠ 0 by omega, ↓reduceDIte, dif_pos hi2,
          dif_pos (by omega : i ≤ n - 3 - (swapK k).val)] at this
        simp only [symMap, Equiv.trans_apply, flip1, flip2, swapCycles,
          swapCyclesFun, Equiv.coe_fn_mk, ↓reduceIte,
          dif_pos (And.intro hi1 hi2), dif_neg (by omega : ¬ (k.val + 3 ≤ k.val + 3 - i)),
          show k.val + 3 - i ≠ 0 by omega, dif_pos (by omega : k.val + 3 - i ≤ k.val + 2)]
        omega
      · intro i hi1 hi2
        have := congrArg Fin.val (hseq2 (i - (k.val + 2)) (by omega))
        simp only [cyc2Fwd, cyc1Rev, show i - (k.val + 2) ≠ 0 by omega, ↓reduceIte,
          dif_pos (by omega : i - (k.val + 2) ≤ n - 3 - k.val),
          dif_pos (by omega : i - (k.val + 2) ≤ (swapK k).val + 2)] at this
        have hidx : (⟨k.val + 2 + (i - (k.val + 2)), by omega⟩ : Fin n) = ⟨i, hi2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this
        simp only [symMap, Equiv.trans_apply, flip1, flip2, swapCycles,
          swapCyclesFun, Equiv.coe_fn_mk, ↓reduceIte,
          dif_neg (by omega : ¬ (1 ≤ i ∧ i ≤ k.val + 2)), dif_pos hi1,
          show k.val + 2 + n - i ≠ 0 by omega,
          dif_neg (by omega : ¬ (k.val + 2 + n - i ≤ k.val + 2))]
        omega
    · exfalso; exact hne_a1_a (Fin.ext (by omega))
    · exfalso; exact hne_a1_1 (Fin.ext (by omega))

private lemma fiber_card_eq_eight {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 4)) [DecidableEq (SimpleGraph (Fin n))] :
    ((Finset.univ : Finset (Equiv.Perm (Fin n) × Fin (n - 4))).filter
      (fun p : Equiv.Perm (Fin n) × Fin (n - 4) => buildGraph hn p.1 p.2 = buildGraph hn σ k)).card = 8 := by
  classical
  have hcard8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [← hcard8]
  refine (Finset.card_bij (fun b _ => ((symMap hn k b).1.symm.trans σ, (symMap hn k b).2))
    ?_ ?_ ?_).symm
  · intro b _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext u v
    simp only [buildGraph, comap_adj, Equiv.symm_trans_apply, Equiv.symm_symm]
    exact symMap_adj hn k b (σ.symm u) (σ.symm v)
  · intro b₁ _ b₂ _ h
    have h2 : (symMap hn k b₁).2 = (symMap hn k b₂).2 := (Prod.mk.inj h).2
    have h1 : (symMap hn k b₁).1 = (symMap hn k b₂).1 := by
      have hfst : (symMap hn k b₁).1.symm.trans σ = (symMap hn k b₂).1.symm.trans σ :=
        (Prod.mk.inj h).1
      ext x
      have hx : ((symMap hn k b₁).1.symm.trans σ) ((symMap hn k b₁).1 x) =
          ((symMap hn k b₂).1.symm.trans σ) ((symMap hn k b₁).1 x) :=
        congrArg (fun e => e ((symMap hn k b₁).1 x)) hfst
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hx
      have := σ.injective hx
      exact congrArg Fin.val ((Equiv.eq_symm_apply _).mp this).symm
    exact symMap_injective hn k (Prod.ext h1 h2)
  · rintro ⟨τ, l⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hφ : ∀ x y, (baseGraph n hn l).Adj ((σ.trans τ.symm) x) ((σ.trans τ.symm) y) ↔
        (baseGraph n hn k).Adj x y := by
      intro x y
      have hxy : (buildGraph hn τ l).Adj (σ x) (σ y) ↔ (buildGraph hn σ k).Adj (σ x) (σ y) := by
        rw [hp]
      simpa [buildGraph] using hxy
    obtain ⟨b, hb⟩ := symMap_surjective hn k (σ.trans τ.symm) l hφ
    refine ⟨b, Finset.mem_univ b, ?_⟩
    have hb1 : (symMap hn k b).1 = σ.trans τ.symm := congrArg Prod.fst hb
    have hb2 : (symMap hn k b).2 = l := congrArg Prod.snd hb
    refine Prod.ext ?_ hb2
    rw [hb1]
    ext x
    simp

/-! ### Surjectivity of buildGraph onto IsGood graphs -/

private lemma exists_unique_deg_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsGood n G) :
    ∃ v₀ : Fin n, G.degree v₀ = 4 ∧ ∀ v : Fin n, v ≠ v₀ → G.degree v = 2 := by
  rcases hG with ⟨hconn, heven, hedges⟩
  rw [edgeSet_ncard_eq_card] at hedges
  have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := by
    intro v
    have hex : ∃ w : Fin n, w ≠ v := by
      by_cases h0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    rcases hex with ⟨w, hw⟩
    obtain ⟨p⟩ := hconn.preconnected v w
    have hdeg1 : 1 ≤ G.degree v := by
      cases p with
      | nil => exact absurd rfl hw.symm
      | @cons _ u _ hadj _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hadj⟩
    have hev : Even (G.degree v) := by
      simpa [neighborSet_ncard_eq_degree] using heven v
    rcases hev with ⟨r, hr⟩
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsum_sub : ∑ v : Fin n, (G.degree v - 2) = 2 := by
    have hadd : ∑ v : Fin n, (G.degree v - 2) + ∑ _v : Fin n, 2 = ∑ v : Fin n, G.degree v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have := hge2 v
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    omega
  have hex_pos : ∃ v₀ : Fin n, 0 < G.degree v₀ - 2 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ v : Fin n, (G.degree v - 2) = 0 :=
      Finset.sum_eq_zero (fun v _ => Nat.le_zero.mp (hall v))
    omega
  rcases hex_pos with ⟨v₀, hv₀⟩
  have hev₀ : Even (G.degree v₀) := by
    simpa [neighborSet_ncard_eq_degree] using heven v₀
  have hge4 : 4 ≤ G.degree v₀ := by
    rcases hev₀ with ⟨r, hr⟩
    omega
  have hsplit : G.degree v₀ - 2 + ∑ v ∈ Finset.univ.erase v₀, (G.degree v - 2) = 2 := by
    rw [Finset.add_sum_erase Finset.univ (fun v => G.degree v - 2) (Finset.mem_univ v₀)]
    exact hsum_sub
  have hdeg4 : G.degree v₀ = 4 := by omega
  have hrest0 : ∑ v ∈ Finset.univ.erase v₀, (G.degree v - 2) = 0 := by omega
  refine ⟨v₀, hdeg4, fun v hv => ?_⟩
  have h0 : G.degree v - 2 = 0 :=
    Finset.sum_eq_zero_iff.mp hrest0 v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have := hge2 v
  omega

private noncomputable def otherNbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ prev curr : Fin n) : Fin n :=
  if h : ((G.neighborFinset curr).erase prev).Nonempty then h.choose else v₀

private lemma otherNbr_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ prev curr : Fin n) (hdeg : G.degree curr = 2) (hadj : G.Adj prev curr) :
    G.Adj curr (otherNbr G v₀ prev curr) ∧ otherNbr G v₀ prev curr ≠ prev := by
  have hmem : prev ∈ G.neighborFinset curr := (mem_neighborFinset G curr prev).mpr hadj.symm
  have hcard : ((G.neighborFinset curr).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hne : ((G.neighborFinset curr).erase prev).Nonempty :=
    Finset.card_pos.mp (by omega)
  unfold otherNbr
  rw [dif_pos hne]
  have hspec := hne.choose_spec
  rw [Finset.mem_erase, mem_neighborFinset] at hspec
  exact ⟨hspec.2, hspec.1⟩

private noncomputable def traceSeq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) : ℕ → Fin n
  | 0 => v₀
  | 1 => u
  | t + 2 =>
    let cur := traceSeq G v₀ u (t + 1)
    if cur = v₀ then v₀ else otherNbr G v₀ (traceSeq G v₀ u t) cur

private lemma deg2_neighbor_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y z : Fin n} (hdeg : G.degree x = 2) (hy : G.Adj x y) (hz : G.Adj x z) (hne : y ≠ z) :
    G.neighborFinset x = {y, z} := by
  have hsub : ({y, z} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hne])).symm

private lemma trace_no_early_repeat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) (hdeg2 : ∀ v, v ≠ v₀ → G.degree v = 2) (hu : G.Adj v₀ u)
    (J : ℕ) (hno : ∀ t, 0 < t → t ≤ J → traceSeq G v₀ u t ≠ v₀) :
    (∀ t, t ≤ J → G.Adj (traceSeq G v₀ u t) (traceSeq G v₀ u (t + 1))) ∧
    (∀ t, t + 1 ≤ J → traceSeq G v₀ u (t + 2) ≠ traceSeq G v₀ u t) ∧
    (∀ i j, i < j → j ≤ J → traceSeq G v₀ u i ≠ traceSeq G v₀ u j) := by
  set f := traceSeq G v₀ u
  have hadj_ne : ∀ t, t ≤ J →
      G.Adj (f t) (f (t + 1)) ∧ (t + 1 ≤ J → f (t + 2) ≠ f t) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hu, fun h1 => ?_⟩
      have hne1 : f 1 ≠ v₀ := hno 1 (by omega) h1
      have hspec := otherNbr_spec G v₀ (f 0) (f 1) (hdeg2 (f 1) hne1) hu
      show (if f 1 = v₀ then v₀ else otherNbr G v₀ (f 0) (f 1)) ≠ f 0
      rw [if_neg hne1]
      exact hspec.2
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hne1 : f (t + 1) ≠ v₀ := hno (t + 1) (by omega) ht
      have hspec1 := otherNbr_spec G v₀ (f t) (f (t + 1)) (hdeg2 (f (t + 1)) hne1) hprev.1
      have hf2 : f (t + 2) = otherNbr G v₀ (f t) (f (t + 1)) := by
        show (if f (t + 1) = v₀ then v₀ else otherNbr G v₀ (f t) (f (t + 1))) = _
        rw [if_neg hne1]
      have hadj_next : G.Adj (f (t + 1)) (f (t + 2)) := by rw [hf2]; exact hspec1.1
      refine ⟨hadj_next, fun h2 => ?_⟩
      have hne2 : f (t + 2) ≠ v₀ := hno (t + 2) (by omega) h2
      have hspec2 := otherNbr_spec G v₀ (f (t + 1)) (f (t + 2)) (hdeg2 (f (t + 2)) hne2) hadj_next
      show (if f (t + 2) = v₀ then v₀ else otherNbr G v₀ (f (t + 1)) (f (t + 2))) ≠ f (t + 1)
      rw [if_neg hne2]
      exact hspec2.2
  have hadj : ∀ t, t ≤ J → G.Adj (f t) (f (t + 1)) := fun t ht => (hadj_ne t ht).1
  have hne2 : ∀ t, t + 1 ≤ J → f (t + 2) ≠ f t := fun t ht => (hadj_ne t (by omega)).2 ht
  refine ⟨hadj, hne2, ?_⟩
  by_contra hrep
  push Not at hrep
  have hex : ∃ j, j ≤ J ∧ ∃ i, i < j ∧ f i = f j := by
    rcases hrep with ⟨i, j, hij, hjJ, heq⟩
    exact ⟨j, hjJ, i, hij, heq⟩
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  have hj_min : ∀ j' < j, ¬ (j' ≤ J ∧ ∃ i, i < j' ∧ f i = f j') := fun j' hlt => Nat.find_min hex hlt
  rcases hj_spec with ⟨hjJ, i, hij, heq⟩
  have hi0 : i ≠ 0 := by
    intro h0; subst h0
    exact hno j (by omega) hjJ heq.symm
  have hj1 : j ≠ i + 1 := by
    intro h1
    have heq' : f i = f (i + 1) := by simpa [j, h1] using heq
    exact (hadj i (by omega)).ne heq'
  have hj2 : j ≠ i + 2 := by
    intro h2
    have heq' : f i = f (i + 2) := by simpa [j, h2] using heq
    exact hne2 i (by omega) heq'.symm
  have hdeg_fi : G.degree (f i) = 2 := hdeg2 (f i) (hno i (by omega) (by omega))
  have hadj_prev : G.Adj (f i) (f (i - 1)) := by
    have := hadj (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    rw [hidx] at this
    exact this.symm
  have hadj_next : G.Adj (f i) (f (i + 1)) := hadj i (by omega)
  have hne_pn : f (i - 1) ≠ f (i + 1) := by
    have := hne2 (i - 1) (by omega)
    have hidx : i - 1 + 2 = i + 1 := by omega
    rw [hidx] at this
    exact this.symm
  have hpair := deg2_neighbor_pair G hdeg_fi hadj_prev hadj_next hne_pn
  have hadj_jm1 : G.Adj (f i) (f (j - 1)) := by
    rw [heq]
    have := hadj (j - 1) (by omega)
    have hidx : j - 1 + 1 = j := by omega
    rw [hidx] at this
    exact this.symm
  have hmem : f (j - 1) ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
    rw [← hpair, mem_neighborFinset]
    exact hadj_jm1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hcase | hcase
  · exact hj_min (j - 1) (by omega) ⟨by omega, i - 1, by omega, hcase.symm⟩
  · exact hj_min (j - 1) (by omega) ⟨by omega, i + 1, by omega, hcase.symm⟩

private lemma trace_cycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ u : Fin n) (hdeg2 : ∀ v, v ≠ v₀ → G.degree v = 2) (hu : G.Adj v₀ u) :
    ∃ m : ℕ, 3 ≤ m ∧
      traceSeq G v₀ u 0 = v₀ ∧
      traceSeq G v₀ u 1 = u ∧
      traceSeq G v₀ u m = v₀ ∧
      (∀ t, 0 < t → t < m → traceSeq G v₀ u t ≠ v₀) ∧
      (∀ i j, i < j → j < m → traceSeq G v₀ u i ≠ traceSeq G v₀ u j) ∧
      (∀ t, 1 ≤ t → t < m →
        G.neighborFinset (traceSeq G v₀ u t) =
          {traceSeq G v₀ u (t - 1), traceSeq G v₀ u (t + 1)}) ∧
      G.Adj v₀ (traceSeq G v₀ u (m - 1)) := by
  classical
  set f := traceSeq G v₀ u
  have hex_ret : ∃ t, 0 < t ∧ f t = v₀ := by
    by_contra hno
    push Not at hno
    have hrep := (trace_no_early_repeat G v₀ u hdeg2 hu n (fun t ht _ => hno t ht)).2.2
    have hinj : Function.Injective (fun x : Fin (n + 1) => f x.val) := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hrep x.val y.val hlt (by omega) hxy
      · exact hrep y.val x.val hgt (by omega) hxy.symm
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  let m := Nat.find hex_ret
  have hm_spec : 0 < m ∧ f m = v₀ := Nat.find_spec hex_ret
  have hm_min : ∀ t, 0 < t → t < m → f t ≠ v₀ := fun t ht hlt h =>
    Nat.find_min hex_ret hlt ⟨ht, h⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have : f 1 = v₀ := by rw [← hm1]; exact hm_spec.2
    exact hu.ne this.symm
  have hprops := trace_no_early_repeat G v₀ u hdeg2 hu (m - 1) (fun t ht hle => hm_min t ht (by omega))
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    have hne : f 2 ≠ f 0 := hprops.2.1 0 (by omega)
    have h2 : f 2 = v₀ := by rw [← hm2]; exact hm_spec.2
    exact hne h2
  have hadj_all : ∀ t, t < m → G.Adj (f t) (f (t + 1)) := fun t ht => hprops.1 t (by omega)
  refine ⟨m, hm_ge3, rfl, rfl, hm_spec.2, hm_min,
    fun i j hij hj => hprops.2.2 i j hij (by omega), ?_, ?_⟩
  · intro t ht1 htm
    have hdeg_ft : G.degree (f t) = 2 := hdeg2 (f t) (hm_min t (by omega) htm)
    have hadj_p : G.Adj (f t) (f (t - 1)) := by
      have := hadj_all (t - 1) (by omega)
      have hidx : t - 1 + 1 = t := by omega
      rw [hidx] at this
      exact this.symm
    have hadj_n : G.Adj (f t) (f (t + 1)) := hadj_all t htm
    have hne_pn : f (t - 1) ≠ f (t + 1) := by
      by_cases htlast : t + 1 < m
      · have := hprops.2.1 (t - 1) (by omega)
        have hidx : t - 1 + 2 = t + 1 := by omega
        rw [hidx] at this
        exact this.symm
      · have htm1 : t + 1 = m := by omega
        rw [htm1, hm_spec.2]
        exact hm_min (t - 1) (by omega) (by omega)
    exact deg2_neighbor_pair G hdeg_ft hadj_p hadj_n hne_pn
  · have := hadj_all (m - 1) (by omega)
    have hidx : m - 1 + 1 = m := by omega
    rw [hidx, hm_spec.2] at this
    exact this.symm

private lemma buildGraph_surjective {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsGood n G) :
    ∃ (σ : Equiv.Perm (Fin n)) (k : Fin (n - 4)), buildGraph hn σ k = G := by
  classical
  obtain ⟨v₀, hdeg4, hdeg2⟩ := exists_unique_deg_four hn G hG
  have hcard4 : (G.neighborFinset v₀).card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg4]
  obtain ⟨u₁, hu₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have hu₁ : G.Adj v₀ u₁ := (mem_neighborFinset G v₀ u₁).mp hu₁_mem
  obtain ⟨m₁, hm₁, hf0, hf1, hfm, hf_ne0, hf_inj, hf_nbr, hf_last⟩ :=
    trace_cycle G v₀ u₁ hdeg2 hu₁
  set f := traceSeq G v₀ u₁
  have hex_u₂ : ∃ u₂ ∈ G.neighborFinset v₀, u₂ ≠ f 1 ∧ u₂ ≠ f (m₁ - 1) := by
    have hsub : ({f 1, f (m₁ - 1)} : Finset (Fin n)) ⊆ G.neighborFinset v₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · simpa [hf1] using hu₁
      · exact hf_last
    have hcard_le : ({f 1, f (m₁ - 1)} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hdiff_pos : 0 < (G.neighborFinset v₀ \ {f 1, f (m₁ - 1)}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₂
    exact ⟨u₂, hu₂.1, hu₂.2.1, hu₂.2.2⟩
  rcases hex_u₂ with ⟨u₂, hu₂_mem, hu₂_ne1, hu₂_nelast⟩
  have hu₂ : G.Adj v₀ u₂ := (mem_neighborFinset G v₀ u₂).mp hu₂_mem
  obtain ⟨m₂, hm₂, hg0, hg1, hgm, hg_ne0, hg_inj, hg_nbr, hg_last⟩ :=
    trace_cycle G v₀ u₂ hdeg2 hu₂
  set g := traceSeq G v₀ u₂
  have hdisj : ∀ i j, 1 ≤ i → i < m₁ → 1 ≤ j → j < m₂ → f i ≠ g j := by
    intro i j hi1 hi2 hj1 hj2
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      intro heq
      by_cases hj_one : j = 1
      · subst hj_one
        have hadj0 : G.Adj (f i) v₀ := by rw [heq, hg1]; exact hu₂.symm
        have hmem : v₀ ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
          rw [← hf_nbr i hi1 hi2, mem_neighborFinset]; exact hadj0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hprev | hnext
        · have hi_eq : i = 1 := by
            by_contra hne
            exact hf_ne0 (i - 1) (by omega) (by omega) hprev.symm
          subst hi_eq
          exact hu₂_ne1 (by rw [← hg1, ← heq])
        · have hi_eq : i = m₁ - 1 := by
            by_contra hne
            exact hf_ne0 (i + 1) (by omega) (by omega) hnext.symm
          subst hi_eq
          exact hu₂_nelast (by rw [← hg1, ← heq])
      · have hgm1 : G.Adj (g j) (g (j - 1)) := by
          have : g (j - 1) ∈ G.neighborFinset (g j) := by
            rw [hg_nbr j hj1 hj2]; simp
          exact (mem_neighborFinset G _ _).mp this
        rw [← heq] at hgm1
        have hmem : g (j - 1) ∈ ({f (i - 1), f (i + 1)} : Finset (Fin n)) := by
          rw [← hf_nbr i hi1 hi2, mem_neighborFinset]; exact hgm1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hprev | hnext
        · by_cases hi_one : i = 1
          · subst hi_one
            exact hg_ne0 (j - 1) (by omega) (by omega) (by simpa [hf0] using hprev)
          · exact ih (j - 1) (by omega) (i - 1) (by omega) (by omega) (by omega) (by omega) hprev.symm
        · by_cases hi_last : i = m₁ - 1
          · subst hi_last
            have hidx : m₁ - 1 + 1 = m₁ := by omega
            rw [hidx, hfm] at hnext
            exact hg_ne0 (j - 1) (by omega) (by omega) hnext
          · exact ih (j - 1) (by omega) (i + 1) (by omega) (by omega) (by omega) (by omega) hnext.symm
  have hnbr0 : G.neighborFinset v₀ = {f 1, f (m₁ - 1), g 1, g (m₂ - 1)} := by
    have hsub : ({f 1, f (m₁ - 1), g 1, g (m₂ - 1)} : Finset (Fin n)) ⊆ G.neighborFinset v₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · simpa [hf1] using hu₁
      · exact hf_last
      · simpa [hg1] using hu₂
      · exact hg_last
    have hcard_four : ({f 1, f (m₁ - 1), g 1, g (m₂ - 1)} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact hg_inj 1 (m₂ - 1) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdisj (m₁ - 1) 1 (by omega) (by omega) (by omega) (by omega),
          hdisj (m₁ - 1) (m₂ - 1) (by omega) (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hf_inj 1 (m₁ - 1) (by omega) (by omega),
          hdisj 1 1 (by omega) (by omega) (by omega) (by omega),
          hdisj 1 (m₂ - 1) (by omega) (by omega) (by omega) (by omega)⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- All vertices are covered by {v₀} ∪ f[1..m₁-1] ∪ g[1..m₂-1]
  let InV : Fin n → Prop := fun x =>
    x = v₀ ∨ (∃ i, 1 ≤ i ∧ i < m₁ ∧ x = f i) ∨ (∃ j, 1 ≤ j ∧ j < m₂ ∧ x = g j)
  have hclosed : ∀ x y, InV x → G.Adj x y → InV y := by
    intro x y hx hadj
    rcases hx with hx0 | ⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · rw [hx0] at hadj
      have hy : y ∈ G.neighborFinset v₀ := (mem_neighborFinset G v₀ y).mpr hadj
      rw [hnbr0] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · right; left; exact ⟨1, by omega, by omega, rfl⟩
      · right; left; exact ⟨m₁ - 1, by omega, by omega, rfl⟩
      · right; right; exact ⟨1, by omega, by omega, rfl⟩
      · right; right; exact ⟨m₂ - 1, by omega, by omega, rfl⟩
    · have hy : y ∈ G.neighborFinset (f i) := (mem_neighborFinset G _ _).mpr hadj
      rw [hf_nbr i hi1 hi2] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · by_cases hi_one : i = 1
        · subst hi_one; left; exact hf0
        · right; left; exact ⟨i - 1, by omega, by omega, rfl⟩
      · by_cases hi_last : i + 1 = m₁
        · rw [hi_last]; left; exact hfm
        · right; left; exact ⟨i + 1, by omega, by omega, rfl⟩
    · have hy : y ∈ G.neighborFinset (g j) := (mem_neighborFinset G _ _).mpr hadj
      rw [hg_nbr j hj1 hj2] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · by_cases hj_one : j = 1
        · subst hj_one; left; exact hg0
        · right; right; exact ⟨j - 1, by omega, by omega, rfl⟩
      · by_cases hj_last : j + 1 = m₂
        · rw [hj_last]; left; exact hgm
        · right; right; exact ⟨j + 1, by omega, by omega, rfl⟩
  have hcover : ∀ w : Fin n, InV w := by
    intro w
    obtain ⟨p⟩ := hG.1.preconnected v₀ w
    have hwalk : ∀ {a b : Fin n}, G.Walk a b → InV a → InV b := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ _ ha hadj)
    exact hwalk p (Or.inl rfl)
  -- Count vertices: 1 + (m₁ - 1) + (m₂ - 1) = n
  let s0 : Finset (Fin n) := {v₀}
  let s1 : Finset (Fin n) := (Finset.Ico 1 m₁).image f
  let s2 : Finset (Fin n) := (Finset.Ico 1 m₂).image g
  have hs1_card : s1.card = m₁ - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hf_inj i j hlt hj.2 hij
      · exact hf_inj j i hgt hi.2 hij.symm
  have hs2_card : s2.card = m₂ - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hg_inj i j hlt hj.2 hij
      · exact hg_inj j i hgt hi.2 hij.symm
  have hd01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [s0, s1, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico] at hx0 hx1
    rcases hx1 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
    exact hf_ne0 i (by omega) hi2 hx0
  have hd02 : Disjoint s0 s2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    simp only [s0, s2, Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico] at hx0 hx2
    rcases hx2 with ⟨j, ⟨hj1, hj2⟩, rfl⟩
    exact hg_ne0 j (by omega) hj2 hx0
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s1, s2, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    rcases hx1 with ⟨i, ⟨hi1, hi2⟩, rfl⟩
    rcases hx2 with ⟨j, ⟨hj1, hj2⟩, heq⟩
    exact hdisj i j hi1 hi2 hj1 hj2 heq.symm
  have hunion : s0 ∪ (s1 ∪ s2) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1, s2,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
    rcases hcover x with rfl | ⟨i, hi1, hi2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · left; rfl
    · right; left; exact ⟨i, ⟨hi1, hi2⟩, rfl⟩
    · right; right; exact ⟨j, ⟨hj1, hj2⟩, rfl⟩
  have hsum_verts : 1 + (m₁ - 1) + (m₂ - 1) = n := by
    have hcard_u : (s0 ∪ (s1 ∪ s2)).card = n := by
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
      Finset.card_union_of_disjoint hd12, Finset.card_singleton, hs1_card, hs2_card] at hcard_u
    omega
  -- Construct permutation σ and parameter k
  let k : Fin (n - 4) := ⟨m₁ - 3, by omega⟩
  have hkm₁ : k.val + 2 = m₁ - 1 := by simp only [k]; omega
  let σFun : Fin n → Fin n := fun x =>
    if x.val = 0 then v₀
    else if x.val ≤ m₁ - 1 then f x.val
    else g (x.val - (m₁ - 1))
  have hσ_inj : Function.Injective σFun := by
    intro x y hxy
    dsimp only [σFun] at hxy
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [hx0, hy0, ↓reduceIte] at hxy
      split_ifs at hxy with hy1
      · exact hf_ne0 y.val (by omega) (by omega) hxy.symm
      · exact hg_ne0 (y.val - (m₁ - 1)) (by omega) (by omega) hxy.symm
    · exfalso
      simp only [hx0, hy0, ↓reduceIte] at hxy
      split_ifs at hxy with hx1
      · exact hf_ne0 x.val (by omega) (by omega) hxy
      · exact hg_ne0 (x.val - (m₁ - 1)) (by omega) (by omega) hxy
    · simp only [hx0, hy0, ↓reduceIte] at hxy
      by_cases hx1 : x.val ≤ m₁ - 1 <;> by_cases hy1 : y.val ≤ m₁ - 1
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hf_inj x.val y.val hlt (by omega) hxy
        · exact hf_inj y.val x.val hgt (by omega) hxy.symm
      · exfalso
        simp only [hx1, hy1, ↓reduceIte] at hxy
        exact hdisj x.val (y.val - (m₁ - 1)) (by omega) (by omega) (by omega) (by omega) hxy
      · exfalso
        simp only [hx1, hy1, ↓reduceIte] at hxy
        exact hdisj y.val (x.val - (m₁ - 1)) (by omega) (by omega) (by omega) (by omega) hxy.symm
      · simp only [hx1, hy1, ↓reduceIte] at hxy
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hg_inj (x.val - (m₁ - 1)) (y.val - (m₁ - 1)) (by omega) (by omega) hxy
        · exact hg_inj (y.val - (m₁ - 1)) (x.val - (m₁ - 1)) (by omega) (by omega) hxy.symm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_apply : ∀ x : Fin n, σ x = σFun x := fun _ => rfl
  refine ⟨σ, k, ?_⟩
  -- Prove buildGraph hn σ k = G by checking adj at σ x, σ y
  have hadj_iff : ∀ x y : Fin n, (baseGraph n hn k).Adj x y ↔ G.Adj (σ x) (σ y) := by
    intro x y
    have hx_lt := x.isLt
    have hy_lt := y.isLt
    rw [← mem_neighborFinset (G := G)]
    have hσ_eq : ∀ z : Fin n, σ z = σFun z := fun _ => rfl
    by_cases hx0 : x.val = 0
    · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [hx]
      rw [baseGraph_adj_zero_iff]
      have hσ0 : σ ⟨0, by omega⟩ = v₀ := by simp [hσ_eq, σFun]
      rw [hσ0, hnbr0]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 : f 1 = σ ⟨1, by omega⟩ := by simp [hσ_eq, σFun, show 1 ≤ m₁ - 1 by omega]
      have h2 : f (m₁ - 1) = σ ⟨k.val + 2, by omega⟩ := by
        simp only [hσ_eq, σFun, show k.val + 2 ≠ 0 by omega, ↓reduceIte,
          if_pos (by omega : k.val + 2 ≤ m₁ - 1)]
        congr 1; omega
      have h3 : g 1 = σ ⟨k.val + 3, by omega⟩ := by
        simp only [hσ_eq, σFun, show k.val + 3 ≠ 0 by omega, ↓reduceIte,
          if_neg (by omega : ¬ (k.val + 3 ≤ m₁ - 1))]
        congr 1; omega
      have h4 : g (m₂ - 1) = σ ⟨n - 1, by omega⟩ := by
        simp only [hσ_eq, σFun, show n - 1 ≠ 0 by omega, ↓reduceIte,
          if_neg (by omega : ¬ (n - 1 ≤ m₁ - 1))]
        congr 1; omega
      rw [h1, h2, h3, h4]
      simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff]
    · by_cases hx1 : x.val = 1
      · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1
        rw [hx]
        rw [baseGraph_adj_one_iff]
        have hσx : σ ⟨1, by omega⟩ = f 1 := by simp [hσ_eq, σFun, show 1 ≤ m₁ - 1 by omega]
        rw [hσx, hf_nbr 1 (by omega) (by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h1 : f 0 = σ ⟨0, by omega⟩ := by simp [hσ_eq, σFun, hf0]
        have h2 : f 2 = σ ⟨2, by omega⟩ := by simp [hσ_eq, σFun, show 2 ≤ m₁ - 1 by omega]
        rw [h1, h2]
        simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff]
      · by_cases hx2 : x.val < k.val + 2
        · rw [baseGraph_adj_mid1_iff hn k x y (by omega) hx2]
          have hσx : σ x = f x.val := by simp [hσ_eq, σFun, hx0, show x.val ≤ m₁ - 1 by omega]
          rw [hσx, hf_nbr x.val (by omega) (by omega)]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have h1 : f (x.val - 1) = σ ⟨x.val - 1, by omega⟩ := by
            simp [hσ_eq, σFun, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≤ m₁ - 1 by omega]
          have h2 : f (x.val + 1) = σ ⟨x.val + 1, by omega⟩ := by
            simp [hσ_eq, σFun, show x.val + 1 ≤ m₁ - 1 by omega]
          rw [h1, h2]
          simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff]
        · by_cases hx3 : x.val = k.val + 2
          · have hx : x = ⟨k.val + 2, by omega⟩ := Fin.ext hx3
            rw [hx]
            rw [baseGraph_adj_a_iff]
            have hσx : σ ⟨k.val + 2, by omega⟩ = f (m₁ - 1) := by
              simp only [hσ_eq, σFun, show k.val + 2 ≠ 0 by omega, ↓reduceIte,
                if_pos (by omega : k.val + 2 ≤ m₁ - 1)]
              exact congrArg f (by omega)
            rw [hσx, hf_nbr (m₁ - 1) (by omega) (by omega)]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have h1 : f (m₁ - 1 - 1) = σ ⟨k.val + 1, by omega⟩ := by
              simp only [hσ_eq, σFun, show k.val + 1 ≠ 0 by omega, ↓reduceIte,
                if_pos (by omega : k.val + 1 ≤ m₁ - 1)]
              congr 1; omega
            have h2 : f (m₁ - 1 + 1) = σ ⟨0, by omega⟩ := by
              have hidx : m₁ - 1 + 1 = m₁ := by omega
              rw [hidx, hfm]
              simp [hσ_eq, σFun]
            rw [h1, h2]
            simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff, or_comm]
          · by_cases hx4 : x.val = k.val + 3
            · have hx : x = ⟨k.val + 3, by omega⟩ := Fin.ext hx4
              rw [hx]
              rw [baseGraph_adj_a1_iff]
              have hσx : σ ⟨k.val + 3, by omega⟩ = g 1 := by
                simp only [hσ_eq, σFun, show k.val + 3 ≠ 0 by omega, ↓reduceIte,
                  if_neg (by omega : ¬ (k.val + 3 ≤ m₁ - 1))]
                congr 1; omega
              rw [hσx, hg_nbr 1 (by omega) (by omega)]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              have h1 : g 0 = σ ⟨0, by omega⟩ := by simp [hσ_eq, σFun, hg0]
              have h2 : g 2 = σ ⟨k.val + 4, by omega⟩ := by
                simp only [hσ_eq, σFun, show k.val + 4 ≠ 0 by omega, ↓reduceIte,
                  if_neg (by omega : ¬ (k.val + 4 ≤ m₁ - 1))]
                congr 1; omega
              rw [h1, h2]
              simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff]
            · by_cases hx5 : x.val < n - 1
              · rw [baseGraph_adj_mid2_iff hn k x y (by omega) hx5]
                have hσx : σ x = g (x.val - (m₁ - 1)) := by
                  simp [hσ_eq, σFun, hx0, show ¬ (x.val ≤ m₁ - 1) by omega]
                rw [hσx, hg_nbr (x.val - (m₁ - 1)) (by omega) (by omega)]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                have h1 : g (x.val - (m₁ - 1) - 1) = σ ⟨x.val - 1, by omega⟩ := by
                  simp only [hσ_eq, σFun, show x.val - 1 ≠ 0 by omega, ↓reduceIte,
                    if_neg (by omega : ¬ (x.val - 1 ≤ m₁ - 1))]
                  congr 1; omega
                have h2 : g (x.val - (m₁ - 1) + 1) = σ ⟨x.val + 1, by omega⟩ := by
                  simp only [hσ_eq, σFun, show x.val + 1 ≠ 0 by omega, ↓reduceIte,
                    if_neg (by omega : ¬ (x.val + 1 ≤ m₁ - 1))]
                  congr 1; omega
                rw [h1, h2]
                simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff]
              · have hx : x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hx]
                rw [baseGraph_adj_last_iff]
                have hσx : σ ⟨n - 1, by omega⟩ = g (m₂ - 1) := by
                  simp only [hσ_eq, σFun, show n - 1 ≠ 0 by omega, ↓reduceIte,
                    if_neg (by omega : ¬ (n - 1 ≤ m₁ - 1))]
                  congr 1; omega
                rw [hσx, hg_nbr (m₂ - 1) (by omega) (by omega)]
                simp only [Finset.mem_insert, Finset.mem_singleton]
                have h1 : g (m₂ - 1 - 1) = σ ⟨n - 2, by omega⟩ := by
                  simp only [hσ_eq, σFun, show n - 2 ≠ 0 by omega, ↓reduceIte,
                    if_neg (by omega : ¬ (n - 2 ≤ m₁ - 1))]
                  congr 1; omega
                have h2 : g (m₂ - 1 + 1) = σ ⟨0, by omega⟩ := by
                  have hidx : m₂ - 1 + 1 = m₂ := by omega
                  rw [hidx, hgm]
                  simp [hσ_eq, σFun]
                rw [h1, h2]
                simp only [Equiv.apply_eq_iff_eq, Fin.ext_iff, or_comm]
  ext u v
  have h := hadj_iff (σ.symm u) (σ.symm v)
  simpa [buildGraph] using h

/-! ### Double counting for n >= 5 -/

private lemma T_mul_eight {n : ℕ} (hn : 5 ≤ n) :
    OMA.S_oeis_a341743.T n (n + 1) * 8 = n.factorial * (n - 4) := by
  classical
  have : Finite (SimpleGraph (Fin n)) := simpleGraph_finite n
  let S : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | IsGood n G}
  let Gset : Finset (SimpleGraph (Fin n)) := (Set.toFinite S).toFinset
  have hT : OMA.S_oeis_a341743.T n (n + 1) = Gset.card := by
    change S.ncard = Gset.card
    exact Set.ncard_eq_toFinset_card S (Set.toFinite S)
  rw [hT]
  let Dom : Finset (Equiv.Perm (Fin n) × Fin (n - 4)) := Finset.univ
  have hmaps : ∀ p ∈ Dom, buildGraph hn p.1 p.2 ∈ Gset := by
    intro p _
    rw [Set.Finite.mem_toFinset]
    exact buildGraph_isGood hn p.1 p.2
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum8 : ∑ G ∈ Gset, (Dom.filter (fun p => buildGraph hn p.1 p.2 = G)).card =
      ∑ _G ∈ Gset, 8 := by
    apply Finset.sum_congr rfl
    intro G hG
    rw [Set.Finite.mem_toFinset] at hG
    obtain ⟨σ, k, rfl⟩ := buildGraph_surjective hn G hG
    exact fiber_card_eq_eight hn σ k
  rw [hsum8, Finset.sum_const, smul_eq_mul] at hfib
  have hdom : Dom.card = n.factorial * (n - 4) := by
    simp [Dom, Fintype.card_perm]
  omega

end OeisA341743Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341743.main := by
  intro n hn
  by_cases h4 : n = 4
  · subst h4
    rw [OeisA341743Proof.T_four]
    norm_num
  · have h5 : 5 ≤ n := by omega
    have hnat := OeisA341743Proof.T_mul_eight h5
    have hq : ((OMA.S_oeis_a341743.T n (n + 1) * 8 : ℕ) : ℚ) =
        ((n.factorial * (n - 4) : ℕ) : ℚ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (by omega : 4 ≤ n)] at hq
    linarith
