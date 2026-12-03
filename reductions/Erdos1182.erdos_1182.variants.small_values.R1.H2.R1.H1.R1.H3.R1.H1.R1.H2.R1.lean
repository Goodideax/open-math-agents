import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @Goodideax
-- Splits the max-degree <= 6 regime on whether C contains an independent 7-set (normalized via
-- R(3,4) <= 9 to disjoint independent 7-set and 4-set) or has independence number at most 6.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hva : C.Adj (emb v) (emb a) := (G.mem_neighborFinset v a).mp (hJn ha)
      have hvb : C.Adj (emb v) (emb b) := (G.mem_neighborFinset v b).mp (hJn hb)
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v) hva hvb hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by
      have hv_lt4 := hdeg4 v
      omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

private lemma relabel_found {C : SimpleGraph (Fin 17)} (σ : Equiv.Perm (Fin 17))
    (h : ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 17)
    (A B : Finset (Fin 17)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 17),
      (∀ i : Fin 17, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 17, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 17) := Finset.univ.filter fun i : Fin 17 => i.val < a
  let P2 : Finset (Fin 17) := Finset.univ.filter fun i : Fin 17 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 17 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 17 :=
      ⟨fun k => ⟨a + k.val, by omega⟩,
        fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P2 = Finset.map emb2 Finset.univ := by
      ext x
      simp only [P2, emb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨⟨x.val - a, by omega⟩, ?_⟩, ?_⟩
      · apply Fin.ext
        change a + (x.val - a) = x.val
        omega
      · rintro ⟨k, rfl⟩
        exact ⟨by change a ≤ a + k.val; omega, by change a + k.val < a + b; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPdis : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  let Rsrc : Finset (Fin 17) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 17) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 17 → Fin 17 := fun x =>
    if hx1 : x ∈ P1 then (e1 ⟨x, hx1⟩).1
    else if hx2 : x ∈ P2 then (e2 ⟨x, hx2⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx1, hx2])⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hx1 : x ∈ P1 <;> by_cases hy1 : y ∈ P1
    · simp only [toF, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ P2
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.disjoint_left.mp hdis (hxy ▸ (e1 _).2) (e2 _).2).elim
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact (Finset.disjoint_left.mp hdis (e1 _).2 (hxy ▸ (e2 _).2)).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy.symm ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2 <;> by_cases hy2 : y ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toF ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change toF i ∈ A
    simp only [toF, dif_pos hmem]
    exact (e1 _).2
  · intro i hlo hhi
    have hn1 : i ∉ P1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hmem2 : i ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
    change toF i ∈ B
    simp only [toF, dif_neg hn1, dif_pos hmem2]
    exact (e2 _).2

private lemma comap_cliqueFree {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 17)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_degree {C : SimpleGraph (Fin 17)} (σ : Equiv.Perm (Fin 17)) (v : Fin 17) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

private lemma comap_no_indep {C : SimpleGraph (Fin 17)} {k : ℕ}
    (hno : ∀ I : Finset (Fin 17), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 17)))
    (σ : Equiv.Perm (Fin 17)) :
    ∀ I : Finset (Fin 17), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 17)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

/-- Sub-regime 2a: Maximum degree at most 6 with an independent 7-set `{0..6}`, a disjoint
independent 4-set `{7..10}`, and no independent 8-set. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Sub-regime 2b: Maximum degree at most 6 with an independent 6-set `{0..5}`, a disjoint
independent 4-set `{6..9}`, and no independent 7-set. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 17), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 C ht hdeg6 hno8 hA hB
  by_cases hind7 : ∃ I : Finset (Fin 17), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 17))
  · obtain ⟨A, hAcard, hAind⟩ := hind7
    have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
      decide
    obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
    have hdis : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
    obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 7 + 4 ≤ 17) A B hAcard hBcard hdis
    apply relabel_found σ
    apply h1 (C.comap σ) (comap_cliqueFree ht σ)
      (fun v => (comap_degree σ v).le.trans (hdeg6 (σ v)))
      (comap_no_indep hno8 σ)
    · intro i j hi hj hadj
      exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
    · intro i j hi1 hi2 hj1 hj2 hadj
      exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
  · push Not at hind7
    exact h2 C ht hdeg6 hind7 hA hB

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
