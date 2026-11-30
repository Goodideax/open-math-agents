import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1
import Mathlib.Data.Fintype.Card

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H3.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H3
-- Credit: @Goodideax

/-!
# Structural degree-12 reduction for R(4,5) = 25 (`R1.H3`)

In a hypothetical `(4, 5; 25)` Ramsey graph with an even-degree vertex of degree `12`,
deleting that vertex leaves a `(4, 5; 24)` host graph partitioned into a `12`-vertex
triangle-free neighborhood `T` (so `G[T]` is a `(3, 5; 12)` graph) and a `12`-vertex
non-neighborhood `U` with independence number at most `3` (so `G[U]` is a `(4, 4; 12)` graph).

Inside `main` we:
1. Normalize `T` and `univ \ T` via `Equiv.Perm (Fin 24)` onto the fixed halves
   `L = {v | v.val < 12}` and `R = {v | 12 ≤ v.val}`.
2. Prove sharp internal and crossing degree bounds across both halves from `R(3,3) ≤ 6`,
   `R(3,4) ≤ 9`, `R(3,5) ≤ 14`, and `R(4,4) ≤ 18`:
   - every `v ∈ L` has `3 ≤ deg_L(v) ≤ 4`, `2 ≤ deg_R(v) ≤ 8`, and `6 ≤ deg(v) ≤ 12`;
   - every `u ∈ R` has `3 ≤ deg_R(u) ≤ 8`, `4 ≤ deg_L(u)`, and `deg(u) ≤ 13`.
3. Prove that every `(3, 3; 5)` graph is `2`-regular and hence every `(3, 4; 8)` graph has
   degree sum at least `20` (`≥ 10` edges), ruling out all `3`-regular `(3, 5; 12)` graphs
   (`deg_sum_L = 36`, `18` edges) and establishing `38 ≤ ∑ v ∈ L, deg_L(v) ≤ 48` with even
   degree sum.
4. Partition the remaining even internal degree sums `{38, 40, 42, 44, 46, 48}` on `L` into
   three balanced regimes (`H1`: `38..42`, `19..21` edges; `H2`: `44`, `22` edges;
   `H3`: `46..48`, `23..24` edges).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- Sparse `(3, 5; 12)` neighborhood regime: internal degree sum in `{38, 40, 42}` (`19` to `21` edges). -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 12)
    let R := Finset.univ.filter (fun v : Fin 24 => 12 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 3 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 4 ≤ (L.filter (G.Adj u)).card ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 38 ∨ s = 40 ∨ s = 42) →
    False

/-- Middle `(3, 5; 12)` neighborhood regime: internal degree sum `44` (`22` edges, degree sequence `3^4 4^8`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 12)
    let R := Finset.univ.filter (fun v : Fin 24 => 12 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 3 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 4 ≤ (L.filter (G.Adj u)).card ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 44 →
    False

/-- Dense `(3, 5; 12)` neighborhood regime: internal degree sum in `{46, 48}` (`23` or `24` edges). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 12)
    let R := Finset.univ.filter (fun v : Fin 24 => 12 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 3 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 4 ≤ (L.filter (G.Adj u)).card ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 46 ∨ s = 48) →
    False

lemma five_two_regular (S : SimpleGraph (Fin 5)) [DecidableRel S.Adj]
    (hTri : S.CliqueFree 3) (hInd : Sᶜ.CliqueFree 3) (x : Fin 5) :
    S.degree x = 2 := by
  have h1 := degree_lt S hTri hInd x
  have h2 := degree_lt Sᶜ hInd (by simpa using hTri : Sᶜᶜ.CliqueFree 3) x
  rw [S.degree_compl, Fintype.card_fin] at h2
  omega

private lemma degree_split_fin' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u0 x : Fin n) :
    G.degree x =
      (if G.Adj x u0 then 1 else 0) +
      ((G.neighborFinset u0).filter (G.Adj x)).card +
      ((Gᶜ.neighborFinset u0).filter (G.Adj x)).card := by
  classical
  let A := G.neighborFinset u0
  let W := Gᶜ.neighborFinset u0
  have hdis_uA : u0 ∉ A := fun h => ((G.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_uW : u0 ∉ W := fun h => ((Gᶜ.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_AW : Disjoint A W := by
    refine Finset.disjoint_left.mpr fun y hyA hyW => ?_
    exact ((Gᶜ.mem_neighborFinset u0 y).mp hyW).2 ((G.mem_neighborFinset u0 y).mp hyA)
  have hcover : insert u0 (A ∪ W) = Finset.univ := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true, A, W,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases hy : u0 = y
    · exact Or.inl hy.symm
    · by_cases hadj : G.Adj u0 y
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hy, hadj⟩)
  have hN : G.neighborFinset x = (insert u0 (A ∪ W)).filter (G.Adj x) := by
    rw [hcover]
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  have hdis_f : Disjoint (A.filter (G.Adj x)) (W.filter (G.Adj x)) :=
    Finset.disjoint_filter_filter hdis_AW
  rw [← G.card_neighborFinset_eq_degree, hN, Finset.filter_insert, Finset.filter_union]
  split_ifs with hxu
  · have hnot_f : u0 ∉ A.filter (G.Adj x) ∪ W.filter (G.Adj x) := by
      intro hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · exact hdis_uA (Finset.mem_filter.mp hm1).1
      · exact hdis_uW (Finset.mem_filter.mp hm2).1
    rw [Finset.card_insert_of_notMem hnot_f, Finset.card_union_of_disjoint hdis_f]
    dsimp only [A, W]
    omega
  · rw [Finset.card_union_of_disjoint hdis_f]
    dsimp only [A, W]
    omega

private lemma bip_sum_comm {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (A W : Finset α) :
    (∑ a ∈ A, (W.filter (G.Adj a)).card) = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
  calc ∑ a ∈ A, (W.filter (G.Adj a)).card
      = ∑ a ∈ A, ∑ w ∈ W, if G.Adj a w then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj a w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj w a then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h : G.Adj a w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w a := fun hwa => h hwa.symm
          simp [h, h']
    _ = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]

private lemma eight_degree_sum_ge_twenty (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj]
    (hTri : M.CliqueFree 3) (hInd : Mᶜ.CliqueFree 4) :
    20 ≤ ∑ v : Fin 8, M.degree v := by
  classical
  have hdeg (v : Fin 8) : 2 ≤ M.degree v ∧ M.degree v ≤ 3 := by
    have h1 := degree_lt M hTri hInd v
    have h2 := nonneighbors_lt six_works M hTri hInd v
    rw [M.degree_compl, Fintype.card_fin] at h2
    omega
  have heven := M.sum_degrees_eq_twice_card_edges
  by_contra! hlt
  have hle18 : ∑ v : Fin 8, M.degree v ≤ 18 := by omega
  have hex2 : ∃ u0 : Fin 8, M.degree u0 = 2 := by
    by_contra! hall
    have h3 : ∀ v : Fin 8, 3 ≤ M.degree v := fun v => by have := hdeg v; have := hall v; omega
    have h24 : 24 ≤ ∑ v : Fin 8, M.degree v := by
      calc 24 = ∑ _v : Fin 8, 3 := by decide
        _ ≤ ∑ v : Fin 8, M.degree v := Finset.sum_le_sum fun v _ => h3 v
    omega
  obtain ⟨u0, hu0⟩ := hex2
  let A := M.neighborFinset u0
  let W := Mᶜ.neighborFinset u0
  have hAcard : A.card = 2 := by rw [M.card_neighborFinset_eq_degree, hu0]
  have hWcard : W.card = 5 := by
    rw [Mᶜ.card_neighborFinset_eq_degree, M.degree_compl, Fintype.card_fin, hu0]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 5) (s := W) (by rw [Fintype.card_fin, hWcard])
  have hf_eq : Finset.univ.map f = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hf ⟨i, rfl⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hWcard]
  let S := M.comap f
  let eS : S ↪g M := SimpleGraph.Embedding.comap f M
  let ecS : Sᶜ ↪g Mᶜ := SimpleGraph.Embedding.complEquiv eS
  have hSTri : S.CliqueFree 3 := CliqueFree.comap eS.isContained hTri
  have hSInd : Sᶜ.CliqueFree 3 := by
    intro t ht
    have hmap := map_clique ecS ht
    apply hInd _ (hmap.insert (a := u0) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Mᶜ.mem_neighborFinset u0 (f i)).mp (hf ⟨i, rfl⟩)
  have hSdeg (i : Fin 5) : (W.filter (M.Adj (f i))).card = 2 := by
    have hreg := five_two_regular S hSTri hSInd i
    rw [← S.card_neighborFinset_eq_degree] at hreg
    have hmapW : (S.neighborFinset i).map f = W.filter (M.Adj (f i)) := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, S,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        exact ⟨hf ⟨j, rfl⟩, hij⟩
      · rintro ⟨hyW, hadj⟩
        rw [← hf_eq] at hyW
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyW
        exact ⟨j, hadj, rfl⟩
    rw [← hmapW, Finset.card_map, hreg]
  have hA_indep : ∀ a ∈ A, (A.filter (M.Adj a)).card = 0 := by
    intro a ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hab
    have hau : M.Adj u0 a := (M.mem_neighborFinset u0 a).mp ha
    have hbu : M.Adj u0 b := (M.mem_neighborFinset u0 b).mp hb
    have hne_ab : a ≠ b := hab.ne
    have hne_ua : u0 ≠ a := hau.ne
    have hne_ub : u0 ≠ b := hbu.ne
    apply hTri {u0, a, b}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hau
      · exact hbu
      · exact hau.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hbu.symm
      · exact hab.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hne_ua, hne_ub]),
        Finset.card_insert_of_notMem (by simp [hne_ab]), Finset.card_singleton]
  have hdegA : ∀ a ∈ A, M.degree a = 1 + (W.filter (M.Adj a)).card := by
    intro a ha
    have hsp := degree_split_fin' M u0 a
    have hau : M.Adj a u0 := ((M.mem_neighborFinset u0 a).mp ha).symm
    have h0 := hA_indep a ha
    change M.degree a = (if M.Adj a u0 then 1 else 0) + (A.filter (M.Adj a)).card + (W.filter (M.Adj a)).card at hsp
    rw [if_pos hau, h0] at hsp
    omega
  have hdegW : ∀ w ∈ W, M.degree w = (A.filter (M.Adj w)).card + 2 := by
    intro w hw
    rw [← hf_eq] at hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    have hsp := degree_split_fin' M u0 (f i)
    have hnot : ¬ M.Adj (f i) u0 := by
      intro hadj
      exact ((Mᶜ.mem_neighborFinset u0 (f i)).mp (hf ⟨i, rfl⟩)).2 hadj.symm
    have hw2 := hSdeg i
    change M.degree (f i) = (if M.Adj (f i) u0 then 1 else 0) + (A.filter (M.Adj (f i))).card + (W.filter (M.Adj (f i))).card at hsp
    rw [if_neg hnot, hw2] at hsp
    omega
  have hdis_uA : u0 ∉ A := fun h => ((M.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_uW : u0 ∉ W := fun h => ((Mᶜ.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_AW : Disjoint A W := by
    refine Finset.disjoint_left.mpr fun y hyA hyW => ?_
    exact ((Mᶜ.mem_neighborFinset u0 y).mp hyW).2 ((M.mem_neighborFinset u0 y).mp hyA)
  have hcover : insert u0 (A ∪ W) = Finset.univ := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true, A, W,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases hy : u0 = y
    · exact Or.inl hy.symm
    · by_cases hadj : M.Adj u0 y
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hy, hadj⟩)
  have hnot_uAW : u0 ∉ A ∪ W := fun h => (Finset.mem_union.mp h).elim hdis_uA hdis_uW
  have hsum_univ : (∑ v : Fin 8, M.degree v) =
      M.degree u0 + (∑ a ∈ A, M.degree a) + (∑ w ∈ W, M.degree w) := by
    rw [← hcover, Finset.sum_insert hnot_uAW, Finset.sum_union hdis_AW, add_assoc]
  have hsumA : (∑ a ∈ A, M.degree a) = 2 + ∑ a ∈ A, (W.filter (M.Adj a)).card := by
    calc ∑ a ∈ A, M.degree a
        = ∑ a ∈ A, (1 + (W.filter (M.Adj a)).card) := Finset.sum_congr rfl hdegA
      _ = (∑ _a ∈ A, 1) + ∑ a ∈ A, (W.filter (M.Adj a)).card := Finset.sum_add_distrib
      _ = 2 + ∑ a ∈ A, (W.filter (M.Adj a)).card := by rw [Finset.sum_const, hAcard]; rfl
  have hsumW : (∑ w ∈ W, M.degree w) = (∑ w ∈ W, (A.filter (M.Adj w)).card) + 10 := by
    calc ∑ w ∈ W, M.degree w
        = ∑ w ∈ W, ((A.filter (M.Adj w)).card + 2) := Finset.sum_congr rfl hdegW
      _ = (∑ w ∈ W, (A.filter (M.Adj w)).card) + ∑ _w ∈ W, 2 := Finset.sum_add_distrib
      _ = (∑ w ∈ W, (A.filter (M.Adj w)).card) + 10 := by rw [Finset.sum_const, hWcard]; rfl
  have hbip := bip_sum_comm M A W
  have heAW : ∑ w ∈ W, (A.filter (M.Adj w)).card ≤ 2 := by
    omega
  let bad := W.filter (fun w => 1 ≤ (A.filter (M.Adj w)).card)
  have hbad_le : bad.card ≤ 2 := by
    have h1 : bad.card ≤ ∑ w ∈ bad, (A.filter (M.Adj w)).card := by
      calc bad.card = ∑ _w ∈ bad, 1 := by simp
        _ ≤ ∑ w ∈ bad, (A.filter (M.Adj w)).card :=
          Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
    have h2 : ∑ w ∈ bad, (A.filter (M.Adj w)).card ≤ ∑ w ∈ W, (A.filter (M.Adj w)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hgood_ge : 3 ≤ (W \ bad).card := by
    have hsub : bad ⊆ W := Finset.filter_subset _ _
    have hcard : (W \ bad).card + bad.card = W.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    omega
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hgood_ge
  have hnot_clique : ¬ M.IsClique (Z : Set (Fin 8)) := fun hcl => hTri Z ⟨hcl, hZcard⟩
  unfold SimpleGraph.IsClique Set.Pairwise at hnot_clique
  push Not at hnot_clique
  obtain ⟨p, hpZ, q, hqZ, hpq_ne, hpq_nadj⟩ := hnot_clique
  have hp_good := Finset.mem_sdiff.mp (hZsub hpZ)
  have hq_good := Finset.mem_sdiff.mp (hZsub hqZ)
  have hp_noA : ∀ a ∈ A, ¬ M.Adj a p := by
    intro a ha hap
    have h1 : 1 ≤ (A.filter (M.Adj p)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hap.symm⟩⟩
    exact hp_good.2 (Finset.mem_filter.mpr ⟨hp_good.1, h1⟩)
  have hq_noA : ∀ a ∈ A, ¬ M.Adj a q := by
    intro a ha haq
    have h1 : 1 ≤ (A.filter (M.Adj q)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, haq.symm⟩⟩
    exact hq_good.2 (Finset.mem_filter.mpr ⟨hq_good.1, h1⟩)
  have hdis_Apq : Disjoint A {p, q} := by
    refine Finset.disjoint_left.mpr fun a ha hpq => ?_
    rcases Finset.mem_insert.mp hpq with rfl | hq'
    · exact Finset.disjoint_left.mp hdis_AW ha hp_good.1
    · rw [Finset.mem_singleton.mp hq'] at ha
      exact Finset.disjoint_left.mp hdis_AW ha hq_good.1
  apply hInd (A ∪ {p, q})
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rw [M.compl_adj]
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxA | rfl | rfl <;> rcases hy with hyA | rfl | rfl
    · intro hadj
      have h0 := hA_indep x hxA
      have hpos : 0 < (A.filter (M.Adj x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA, hadj⟩⟩
      omega
    · exact hp_noA x hxA
    · exact hq_noA x hxA
    · exact fun hadj => hp_noA y hyA hadj.symm
    · exact (hxy rfl).elim
    · exact hpq_nadj
    · exact fun hadj => hq_noA y hyA hadj.symm
    · exact fun hadj => hpq_nadj hadj.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_union_of_disjoint hdis_Apq, hAcard,
      Finset.card_insert_of_notMem (by simp [hpq_ne]), Finset.card_singleton]

private lemma twelve_degree_sum_ge_thirtyeight (Q : SimpleGraph (Fin 12)) [DecidableRel Q.Adj]
    (hTri : Q.CliqueFree 3) (hInd : Qᶜ.CliqueFree 5) :
    38 ≤ ∑ v : Fin 12, Q.degree v := by
  classical
  have hdeg (v : Fin 12) : 3 ≤ Q.degree v ∧ Q.degree v ≤ 4 := by
    have h1 := degree_lt Q hTri hInd v
    have h2 := nonneighbors_lt nine_works Q hTri hInd v
    rw [Q.degree_compl, Fintype.card_fin] at h2
    omega
  have heven := Q.sum_degrees_eq_twice_card_edges
  have hge36 : 36 ≤ ∑ v : Fin 12, Q.degree v := by
    calc 36 = ∑ _v : Fin 12, 3 := by decide
      _ ≤ ∑ v : Fin 12, Q.degree v := Finset.sum_le_sum fun v _ => (hdeg v).1
  by_contra! hlt
  have heq36 : ∑ v : Fin 12, Q.degree v = 36 := by omega
  have hall3 (v : Fin 12) : Q.degree v = 3 := by
    by_contra hne
    have h4 : 4 ≤ Q.degree v := by have := hdeg v; omega
    have hgt : 36 < ∑ x : Fin 12, Q.degree x := by
      have hsub := Finset.sum_erase_add (s := Finset.univ) (f := fun x : Fin 12 => Q.degree x)
        (Finset.mem_univ v)
      have herase : 33 ≤ ∑ x ∈ Finset.univ.erase v, Q.degree x := by
        have hcard_er : (Finset.univ.erase v).card = 11 := by simp
        calc 33 = ∑ _x ∈ Finset.univ.erase v, 3 := by rw [Finset.sum_const, hcard_er]; rfl
          _ ≤ ∑ x ∈ Finset.univ.erase v, Q.degree x :=
            Finset.sum_le_sum fun x _ => (hdeg x).1
      omega
    omega
  let u0 : Fin 12 := 0
  let A := Q.neighborFinset u0
  let W := Qᶜ.neighborFinset u0
  have hAcard : A.card = 3 := by rw [Q.card_neighborFinset_eq_degree, hall3 u0]
  have hWcard : W.card = 8 := by
    rw [Qᶜ.card_neighborFinset_eq_degree, Q.degree_compl, Fintype.card_fin, hall3 u0]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 8) (s := W) (by rw [Fintype.card_fin, hWcard])
  have hf_eq : Finset.univ.map f = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hf ⟨i, rfl⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hWcard]
  let M := Q.comap f
  let eM : M ↪g Q := SimpleGraph.Embedding.comap f Q
  let ecM : Mᶜ ↪g Qᶜ := SimpleGraph.Embedding.complEquiv eM
  have hMTri : M.CliqueFree 3 := CliqueFree.comap eM.isContained hTri
  have hMInd : Mᶜ.CliqueFree 4 := by
    intro t ht
    have hmap := map_clique ecM ht
    apply hInd _ (hmap.insert (a := u0) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Qᶜ.mem_neighborFinset u0 (f i)).mp (hf ⟨i, rfl⟩)
  have hMge20 := eight_degree_sum_ge_twenty M hMTri hMInd
  have hA_indep : ∀ a ∈ A, (A.filter (Q.Adj a)).card = 0 := by
    intro a ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hab
    have hau : Q.Adj u0 a := (Q.mem_neighborFinset u0 a).mp ha
    have hbu : Q.Adj u0 b := (Q.mem_neighborFinset u0 b).mp hb
    apply hTri {u0, a, b}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hau
      · exact hbu
      · exact hau.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hbu.symm
      · exact hab.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne]),
        Finset.card_insert_of_notMem (by simp [hab.ne]), Finset.card_singleton]
  have hW_degA : ∀ a ∈ A, (W.filter (Q.Adj a)).card = 2 := by
    intro a ha
    have hsp := degree_split_fin' Q u0 a
    have hau : Q.Adj a u0 := ((Q.mem_neighborFinset u0 a).mp ha).symm
    have h0 := hA_indep a ha
    change Q.degree a = (if Q.Adj a u0 then 1 else 0) + (A.filter (Q.Adj a)).card + (W.filter (Q.Adj a)).card at hsp
    rw [hall3 a, if_pos hau, h0] at hsp
    omega
  have heAW : ∑ w ∈ W, (A.filter (Q.Adj w)).card = 6 := by
    rw [← bip_sum_comm Q A W]
    calc ∑ a ∈ A, (W.filter (Q.Adj a)).card
        = ∑ _a ∈ A, 2 := Finset.sum_congr rfl hW_degA
      _ = 6 := by rw [Finset.sum_const, hAcard]; rfl
  have hMdeg (i : Fin 8) : (W.filter (Q.Adj (f i))).card = M.degree i := by
    rw [← M.card_neighborFinset_eq_degree]
    have hmapW : (M.neighborFinset i).map f = W.filter (Q.Adj (f i)) := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, M,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        exact ⟨hf ⟨j, rfl⟩, hij⟩
      · rintro ⟨hyW, hadj⟩
        rw [← hf_eq] at hyW
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyW
        exact ⟨j, hadj, rfl⟩
    rw [← hmapW, Finset.card_map]
  have hsumW : ∑ i : Fin 8, (A.filter (Q.Adj (f i))).card + ∑ i : Fin 8, M.degree i = 24 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin 8, ((A.filter (Q.Adj (f i))).card + M.degree i)
        = ∑ i : Fin 8, Q.degree (f i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsp := degree_split_fin' Q u0 (f i)
          have hnot : ¬ Q.Adj (f i) u0 := fun hadj =>
            ((Qᶜ.mem_neighborFinset u0 (f i)).mp (hf ⟨i, rfl⟩)).2 hadj.symm
          change Q.degree (f i) = (if Q.Adj (f i) u0 then 1 else 0) +
            (A.filter (Q.Adj (f i))).card + (W.filter (Q.Adj (f i))).card at hsp
          rw [if_neg hnot, hMdeg i] at hsp
          omega
      _ = ∑ _i : Fin 8, 3 := Finset.sum_congr rfl fun i _ => hall3 (f i)
      _ = 24 := by decide
  have heAW' : ∑ i : Fin 8, (A.filter (Q.Adj (f i))).card = 6 := by
    rw [← heAW, ← hf_eq, Finset.sum_map]
  omega

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1.H3 := by
  classical
  intro h1 h2 h3 H0 hK4_0 hI5_0 T hT
  by_contra hcontra
  have noTri0 : ∀ S ⊆ T, ¬ H0.IsNClique 3 S := fun S hS hs => hcontra (Or.inl ⟨S, hS, hs⟩)
  have out0 : ∀ S, Disjoint S T → ¬ H0ᶜ.IsNClique 4 S :=
    fun S hd hs => hcontra (Or.inr ⟨S, hd, hs⟩)
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 12)
  let R := Finset.univ.filter (fun v : Fin 24 => 12 ≤ v.val)
  have hL_card : L.card = 12 := by decide
  have hTc_card : (Finset.univ.filter (fun v : Fin 24 => v ∉ T)).card = 12 := by
    have h1' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24))) (p := (· ∈ T))
    have h2' : (Finset.univ.filter (fun v : Fin 24 => v ∈ T)) = T := by ext v; simp
    rw [h2', hT, Finset.card_univ, Fintype.card_fin] at h1'
    omega
  have hLc_card : (Finset.univ.filter (fun v : Fin 24 => ¬ v.val < 12)).card = 12 := by decide
  have eL_card : Fintype.card {v : Fin 24 // v.val < 12} = Fintype.card {v : Fin 24 // v ∈ T} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hL_card]
    have : Finset.univ.filter (fun v : Fin 24 => v ∈ T) = T := by ext v; simp
    rw [this, hT]
  have eR_card : Fintype.card {v : Fin 24 // ¬ v.val < 12} = Fintype.card {v : Fin 24 // v ∉ T} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hLc_card, hTc_card]
  let eL := Fintype.equivOfCardEq eL_card
  let eR := Fintype.equivOfCardEq eR_card
  let σ : Fin 24 ≃ Fin 24 :=
    (Equiv.sumCompl (fun v : Fin 24 => v.val < 12)).symm.trans
      ((eL.sumCongr eR).trans (Equiv.sumCompl (fun v : Fin 24 => v ∈ T)))
  have hσ_mem (v : Fin 24) : σ v ∈ T ↔ v.val < 12 := by
    dsimp [σ]
    by_cases hv : v.val < 12
    · simp [hv, (eL ⟨v, hv⟩).2]
    · simp [hv, (eR ⟨v, hv⟩).2]
  let G := H0.comap σ
  let embG : G ↪g H0 := SimpleGraph.Embedding.comap σ.toEmbedding H0
  let embGc : Gᶜ ↪g H0ᶜ := SimpleGraph.Embedding.complEquiv embG
  have hK4 : G.CliqueFree 4 := CliqueFree.comap embG.isContained hK4_0
  have hI5 : Gᶜ.CliqueFree 5 := CliqueFree.comap embGc.isContained hI5_0
  have noTriL : ∀ S ⊆ L, ¬ G.IsNClique 3 S := by
    intro S hSL hs
    apply noTri0 (S.map σ.toEmbedding)
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (hσ_mem v).mpr (Finset.mem_filter.mp (hSL hv)).2
    · exact map_clique embG hs
  have outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S := by
    intro S hSR hs
    apply out0 (S.map σ.toEmbedding)
    · refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hxS
      have hv12 : 12 ≤ v.val := (Finset.mem_filter.mp (hSR hv)).2
      have hvlt : v.val < 12 := (hσ_mem v).mp hxT
      omega
    · exact map_clique embGc hs
  let embL : Fin 12 ↪ Fin 24 := Fin.castAddEmb 12
  let embR : Fin 12 ↪ Fin 24 := Fin.natAddEmb 12
  have hmapL : Finset.univ.map embL = L := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, L, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hv
      exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  have hmapR : Finset.univ.map embR = R := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, R, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      change 12 ≤ 12 + i.val
      omega
    · intro hv
      refine ⟨⟨v.val - 12, by omega⟩, Fin.ext ?_⟩
      change 12 + (v.val - 12) = v.val
      omega
  let Q := G.comap embL
  let eqL : Q ↪g G := SimpleGraph.Embedding.comap embL G
  let eqLc : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqL
  have hQTri : Q.CliqueFree 3 := by
    intro t ht
    apply noTriL (t.map embL)
    · rw [← hmapL]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · exact map_clique eqL ht
  have hQInd : Qᶜ.CliqueFree 5 := CliqueFree.comap eqLc.isContained hI5
  have hQdeg_eq (i : Fin 12) : (L.filter (G.Adj (embL i))).card = Q.degree i := by
    rw [← Q.card_neighborFinset_eq_degree]
    have hm : (Q.neighborFinset i).map embL = L.filter (G.Adj (embL i)) := by
      ext v
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        rw [← hmapL]
        exact ⟨Finset.mem_map_of_mem embL (Finset.mem_univ j), hij⟩
      · rintro ⟨hvL, hadj⟩
        rw [← hmapL] at hvL
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvL
        exact ⟨j, hadj, rfl⟩
    rw [← hm, Finset.card_map]
  have hdegL : ∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4 := by
    intro v hv
    rw [← hmapL] at hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    rw [hQdeg_eq i]
    have h1' := degree_lt Q hQTri hQInd i
    have h2' := nonneighbors_lt nine_works Q hQTri hQInd i
    rw [Q.degree_compl, Fintype.card_fin] at h2'
    omega
  let P := G.comap embR
  let eqR : P ↪g G := SimpleGraph.Embedding.comap embR G
  let eqRc : Pᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqR
  have hPK4 : P.CliqueFree 4 := CliqueFree.comap eqR.isContained hK4
  have hPI4 : Pᶜ.CliqueFree 4 := by
    intro t ht
    apply outR (t.map embR)
    · rw [← hmapR]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · exact map_clique eqRc ht
  have hPdeg_eq (i : Fin 12) : (R.filter (G.Adj (embR i))).card = P.degree i := by
    rw [← P.card_neighborFinset_eq_degree]
    have hm : (P.neighborFinset i).map embR = R.filter (G.Adj (embR i)) := by
      ext v
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, P,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        rw [← hmapR]
        exact ⟨Finset.mem_map_of_mem embR (Finset.mem_univ j), hij⟩
      · rintro ⟨hvR, hadj⟩
        rw [← hmapR] at hvR
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvR
        exact ⟨j, hadj, rfl⟩
    rw [← hm, Finset.card_map]
  have hdegR : ∀ u ∈ R, 3 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8 := by
    intro u hu
    rw [← hmapR] at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    rw [hPdeg_eq i]
    have nine_sym := (IsGraphRamsey.symm 9 3 4).mp nine_works
    have h1' := nonneighbors_lt nine_sym P hPK4 hPI4 i
    have h2' := nonneighbors_lt nine_sym Pᶜ hPI4 (by simpa using hPK4 : Pᶜᶜ.CliqueFree 4) i
    rw [P.degree_compl, Fintype.card_fin] at h1'
    rw [Pᶜ.degree_compl, P.degree_compl, Fintype.card_fin] at h2'
    omega
  have hdisLR : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
    have h1' := (Finset.mem_filter.mp hvL).2
    have h2' := (Finset.mem_filter.mp hvR).2
    omega
  have hunivLR : L ∪ R = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]
    omega
  have hdeg_total (v : Fin 24) :
      G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hm : G.neighborFinset v = (L ∪ R).filter (G.Adj v) := by
      rw [hunivLR]
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    rw [hm, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisLR)]
  have hG_deg_bounds (v : Fin 24) : 6 ≤ G.degree v ∧ G.degree v ≤ 13 := by
    have hlo := nonneighbors_lt eighteen_works G hK4 hI5 v
    have hhi := nonneighbors_lt ((IsGraphRamsey.symm 14 3 5).mp fourteen_works)
      Gᶜ hI5 (by simpa using hK4 : Gᶜᶜ.CliqueFree 4) v
    rw [G.degree_compl, Fintype.card_fin] at hlo
    rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hhi
    omega
  have hcrossL : ∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v := by
    intro v hv
    have hdL := hdegL v hv
    have hdT := hdeg_total v
    have hgb := hG_deg_bounds v
    have hle8 : (R.filter (G.Adj v)).card ≤ 8 := by
      by_contra! h9
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 9) (s := R.filter (G.Adj v)) (by rw [Fintype.card_fin]; omega)
      let N9 := G.comap f
      let e9 : N9 ↪g G := SimpleGraph.Embedding.comap f G
      let ec9 : N9ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e9
      apply nine_works N9
      refine ⟨?_, ?_⟩
      · intro S hS
        have hm := map_clique e9 hS
        apply hK4 _ (hm.insert (a := v) ?_)
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
      · intro S hS
        apply outR (S.map f)
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).1
        · exact map_clique ec9 hS
    exact ⟨by omega, hle8, hgb.1⟩
  have hcrossR : ∀ u ∈ R, 4 ≤ (L.filter (G.Adj u)).card ∧ G.degree u ≤ 13 := by
    intro u hu
    have hgb := hG_deg_bounds u
    refine ⟨?_, hgb.2⟩
    by_contra! hlt4
    have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := G.Adj u)
    have h9 : 9 ≤ (L.filter (fun v => ¬ G.Adj u v)).card := by omega
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin 9) (s := L.filter (fun v => ¬ G.Adj u v)) (by simpa using h9)
    let M9 := G.comap f
    let e9 : M9 ↪g G := SimpleGraph.Embedding.comap f G
    let ec9 : M9ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e9
    apply nine_works M9
    refine ⟨?_, ?_⟩
    · intro S hS
      apply noTriL (S.map f)
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).1
      · exact map_clique e9 hS
    · intro S hS
      have hm := map_clique ec9 hS
      apply hI5 _ (hm.insert (a := u) ?_)
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      have hmem := Finset.mem_filter.mp (hf ⟨i, rfl⟩)
      have hne : u ≠ f i := by
        intro heq
        rw [← heq] at hmem
        exact Finset.disjoint_left.mp hdisLR hmem.1 hu
      exact (G.compl_adj u (f i)).mpr ⟨hne, hmem.2⟩
  have hsumL_eq : (∑ v ∈ L, (L.filter (G.Adj v)).card) = ∑ i : Fin 12, Q.degree i := by
    rw [← hmapL, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hQdeg_eq i
  have hge38 : 38 ≤ ∑ v ∈ L, (L.filter (G.Adj v)).card := by
    rw [hsumL_eq]
    exact twelve_degree_sum_ge_thirtyeight Q hQTri hQInd
  have hle48 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 48 := by
    calc ∑ v ∈ L, (L.filter (G.Adj v)).card
        ≤ ∑ _v ∈ L, 4 := Finset.sum_le_sum fun v hv => (hdegL v hv).2
      _ = 48 := by rw [Finset.sum_const, hL_card]; rfl
  have hevenL : ∑ v ∈ L, (L.filter (G.Adj v)).card = 2 * Q.edgeFinset.card := by
    rw [hsumL_eq]
    exact Q.sum_degrees_eq_twice_card_edges
  let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
  have hcases : (s = 38 ∨ s = 40 ∨ s = 42) ∨ s = 44 ∨ (s = 46 ∨ s = 48) := by
    dsimp only [s]
    omega
  rcases hcases with hc1 | hc2 | hc3
  · exact @h1 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc1
  · exact @h2 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc2
  · exact @h3 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc3

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1
