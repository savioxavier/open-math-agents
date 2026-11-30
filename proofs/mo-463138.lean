import OMAStatements.S_mo_463138

open Set Matroid Function
open scoped BigOperators

namespace OMA.MatroidParity

noncomputable def rankZ {α : Type} (M : Matroid α) (S : Set α) : ℤ :=
  (M.eRk S).toNat

theorem finiteRank {α : Type} (M : Matroid α) {S : Set α} (h : S.Finite) :
    M.eRk S ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr h) (M.eRk_le_encard S)

theorem rankBasis {α : Type} {M : Matroid α} {S B : Set α}
    (h : M.IsBasis' B S) : rankZ M S = B.ncard := by
  rw [rankZ, ← h.encard_eq_eRk, Set.ncard_def]

theorem rankMono {α : Type} {M : Matroid α} {S T : Set α}
    (h : S ⊆ T) (hf : T.Finite) : rankZ M S ≤ rankZ M T := by
  unfold rankZ
  exact_mod_cast ENat.toNat_le_toNat (M.eRk_mono h) (finiteRank M hf)

theorem rankContract {α : Type} {M : Matroid α} {S T : Set α}
    (hs : S.Finite) (ht : T.Finite) (hd : Disjoint S T)
    (hg : S ∪ T ⊆ M.E) :
    rankZ (M ／ S) T + rankZ M S = rankZ M (S ∪ T) := by
  obtain ⟨B, hB⟩ := M.exists_isBasis S (subset_union_left.trans hg)
  obtain ⟨C, hC, hBC⟩ := hB.indep.subset_isBasis_of_subset
    (hB.subset.trans subset_union_left) hg
  have hi := hB.inter_eq_of_subset_indep hBC hC.indep
  have hc : C \ S ∪ B = C := by rw [← hi]; tauto_set
  have hst : (S ∪ T) \ S = T := by
    have := disjoint_left.1 hd
    tauto_set
  have hCt := hC.contract_isBasis hB (hc.symm ▸ hC.indep)
  rw [hst] at hCt
  rw [rankBasis hCt.isBasis', rankBasis hB.isBasis', rankBasis hC.isBasis']
  have hdis : Disjoint (C \ S) B := disjoint_sdiff_left.mono_right hB.subset
  have hcard := Set.ncard_union_eq hdis
    ((hs.union ht).subset (sdiff_subset.trans hC.subset)) (hs.subset hB.subset)
  rw [hc] at hcard
  exact_mod_cast hcard.symm

theorem rankRestrict {α : Type} (M : Matroid α) {S T : Set α} (h : T ⊆ S) :
    rankZ (M ↾ S) T = rankZ M T := by
  simp [rankZ, Matroid.restrict_eRk_eq M h]

theorem rankDual {α : Type} {M : Matroid α} {S : Set α}
    (h : S ⊆ M.E) (hf : M.E.Finite) :
    rankZ M✶ S + rankZ M M.E = rankZ M (M.E \ S) + S.ncard := by
  have hh := congrArg ENat.toNat (M.eRk_dual_add_eRank S h)
  rw [← Matroid.eRk_ground] at hh
  rw [ENat.toNat_add (finiteRank _ (hf.subset h)) (finiteRank _ hf),
    ENat.toNat_add (finiteRank _ (hf.subset sdiff_subset)) (Set.encard_ne_top_iff.mpr (hf.subset h))] at hh
  unfold rankZ
  rw [Set.ncard_def]
  exact_mod_cast hh



theorem rankNonneg {α : Type} (M : Matroid α) (S : Set α) :
    0 ≤ rankZ M S := Int.natCast_nonneg _

theorem rankEmpty {α : Type} (M : Matroid α) : rankZ M ∅ = 0 := by
  simp [rankZ]

theorem rankIndep {α : Type} {M : Matroid α} {S : Set α} (h : M.Indep S) :
    rankZ M S = S.ncard := rankBasis h.isBasis_self.isBasis'

theorem rankSubmod {α : Type} (M : Matroid α) {S T : Set α} (hs : S.Finite) (ht : T.Finite) :
    rankZ M (S ∩ T) + rankZ M (S ∪ T) ≤ rankZ M S + rankZ M T := by
  have h := ENat.toNat_le_toNat (M.eRk_submod S T)
    (by simp [finiteRank M hs, finiteRank M ht])
  rw [ENat.toNat_add (finiteRank M (hs.subset inter_subset_left)) (finiteRank M (hs.union ht)),
    ENat.toNat_add (finiteRank M hs) (finiteRank M ht)] at h
  unfold rankZ
  exact_mod_cast h

theorem joinBases {α : Type} {M : Matroid α} {S B C : Set α}
    (hB : M.IsBasis B S) (hC : (M ／ S).IsBase C) : M.IsBase (C ∪ B) := by
  have hI := (hB.contract_indep_iff.1 hC.indep).1
  obtain ⟨A, hA, hsub⟩ := hI.exists_isBase_superset
  have heq := hB.inter_eq_of_subset_indep (subset_union_right.trans hsub) hA.indep
  have hsplit : A \ S ∪ B = A := by rw [← heq]; tauto_set
  have hAb := hA.isBasis_ground.contract_isBasis hB (hsplit.symm ▸ hA.indep)
  have hAb' : (M ／ S).IsBase (A \ S) := by
    apply Matroid.isBasis_ground_iff.1
    simpa [Matroid.contract_ground] using hAb
  have hCs : C ⊆ A \ S := by
    have hc := hC.subset_ground
    rw [Matroid.contract_ground] at hc
    exact Set.subset_sdiff.2 ⟨subset_union_left.trans hsub, (Set.subset_sdiff.1 hc).2⟩
  rw [← hC.eq_of_subset_indep hAb'.indep hCs] at hsplit
  exact hsplit.symm ▸ hA

theorem baseOfRank {α : Type} {M : Matroid α} {B : Set α} (hb : M.Indep B)
    (hfin : M.E.Finite) (h : rankZ M M.E = B.ncard) : M.IsBase B := by
  obtain ⟨C, hC, hBC⟩ := hb.exists_isBase_superset
  have hh := rankBasis hC.isBasis_ground.isBasis'
  have hcf := hfin.subset hC.subset_ground
  have he : B = C := Set.eq_of_subset_of_ncard_le hBC (by omega) hcf
  simpa [he] using hC
-- Finite base packing, by splitting at a proper tight set.
set_option maxHeartbeats 4000000 in
theorem packBases {α ι : Type} [Fintype ι] (F : Set α) (hf : F.Finite)
    (M : ι → Matroid α) (hg : ∀ i, (M i).E = F)
    (hr : ∀ S ⊆ F, ∑ i, (rankZ (M i) F - rankZ (M i) S) ≤ (F \ S).ncard) :
    ∃ B : ι → Set α, (∀ i, (M i).IsBase (B i)) ∧ Pairwise (Disjoint on B) := by
  classical
  by_cases hz : ∀ i, rankZ (M i) F = 0
  · refine ⟨fun _ => ∅, ?_, fun i j _ => by simp⟩
    intro i
    obtain ⟨B, hb⟩ := (M i).exists_isBase
    have hB : B.Finite := hf.subset (hg i ▸ hb.subset_ground)
    have hh := rankBasis hb.isBasis_ground.isBasis'
    rw [hg, hz] at hh
    simpa [(Set.ncard_eq_zero hB).1 (by exact_mod_cast hh.symm)] using hb
  by_cases tight : ∃ S ⊆ F, S.Nonempty ∧ S ≠ F ∧
      ∑ i, (rankZ (M i) F - rankZ (M i) S) = (F \ S).ncard
  · obtain ⟨S, hSF, hs, hsF, heq⟩ := tight
    have hfs := hf.subset hSF
    have hfd := hf.subset (sdiff_subset : F \ S ⊆ F)
    have hleft (U : Set α) (hUS : U ⊆ S) :
        ∑ i, (rankZ (M i ↾ S) S - rankZ (M i ↾ S) U) ≤ (S \ U).ncard := by
      simp_rw [rankRestrict _ (Subset.rfl : S ⊆ S), rankRestrict _ hUS]
      have horig := hr U (hUS.trans hSF)
      have hdis : Disjoint (F \ S) (S \ U) := disjoint_sdiff_left.mono_right sdiff_subset
      have hu : F \ S ∪ (S \ U) = F \ U := by tauto_set
      have hcard := Set.ncard_union_eq hdis hfd (hfs.subset sdiff_subset)
      rw [hu] at hcard
      have hh : (↑((F \ U).ncard) : ℤ) = (F \ S).ncard + (S \ U).ncard := by
        exact_mod_cast hcard
      simp only [Finset.sum_sub_distrib] at *
      omega
    have hright (U : Set α) (hUF : U ⊆ F \ S) :
        ∑ i, (rankZ (M i ／ S) (F \ S) - rankZ (M i ／ S) U) ≤ ((F \ S) \ U).ncard := by
      have hcover : S ∪ (F \ S) = F := by tauto_set
      have hcut : F \ (S ∪ U) = (F \ S) \ U := by tauto_set
      have hU : S ∪ U ⊆ F := union_subset hSF (hUF.trans sdiff_subset)
      have horig := hr (S ∪ U) hU
      rw [hcut] at horig
      convert horig using 1
      apply Finset.sum_congr rfl
      intro i _
      have ha := rankContract (M := M i) hfs hfd disjoint_sdiff_right
        (by rw [hcover, hg])
      have hb := rankContract (M := M i) hfs (hfd.subset hUF)
        (disjoint_sdiff_right.mono_right hUF) (by rwa [hg])
      rw [hcover] at ha
      linarith
    obtain ⟨L, hL, hLd⟩ := packBases S hfs (fun i => M i ↾ S)
      (fun i => Matroid.restrict_ground_eq) hleft
    obtain ⟨R, hR, hRd⟩ := packBases (F \ S) hfd (fun i => M i ／ S)
      (fun i => by rw [Matroid.contract_ground, hg]) hright
    have hLs i : L i ⊆ S := (hL i).subset_ground
    have hRs i : R i ⊆ F \ S := by simpa [hg] using (hR i).subset_ground
    refine ⟨fun i => R i ∪ L i, ?_, ?_⟩
    · intro i
      have hl := (Matroid.isBase_restrict_iff (show S ⊆ (M i).E by rwa [hg])).1 (hL i)
      exact joinBases hl (hR i)
    · intro i j hij
      exact disjoint_union_left.2 ⟨disjoint_union_right.2
        ⟨hRd hij, disjoint_sdiff_left.mono (hRs i) (hLs j)⟩,
        disjoint_union_right.2 ⟨disjoint_sdiff_right.mono (hLs i) (hRs j), hLd hij⟩⟩
  · push_neg at hz tight
    obtain ⟨i, hi⟩ := hz
    obtain ⟨A, hA⟩ := (M i).exists_isBase
    have hAn : A.Nonempty := by
      by_contra! h
      have hh := rankBasis hA.isBasis_ground.isBasis'
      rw [hg, h, Set.ncard_empty, Nat.cast_zero] at hh
      exact hi hh
    obtain ⟨e, heA⟩ := hAn
    have he : e ∈ F := hg i ▸ hA.subset_ground heA
    let D := F \ ({e} : Set α)
    have hd : D.Finite := hf.subset sdiff_subset
    have heD : e ∉ D := by simp [D]
    have hcover : ({e} : Set α) ∪ D = F := by
      ext x
      by_cases hx : x = e <;> simp [D, hx, he]
    have heI : (M i).Indep ({e} : Set α) := hA.indep.subset (singleton_subset_iff.mpr heA)
    have hone : rankZ (M i) {e} = 1 := by simpa using rankIndep heI
    let N (j : ι) := if j = i then M j ／ ({e} : Set α) else M j ↾ D
    have hNg (j : ι) : (N j).E = D := by
      by_cases hji : j = i <;> simp [N, hji, D, Matroid.contract_ground, hg]
    have hDne : D ≠ F := fun h => heD (h ▸ he)
    have hdi (U : Set α) (hU : U ⊆ D) :
        rankZ (N i) U = rankZ (M i) (insert e U) - 1 := by
      have hu : Disjoint ({e} : Set α) U := disjoint_singleton_left.mpr (fun h => heD (hU h))
      have h := rankContract (M := M i) (finite_singleton e) (hd.subset hU) hu
        (by rw [hg]; exact union_subset (singleton_subset_iff.mpr he) (hU.trans sdiff_subset))
      rw [hone, singleton_union] at h
      simpa [N, eq_sub_iff_add_eq] using h
    have hins : insert e D = F := by simpa [singleton_union] using hcover
    have htotali : rankZ (N i) D = rankZ (M i) F - 1 := by rw [hdi D Subset.rfl, hins]
    have htotal (j : ι) (hji : j ≠ i) : rankZ (N j) D = rankZ (M j) F := by
      rw [show N j = M j ↾ D by simp [N, hji], rankRestrict _ Subset.rfl]
      have hn : ∀ a : ι, 0 ≤ rankZ (M a) F - rankZ (M a) D :=
        fun a => sub_nonneg.mpr (rankMono sdiff_subset hf)
      have hsum := hr D sdiff_subset
      have hsingle : F \ D = {e} := by
        ext x
        by_cases hx : x = e <;> simp [D, hx, he]
      rw [hsingle, Set.ncard_singleton, Nat.cast_one] at hsum
      have hterm (a : ι) := Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ a)
      by_cases he' : D.Nonempty
      · have hlt := lt_of_le_of_ne hsum (by simpa [hsingle] using tight D sdiff_subset he' hDne)
        linarith [hterm j, hn j]
      · rw [Set.not_nonempty_iff_eq_empty] at he'
        have hi' : rankZ (M i) F - rankZ (M i) D = 1 := by
          rw [he', rankEmpty, sub_zero]
          have hEq : F = ({e} : Set α) := by simpa [he'] using hcover.symm
          rwa [hEq]
        have hj := Finset.sum_erase_add Finset.univ
          (fun a => rankZ (M a) F - rankZ (M a) D) (Finset.mem_univ i)
        have hj' := Finset.single_le_sum (s := Finset.univ.erase i) (fun b _ => hn b)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        linarith [hn j]
    have hnew (U : Set α) (hU : U ⊆ D) :
        ∑ j, (rankZ (N j) D - rankZ (N j) U) ≤ (D \ U).ncard := by
      have hUF : U ⊆ F := hU.trans sdiff_subset
      have hsum := hr U hUF
      have hsumle :
          ∑ j, (rankZ (N j) D - rankZ (N j) U) ≤
          ∑ j, (rankZ (M j) F - rankZ (M j) U) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst j
          rw [htotali, hdi U hU]
          have h := rankMono (M := M i) (subset_insert e U) ((hd.subset hU).insert e)
          linarith
        · rw [htotal j hj, show N j = M j ↾ D by simp [N, hj], rankRestrict _ hU]
      have hcard : (↑((F \ U).ncard) : ℤ) = (D \ U).ncard + 1 := by
        have hEq : F \ U = insert e (D \ U) := by
          have heU : e ∉ U := fun hm => heD (hU hm)
          rw [← hcover, singleton_union]
          ext x
          simp only [mem_sdiff, mem_insert_iff]
          constructor
          · rintro ⟨hxe | hxd, hxu⟩
            · exact Or.inl hxe
            · exact Or.inr ⟨hxd, hxu⟩
          · rintro (rfl | ⟨hxd, hxu⟩)
            · exact ⟨Or.inl rfl, heU⟩
            · exact ⟨Or.inr hxd, hxu⟩
        rw [hEq, Set.ncard_insert_of_notMem (notMem_subset sdiff_subset heD)
          (hd.subset sdiff_subset)]
        push_cast
        rfl
      by_cases hUn : U.Nonempty
      · have hlt := lt_of_le_of_ne hsum (tight U hUF hUn
          (fun h => hDne (Subset.antisymm sdiff_subset (h ▸ hU))))
        omega
      · rw [Set.not_nonempty_iff_eq_empty] at hUn
        subst U
        simp only [rankEmpty, sub_zero, sdiff_empty] at hsum ⊢
        simp only [sdiff_empty] at hcard
        have hsumEq : ∑ j, rankZ (N j) D = (∑ j, rankZ (M j) F) - 1 := by
          have heq : (∑ j ∈ Finset.univ.erase i, rankZ (N j) D) =
              ∑ j ∈ Finset.univ.erase i, rankZ (M j) F :=
            Finset.sum_congr rfl (fun j hj => htotal j (Finset.ne_of_mem_erase hj))
          have hN := Finset.sum_erase_add Finset.univ (fun j => rankZ (N j) D) (Finset.mem_univ i)
          have hM := Finset.sum_erase_add Finset.univ (fun j => rankZ (M j) F) (Finset.mem_univ i)
          linarith
        omega
    obtain ⟨B, hB, hBd⟩ := packBases D hd N hNg hnew
    have hBs j : B j ⊆ D := hNg j ▸ (hB j).subset_ground
    refine ⟨fun j => if j = i then insert e (B j) else B j, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        have hbi : (M i ／ ({e} : Set α)).IsBase (B i) := by simpa [N] using hB i
        have h := heI.union_isBasis_union_of_contract_isBasis hbi.isBasis_ground
        rw [Matroid.contract_ground, hg] at h
        have hEq : D ∪ ({e} : Set α) = (M i).E := by rw [union_comm, hcover, hg]
        rw [hEq] at h
        simpa [union_singleton] using h
      · simp only [if_neg hj]
        have hb : (M j ↾ D).IsBase (B j) := by simpa [N, hj] using hB j
        apply baseOfRank hb.indep.of_restrict (by rwa [hg])
        have h1 := rankBasis (hB j).isBasis_ground.isBasis'
        rwa [hNg, htotal j hj, ← hg j] at h1
    · intro a b hab
      change Disjoint (if a = i then insert e (B a) else B a)
        (if b = i then insert e (B b) else B b)
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact False.elim (hab (ha.trans hb.symm))
      · simp only [ha, hb, if_true, if_false]
        exact disjoint_insert_left.2 ⟨fun h => heD (hBs b h), hBd (fun h => hab (ha.trans h))⟩
      · simp only [ha, hb, if_true, if_false]
        exact disjoint_insert_right.2 ⟨fun h => heD (hBs a h), hBd (fun h => hab (h.trans hb.symm))⟩
      · simpa [ha, hb] using hBd hab
termination_by F.ncard
decreasing_by
  · exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hSF hsF) hf
  · obtain ⟨x, hx⟩ := hs
    exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne sdiff_subset
      (fun h => (show x ∈ F \ S by rw [h]; exact hSF hx).2 hx)) hf
  · exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne sdiff_subset hDne) hf

end OMA.MatroidParity








namespace OMA.MatroidParity

theorem rankDeficit {α ι : Type} [Fintype ι] (M : Matroid α) (A : ι → Set α)
    (hAf : ∀ i, (A i).Finite) (hAi : M.Indep (⋃ i, A i))
    (hAd : Pairwise (Disjoint on A)) (T : Set α) (hTf : T.Finite) :
    ∑ i, (rankZ M T + rankZ M (A i) - rankZ M (T ∪ A i)) ≤ rankZ M T := by
  classical
  have step (s : Finset ι) :
      ∑ i ∈ s, (rankZ M T + rankZ M (A i) - rankZ M (T ∪ A i)) ≤
        rankZ M T + rankZ M (⋃ i ∈ s, A i) - rankZ M (T ∪ ⋃ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simp [rankEmpty]
    | @insert i s hi ih =>
      let U : Set α := ⋃ j ∈ s, A j
      have hUf : U.Finite := s.finite_toSet.biUnion (fun j _ => hAf j)
      have hunion : (⋃ j ∈ insert i s, A j) = A i ∪ U := by
        ext x
        simp [U, Finset.mem_insert, or_and_right, exists_or, eq_comm]
      have hdu : Disjoint (A i) U := by
        apply Set.disjoint_left.2
        intro x hx hxU
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hxU
        have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
        exact Set.disjoint_left.1 (hAd hij) hx hxj
      have hsub : A i ∪ U ⊆ ⋃ j, A j := by
        apply union_subset (Set.subset_iUnion A i)
        intro x hx
        obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion.2 ⟨j, hxj⟩
      have hI := hAi.subset hsub
      have hcard : rankZ M (A i ∪ U) = rankZ M (A i) + rankZ M U := by
        rw [rankIndep hI, rankIndep (hI.subset subset_union_left),
          rankIndep (hI.subset subset_union_right), Set.ncard_union_eq hdu (hAf i) hUf]
        push_cast
        rfl
      have hmod := rankSubmod M (hTf.union (hAf i)) (hTf.union hUf)
      have hinter : (T ∪ A i) ∩ (T ∪ U) = T := by
        rw [← union_inter_distrib_left, hdu.inter_eq, union_empty]
      have hjoin : (T ∪ A i) ∪ (T ∪ U) = T ∪ (A i ∪ U) := by tauto_set
      rw [hinter, hjoin] at hmod
      rw [Finset.sum_insert hi, hunion, hcard]
      change _ ≤ rankZ M T + (rankZ M (A i) + rankZ M U) - rankZ M (T ∪ (A i ∪ U))
      change _ ≤ rankZ M T + rankZ M U - rankZ M (T ∪ U) at ih
      linarith
  have h := step Finset.univ
  have hU : (⋃ i, A i).Finite := Set.finite_iUnion hAf
  simp only [Finset.mem_univ, iUnion_true] at h
  linarith [rankMono (M := M) (subset_union_right : (⋃ i, A i) ⊆ T ∪ ⋃ i, A i)
    (hTf.union hU)]

/-- Pack disjoint sets of deletions for a family of additions to an independent set. -/
theorem exchangeDeletions {α ι : Type} [Fintype ι] (M : Matroid α) (A : ι → Set α)
    (hAf : ∀ i, (A i).Finite) (hAi : M.Indep (⋃ i, A i))
    (hAd : Pairwise (Disjoint on A)) {F : Set α} (hf : F.Finite) (hFi : M.Indep F)
    (hDisjoint : ∀ i, Disjoint (A i) F) :
    ∃ D : ι → Set α, Pairwise (Disjoint on D) ∧
      ∀ i, D i ⊆ F ∧ (D i).ncard ≤ (A i).ncard ∧ M.Indep ((F \ D i) ∪ A i) := by
  classical
  let N (i : ι) := (M ／ A i) ↾ F
  have hg (i : ι) : (N i).E = F := Matroid.restrict_ground_eq
  have hai (i : ι) : M.Indep (A i) := hAi.subset (Set.subset_iUnion A i)
  have hcon (i : ι) (T : Set α) (hT : T ⊆ F) :
      rankZ (N i) T + rankZ M (A i) = rankZ M (T ∪ A i) := by
    rw [rankRestrict _ hT, union_comm]
    exact rankContract (hAf i) (hf.subset hT) ((hDisjoint i).mono_right hT)
      (union_subset (hai i).subset_ground (hT.trans hFi.subset_ground))
  have hNdual (i : ι) : (N i)✶.E = F := Matroid.dual_ground.trans (hg i)
  have hdual (i : ι) (S : Set α) (hS : S ⊆ F) :
      rankZ (N i)✶ S + rankZ (N i) F = rankZ (N i) (F \ S) + S.ncard := by
    have h := rankDual (M := N i) (S := S) (by rwa [hg]) (by rwa [hg])
    simpa only [hg] using h
  have hdualF (i : ι) :
      rankZ (N i)✶ F + rankZ (N i) F = F.ncard := by
    simpa [rankEmpty] using hdual i F Subset.rfl
  have hr (S : Set α) (hS : S ⊆ F) :
      ∑ i, (rankZ (N i)✶ F - rankZ (N i)✶ S) ≤ (F \ S).ncard := by
    have hT : F \ S ⊆ F := sdiff_subset
    have hcard : (↑F.ncard : ℤ) = (F \ S).ncard + S.ncard := by
      have h := Set.ncard_union_eq disjoint_sdiff_left
        (hf.subset (sdiff_subset : F \ S ⊆ F)) (hf.subset hS)
      rw [sdiff_union_of_subset hS] at h
      exact_mod_cast h
    have heq (i : ι) : rankZ (N i)✶ F - rankZ (N i)✶ S =
        rankZ M (F \ S) + rankZ M (A i) - rankZ M ((F \ S) ∪ A i) := by
      rw [rankIndep (hFi.subset hT)]
      linarith [hdual i S hS, hdualF i, hcon i (F \ S) hT]
    simp_rw [heq]
    simpa [rankIndep (hFi.subset hT)] using rankDeficit M A hAf hAi hAd (F \ S) (hf.subset hT)
  obtain ⟨D, hDb, hDd⟩ := packBases F hf (fun i => (N i)✶) hNdual hr
  refine ⟨D, hDd, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact hNdual i ▸ (hDb i).subset_ground
  · have hsize := rankBasis (hDb i).isBasis_ground.isBasis'
    rw [hNdual] at hsize
    have hm := rankMono (M := M) (subset_union_left : F ⊆ F ∪ A i) (hf.union (hAf i))
    have h := hcon i F Subset.rfl
    rw [rankIndep hFi] at hm
    rw [rankIndep (hai i)] at h
    have hbound := hdualF i
    omega
  · have hb := (hDb i).compl_isBase_of_dual
    rw [hg] at hb
    exact ((hai i).contract_indep_iff.1 hb.indep.of_restrict).2

end OMA.MatroidParity

open OMA.S_mo_463138 Set Matroid
open scoped BigOperators

namespace OMA.MatroidParity

theorem memElements {α : Type} [DecidableEq α] {p : α} {s : Finset (Finset α)} :
    p ∈ elements s ↔ ∃ q ∈ s, p ∈ q := by
  simp [elements]

theorem elementsMono {α : Type} [DecidableEq α] {s t : Finset (Finset α)} (h : s ⊆ t) :
    elements s ⊆ elements t := by
  intro e he
  obtain ⟨p, hp, hep⟩ := memElements.1 he
  exact memElements.2 ⟨p, h hp, hep⟩

theorem elementsDisjoint {α : Type} [DecidableEq α] {M : Matroid α}
    {pairs s t : Finset (Finset α)} (hp : IsPairPartition M pairs)
    (hs : s ⊆ pairs) (ht : t ⊆ pairs) (h : Disjoint s t) :
    Disjoint (elements s) (elements t) := by
  apply Set.disjoint_left.2
  intro e he he'
  obtain ⟨p, hps, hep⟩ := memElements.1 he
  obtain ⟨q, hqt, heq⟩ := memElements.1 he'
  have hn : p ≠ q := fun eq => Finset.disjoint_left.1 h hps (eq.symm ▸ hqt)
  exact Finset.disjoint_left.1 (hp.2.2 p (hs hps) q (ht hqt) hn) hep heq

theorem assemble {α : Type} [DecidableEq α] {M : Matroid α}
    {pairs Y : Finset (Finset α)} (hp : IsPairPartition M pairs) (hy : Y ⊆ pairs)
    {k : ℕ} (b : Fin k) (A : Fin k → Finset (Finset α))
    (D : Fin k → Set α) (hD : Pairwise (Disjoint on D))
    (hDF : ∀ i, D i ⊆ elements Y)
    (hsmall : ∀ i ≠ b, (D i).ncard ≤ 2)
    (hI : ∀ i, M.Indep ((elements Y \ D i) ∪ elements (A i))) :
    ∃ removed : Fin k → Finset (Finset α), ∃ reusable : Finset (Finset α),
      (∀ i, removed i ⊆ Y ∧ M.Indep (elements ((Y \ removed i) ∪ A i))) ∧
      reusable ⊆ Y ∧ reusable.card ≤ 2 * k ∧
      (∀ p ∈ Y, p ∉ reusable → removalCount removed p ≤ 1) ∧
      (∀ p ∈ reusable, removalCount removed p ≤ 2) := by
  classical
  let R (i : Fin k) := Y.filter (fun p => ∃ e ∈ p, e ∈ D i)
  let U := (Finset.univ.erase b).biUnion R
  have hR i : R i ⊆ Y := Finset.filter_subset _ _
  have hU : U ⊆ Y := by
    intro p hp'
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp'
    exact hR i hi
  have hfin (i : Fin k) : (D i).Finite :=
    (Finset.finite_toSet _).subset (hDF i)
  have hsum (i : Fin k) : (R i).card ≤ (D i).ncard := by
    have h (p : R i) : ∃ e ∈ p.val, e ∈ D i :=
      (Finset.mem_filter.1 p.property).2
    let f (p : R i) : D i := ⟨(h p).choose, (h p).choose_spec.2⟩
    have hI' : Function.Injective f := by
      intro p q he
      apply Subtype.ext
      by_contra hn
      have hm : (h p).choose = (h q).choose := congrArg Subtype.val he
      have hq : (h p).choose ∈ q.val := hm.symm ▸ (h q).choose_spec.1
      exact Finset.disjoint_left.1
        (hp.2.2 _ (hy (hR i p.property)) _ (hy (hR i q.property)) hn)
        (h p).choose_spec.1 hq
    haveI : Fintype (D i) := (hfin i).fintype
    rw [Set.ncard_eq_toFinset_card']
    simpa using
      Fintype.card_le_of_injective f hI'
  refine ⟨R, U, ?_, hU, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hR i, (hI i).subset ?_⟩
    intro e he
    obtain ⟨p, hpm, he⟩ := memElements.1 he
    rcases Finset.mem_union.1 hpm with h | h
    · obtain ⟨hY, hn⟩ := Finset.mem_sdiff.1 h
      left
      exact ⟨memElements.2 ⟨p, hY, he⟩, fun hD' =>
        hn (Finset.mem_filter.2 ⟨hY, e, he, hD'⟩)⟩
    · exact Or.inr (memElements.2 ⟨p, h, he⟩)
  · calc
      U.card ≤ ∑ i ∈ Finset.univ.erase b, (R i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ.erase b, 2 := Finset.sum_le_sum fun i hi =>
        (hsum i).trans (hsmall i (Finset.ne_of_mem_erase hi))
      _ ≤ 2 * k := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm]
        gcongr
        simpa using Finset.card_le_card (Finset.erase_subset b (Finset.univ : Finset (Fin k)))
  · intro p _ hn
    unfold removalCount
    have hsub : (Finset.univ.filter (fun i => p ∈ R i)) ⊆ {b} := by
      intro i hi
      by_contra hne
      have hi' : i ≠ b := by simpa using hne
      exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hi', Finset.mem_univ _⟩,
        (Finset.mem_filter.1 hi).2⟩)
    simpa using Finset.card_le_card hsub
  · intro p hup
    let J := (Finset.univ.filter (fun i => p ∈ R i))
    have h (i : J) : ∃ e ∈ p, e ∈ D i.val :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 i.property).2).2
    let f (i : J) : p := ⟨(h i).choose, (h i).choose_spec.1⟩
    have hinj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      by_contra hne
      have hh : (h i).choose = (h j).choose := congrArg Subtype.val he
      exact Set.disjoint_left.1 (hD hne) (h i).choose_spec.2 (hh.symm ▸ (h j).choose_spec.2)
    have hh := Fintype.card_le_of_injective f hinj
    change J.card ≤ 2
    simpa [hp.2.1 p (hy (hU hup))] using hh

end OMA.MatroidParity


open OMA.MatroidParity Function

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_463138.main := by
  classical

  intro α _ M pairs X Y k hp hx hy hXi hYi hcard hY hk hdiv
  have hkY : k ≤ Y.card := Nat.le_of_dvd hY hdiv
  have hkX : k ≤ X.card := hcard.symm ▸ hkY
  have hsmall : k - 1 ≤ X.card := (Nat.sub_le _ _).trans hkX
  obtain ⟨S, hSX, hS, hside⟩ :
      ∃ S ⊆ X, S.card = k - 1 ∧ (S ⊆ Y ∨ X ∩ Y ⊆ S) := by
    by_cases h : k - 1 ≤ (X ∩ Y).card
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq h
      exact ⟨S, hS.trans Finset.inter_subset_left, hcard, Or.inl (hS.trans Finset.inter_subset_right)⟩
    · obtain ⟨S, hS, hSX, hcard⟩ := Finset.exists_subsuperset_card_eq
        (Finset.inter_subset_left : X ∩ Y ⊆ X) (by omega) hsmall
      exact ⟨S, hSX, hcard, Or.inr hS⟩
  let e : Fin k ≃ Option (↑S) := (Fintype.equivFinOfCardEq (by simp [hS]; omega)).symm
  let b := e.symm none
  have hb : e b = none := e.apply_symm_apply none
  let G (i : Fin k) : Finset (Finset α) :=
    match e i with
    | none => X \ S
    | some p => {p.val}
  have hG i : G i ⊆ X := by
    cases h : e i with
    | none => simpa [G, h] using (Finset.sdiff_subset : X \ S ⊆ X)
    | some p =>
      simp [G, h, Finset.singleton_subset_iff, hSX p.property]
  have hBig : G b = X \ S := by simp [G, hb]
  have hGsmall (i : Fin k) (hi : i ≠ b) : ∃ p : S, G i = {p.val} := by
    cases h : e i with
    | none => exact (hi (e.injective (h.trans hb.symm))).elim
    | some p => exact ⟨p, by simp [G, h]⟩
  have hNonempty (i : Fin k) : (G i).Nonempty := by
    by_cases hi : i = b
    · rw [hi, hBig]
      have hc := Finset.card_sdiff_of_subset hSX
      exact Finset.card_pos.1 (by omega)
    · obtain ⟨p, he⟩ := hGsmall i hi
      simp [he]
  have hUnion : Finset.univ.biUnion G = X := by
    ext p
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      exact hG i hi
    · intro h
      by_cases hs : p ∈ S
      · refine Finset.mem_biUnion.2 ⟨e.symm (some ⟨p, hs⟩), Finset.mem_univ _, ?_⟩
        simp [G]
      · exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hBig ▸ Finset.mem_sdiff.2 ⟨h, hs⟩⟩
  have hPairwise : Pairwise (Disjoint on G) := by
    intro i j hij
    change Disjoint (G i) (G j)
    cases hi : e i with
    | none =>
      cases hj : e j with
      | none => exact (hij (e.injective (hi.trans hj.symm))).elim
      | some p => simp [G, hi, hj, p.property]
    | some p =>
      cases hj : e j with
      | none => simp [G, hi, hj, p.property]
      | some q =>
        have hne : p.val ≠ q.val := fun he =>
          hij (e.injective (hi.trans (congrArg some (Subtype.ext he) |>.trans hj.symm)))
        simp [G, hi, hj, hne]
  have hData : ∃ D : Fin k → Set α, Pairwise (Disjoint on D) ∧
      (∀ i, D i ⊆ elements Y) ∧ (∀ i ≠ b, (D i).ncard ≤ 2) ∧
      ∀ i, M.Indep ((elements Y \ D i) ∪ elements (G i)) := by
    rcases hside with hSY | hScommon
    · let D (i : Fin k) : Set α := if i = b then elements Y else ∅
      refine ⟨D, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        change Disjoint (D i) (D j)
        by_cases hi : i = b
        · have hj : j ≠ b := by aesop
          simp [D, hi, hj]
        · simp [D, hi]
      · intro i
        by_cases hi : i = b <;> simp [D, hi]
      · intro i hi
        simp [D, hi]
      · intro i
        by_cases hi : i = b
        · simpa [D, hi] using hXi.subset (elementsMono (hG i))
        · obtain ⟨p, hgi⟩ := hGsmall i hi
          have he : elements (G i) ⊆ elements Y :=
            elementsMono (by simp [hgi, hSY p.property])
          simpa [D, hi, union_eq_self_of_subset_right he] using hYi
    · let A (i : Fin k) := if G i ⊆ Y then ∅ else elements (G i)
      have hAf (i : Fin k) : (A i).Finite := by
        by_cases h : G i ⊆ Y
        · simp [A, h]
        · rw [show A i = elements (G i) by simp [A, h]]
          exact Finset.finite_toSet _
      have hAG (i : Fin k) : A i ⊆ elements (G i) := by
        by_cases h : G i ⊆ Y <;> simp [A, h]
      have hAi : M.Indep (⋃ i, A i) := hXi.subset (Set.iUnion_subset fun i =>
        (hAG i).trans (elementsMono (hG i)))
      have hAd : Pairwise (Disjoint on A) := by
        intro i j hij
        exact (elementsDisjoint hp ((hG i).trans hx) ((hG j).trans hx)
          (hPairwise hij)).mono (hAG i) (hAG j)
      have hd (i : Fin k) : Disjoint (A i) (elements Y) := by
        by_cases h : G i ⊆ Y
        · simp [A, h]
        · rw [show A i = elements (G i) by simp [A, h]]
          refine elementsDisjoint hp ((hG i).trans hx) hy (Finset.disjoint_left.2 ?_)
          intro p hpg hpy
          by_cases hi : i = b
          · rw [hi, hBig] at hpg
            exact (Finset.mem_sdiff.1 hpg).2
              (hScommon (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hpg).1, hpy⟩))
          · obtain ⟨q, hEq⟩ := hGsmall i hi
            rw [hEq] at hpg
            simp only [Finset.mem_singleton] at hpg
            exact h (by simpa [hEq, ← hpg] using hpy)
      obtain ⟨D, hDd, hD⟩ := exchangeDeletions M A hAf hAi hAd
        (show (elements Y).Finite from Finset.finite_toSet _) hYi hd
      refine ⟨D, hDd, fun i => (hD i).1, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, he⟩ := hGsmall i hi
        refine (hD i).2.1.trans ?_
        by_cases h : G i ⊆ Y
        · simp [A, h]
        · rw [show A i = elements (G i) by simp [A, h], he]
          simpa [elements, hp.2.1 p.val (hx (hSX p.property))]
      · intro i
        by_cases h : G i ⊆ Y
        · have he := elementsMono h
          have hz : (D i).ncard = 0 := Nat.eq_zero_of_le_zero (by simpa [A, h] using (hD i).2.1)
          have hf : (D i).Finite := (Finset.finite_toSet _).subset (hD i).1
          have hd0 := (Set.ncard_eq_zero hf).1 hz
          simpa [hd0, union_eq_self_of_subset_right he] using hYi
        · have hEq : A i = elements (G i) := by simp [A, h]
          rw [← hEq]
          exact (hD i).2.2
  obtain ⟨D, hDd, hDF, hDs, hDI⟩ := hData
  obtain ⟨R, U, hR, hU, hUcard, h1, h2⟩ := assemble hp hy b G D hDd hDF hDs hDI
  exact ⟨G, R, U, hNonempty, hUnion, hPairwise, hR, hU, hUcard, h1, h2⟩



