module

public import HigherToposTheory.Chapter5.ConnectedWallConverseAssembly
public import HigherToposTheory.Chapter5.DiskAttachmentFundamentalGroup
public import HigherToposTheory.Chapter5.WallNormalizedObstruction
public import HigherToposTheory.Chapter5.WallRelativeConeEuler
public import HigherToposTheory.Chapter5.WallTerminalStabilizationHomology

/-!
# Terminal stabilization of the connected Wall stage

A geometric null-cell attachment gives the actual source stabilization of the
relative group-ring cone and preserves the based data of the stage.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra HomologicalComplex Opposite SSet
open scoped Simplicial TopCat

universe u

namespace HigherToposTheory.ConnectedWallConverseAssembly

open HigherToposTheory.NullCellStabilization
open HigherToposTheory.ConnectedWallInduction
open HigherToposTheory.RelativeDiskAttachment (boundaries simplices boundariesIn)
open HigherToposTheory.WallBoundary

noncomputable section

/-- Realizing the simplicial null-cell construction gives an actual attachment
of the same family of disks to the old stage. -/
def realizedNullCellAttachment (K : SSet.{u}) (k₀ : K _⦋0⦌) (n : ℕ) (J : Type u) :
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n)
      (toTop.map (NullCellStabilization.inclusion K k₀ n J)) := by
  let c : AttachCells.{u} (fun _ : Unit ↦ toTop.map (simplexDiskPair.{u} n).hom)
      (toTop.map (NullCellStabilization.inclusion K k₀ n J)) :=
    { ι := J
      π := fun _ ↦ ()
      cofan₁ := Cofan.mk (toTop.obj (boundaries J n))
        (fun i ↦ toTop.map (Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).left) i))
      cofan₂ := Cofan.mk (toTop.obj (simplices J n))
        (fun i ↦ toTop.map (Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).right) i))
      isColimit₁ := isColimitCofanMkObjOfIsColimit toTop
        (fun _ : J ↦ (simplexDiskPair.{u} n).left) _ (coproductIsCoproduct _)
      isColimit₂ := isColimitCofanMkObjOfIsColimit toTop
        (fun _ : J ↦ (simplexDiskPair.{u} n).right) _ (coproductIsCoproduct _)
      m := toTop.map (boundariesIn J n)
      hm := fun j ↦ by
        change toTop.map (Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).left) j) ≫
            toTop.map (boundariesIn J n) =
          toTop.map (simplexDiskPair.{u} n).hom ≫
            toTop.map (Sigma.ι (fun _ : J ↦ (simplexDiskPair.{u} n).right) j)
        rw [← Functor.map_comp, Sigma.ι_map, Functor.map_comp]
      g₁ := toTop.map (nullBoundaryMap K k₀ n J)
      g₂ := toTop.map (sheetsIn K k₀ n J)
      isPushout := (NullCellStabilization.isPushout K k₀ n J).map toTop }
  exact c.reindexCellTypes (TopCat.RelativeCWComplex.basicCell n) id
    (fun _ ↦ RealizedSimplex.boundaryArrowIso n)

/-- The actual null-cell attachment chain map has the same relative cone
homology as the split enlargement of the original map by the free stalk. -/
def nullCellRelativeConeHomologyIso
    {G : Type u} [Group G] {K X : SSet.{u}} (f : K ⟶ X) (α : X ⟶ BG G)
    (k₀ : K _⦋0⦌) (n : ℕ) (J : Type u) (k : ℕ) :
    (homotopyCofiber (coverNormalizedChainComplexMap (NullCellStabilization.extend K k₀ n J f) α)).homology k ≅
      (homotopyCofiber (biprod.fst ≫ coverNormalizedChainComplexMap f α :
        coverNormalizedChainComplex (f ≫ α) ⊞ freeStalk G J n ⟶
          coverNormalizedChainComplex α)).homology k := by
  let a := coverNormalizedChainComplexMap (NullCellStabilization.extend K k₀ n J f) α
  let b := (biprod.fst ≫ coverNormalizedChainComplexMap f α :
    coverNormalizedChainComplex (f ≫ α) ⊞ freeStalk G J n ⟶ coverNormalizedChainComplex α)
  let e := coverNormalizedCast (extend_comp_classifyingMap K k₀ n J f α) ≪≫
    coverNormalizedChainComplexIsoBiprod K k₀ n J (f ≫ α)
  have hsq : a ≫ 𝟙 _ = e.hom ≫ b := by
    dsimp only [a, b, e]
    rw [Category.comp_id, Iso.trans_hom, Category.assoc, ← Category.assoc
      (coverNormalizedChainComplexIsoBiprod K k₀ n J (f ≫ α)).hom,
      isoBiprod_hom_comp_fst, ← coverNormalizedChainComplexMap_extend]
  let q := wallRelativeConeMapOfHomotopy (Homotopy.ofEq hsq)
  let _ := quasiIso_wallRelativeConeMapOfHomotopy (Homotopy.ofEq hsq)
  exact isoOfQuasiIsoAt q k

/-- Attaching a finite family of null cells of dimension at least two preserves
the based dominated stage together with its relative vanishing through that
dimension. The map of the new stage is the actual collapse extension. -/
@[expose] def nullStabilizedDominatedStage
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {n : ℕ} (hn : 2 ≤ n) (S : DominatedConnectedWallStage α x₀ n)
    (k₀ : S.source _⦋0⦌) (J : Type u) [Finite J] :
    DominatedConnectedWallStage α x₀ n := by
  let K := S.source
  let K' := nullCellStabilization K k₀ n J
  let i := toTop.map (NullCellStabilization.inclusion K k₀ n J)
  let g := NullCellStabilization.extend K k₀ n J S.map
  let cells := realizedNullCellAttachment K k₀ n J
  let : K.Finite := S.finite
  let : PathConnectedSpace (toTop.obj K) := S.pathConnected
  let : K'.Finite := NullCellStabilization.finite K k₀ n J
  have hConnected : PathConnectedSpace (toTop.obj K') := by
    refine ⟨⟨i S.basepoint⟩, fun b c ↦ ?_⟩
    obtain ⟨b', hb⟩ := DiskAttachment.exists_joined_oldIn cells hn b
    obtain ⟨c', hc⟩ := DiskAttachment.exists_joined_oldIn cells hn c
    exact hb.symm.trans (((PathConnectedSpace.joined (X := toTop.obj K) b' c').map i.hom.continuous).trans hc)
  let : PathConnectedSpace (toTop.obj K') := hConnected
  have hComp : i ≫ toTop.map g = toTop.map S.map := by
    rw [← Functor.map_comp, NullCellStabilization.inclusion_comp_extend]
  have hπ : Function.Bijective (FundamentalGroup.map (toTop.map g).hom (i S.basepoint)) := by
    refine fundamentalGroupMap_bijective_of_diskAttachment (toTop.map g) cells hn S.basepoint ∅ ?_ ?_ ?_
    · rw [hComp]; exact S.bijectivePiOne.surjective
    · rw [hComp, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_eq_bot _ S.bijectivePiOne.injective
    · simp
  have hCover : SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) := by
    obtain ⟨k₀', hk₀'⟩ := realizedToSimplicialPiOneBridge X g (i S.basepoint) hπ
    exact simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x₀ hα g k₀' hk₀'
  have hVanishing k (hk : k ≤ n) :
      IsZero ((mappingCylinderPair (simplicialCover.map g α)).homology
        (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
    apply (isZero_homotopyCofiber_iff_mappingCylinderPair g α k).1
    apply (nullCellRelativeConeHomologyIso S.map α k₀ n J k).isZero_iff.mpr
    rw [← exactAt_iff_isZero_homology,
      wallStabilizedCone_exactAt_iff _ n _ k (by omega),
      exactAt_iff_isZero_homology]
    exact (isZero_homotopyCofiber_iff_mappingCylinderPair S.map α k).2 (S.relCoverHomologyZero k hk)
  have hPath : Nonempty (Path (toTop.map g (i S.basepoint)) (realizedVertex x₀)) := by
    rw [← TopCat.comp_app, hComp]
    exact S.basePath
  have hSection : ((toTop.map g).hom.comp (i.hom.comp S.homotopySection)).Homotopic
      (ContinuousMap.id _) := by
    rw [← ContinuousMap.comp_assoc, ← TopCat.hom_comp, hComp]
    exact S.homotopySection_spec
  exact
    { source := K'
      finite := inferInstance
      model := ConnectedWallInduction.finiteCellAssembly_model_of_finite K'
      pathConnected := hConnected
      map := g
      simplyConnectedCover := hCover
      relCoverHomologyZero := hVanishing
      basepoint := i S.basepoint
      basePath := hPath
      bijectivePiOne := hπ
      homotopySection := i.hom.comp S.homotopySection
      homotopySection_spec := hSection }

/-- If the old terminal cone homology is finite stably free and the other
degrees vanish, an actual finite null-cell attachment makes the surviving
relative covering homology finite free. The new stage retains its based data. -/
theorem exists_nullStabilizedTerminalStage_of_stablyFree
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {n : ℕ} (hn : 2 ≤ n) (S : DominatedConnectedWallStage α x₀ n)
    (k₀ : S.source _⦋0⦌)
    (hOther : ∀ k, k ≠ n + 1 →
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology k))
    (hFinite : Module.Finite (MonoidAlgebra ℤ G)
      ((homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology (n + 1)))
    (hStable : Module.IsStablyFree (MonoidAlgebra ℤ G)
      ((homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology (n + 1))) :
    ∃ (J : Type u) (hJ : Finite J),
      letI := hJ
      let S' := nullStabilizedDominatedStage α x₀ hα hn S k₀ J
      let C := liftedCylinderRelativeChains S'.map α
      (∀ k, k ≠ n + 1 → IsZero (C.homology k)) ∧
      Module.Finite (MonoidAlgebra ℤ G) (C.homology (n + 1)) ∧
      Module.Free (MonoidAlgebra ℤ G) (C.homology (n + 1)) := by
  let R := MonoidAlgebra ℤ G
  let f := coverNormalizedChainComplexMap S.map α
  let H := (homotopyCofiber f).homology (n + 1)
  let : Module.Finite R H := hFinite
  let : Module.IsStablyFree R H := hStable
  obtain ⟨N, _, _, hNFinite, hNFree, hProdFree⟩ := Module.IsStablyFree.exist_free_prod R H
  let _ := hNFinite
  let _ := hNFree
  let _ := hProdFree
  let b := Module.Free.chooseBasis R N
  let J := Module.Free.ChooseBasisIndex R N
  let hJ : Finite J := Module.Finite.finite_basis b
  let _ := hJ
  let S' := nullStabilizedDominatedStage α x₀ hα hn S k₀ J
  let F := (ModuleCat.free R).obj J
  let eStabilized k := nullCellRelativeConeHomologyIso S.map α k₀ n J k
  let eCylinder k := homotopyCofiber_homologyIso_coverNormalizedRelative S'.map α k
  let e := (eCylinder (n + 1)).symm ≪≫ eStabilized (n + 1) ≪≫
    wallStabilizedConeTerminalHomologyIso f n F ≪≫ ModuleCat.biprodIsoProd H F
  let lin := e.toLinearEquiv.trans ((LinearEquiv.refl R H).prodCongr b.repr.symm)
  refine ⟨J, hJ, ?_, Module.Finite.equiv lin.symm, Module.Free.of_equiv lin.symm⟩
  intro k hk
  apply (eCylinder k).isZero_iff.mp
  apply (eStabilized k).isZero_iff.mpr
  rw [← exactAt_iff_isZero_homology, wallStabilizedCone_exactAt_iff f n F k hk,
    exactAt_iff_isZero_homology]
  exact hOther k hk

/-- A finite-free source model supported through `n` and a finite-projective
target model supported through `n + 1` concentrate the actual relative cone
homology in degree `n + 1`. When the intrinsic fixed-cover obstruction
vanishes, that group is finite stably free. -/
theorem terminalCone_of_boundedModels_of_obstructionZero
    {G : Type u} [Group G] (X : KanCat.{u})
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌) (n : ℕ)
    (S : DominatedConnectedWallStage α x₀ n)
    {C P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (s : C ⟶ coverNormalizedChainComplex (S.map ≫ α)) [QuasiIso s]
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Free (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i)]
    [∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i)]
    (hSourceBound : ∀ i ≥ n + 1, Subsingleton (C.X i))
    (hTargetBound : ∀ i ≥ n + 2, Subsingleton (P.X i))
    (hWall : normalizedCoverWallObstruction X hCompact α = 0) :
    let H := (homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology (n + 1)
    (∀ k, k ≠ n + 1 →
      IsZero ((homotopyCofiber (coverNormalizedChainComplexMap S.map α)).homology k)) ∧
    Module.Finite (MonoidAlgebra ℤ G) H ∧ Module.IsStablyFree (MonoidAlgebra ℤ G) H := by
  let : X.obj.KanComplex := X.property
  let f := coverNormalizedChainComplexMap S.map α
  let a := s ≫ f ≫ e.hom
  let Q := homotopyCofiber a
  have hw : a ≫ 𝟙 P = s ≫ (f ≫ e.hom) := Category.comp_id _
  let q := wallRelativeConeMapOfHomotopy (Homotopy.ofEq hw)
  let _ := quasiIso_wallRelativeConeMapOfHomotopy (Homotopy.ofEq hw)
  let eHom k := (wallRelativeConeHomotopyEquiv f e).toHomologyIso k ≪≫ (isoOfQuasiIsoAt q k).symm
  have hLower k (hk : k < n + 1) : IsZero ((homotopyCofiber f).homology k) :=
    (isZero_homotopyCofiber_iff_mappingCylinderPair S.map α k).2
      (S.relCoverHomologyZero k (Nat.lt_succ_iff.mp hk))
  have hExact k (hk : k < n + 1) : Q.ExactAt k := by
    rw [exactAt_iff_isZero_homology]
    exact (eHom k).isZero_iff.mp (hLower k hk)
  obtain ⟨hFin, hProj, hBound⟩ := homotopyCofiber_finiteProjectiveTerms a (n + 1) (n + 2)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hSourceBound
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hTargetBound
  let _ := hFin
  let _ := hProj
  have hAbove k (hk : n + 1 < k) : IsZero (Q.X k) := by
    let _ := hBound k (by omega)
    exact ModuleCat.isZero_of_subsingleton _
  have hEuler := wallEulerChar_homotopyCofiber a (n + 1) (n + 2) hSourceBound hTargetBound
  have hmax : max (n + 1 + 1) (n + 2) = n + 2 := by omega
  rw [hmax, wallEulerChar_eq_zero_of_free C (n + 1), sub_zero,
    wallEulerChar_eq_normalizedCoverWallObstruction X hCompact α (n + 2)
      hTargetBound e.inv e.quasiIso_inv] at hEuler
  have hStable := (wallEulerChar_eq_zero_iff_stablyFree_homology Q (n + 1) hExact hAbove).mp
    (hEuler.trans hWall)
  have hFinite := (finite_projective_homology_of_exactAt_below_of_isZero_above Q (n + 1) hExact hAbove).1
  let _ := hStable
  let _ := hFinite
  refine ⟨?_, Module.Finite.equiv (eHom (n + 1)).symm.toLinearEquiv,
    Module.IsStablyFree.equiv (eHom (n + 1)).symm.toLinearEquiv⟩
  intro k hk
  by_cases hBelow : k < n + 1
  · exact hLower k hBelow
  exact (eHom k).isZero_iff.mpr (ExactAt.of_isZero (hAbove k (by omega))).isZero_homology

/-- Under the terminal bounds and vanishing of the intrinsic obstruction, choose
one actual stabilized stage and lifted disks for every element of a finite
group-ring basis of its surviving relative covering homology. -/
theorem exists_terminalBasisLifts_of_boundedModels
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {n : ℕ} (hn : 2 ≤ n) (S : DominatedConnectedWallStage α x₀ n)
    {C P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
    (s : C ⟶ coverNormalizedChainComplex (S.map ≫ α)) [QuasiIso s]
    (e : HomotopyEquiv (coverNormalizedChainComplex α) P)
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Free (MonoidAlgebra ℤ G) (C.X i)]
    [∀ i, Module.Finite (MonoidAlgebra ℤ G) (P.X i)]
    [∀ i, Module.Projective (MonoidAlgebra ℤ G) (P.X i)]
    (hSourceBound : ∀ i ≥ n + 1, Subsingleton (C.X i))
    (hTargetBound : ∀ i ≥ n + 2, Subsingleton (P.X i))
    (hWall : normalizedCoverWallObstruction X hCompact α = 0) :
    ∃ (S' : DominatedConnectedWallStage α x₀ n) (J : Type u) (_ : Finite J)
      (b : Module.Basis J (MonoidAlgebra ℤ G)
        ((liftedCylinderRelativeChains S'.map α).homology (n + 1)))
      (lift : J → RealizedRelativeDisk
        (realizedPairArrow (simplicialCover.liftedMappingCylinderPair S'.map α)) (n + 1)),
      (∀ k, k ≠ n + 1 → IsZero ((liftedCylinderRelativeChains S'.map α).homology k)) ∧
        ∀ j, (liftedCylinderRelativeHomologyIso S'.map α (n + 1)).inv
          (liftedDiskClass S'.map α (lift j)) = b j := by
  let : X.obj.KanComplex := X.property
  let : S.source.Finite := S.finite
  let : PathConnectedSpace (toTop.obj S.source) := S.pathConnected
  obtain ⟨k₀, _⟩ := realizedToSimplicialPiOneBridge X.obj S.map S.basepoint S.bijectivePiOne
  obtain ⟨hOther, hFin, hStable⟩ := terminalCone_of_boundedModels_of_obstructionZero
    X hCompact α x₀ n S s e hSourceBound hTargetBound hWall
  obtain ⟨L, hL, hOther', hFin', hFree'⟩ :=
    exists_nullStabilizedTerminalStage_of_stablyFree α x₀ hα hn S k₀ hOther hFin hStable
  let _ := hL
  let S' := nullStabilizedDominatedStage α x₀ hα hn S k₀ L
  let R := MonoidAlgebra ℤ G
  let H := (liftedCylinderRelativeChains S'.map α).homology (n + 1)
  let : Module.Finite R H := hFin'
  let : Module.Free R H := hFree'
  let J := Module.Free.ChooseBasisIndex R H
  let b := Module.Free.chooseBasis R H
  let : Fintype J := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let index : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hCoverX := simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  obtain ⟨lift, _, hLift⟩ := projectedDiskClasses_of_dominatedStage
    (by omega : 0 < n) hCoverX S' (fun j ↦ b (index j))
  refine ⟨S', J, inferInstance, b, fun j ↦ lift (index.symm j), hOther', fun j ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply] using (hLift (index.symm j)).1

end

end HigherToposTheory.ConnectedWallConverseAssembly
