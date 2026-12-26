module

public import HigherToposTheory.Chapter5.ConnectedWallConverseAssembly
public import HigherToposTheory.Chapter5.DiskAttachmentFundamentalGroup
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

end

end HigherToposTheory.ConnectedWallConverseAssembly
