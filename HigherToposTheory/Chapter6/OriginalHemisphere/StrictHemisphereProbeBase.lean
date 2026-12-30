module

import all HigherToposTheory.Chapter6.OriginalHemisphere.NativeHemisphereComparison
import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereNaturality
import all HigherToposTheory.Chapter4.FatJoinSimplices

/-! The identity probe of the strict restriction uses a literal thin
triangle to specify the base in the original iterated slice. -/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev P := (Δ[0] : SSet.{u})
private abbrev I := (Δ[1] : SSet.{u})

variable {D H : SSet.{u}} {a : D _⦋0⦌} {e : I ⟶ D}

private def pointProbeTriangle (A : ArrowExtensionPrism (H := H) a e) (l : P ⊗ P ⟶ H) :
    (Δ[2] : SSet.{u}) ⟶ D :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ lift (𝟙 P) (𝟙 P) ≫ l) (𝟙 _) ≫ A.prism

private theorem pointProbeTriangle_last (A : ArrowExtensionPrism (H := H) a e) (l : P ⊗ P ⟶ H) :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ pointProbeTriangle A l = e := by
  let s : I ⟶ H := SSet.stdSimplex.isTerminalObj₀.from _ ≫ lift (𝟙 P) (𝟙 P) ≫ l
  have hs : SSet.stdSimplex.δ (0 : Fin 3) ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ lift (𝟙 P) (𝟙 P) ≫ l) (𝟙 _) =
      lift s (𝟙 I) ≫ (H ◁ SSet.stdSimplex.δ (0 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [s, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst]
      rw [← Category.assoc (SSet.stdSimplex.δ _) (SSet.stdSimplex.isTerminalObj₀.from _) ]
      rfl
    · simp
  rw [pointProbeTriangle, ← Category.assoc, hs, Category.assoc, A.last,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

private theorem pointProbeTriangle_join (A : ArrowExtensionPrism (H := H) a e) (l : P ⊗ P ⟶ H) :
    fatJoin.map (𝟙 P) edgeParameter ≫ A.extension l =
      fatJoinComparison P I ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫
        pointProbeTriangle A l := by
  have hc : fatJoinCylinder P I ≫ fatJoin.map (𝟙 P) edgeParameter ≫ A.extension l =
      fatJoinCylinder P I ≫ fatJoinComparison P I ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫
        pointProbeTriangle A l := by
    rw [fatJoin.cylinder_map_assoc, ArrowExtensionPrism.extension, fatJoin.cylinder_desc,
      fatJoinCylinder_comparison_assoc, reassoc_of% fatJoinCylinderComparison_stdSimplex]
    simp only [pointProbeTriangle, ← Category.assoc]
    apply congrArg (· ≫ A.prism)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_fst]
      simp only [← Category.assoc _ _ (lift (𝟙 P) (𝟙 P) ≫ l)]
      have u : IsTerminal (P ⊗ P) :=
        IsTerminal.ofUniqueHom (fun _ ↦ lift (SSet.stdSimplex.isTerminalObj₀.from _)
          (SSet.stdSimplex.isTerminalObj₀.from _)) (fun _ _ ↦ by
            apply CartesianMonoidalCategory.hom_ext <;>
              exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [← Category.assoc]
      apply congrArg (fun f : (P ⊗ I) ⊗ I ⟶ P ⊗ P ↦ f ≫ l)
      exact u.hom_ext _ _
    · simp only [arrowPrismCoordinates, Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rw [← Category.assoc _ _ arrowOrdinal, arrowOrdinal, ← Category.assoc]
      conv_rhs => rw [← Category.id_comp (fatJoinStdCylinderOrdinal 0 1)]
      apply congrArg (· ≫ fatJoinStdCylinderOrdinal 0 1)
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc]
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [edgeParameter]
      · simp
  apply fatJoin.hom_ext
  · have h := congrArg ((SSet.ι₀ : P ⊗ I ⟶ _) ≫ ·) hc
    rw [ι₀_fatJoinCylinder_assoc, ι₀_fatJoinCylinder_assoc] at h
    have h' := congrArg (lift (𝟙 P) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ ·) h
    simpa only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] using h'
  · exact hc
  · have h := congrArg ((SSet.ι₁ : P ⊗ I ⟶ _) ≫ ·) hc
    rw [ι₁_fatJoinCylinder_assoc, ι₁_fatJoinCylinder_assoc] at h
    have h' := congrArg (edgeParameter ≫ ·) h
    simpa only [edgeParameter, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] using h'

/-- At a point the restriction of the fat composition prism at the last
vertex comes from the same thin triangle. Thus its base lifts to the
literal iterated slice without choosing an unrelated base point. -/
theorem exists_pointPrismBaseInSlice {x y : D _⦋0⦌} (f : Edge x y)
    (A : ArrowExtensionPrism (H := H) a (SSet.yonedaEquiv.symm f.edge)) (l : P ⊗ P ⟶ H) :
    ∃ b : P ⟶ boundarySlice f,
      (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm f.edge) P (b ≫ (nativeBaseIso f).hom)).val =
        (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫ pointProbeTriangle A l ∧
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm f.edge) P (b ≫ fatBoundaryBaseMap f)).val =
        fatJoin.map (𝟙 P) edgeParameter ≫ A.extension l := by
  let q := (HigherToposTheory.simplicialJoinStdIso.{u} 0 1).hom ≫ pointProbeTriangle A l
  have hq : simplicialJoinInr P I ≫ q = SSet.yonedaEquiv.symm f.edge := by
    change simplicialJoinInr P I ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫
      pointProbeTriangle A l = _
    rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr]
    have hface : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
        SSet.stdSimplex.δ (0 : Fin 3) := by
      apply congrArg SSet.stdSimplex.map
      decide
    rw [hface]
    exact pointProbeTriangle_last A l
  let v := (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm f.edge) P).symm ⟨q, hq⟩
  let b := v ≫ (nativeBaseIso f).inv
  have hv : b ≫ (nativeBaseIso f).hom = v := by simp [b]
  have hval : (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm f.edge) P v).val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨b, by rw [hv, hval], ?_⟩
  rw [fatBoundaryBaseMap, ← Category.assoc, hv, fatOvercategoryHomEquiv_comparison, hval]
  exact (pointProbeTriangle_join A l).symm

/-- Both families of the coherent hemisphere restriction at a point lift to
the original iterated slice. The base is the thin triangle from the lower
family at its literal last vertex. -/
theorem exists_pointHemisphereRestrictionInSlice
    {V : SmallSimplicialCategory.{u}} {U B C : V}
    (J : simplicialNerveFunctor.obj V ⟶ D) (f : CoherentNerveEdge B C) (i : ℕ)
    (l : P ⊗ Lower i ⟶ (U ⟶[SSet.{u}] B)) (g : P ⊗ Sphere i ⟶ (U ⟶[SSet.{u}] C))
    (w : (P ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv B C f))) :
    ∃ (b : P ⟶ boundarySlice (chartArrow J f))
      (v : Over.mk b ⟶ fatHemisphereSourceInSlice (chartArrow J f) i)
      (t : Over.mk b ⟶ fatHemisphereTargetInSlice (chartArrow J f) i),
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm (chartArrow J f).edge) P
        (b ≫ fatBoundaryBaseMap (chartArrow J f))).val =
        fatJoin.map (𝟙 P) edgeParameter ≫
          (coherentArrowExtensionPrism J f).extension ((P ◁ lowerPoint i) ≫ l) ∧
      v.left ≫ pullback.fst _ _ = coherentHemisphereSource J f i l g w ∧
      t.left ≫ pullback.fst _ _ = coherentHemisphereTarget J f i
        ((P ◁ equatorLower i) ≫ l) ((P ◁ upperSphere i) ≫ g)
        (coherentHemisphere_compatible f i l g w) ∧
      v ≫ fatHemisphereRestrictionInSlice (chartArrow J f) i = t := by
  let e := chartArrow J f
  let R := coherentArrowExtensionPrism (A := U) J f
  let m := (P ◁ lowerPoint i) ≫ l
  have he : SSet.yonedaEquiv.symm e.edge = f.val ≫ J := Equiv.symm_apply_apply _ _
  let R' : ArrowExtensionPrism (H := (U ⟶[SSet.{u}] B)) (chartObject J U)
      (SSet.yonedaEquiv.symm e.edge) := he.symm ▸ R
  obtain ⟨b, _, hb⟩ := exists_pointPrismBaseInSlice e R' m
  have hext {a₁ a₂ : I ⟶ D} (h : a₁ = a₂)
      (Q : ArrowExtensionPrism (H := (U ⟶[SSet.{u}] B)) (chartObject J U) a₁) :
      (h ▸ Q : ArrowExtensionPrism (chartObject J U) a₂).extension m = Q.extension m := by
    subst a₂
    rfl
  have hprism := hb.trans (congrArg (fatJoin.map (𝟙 P) edgeParameter ≫ ·) (hext he.symm R))
  have hb' : coherentLiftClassifier J f m ≫
      fatRestrict edgeParameter (by rw [cylinderDiagram, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]) =
      b ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) P).injective
    apply Subtype.ext
    rw [fatRestrict_probe, hprism, coherentLiftClassifier, Equiv.apply_symm_apply]
  obtain ⟨v, t, hv, ht, hr⟩ := exists_coherentHemisphereProbe_inSlice J f i (Over.mk b) l g w hb'
  exact ⟨b, v, t, hprism, hv, ht, hr⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
