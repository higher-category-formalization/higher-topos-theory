module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
HTT 6.3.5.13 (b″), pp. 623–626. For a single actual 3-simplex of `LTop` with all six
edges, prove the exact homotopy-category pasting equation for the four `natIsoOfTwoSimplex`
isomorphisms of its triangular faces in the orientation of `ApexTriangles.legIso`, reusing
the actual `Cat∞` 3-simplex. Follows Lurie's terminal shift argument as detailed by
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
universe u

namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms ToposSquareCoherence
noncomputable section

private theorem triangleEdgeEqs {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv y.1)).symm (edgeInverseImage r)).val ∧
    stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv y.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage e)).val ∧
    stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage r')).val := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp only [edgeInverseImage]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

/-- Read the original 2-simplex filler in `Cat∞`, oriented from the composite to the long
edge (definitionally matching `ApexTriangles.legIso`). -/
private def triangleIso {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    mapHomotopyCategory (edgeInverseImage r) ⋙ mapHomotopyCategory (edgeInverseImage e) ≅
      mapHomotopyCategory (edgeInverseImage r') :=
  (natIsoOfTwoSimplex (C₀ := catInfinity.vertexEquiv x.1)
    (C₁ := catInfinity.vertexEquiv y.1) (C₂ := catInfinity.vertexEquiv z.1)
    (SSet.yonedaEquiv.symm c.simplex.1)
    (triangleEdgeEqs c).1 (triangleEdgeEqs c).2.1 (triangleEdgeEqs c).2.2).symm

/-- Simplicial-composite variant of `triangleIso` (definitionally matching
`ApexTriangles.postLegIso`). -/
private def postTriangleIso {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    mapHomotopyCategory (edgeInverseImage r ≫ edgeInverseImage e) ≅
      mapHomotopyCategory (edgeInverseImage r') :=
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)) ≪≫ triangleIso c

private theorem triangleIso_eq_symm_natIsoOfTwoSimplex
    {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (hτ : τ = SSet.yonedaEquiv.symm c.simplex.1)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ τ =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv y.1)).symm (edgeInverseImage r)).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ τ =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv y.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage e)).val)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ τ =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage r')).val) :
    triangleIso c = (natIsoOfTwoSimplex τ hf hg hh).symm := by
  subst hτ
  rfl

private theorem compStruct_eq_of_simplex_eq
    {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c c' : Edge.CompStruct r e r'} (h : c.simplex = c'.simplex) : c = c' := by
  cases c
  cases c'
  cases h
  rfl

/-- Package a 2-simplex map `Δ[2] ⟶ LTop` with prescribed typed edges as an `Edge.CompStruct`
retaining the underlying 2-simplex. -/
private def readTriangle {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (T : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (hr : r.edge = SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
    (he : e.edge = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ T))
    (hr' : r'.edge = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T)) :
    Edge.CompStruct r e r' :=
  Edge.CompStruct.mk (SSet.yonedaEquiv T)
    ((stdSimplex.yonedaEquiv_δ_comp T 2).symm.trans hr.symm)
    ((stdSimplex.yonedaEquiv_δ_comp T 0).symm.trans he.symm)
    ((stdSimplex.yonedaEquiv_δ_comp T 1).symm.trans hr'.symm)

private theorem catInfinityFace_eq
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌) (i : Fin 4)
    {t : (LTop.{u} : SSet.{u + 2}) _⦋2⦌}
    (hi : (LTop.{u} : SSet.{u + 2}).δ i σ = t) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ.1 = SSet.yonedaEquiv.symm t.1 := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val hi

private theorem functorTetrahedron_symm
    {C₀ C₁ C₂ C₃ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
    {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
    {F₀₂ : C₀ ⥤ C₂} {F₁₃ : C₁ ⥤ C₃} {F₀₃ : C₀ ⥤ C₃}
    {τ₀ : F₁₂ ⋙ F₂₃ ≅ F₁₃} {τ₁ : F₀₂ ⋙ F₂₃ ≅ F₀₃}
    {τ₂ : F₀₁ ⋙ F₁₃ ≅ F₀₃} {τ₃ : F₀₁ ⋙ F₁₂ ≅ F₀₂}
    (h : τ₂.symm ≪≫ Functor.isoWhiskerLeft F₀₁ τ₀.symm ≪≫
        (Functor.associator F₀₁ F₁₂ F₂₃).symm =
      τ₁.symm ≪≫ Functor.isoWhiskerRight τ₃.symm F₂₃) :
    Functor.associator F₀₁ F₁₂ F₂₃ ≪≫ Functor.isoWhiskerLeft F₀₁ τ₀ ≪≫ τ₂ =
      Functor.isoWhiskerRight τ₃ F₂₃ ≪≫ τ₁ := by
  have h' := congrArg Iso.symm h
  simpa only [Iso.trans_symm, Iso.trans_assoc, Functor.isoWhiskerLeft_symm,
    Functor.isoWhiskerRight_symm, Iso.symm_symm_eq] using h'

/-- Exact pasting equation on homotopy categories for the four `natIsoOfTwoSimplex`
isomorphisms of the triangular faces of a single actual 3-simplex of `LTop` with all six
edges, oriented as in `ApexTriangles.legIso`. -/
private theorem tetrahedronIso
    {x₀ x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (c₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (c₁ : Edge.CompStruct e₀₂ e₂₃ e₀₃)
    (c₂ : Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (c₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (h₀ : (LTop.{u} : SSet.{u + 2}).δ 0 σ = c₀.simplex)
    (h₁ : (LTop.{u} : SSet.{u + 2}).δ 1 σ = c₁.simplex)
    (h₂ : (LTop.{u} : SSet.{u + 2}).δ 2 σ = c₂.simplex)
    (h₃ : (LTop.{u} : SSet.{u + 2}).δ 3 σ = c₃.simplex) :
    Functor.associator
        (mapHomotopyCategory (edgeInverseImage e₀₁))
        (mapHomotopyCategory (edgeInverseImage e₁₂))
        (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (edgeInverseImage e₀₁)) (triangleIso c₀) ≪≫
      triangleIso c₂ =
    Functor.isoWhiskerRight (triangleIso c₃) (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      triangleIso c₁ := by
  let τ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := SSet.yonedaEquiv.symm σ.1
  have f₀ : stdSimplex.δ (0 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm c₀.simplex.1 :=
    catInfinityFace_eq σ 0 h₀
  have f₁ : stdSimplex.δ (1 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm c₁.simplex.1 :=
    catInfinityFace_eq σ 1 h₁
  have f₂ : stdSimplex.δ (2 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm c₂.simplex.1 :=
    catInfinityFace_eq σ 2 h₂
  have f₃ : stdSimplex.δ (3 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm c₃.simplex.1 :=
    catInfinityFace_eq σ 3 h₃
  have e₀ := triangleEdgeEqs c₀
  have e₁ := triangleEdgeEqs c₁
  have e₂ := triangleEdgeEqs c₂
  have e₃ := triangleEdgeEqs c₃
  have h01 := (congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) f₃).trans e₃.1
  have h12 := (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) f₃).trans e₃.2.1
  have h02 := (congrArg (stdSimplex.δ (1 : Fin 3) ≫ ·) f₃).trans e₃.2.2
  have h23 := (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) f₀).trans e₀.2.1
  have h13 := (congrArg (stdSimplex.δ (1 : Fin 3) ≫ ·) f₀).trans e₀.2.2
  have h03 := (congrArg (stdSimplex.δ (1 : Fin 3) ≫ ·) f₁).trans e₁.2.2
  have h12_0 := (congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) f₀).trans e₀.1
  have h02_1 := (congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) f₁).trans e₁.1
  have h23_1 := (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) f₁).trans e₁.2.1
  have h01_2 := (congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) f₂).trans e₂.1
  have h13_2 := (congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) f₂).trans e₂.2.1
  have h03_2 := (congrArg (stdSimplex.δ (1 : Fin 3) ≫ ·) f₂).trans e₂.2.2
  have hCoh := natIsoOfTwoSimplex_threeSimplex_coherence
    (C₀ := catInfinity.vertexEquiv x₀.1) (C₁ := catInfinity.vertexEquiv x₁.1)
    (C₂ := catInfinity.vertexEquiv x₂.1) (C₃ := catInfinity.vertexEquiv x₃.1)
    τ h01 h12 h02 h23 h13 h03 h12_0 h02_1 h23_1 h01_2 h13_2 h03_2
  have i₂ : natIsoOfTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ τ) h01_2 h13_2 h03_2 =
      (triangleIso c₂).symm :=
    natIsoOfTwoSimplex_congr f₂ h01_2 h13_2 h03_2 e₂.1 e₂.2.1 e₂.2.2
  have i₀ : natIsoOfTwoSimplex (stdSimplex.δ (0 : Fin 4) ≫ τ) h12_0 h23 h13 =
      (triangleIso c₀).symm :=
    natIsoOfTwoSimplex_congr f₀ h12_0 h23 h13 e₀.1 e₀.2.1 e₀.2.2
  have i₁ : natIsoOfTwoSimplex (stdSimplex.δ (1 : Fin 4) ≫ τ) h02_1 h23_1 h03 =
      (triangleIso c₁).symm :=
    natIsoOfTwoSimplex_congr f₁ h02_1 h23_1 h03 e₁.1 e₁.2.1 e₁.2.2
  have i₃ : natIsoOfTwoSimplex (stdSimplex.δ (3 : Fin 4) ≫ τ) h01 h12 h02 =
      (triangleIso c₃).symm :=
    natIsoOfTwoSimplex_congr f₃ h01 h12 h02 e₃.1 e₃.2.1 e₃.2.2
  rw [i₂, i₀, i₁, i₃] at hCoh
  exact functorTetrahedron_symm hCoh

/-- Whiskered-composite form of `tetrahedronIso`, isolating the diagonal face `c₁` on the
right so two 3-simplices sharing `c₁` cancel directly along their common diagonal. -/
private theorem tetrahedronWhiskerIso
    {x₀ x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (c₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (c₁ : Edge.CompStruct e₀₂ e₂₃ e₀₃)
    (c₂ : Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (c₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (h₀ : (LTop.{u} : SSet.{u + 2}).δ 0 σ = c₀.simplex)
    (h₁ : (LTop.{u} : SSet.{u + 2}).δ 1 σ = c₁.simplex)
    (h₂ : (LTop.{u} : SSet.{u + 2}).δ 2 σ = c₂.simplex)
    (h₃ : (LTop.{u} : SSet.{u + 2}).δ 3 σ = c₃.simplex) :
    Functor.isoWhiskerLeft (mapHomotopyCategory (edgeInverseImage e₀₁)) (triangleIso c₀) ≪≫
        triangleIso c₂ =
      (Functor.associator
          (mapHomotopyCategory (edgeInverseImage e₀₁))
          (mapHomotopyCategory (edgeInverseImage e₁₂))
          (mapHomotopyCategory (edgeInverseImage e₂₃))).symm ≪≫
        Functor.isoWhiskerRight (triangleIso c₃) (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
        triangleIso c₁ :=
  (Iso.symm_self_id_assoc _ _).symm.trans
    (congrArg ((Functor.associator _ _ _).symm ≪≫ ·)
      (tetrahedronIso c₀ c₁ c₂ c₃ σ h₀ h₁ h₂ h₃))

/-- Map form (`D : Δ[3] ⟶ LTop`) of `tetrahedronIso`, directly matching the face equations of
`DoubleFaces.FourFaces` and `ApexTriangles.ApexLeg.face_eq`. -/
private theorem tetrahedronIso_of_map
    {x₀ x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (c₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (c₁ : Edge.CompStruct e₀₂ e₂₃ e₀₃)
    (c₂ : Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (c₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (D : (Δ[3] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (h₀ : c₀.simplex = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ D))
    (h₁ : c₁.simplex = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 4) ≫ D))
    (h₂ : c₂.simplex = SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 4) ≫ D))
    (h₃ : c₃.simplex = SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ D)) :
    Functor.associator
        (mapHomotopyCategory (edgeInverseImage e₀₁))
        (mapHomotopyCategory (edgeInverseImage e₁₂))
        (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (edgeInverseImage e₀₁)) (triangleIso c₀) ≪≫
      triangleIso c₂ =
    Functor.isoWhiskerRight (triangleIso c₃) (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      triangleIso c₁ :=
  tetrahedronIso c₀ c₁ c₂ c₃ (SSet.yonedaEquiv D)
    ((stdSimplex.yonedaEquiv_δ_comp D 0).symm.trans h₀.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 1).symm.trans h₁.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 2).symm.trans h₂.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 3).symm.trans h₃.symm)

/-- Map form (`D : Δ[3] ⟶ LTop`) of `tetrahedronWhiskerIso`. -/
private theorem tetrahedronWhiskerIso_of_map
    {x₀ x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (c₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (c₁ : Edge.CompStruct e₀₂ e₂₃ e₀₃)
    (c₂ : Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (c₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    (D : (Δ[3] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (h₀ : c₀.simplex = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ D))
    (h₁ : c₁.simplex = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 4) ≫ D))
    (h₂ : c₂.simplex = SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 4) ≫ D))
    (h₃ : c₃.simplex = SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ D)) :
    Functor.isoWhiskerLeft (mapHomotopyCategory (edgeInverseImage e₀₁)) (triangleIso c₀) ≪≫
        triangleIso c₂ =
      (Functor.associator
          (mapHomotopyCategory (edgeInverseImage e₀₁))
          (mapHomotopyCategory (edgeInverseImage e₁₂))
          (mapHomotopyCategory (edgeInverseImage e₂₃))).symm ≪≫
        Functor.isoWhiskerRight (triangleIso c₃) (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
        triangleIso c₁ :=
  tetrahedronWhiskerIso c₀ c₁ c₂ c₃ (SSet.yonedaEquiv D)
    ((stdSimplex.yonedaEquiv_δ_comp D 0).symm.trans h₀.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 1).symm.trans h₁.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 2).symm.trans h₂.symm)
    ((stdSimplex.yonedaEquiv_δ_comp D 3).symm.trans h₃.symm)

/-- Zeroth triangular face (`δ 0 σ`, vertices `1, 2, 3`) of a 3-simplex `σ` of `LTop`
with specified edges. -/
private def tetraFace₀
    {x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃} {e₁₃ : Edge x₁ x₃}
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (he₁₂ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₁₂.edge)
    (he₂₃ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₂₃.edge)
    (he₁₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₁₃.edge) :
    Edge.CompStruct e₁₂ e₂₃ e₁₃ :=
  Edge.CompStruct.mk ((LTop.{u} : SSet.{u + 2}).δ 0 σ)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 0) (j := 2) (by decide) σ).symm.trans he₁₂)
    he₂₃ he₁₃

/-- First triangular face (`δ 1 σ`, vertices `0, 2, 3`) of a 3-simplex `σ` of `LTop`
with specified edges. -/
private def tetraFace₁
    {x₀ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₂ : Edge x₀ x₂} {e₂₃ : Edge x₂ x₃} {e₀₃ : Edge x₀ x₃}
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (he₂₃ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₂₃.edge)
    (he₀₂ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₂.edge)
    (he₀₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 1 σ) = e₀₃.edge) :
    Edge.CompStruct e₀₂ e₂₃ e₀₃ :=
  Edge.CompStruct.mk ((LTop.{u} : SSet.{u + 2}).δ 1 σ)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 1) (j := 2) (by decide) σ).symm.trans he₀₂)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ).trans he₂₃)
    he₀₃

/-- Second triangular face (`δ 2 σ`, vertices `0, 1, 3`) of a 3-simplex `σ` of `LTop`
with specified edges. -/
private def tetraFace₂
    {x₀ x₁ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (he₀₁ : (LTop.{u} : SSet.{u + 2}).δ 2 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₁.edge)
    (he₁₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₁₃.edge)
    (he₀₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 1 σ) = e₀₃.edge) :
    Edge.CompStruct e₀₁ e₁₃ e₀₃ :=
  Edge.CompStruct.mk ((LTop.{u} : SSet.{u + 2}).δ 2 σ)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 2) (j := 2) (by decide) σ).symm.trans he₀₁)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).trans he₁₃)
    (((LTop.{u} : SSet.{u + 2}).δ_comp_δ_apply (i := 1) (j := 1) (by decide) σ).trans he₀₃)

/-- Third triangular face (`δ 3 σ`, vertices `0, 1, 2`) of a 3-simplex `σ` of `LTop`
with specified edges. -/
private def tetraFace₃
    {x₀ x₁ x₂ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (he₀₁ : (LTop.{u} : SSet.{u + 2}).δ 2 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₁.edge)
    (he₁₂ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₁₂.edge)
    (he₀₂ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₂.edge) :
    Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
  Edge.CompStruct.mk ((LTop.{u} : SSet.{u + 2}).δ 3 σ) he₀₁ he₁₂ he₀₂

/-- Direct 6-edge formulation of `tetrahedronIso` from a single 3-simplex `σ` of `LTop`
and its six typed edges. -/
private theorem tetrahedronIso_of_edges
    {x₀ x₁ x₂ x₃ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₂₃ : Edge x₂ x₃}
    {e₀₂ : Edge x₀ x₂} {e₁₃ : Edge x₁ x₃} {e₀₃ : Edge x₀ x₃}
    (σ : (LTop.{u} : SSet.{u + 2}) _⦋3⦌)
    (he₀₁ : (LTop.{u} : SSet.{u + 2}).δ 2 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₁.edge)
    (he₁₂ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₁₂.edge)
    (he₂₃ : (LTop.{u} : SSet.{u + 2}).δ 0 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₂₃.edge)
    (he₀₂ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 3 σ) = e₀₂.edge)
    (he₁₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 0 σ) = e₁₃.edge)
    (he₀₃ : (LTop.{u} : SSet.{u + 2}).δ 1 ((LTop.{u} : SSet.{u + 2}).δ 1 σ) = e₀₃.edge) :
    Functor.associator
        (mapHomotopyCategory (edgeInverseImage e₀₁))
        (mapHomotopyCategory (edgeInverseImage e₁₂))
        (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory (edgeInverseImage e₀₁))
        (triangleIso (tetraFace₀ σ he₁₂ he₂₃ he₁₃)) ≪≫
      triangleIso (tetraFace₂ σ he₀₁ he₁₃ he₀₃) =
    Functor.isoWhiskerRight (triangleIso (tetraFace₃ σ he₀₁ he₁₂ he₀₂))
        (mapHomotopyCategory (edgeInverseImage e₂₃)) ≪≫
      triangleIso (tetraFace₁ σ he₂₃ he₀₂ he₀₃) :=
  tetrahedronIso
    (tetraFace₀ σ he₁₂ he₂₃ he₁₃)
    (tetraFace₁ σ he₂₃ he₀₂ he₀₃)
    (tetraFace₂ σ he₀₁ he₁₃ he₀₃)
    (tetraFace₃ σ he₀₁ he₁₂ he₀₂)
    σ rfl rfl rfl rfl

end
end HigherToposTheory.ShiftSection
