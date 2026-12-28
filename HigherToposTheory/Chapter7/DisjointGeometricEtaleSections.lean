module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleSite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant sheaves and global sections on the disjoint geometric basis
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

/-- Global sections are evaluated at the identity of the entire scheme. -/
def terminalChart : (base K).Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 (base K)) inferInstance

def terminalChartIsTerminal : IsTerminal (terminalChart K) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ MorphismProperty.Over.homMk T.hom (Category.comp_id _))
    (fun T f ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)))

variable [∀ i, IsSepClosed (K i)]

instance simplicialSheafRestrictionEquivalence :
    ((inclusion K).sheafPushforwardContinuous SSet.{u} (topology K) (etaleTopology K)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense
    (inclusion K) (topology K) (etaleTopology K) SSet.{u}

instance basisSimplicialSheafify : HasSheafify (topology K) SSet.{u} := by
  rw [topology_eq_bot K]
  infer_instance

instance etaleSimplicialSheafify : HasSheafify (etaleTopology K) SSet.{u} :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (A := SSet.{u})
    (topology K) (etaleTopology K) (inclusion K)

instance basisSheafToPresheafEquivalence :
    (sheafToPresheaf (topology K) SSet.{u}).IsEquivalence := by
  rw [topology_eq_bot K]
  exact inferInstanceAs ((sheafBotEquivalence (C := Discrete I) SSet.{u}).functor.IsEquivalence)

/-- Actual restriction along the geometric charts, viewed as a family of simplicial sets. -/
def restrict :
    Sheaf (etaleTopology K) SSet.{u} ⥤ (Discrete I)ᵒᵖ ⥤ SSet.{u} :=
  (simplicialSheafEquiv K).inverse ⋙ sheafToPresheaf _ _

instance restrictIsEquivalence : (restrict K).IsEquivalence :=
  inferInstanceAs (((simplicialSheafEquiv K).inverse ⋙ sheafToPresheaf _ _).IsEquivalence)

/-- Restriction of the actual sheafified constant is the literal constant family. -/
def constantRestrictIso :
    Functor.const (Discrete I)ᵒᵖ ≅ constantSheaf (etaleTopology K) SSet.{u} ⋙ restrict K :=
  let B := sheafificationAdjunction (topology K) SSet.{u}
  isoWhiskerLeft (Functor.const (Discrete I)ᵒᵖ) (asIso B.unit) ≪≫
    isoWhiskerRight
      (isoWhiskerLeft (Functor.const (base K).Etaleᵒᵖ)
        (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
          (topology K) (etaleTopology K) (inclusion K) SSet.{u}))
      (sheafToPresheaf _ _) ≪≫
    Functor.associator _ _ _

/-- The varying global sections of the actual étale site are the product of the sections on
all the summands. The product is written as a limit over the opposite discrete category. -/
def sectionsRestrictIso :
    (sheafSections (etaleTopology K) SSet.{u}).obj (op (terminalChart K)) ≅
      restrict K ⋙ lim := by
  let e := (restrict K).asEquivalence
  have h : Functor.const (Discrete I)ᵒᵖ ⋙ e.inverse ≅
      constantSheaf (etaleTopology K) SSet.{u} :=
    isoWhiskerRight (constantRestrictIso K) e.inverse ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e.unitIso.symm ≪≫ Functor.rightUnitor _
  exact (constantSheafAdj (etaleTopology K) SSet.{u} (terminalChartIsTerminal K)).rightAdjointUniq
    ((Limits.constLimAdj.comp e.symm.toAdjunction).ofNatIsoLeft h)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
