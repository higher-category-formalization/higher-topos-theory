module

public import HigherToposTheory.Chapter7.SmallEtaleAffineQuillen
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-! The mapping complexes of literal affine restriction and its right Kan extension. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite SSet MonoidalCategory
open HigherToposTheory.LocalModelStructure
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
/-- Literal affine restriction applied to each parameterized presheaf map. -/
def restrictAffineEnriched : EnrichedFunctor SSet.{u}
    ((Site X)ᵒᵖ ⥤ SSet.{u}) ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) where
  obj := (restrictAffinePresheaves X).obj
  map P Q :=
    { app := fun n ↦ TypeCat.ofHom fun f ↦ (restrictAffinePresheaves X).map f
      naturality := by
        intro m n f
        apply ConcreteCategory.hom_ext
        intro α
        rfl }
  map_id P := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  map_comp P Q R := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    rfl

/-- The original ordinary adjunction on the mapping complexes, parameterized by simplices. -/
def affineEnrichedHomAdjunction (P : (Site X)ᵒᵖ ⥤ SSet.{u})
    (Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    (P ⟶[SSet.{u}] (extendAffinePresheaves X).obj Q) ⟶
      ((restrictAffinePresheaves X).obj P ⟶[SSet.{u}] Q) :=
  (restrictAffineEnriched X).map _ _ ≫
    eHomWhiskerLeft SSet.{u} ((restrictAffinePresheaves X).obj P)
      ((restrictAffineAdjunction X).counit.app Q)

set_option backward.isDefEq.respectTransparency false in
theorem affineEnrichedHomAdjunction_app (P : (Site X)ᵒᵖ ⥤ SSet.{u})
    (Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (f : presheafTensor P (stdSimplex.obj n.unop) ⟶ (extendAffinePresheaves X).obj Q) :
    (affineEnrichedHomAdjunction X P Q).app n f =
      ((restrictAffineAdjunction X).homEquiv (presheafTensor P (stdSimplex.obj n.unop)) Q).symm f := by
  rw [Adjunction.homEquiv_counit]
  apply NatTrans.ext
  funext A
  ext m ⟨x, t⟩
  rfl

instance (P : (Site X)ᵒᵖ ⥤ SSet.{u}) (Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    IsIso (affineEnrichedHomAdjunction X P Q) := by
  let : ∀ n, IsIso ((affineEnrichedHomAdjunction X P Q).app n) := by
    intro n
    rw [CategoryTheory.isIso_iff_bijective]
    let e := ((restrictAffineAdjunction X).homEquiv (presheafTensor P (stdSimplex.obj n.unop)) Q).symm
    change Function.Bijective (fun f : presheafTensor P (stdSimplex.obj n.unop) ⟶
      (extendAffinePresheaves X).obj Q ↦ (affineEnrichedHomAdjunction X P Q).app n f)
    have he : (fun f ↦ (affineEnrichedHomAdjunction X P Q).app n f) = ⇑e :=
      funext (affineEnrichedHomAdjunction_app X P Q n)
    exact he.symm ▸ e.bijective
  exact NatIso.isIso_of_isIso_app _

end HigherToposTheory.SmallEtaleLimitSite
