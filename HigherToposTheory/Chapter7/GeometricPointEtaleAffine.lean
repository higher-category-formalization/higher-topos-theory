module

public import HigherToposTheory.Chapter7.GeometricPointEtaleDescent
public import Mathlib.CategoryTheory.EssentiallySmall

/-! A same-universe ordinary presentation of the actual affine étale site. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u
variable (K : Type u) [Field K]

/-- The identity étale scheme is terminal in the actual étale site. -/
def pointTerminal : IsTerminal (point K) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ MorphismProperty.Over.homMk T.hom (Category.comp_id _))
    (fun {T} f ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f))

abbrev affinePoint : (base K).AffineEtale :=
  Scheme.AffineEtale.mk (𝟙 (base K))

set_option backward.isDefEq.respectTransparency false in
def affinePointTerminal : IsTerminal (affinePoint K) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (Scheme.AffineEtale.Spec (base K)).preimage
      ((pointTerminal K).from ((Scheme.AffineEtale.Spec (base K)).obj T)))
    (fun T f ↦ by
      let F := Scheme.AffineEtale.Spec (base K)
      let g : F.obj T ⟶ F.obj (affinePoint K) := (pointTerminal K).from (F.obj T)
      exact F.map_injective (((pointTerminal K).hom_ext (F.map f) g).trans
        (Functor.map_preimage F g).symm))

abbrev SmallAffineEtale := SmallModel ((base K).AffineEtale)

def smallAffineEtaleEquiv : SmallAffineEtale K ≌ (base K).AffineEtale :=
  (equivSmallModel ((base K).AffineEtale)).symm

abbrev smallAffinePoint :=
  (smallAffineEtaleEquiv K).inverse.obj (affinePoint K)

def smallAffinePointTerminal : IsTerminal (smallAffinePoint K) :=
  IsTerminal.isTerminalObj (smallAffineEtaleEquiv K).inverse (affinePoint K) (affinePointTerminal K)

instance smallAffineFiniteLimits : HasFiniteLimits (SmallAffineEtale K) where
  out J _ _ := by
    let : ∀ T : (base K).AffineEtale, Nonempty (T ⟶ affinePoint K) :=
      fun T ↦ ⟨(affinePointTerminal K).from T⟩
    let : ∀ T : (base K).AffineEtale, Subsingleton (T ⟶ affinePoint K) :=
      fun _ ↦ ⟨(affinePointTerminal K).hom_ext⟩
    let : HasTerminal ((base K).AffineEtale) := hasTerminal_of_unique (affinePoint K)
    let : HasFiniteLimits ((base K).AffineEtale) := hasFiniteLimits_of_hasTerminal_and_pullbacks
    exact Adjunction.hasLimitsOfShape_of_equivalence (smallAffineEtaleEquiv K).functor

def smallAffineEtaleTopology : GrothendieckTopology (SmallAffineEtale K) :=
  (smallAffineEtaleEquiv K).functor.inducedTopology (Scheme.AffineEtale.topology (base K))

/-- The small affine presentation compares to the ordinary sheaves of the actual étale site. -/
def smallAffineEtaleSheafEquiv :
    Sheaf (smallAffineEtaleTopology K) (Type u) ≌ Sheaf (etaleTopology K) (Type u) :=
  ((smallAffineEtaleEquiv K).functor.sheafInducedTopologyEquivOfIsCoverDense
    (Scheme.AffineEtale.topology (base K)) (Type u)).trans
      (Scheme.AffineEtale.sheafEquiv (S := base K) (Type u))

variable [IsSepClosed K]

/-- Restriction identifies the set-valued sheaves of the affine model and the named point basis. -/
def smallAffineToPointSheafEquiv :
    Sheaf (smallAffineEtaleTopology K) (Type u) ≌ Sheaf (topology K) (Type u) :=
  (smallAffineEtaleSheafEquiv K).trans (sheafEquiv K).symm

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
